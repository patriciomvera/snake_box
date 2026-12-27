import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s39756 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 7305604288900155785236) (lf 90117)) (node (lf 3691307043) (lf 1080987064931844192) (lf 3691307043) (lf 3691307043)) (node (lf 42336231399437) (lf 112155286896698) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584145481) (lf 9150639026026098540640) (lf 7584145481) (lf 7584145481))) (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 828753601236353050) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 981868287690866712) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 1035944469373550656) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485287) (lf 891789696731021320) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117108257235091) (lf 100059450884107) (lf 7969849213937586257956) (lf 117108257235091)) (node (lf 136901614297241) (lf 119852807749676) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426865689) (lf 1008926169741606984) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130775) (lf 936838887815544840) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214813709) (lf 139647305891904) (lf 7305793463174249873470) (lf 2214813709)) (node (lf 1026937276964839618) (lf 963870381587300406) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 53332690018337) (lf 8412697198885266473044) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277079) (lf 6124985642184786214924) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3424599) (lf 7305658332095684329492) (lf 1204359)) (node (lf 401447) (lf 1080990363735162982) (lf 401447) (lf 401447)) (node (lf 112713499443340) (lf 1117009263874179130) (lf 112713499443340) (lf 112713499443340)) (node (lf 61030211084363) (lf 9150666053121420951658) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1695889) (lf 3506559) (lf 7969876230037792391194) (lf 1695889)) (node (lf 131953275027600) (lf 8855392002071987912728) (lf 131953275027600) (lf 131953275027600)) (node (lf 102762974726248130400518164) (lf 1117012562409111616) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584210993) (lf 936830091722391560) (lf 7584210993) (lf 7584210993))) (node (node (lf 118207768879251) (lf 1053942377691824182) (lf 891813892429758502) (lf 118207768879251)) (node (lf 69823216705591) (lf 139646433034284) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709622493337) (lf 1144039658134208584) (lf 123709622493337) (lf 123709622493337)) (node (lf 136905708208312) (lf 101166478606344) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 4228112411) (lf 126450682888203) (lf 972886377472131142) (lf 4228112411)) (node (lf 127008023109831) (lf 1080963973643829302) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181475939) (lf 9150621005030519259220) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 6272586616372495335436) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3342687) (lf 1071938082557378580) (lf 10000375941)) (node (lf 1053937981793255562) (lf 1026904284635430936) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893198023) (lf 1080989262411497530) (lf 13893198023) (lf 13893198023)) (node (lf 1071985919098699946) (lf 720658412006014998) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473609) (lf 918817896196046872) (lf 7969786161343779700768) (lf 3288473609)) (node (lf 12416491669) (lf 8634085116382599184408) (lf 12416491669) (lf 12416491669)) (node (lf 103367511432038939215151174) (lf 1080992560946430016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974947) (lf 720660604922314760) (lf 974947) (lf 974947))) (node (node (lf 18143619768329) (lf 131948912001035) (lf 7674638261661448142890) (lf 18143619768329)) (node (lf 175926222913568) (lf 1117010363385823276) (lf 175926222913568) (lf 175926222913568)) (node (lf 104576584825608357357895706) (lf 9150539935839179931724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310388927) (lf 114361557975048) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6509830161) (lf 963886877550231636) (lf 6509830161) (lf 6509830161)) (node (lf 48933703852101) (lf 8412697182392592056374) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778560549) (lf 9150611998930776129622) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 7674566187574735667212) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4899151881) (lf 3285391) (lf 101165136855062) (lf 4899151881)) (node (lf 4228259887) (lf 1053925882802421784) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 125351037042752) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826572574799) (lf 855780694075883568) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5570224147) (lf 100059182366731) (lf 7010510435711887654948) (lf 5570224147)) (node (lf 135802102669479) (lf 100059450884140) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 981901273039798344) (lf 1777753) (lf 1777753)) (node (lf 991349) (lf 101165807435784) (lf 991349) (lf 991349))) (node (node (lf 119309428007061) (lf 123154362794048) (lf 882809992917844030) (lf 119309428007061)) (node (lf 46734412161093) (lf 1080992560946429996) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820749) (lf 9371972922318135263308) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 936857579513495560) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 1035945568885194763) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 9150620988537844842550) (lf 120410416455883) (lf 120410416455883)) (node (lf 127008828350631) (lf 9150612001129799385178) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178821) (lf 891813890684928012) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286731) (lf 3211601) (lf 6125039689778361270292) (lf 286731)) (node (lf 100617059360931) (lf 1035953267681312868) (lf 100617059360931) (lf 100617059360931)) (node (lf 100344827939109294114947140) (lf 123151745351738) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 843849) (lf 8855473108646722584676) (lf 843849) (lf 843849))) (node (node (lf 112159649513604) (lf 3375485) (lf 747682206847385626) (lf 112159649513604)) (node (lf 3288719405) (lf 1053925882802536472) (lf 3288719405) (lf 3288719405)) (node (lf 14698602707) (lf 1144030862041055296) (lf 14698602707) (lf 14698602707)) (node (lf 140203773485231) (lf 76972122275848) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295441557) (lf 100064886784054) (lf 8781623046772594769956) (lf 14295441557)) (node (lf 34638576115739) (lf 136347495432236) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426767385) (lf 1117012562409111624) (lf 66526426767385) (lf 66526426767385)) (node (lf 17114783927) (lf 765703198936973320) (lf 17114783927) (lf 17114783927))) (node (node (lf 1279039888104259596) (lf 116557561364552) (lf 7969885257028256448574) (lf 1279039888104259596)) (node (lf 1026937276964839556) (lf 1035927976698970166) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 12986944728738600517664) (lf 9371927890719907987540) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522841) (lf 7010429357724455305228) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335435) (lf 3342681) (lf 7969786154746709934100) (lf 1335435)) (node (lf 303113) (lf 1144040758250029158) (lf 303113) (lf 303113)) (node (lf 5436465223) (lf 1144031961552699450) (lf 5436465223) (lf 5436465223)) (node (lf 109412288176133265261609034) (lf 87969184874504) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1302663) (lf 136348770959367) (lf 828752502127362080) (lf 1302663)) (node (lf 1499315) (lf 8265105198911463276568) (lf 1499315) (lf 1499315)) (node (lf 119311307415701) (lf 1080987063388209216) (lf 119311307415701) (lf 119311307415701)) (node (lf 13577312605488510795824) (lf 720658405899026440) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 100615985488019) (lf 1144014370239397942) (lf 101166210596902) (lf 100615985488019)) (node (lf 140200551833759) (lf 1053954470104891436) (lf 140200551833759) (lf 140200551833759)) (node (lf 1008925627905638552) (lf 1144040757645852744) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1007707) (lf 909820588183601160) (lf 1007707) (lf 1007707))) (node (node (lf 6375858207) (lf 131948912115723) (lf 1071975465952723032) (lf 6375858207)) (node (lf 1035945575865442438) (lf 9150503894947532996662) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15369789635) (lf 9372026969911710318676) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 7305604284502109274124) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 6125039690877872898070) (lf 13221666949)) (node (lf 24741897609229) (lf 819738699360550936) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 1117019159478976570) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315742765) (lf 738678308073668640) (lf 7315742765) (lf 7315742765))) (node (node (lf 5436219409) (lf 981868290979348504) (lf 972878685319921696) (lf 5436219409)) (node (lf 34638307581975) (lf 8486529178191163850776) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 1144050653250650176) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007667) (lf 101165404733448) (lf 1007667) (lf 1007667))) (node (node (lf 48930482233365) (lf 139647305891898) (lf 101166479032362) (lf 48930482233365)) (node (lf 5033746499) (lf 1117012562409111596) (lf 5033746499) (lf 5033746499)) (node (lf 14698561738) (lf 8486466156383682871372) (lf 14698561738) (lf 14698561738)) (node (lf 17114710206) (lf 891817184522125320) (lf 17114710206) (lf 17114710206))) (node (node (lf 123705863954585) (lf 1026937272333533268) (lf 123705863954585) (lf 123705863954585)) (node (lf 48933166948361) (lf 8412724203990356328502) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369781444) (lf 9371981935014948159574) (lf 15369781444) (lf 15369781444)) (node (lf 3473723) (lf 828753600296828940) (lf 3473723) (lf 3473723)))) (node (node (node (lf 221195) (lf 3457393) (lf 891795195900248086) (lf 221195)) (node (lf 7449468971) (lf 83567716073496) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 136347495497792) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 69826438291503) (lf 114357061795920) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161191059) (lf 9060286508) (lf 747687704405524516) (lf 14161191059)) (node (lf 100617327796375) (lf 981884780365135916) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 1053958868151468104) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523817079) (lf 909815090625380360) (lf 8523817079) (lf 8523817079))) (node (node (lf 972878684850667668) (lf 125351036977163) (lf 104465953439806) (lf 972878684850667668)) (node (lf 55531042086981) (lf 100059853570102) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825498701915) (lf 9150639015030982262860) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 936859778536783880) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 1117010364661170262) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 9150666024534118629430) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805189808295) (lf 9150639022727563657306) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227975) (lf 5903633724897170210836) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548899) (lf 3375445) (lf 7010483405318030360596) (lf 548899)) (node (lf 1035923583015338118) (lf 1080989264223535204) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114897932) (lf 131948912115770) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121000009) (lf 9150639028225121796196) (lf 8121000009) (lf 8121000009))) (node (node (lf 647185) (lf 3473789) (lf 765696605356900378) (lf 647185)) (node (lf 7583703085) (lf 7896125281440327368728) (lf 7583703085) (lf 7583703085)) (node (lf 14698569875) (lf 1035945568885194816) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762366017710) (lf 720657306387382280) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 30238247673875) (lf 981884783653765174) (lf 765703202426667046) (lf 30238247673875)) (node (lf 11585104751532957909018) (lf 117653516124204) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 103972048137830297449857048) (lf 1053965465221333064) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9372063017957162926262) (lf 882796790993436680) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1279072873453092876) (lf 119856096297032) (lf 7674737355146901635140) (lf 1279072873453092876)) (node (lf 56630687899719) (lf 918834384642572342) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709622460577) (lf 8855446078252865290324) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391773) (lf 7674512144379207122956) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597603) (lf 3473755) (lf 972878684514615316) (lf 1597603)) (node (lf 58827831894059) (lf 1117021359777448042) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 1117012562409111610) (lf 6375989323) (lf 6375989323)) (node (lf 131407411962059) (lf 720652914447876108) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695903) (lf 819738698689216523) (lf 828753601639006240) (lf 1695903)) (node (lf 12282388627) (lf 9371909843336049639448) (lf 12282388627) (lf 12282388627)) (node (lf 117112082825364) (lf 1053967664244621376) (lf 117112082825364) (lf 117112082825364)) (node (lf 132507124760752) (lf 792716001010696200) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7895918115861830975622) (lf 9328721978) (lf 7969849215037097885734) (lf 7895918115861830975622)) (node (lf 139650795946142) (lf 981901273039798316) (lf 139650795946142) (lf 139650795946142)) (node (lf 1117015867454554264) (lf 1117024657037197384) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 958573) (lf 855780690384781320) (lf 958573) (lf 958573))) (node (node (lf 10671579287) (lf 136347495497739) (lf 10671579287) (lf 10671579287)) (node (lf 4899528773) (lf 8486457137089800208438) (lf 4899528773) (lf 4899528773)) (node (lf 15504007331) (lf 8855419057754612645974) (lf 15504007331) (lf 15504007331)) (node (lf 3391789) (lf 6051252709085342334988) (lf 3391789) (lf 3391789)))) (node (node (node (lf 73735) (lf 3391845) (lf 720658410059857942) (lf 73735)) (node (lf 11068262641749675245580) (lf 8633895965198249279512) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750363153) (lf 1117024657037197370) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315693645) (lf 855771897982861344) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 1035911486239457304) (lf 855771896439357472) (lf 11879587985)) (node (lf 93696104730988573316399126) (lf 9371972893730832941080) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 1008918473160097864) (lf 118211661586583) (lf 118211661586583)) (node (lf 111830139851395718072385586) (lf 909811792090447880) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10330573015638421438472) (lf 112155286831115) (lf 855785096081817648) (lf 10330573015638421438472)) (node (lf 14161584323) (lf 1117015860944044076) (lf 14161584323) (lf 14161584323)) (node (lf 120410617757850) (lf 9371927886321861476428) (lf 120410617757850) (lf 120410617757850)) (node (lf 3318163) (lf 104459913379848) (lf 3318163) (lf 3318163))) (node (node (lf 123156108132504) (lf 1117009263874179083) (lf 123156108132504) (lf 123156108132504)) (node (lf 5436416009) (lf 9150593966940080570422) (lf 5436416009) (lf 5436416009)) (node (lf 1892455) (lf 9372062999808240975958) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 828755799320117260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1269899) (lf 3424627) (lf 828750302701420570) (lf 1269899)) (node (lf 11879702699) (lf 1035911484024553496) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898653840) (lf 1035940071326974016) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 140203907735787) (lf 693631310173929480) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013756563) (lf 119852807585803) (lf 828759099465662500) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 1116992771199516716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 981902372551442504) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800679) (lf 1071944679626637320) (lf 8523800679) (lf 8523800679))) (node (node (lf 6107389979) (lf 126453166161984) (lf 1071964475802632260) (lf 6107389979)) (node (lf 97926681115943860034904068) (lf 981884780365168694) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 69825364451415) (lf 8265105231896812109908) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 114355518177288) (lf 3244303) (lf 3244303))) (node (node (lf 8338730055520019054755) (lf 1008926172627337306) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 116553870213178) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1108012517094375590) (lf 9372063002007264231514) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3162443) (lf 7010438369321756573716) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 7969714097152671875092) (lf 1204357)) (node (lf 3288653861) (lf 1144039659006836836) (lf 3288653861) (lf 3288653861)) (node (lf 114912724033677) (lf 1117004865827602490) (lf 114912724033677) (lf 114912724033677)) (node (lf 991345) (lf 9372063007504822370404) (lf 991345) (lf 991345))) (node (node (lf 1187979) (lf 3383707) (lf 891813891624452122) (lf 1187979)) (node (lf 7583834161) (lf 9150503878454858579992) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726248130400632900) (lf 1026940568519524416) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372022478413690945710) (lf 855765297221763080) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84023517438318590189256710) (lf 1026920779927552054) (lf 7453277330577507614758) (lf 84023517438318590189256710)) (node (lf 35738356244535) (lf 126450682888236) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930391) (lf 1035953265466703944) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775325369) (lf 972868784883023880) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214846487) (lf 123154631229512) (lf 7969930296323065118788) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 1008906378532159542) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709555343520) (lf 8634103163766457532500) (lf 123709555343520) (lf 123709555343520)) (node (lf 3522845) (lf 5682272791614206427148) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3211615) (lf 7969885233938512265236) (lf 2483101701)) (node (lf 95668988559498) (lf 1144050654123114616) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449862223) (lf 1080987063388209210) (lf 7449862223) (lf 7449862223)) (node (lf 130857656139978) (lf 855760902866583564) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1140957193) (lf 83567178874891) (lf 828755800662294560) (lf 1140957193)) (node (lf 1466533) (lf 9150566928849641881624) (lf 1466533) (lf 1466533)) (node (lf 52232775720983) (lf 1053968763756265536) (lf 52232775720983) (lf 52232775720983)) (node (lf 958563) (lf 891795194289242120) (lf 958563) (lf 958563))) (node (node (lf 1253401) (lf 125353654517818) (lf 8781559997477323096102) (lf 1253401)) (node (lf 175926223028272) (lf 1117009263874179116) (lf 175926223028272) (lf 175926223028272)) (node (lf 52232909905947) (lf 8265096220299510841420) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826438225983) (lf 104465953177608) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4362346527) (lf 963882479503720524) (lf 4362346527) (lf 4362346527)) (node (lf 44535120453641) (lf 8043744286519220420662) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 8855446079352376918102) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 7010483400919983849484) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1237127) (lf 3391851) (lf 7010555464011580047382) (lf 1237127)) (node (lf 11068532859376786243596) (lf 83567716024344) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085573325) (lf 116553870278720) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856929895) (lf 101166210785318) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 1116976279532273688) (lf 972865486751203360) (lf 1204243)) (node (lf 105015777091751) (lf 8855491081263790243864) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108004270019068054) (lf 1080976068271767624) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1859795) (lf 1071941381091704840) (lf 1859795) (lf 1859795))) (node (node (lf 101715631349911) (lf 117653516058635) (lf 972878686393663536) (lf 101715631349911)) (node (lf 15235342531) (lf 1117018059967332396) (lf 15235342531) (lf 15235342531)) (node (lf 761947) (lf 8486529206778466173004) (lf 761947) (lf 761947)) (node (lf 3514795) (lf 936856480001851400) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 1008923973604081750) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 9150611981338590085174) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 6912794663) (lf 9150593986731289870426) (lf 6912794663) (lf 6912794663)) (node (lf 3473729) (lf 7010555458514021908492) (lf 3473729) (lf 3473729)))) (node (node (node (lf 3020038157) (lf 3375481) (lf 7674566195271317061658) (lf 3020038157)) (node (lf 11745452199) (lf 1143997876692058136) (lf 11745452199) (lf 11745452199)) (node (lf 5704933443) (lf 963886874261880896) (lf 5704933443) (lf 5704933443)) (node (lf 132507192058063) (lf 792710503452475400) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1677893651) (lf 131950724382764) (lf 855785095276511268) (lf 1677893651)) (node (lf 9076653869361651826838) (lf 131948912001068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 1053959967663112264) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798647) (lf 101166075904008) (lf 7986798647) (lf 7986798647))) (node (node (lf 119857371897994) (lf 136347495432199) (lf 108863999950918) (lf 119857371897994)) (node (lf 125908377247941) (lf 1080963973643714614) (lf 125908377247941) (lf 125908377247941)) (node (lf 105785658228184424395685918) (lf 8855401042256591503444) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195157) (lf 5534689831825006821388) (lf 3195157) (lf 3195157))) (node (node (lf 15369281699) (lf 1144034161448697946) (lf 15369281699) (lf 15369281699)) (node (lf 8634058124478159274122) (lf 125351036977210) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121016421) (lf 9150612004428334268512) (lf 8121016421) (lf 8121016421)) (node (lf 3293515) (lf 6272586620770541846548) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 7674539170375017906196) (lf 155653)) (node (lf 3691372583) (lf 1117015860944044043) (lf 3691372583) (lf 3691372583)) (node (lf 44535388872717) (lf 116553870278714) (lf 44535388872717) (lf 44535388872717)) (node (lf 925799) (lf 9150666047623862812768) (lf 925799) (lf 925799))) (node (node (lf 79174300680324) (lf 3539321) (lf 7010510430214329516058) (lf 79174300680324)) (node (lf 16040583343) (lf 1008889885857742872) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 1053958868151468096) (lf 14698586323) (lf 14698586323)) (node (lf 131407411994831) (lf 909804095508938760) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14295408787) (lf 100064886734902) (lf 855774095462613028) (lf 14295408787)) (node (lf 16711622809) (lf 125351036977196) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769417) (lf 1026940568519524424) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130743) (lf 972867685371379720) (lf 16712130743) (lf 16712130743))) (node (node (lf 6241394715) (lf 112159246352456) (lf 7969876249829001691198) (lf 6241394715)) (node (lf 954875284410613892) (lf 981884780365217846) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 53332689952801) (lf 8486484175180238897236) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326231) (lf 6272559594774731063308) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3490135) (lf 7453232284685629177876) (lf 1335431)) (node (lf 319497) (lf 1117019160485757030) (lf 319497) (lf 319497)) (node (lf 114362968211596) (lf 1144030862041055290) (lf 114362968211596) (lf 114362968211596)) (node (lf 61030211084331) (lf 9372063010803357253738) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1302667) (lf 3539327) (lf 909811793433018394) (lf 1302667)) (node (lf 131953275027600) (lf 9150539907251877609496) (lf 131953275027600) (lf 131953275027600)) (node (lf 119311307530437) (lf 1144034160575987776) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856716849) (lf 972858889278226440) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985504407) (lf 1080963973643681803) (lf 909828290939273254) (lf 100615985504407)) (node (lf 69823216705567) (lf 954875276826345516) (lf 69823216705567) (lf 69823216705567)) (node (lf 136903762026649) (lf 1053968763756265544) (lf 136903762026649) (lf 136903762026649)) (node (lf 16711876792) (lf 855777391849848840) (lf 16711876792) (lf 16711876792))) (node (node (lf 6375596059) (lf 126453166161992) (lf 972888576495386698) (lf 6375596059)) (node (lf 963883583311200390) (lf 1116992771199664182) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181492323) (lf 8855491114249139077204) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 828747003226963980) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 6125012669280108625942) (lf 11074117765)) (node (lf 26941055131685) (lf 1080947480969183256) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 1117018059967332410) (lf 16040714443) (lf 16040714443)) (node (lf 7584194667) (lf 101165137043478) (lf 7584194667) (lf 7584194667))) (node (node (lf 5435957257) (lf 954846692946640920) (lf 855785095008075808) (lf 5435957257)) (node (lf 1351829) (lf 8855446045267516456984) (lf 1351829) (lf 1351829)) (node (lf 103367511432038939215151126) (lf 1117021358502264896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974931) (lf 747682203089190920) (lf 974931) (lf 974931))) (node (node (lf 48930482233367) (lf 136347495383051) (lf 7969786166841337839658) (lf 48930482233367)) (node (lf 1597507) (lf 1035947767908483116) (lf 1597507) (lf 1597507)) (node (lf 104576584816600607743361050) (lf 9371900864724097204300) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114775790) (lf 118759604551688) (lf 17114775790) (lf 17114775790))) (node (node (lf 6510092321) (lf 963886877818667092) (lf 6510092321) (lf 6510092321)) (node (lf 5436416069) (lf 8855419040162426601526) (lf 5436416069) (lf 5436416069)) (node (lf 59930162274341) (lf 8634112172065223917654) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359035) (lf 7969714092754625363980) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760533807327459983364) (lf 3309935) (lf 7305766419586253045782) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 1080947480969297944) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579089) (lf 126450682888256) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826572574767) (lf 936845487368699952) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659219) (lf 100064886702124) (lf 7305658340891777351716) (lf 10134659219)) (node (lf 135802102669463) (lf 100059853537324) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 1008922871206674504) (lf 53332287348821) (lf 53332287348821)) (node (lf 958565) (lf 855771894291628040) (lf 958565) (lf 958565))) (node (node (lf 119309428072601) (lf 123151745286155) (lf 891817192172601406) (lf 119309428072601)) (node (lf 55530505183301) (lf 1117021358502264876) (lf 55530505183301) (lf 55530505183301)) (node (lf 761941) (lf 8855473095452583051340) (lf 761941) (lf 761941)) (node (lf 3227913) (lf 972886377069330440) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 1080981567642140758) (lf 12013838499) (lf 12013838499)) (node (lf 129206509478091) (lf 9371981917422762115126) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805726941383) (lf 9150621008329054142554) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195205) (lf 972878683977744396) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 6272613642368306118676) (lf 548875)) (node (lf 127005875298467) (lf 1035953265466703883) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344237589254090412032012) (lf 125351037042746) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8121098341) (lf 9150621013826612281444) (lf 8121098341) (lf 8121098341))) (node (node (lf 139275) (lf 3391869) (lf 6494019610548032061466) (lf 139275)) (node (lf 35737416622125) (lf 1080947480969412632) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134467) (lf 981902372551442496) (lf 14430134467) (lf 14430134467)) (node (lf 140203773452495) (lf 1071933684510195720) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295408773) (lf 100064618414134) (lf 828755801064947750) (lf 14295408773)) (node (lf 34638576050203) (lf 139646432968748) (lf 34638576050203) (lf 34638576050203)) (node (lf 103971162662587912732344344) (lf 1144034160575987784) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577781975) (lf 792724797103849480) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164982626674442252) (lf 117653516124167) (lf 891817186132803646) (lf 10478164982626674442252)) (node (lf 1630279) (lf 1053942375476887606) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600452128) (lf 8412724220483030745172) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195163) (lf 7231790286609372577804) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3359067) (lf 855785094202769428) (lf 1597579)) (node (lf 401417) (lf 1144040757645852683) (lf 401417) (lf 401417)) (node (lf 6376005711) (lf 1026940568519524410) (lf 6376005711) (lf 6376005711)) (node (lf 109412288176133265261609002) (lf 104461456883720) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433735) (lf 83565836697611) (lf 7010501426313609642016) (lf 1433735)) (node (lf 1466531) (lf 8486466127796380549144) (lf 1466531) (lf 1466531)) (node (lf 118761551708356) (lf 1117015860944044096) (lf 118761551708356) (lf 118761551708356)) (node (lf 132507191877809) (lf 738672804676943880) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118209782145171) (lf 4295442443) (lf 1071957877524906022) (lf 118209782145171)) (node (lf 105015575691422) (lf 1080976068271767596) (lf 105015575691422) (lf 105015575691422)) (node (lf 9150593986187843240088) (lf 1080992560946430024) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 1007675) (lf 972870983906312200) (lf 1007675) (lf 1007675))) (node (node (lf 10805829787) (lf 131950724382792) (lf 10805829787) (lf 10805829787)) (node (lf 8486466157489704943750) (lf 8043735279319965663286) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789603) (lf 9372062998708729348180) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 7674539165976971395084) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 6493974572352735019030) (lf 13221798021)) (node (lf 59926403964965) (lf 819738699897421848) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843418185) (lf 1144040757645852730) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194661) (lf 792721503199559712) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715085) (lf 1008889888475185176) (lf 101165807943712) (lf 10805715085)) (node (lf 11437512784544503578662) (lf 8634103130781108699160) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415303) (lf 954875276826345544) (lf 135804250415303) (lf 135804250415303)) (node (lf 811091) (lf 855768595756695560) (lf 811091) (lf 811091))) (node (node (lf 48929945329673) (lf 9060286528) (lf 7453340383171314171946) (lf 48929945329673)) (node (lf 6644359235) (lf 1144034160575987756) (lf 6644359235) (lf 6644359235)) (node (lf 14698561690) (lf 9150548943038434689100) (lf 14698561690) (lf 14698561690)) (node (lf 140204243271870) (lf 909831583300042760) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 123705863905425) (lf 1035944471588290644) (lf 123705863905425) (lf 123705863905425)) (node (lf 4899512329) (lf 8486511180285328752694) (lf 4899512329) (lf 4899512329)) (node (lf 15369781412) (lf 9150639020528540401750) (lf 15369781412) (lf 15369781412)) (node (lf 3506491) (lf 7010510422517748121612) (lf 3506491) (lf 3506491)))) (node (node (node (lf 352267) (lf 3482023) (lf 6051252716781923729434) (lf 352267)) (node (lf 4228243495) (lf 954846689523925016) (lf 4228243495) (lf 4228243495)) (node (lf 1080978823360118928) (lf 139646433034304) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 110620845065368920025317422) (lf 130849736343646) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 9328721964) (lf 8781397866791225835556) (lf 10403111059)) (node (lf 105015642742935) (lf 1026920777309929516) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 1080980466318344264) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147495) (lf 936836688792256520) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878685320454294) (lf 125353654517824) (lf 891820490707484740) (lf 972878685320454294)) (node (lf 97926090784102505085681668) (lf 100060390441014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825498701911) (lf 9150666036628746534988) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326221) (lf 972888576092618760) (lf 3326221) (lf 3326221))) (node (node (lf 15235080355) (lf 1144031962157006934) (lf 15235080355) (lf 15235080355)) (node (lf 129206509461699) (lf 9372026953419035902006) (lf 129206509461699) (lf 129206509461699)) (node (lf 1108016365720846534) (lf 9371999951612480929882) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3260743) (lf 6124994653782087483412) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 7231844334202947633172) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 1117018059967332363) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082885) (lf 136347495497786) (lf 114912724082885) (lf 114912724082885)) (node (lf 991333) (lf 9371999957110039068772) (lf 991333) (lf 991333))) (node (node (lf 385055) (lf 3506557) (lf 7969786158045244817434) (lf 385055)) (node (lf 35737416605713) (lf 8265060162915189489688) (lf 35737416605713) (lf 35737416605713)) (node (lf 8043744303020015894674) (lf 1080981565829988416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8855513644349823500462) (lf 747678904554258440) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 30238650343447) (lf 1008906381149601846) (lf 828759099599880230) (lf 30238650343447)) (node (lf 11585104751532957843482) (lf 119852807815212) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709622509781) (lf 1080987063388209224) (lf 123709622509781) (lf 123709622509781)) (node (lf 2039929) (lf 891803990382395400) (lf 2039929) (lf 2039929))) (node (node (lf 1279072873855746060) (lf 123151745351687) (lf 7969885260326791331908) (lf 1279072873855746060)) (node (lf 56630687883331) (lf 954863182198407222) (lf 56630687883331) (lf 56630687883331)) (node (lf 15101264080) (lf 9150593983432754987092) (lf 15101264080) (lf 15101264080)) (node (lf 3440925) (lf 7969660049559096819724) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7453340371076686266388) (lf 7158066364012550996100)) (node (lf 58827831861283) (lf 1117024657037197323) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731147) (lf 1144034160575987770) (lf 7449731147) (lf 7449731147)) (node (lf 131407411962027) (lf 792710508083281932) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695919) (lf 83571943882776) (lf 7674593220167616217120) (lf 1695919)) (node (lf 1515699) (lf 8265123213309972791320) (lf 1515699) (lf 1515699)) (node (lf 118761551593620) (lf 1080989262411497536) (lf 118761551593620) (lf 118761551593620)) (node (lf 132507124760752) (lf 101165136265224) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7896026202252887867526) (lf 119856096297018) (lf 855775194974240806) (lf 7896026202252887867526)) (node (lf 1144019320927797406) (lf 1008922871206674476) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1794139) (lf 1144046255204073544) (lf 1794139) (lf 1794139)) (node (lf 893021) (lf 882802288551657480) (lf 893021) (lf 893021))) (node (node (lf 12819095707) (lf 136348770959432) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 8855392018564662329398) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442819) (lf 9150566962934502342742) (lf 15772442819) (lf 15772442819)) (node (lf 3440941) (lf 6125039685380314759180) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3424613) (lf 828753600967917590) (lf 188423)) (node (lf 11068532859376786292772) (lf 9150404799263056248856) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 101553310987325458780586000) (lf 1144046255204073530) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315693613) (lf 909815093511405600) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027071633) (lf 1035911484024225803) (lf 7969876233336327274528) (lf 14027071633)) (node (lf 105015777091763) (lf 8634112137980363456536) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804116066455) (lf 1026932871938015304) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023651) (lf 936833390257324040) (lf 2023651) (lf 2023651))) (node (node (lf 88520954929301) (lf 116553870213131) (lf 882806693846089776) (lf 88520954929301)) (node (lf 15235326147) (lf 1035953265466703916) (lf 15235326147) (lf 15235326147)) (node (lf 6510321755) (lf 8412724216084984234060) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 1071961172301299720) (lf 3350935) (lf 3350935))) (node (node (lf 123156108132496) (lf 1117009265149542484) (lf 123156108132496) (lf 123156108132496)) (node (lf 5973286921) (lf 9371954895824997842998) (lf 5973286921) (lf 5973286921)) (node (lf 7986864231) (lf 8412724223781565628506) (lf 7986864231) (lf 7986864231)) (node (lf 3375425) (lf 7010528436916257636364) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1400971) (lf 3506547) (lf 7010483408616565243930) (lf 1400971)) (node (lf 11879702695) (lf 1053925882802470936) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1053954470104891456) (lf 1728595) (lf 1728595)) (node (lf 132507192090831) (lf 720652908340805640) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161240211) (lf 123151745122315) (lf 7010555471708161441828) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 1144014369366392876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 1008923970718318664) (lf 48934106505241) (lf 48934106505241)) (node (lf 8523800663) (lf 747687700647411720) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590957989897410068490) (lf 128649974513675) (lf 909835988728627270) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 1008906378532044854) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825364451359) (lf 8412679184486756958292) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260687) (lf 118753564753928) (lf 3260687) (lf 3260687))) (node (node (lf 1351717) (lf 1035947767908483083) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 117653516058682) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1108016365720617126) (lf 8486529217773582450784) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195211) (lf 7969669061156398088212) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 6493992585651732906004) (lf 1335429)) (node (lf 2617548809) (lf 1053968763756265483) (lf 2617548809) (lf 2617548809)) (node (lf 114362968260804) (lf 1008922871206674490) (lf 114362968260804) (lf 114362968260804)) (node (lf 925769) (lf 9150639029324633423974) (lf 925769) (lf 925769))) (node (node (lf 1187975) (lf 3408255) (lf 972878684917268506) (lf 1187975)) (node (lf 11879694480) (lf 7896161310237346398232) (lf 11879694480) (lf 11879694480)) (node (lf 102762974726248130400632852) (lf 1035947767908483136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 882786895388639240) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279848181766) (lf 1035927978913873974) (lf 7969786164642314584102) (lf 84023517546408279848181766)) (node (lf 69823350956091) (lf 128649974579244) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709622509721) (lf 1053967664244621384) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712122584) (lf 91265773649928) (lf 16712122584) (lf 16712122584))) (node (node (lf 4228128799) (lf 125353386082376) (lf 8781560015069509140550) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 1026920777310076982) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709555343520) (lf 9150611997831264501844) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178785) (lf 5903633720499123699724) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3244383) (lf 891794096388620308) (lf 4630585349)) (node (lf 1053937981793255562) (lf 83567179038744) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14027448523) (lf 1117015860944044090) (lf 14027448523) (lf 14027448523)) (node (lf 130857656139946) (lf 76973666451468) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 3288473613) (lf 83571943997464) (lf 7969759139746015428640) (lf 3288473613)) (node (lf 12013838485) (lf 9371927857734559154200) (lf 12013838485) (lf 12013838485)) (node (lf 48934106488855) (lf 1080990361923141696) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 909809593067159560) (lf 958547) (lf 958547))) (node (node (lf 18143619768341) (lf 126450682773515) (lf 972868785286086694) (lf 18143619768341)) (node (lf 175926223028256) (lf 981902372551442476) (lf 175926223028256) (lf 175926223028256)) (node (lf 52232909840411) (lf 8412670172889455689804) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529118) (lf 107764488110088) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4362346521) (lf 1026932874287022156) (lf 4362346521) (lf 4362346521)) (node (lf 5973286983) (lf 8486466144289054965814) (lf 5973286983) (lf 5973286983)) (node (lf 7315693667) (lf 9150593984532266614870) (lf 7315693667) (lf 7315693667)) (node (lf 3359031) (lf 7231844329804901122060) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3441003) (lf 855785094336987158) (lf 1368199)) (node (lf 1433647) (lf 963853888912834584) (lf 1433647) (lf 1433647)) (node (lf 132505178595533) (lf 117653516124224) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574827) (lf 101166210834470) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1543675923) (lf 1116976279800709144) (lf 8781623044573571514400) (lf 1543675923)) (node (lf 105015777091735) (lf 9150638986443679940632) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 1117004865827602504) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859763) (lf 738678302235164680) (lf 1859763) (lf 1859763))) (node (node (lf 119307817394327) (lf 119852807749639) (lf 8781505959779352690736) (lf 119307817394327)) (node (lf 14161633475) (lf 1080990361923141676) (lf 14161633475) (lf 14161633475)) (node (lf 6510321749) (lf 8634103159368411021388) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 972885277557686280) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 1026938371845161046) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 9371972910223507357750) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029808136231) (lf 9371954915616207143002) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506497) (lf 7969786150348663422988) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5167521805) (lf 3408249) (lf 7969714100451206758426) (lf 5167521805)) (node (lf 12819226795) (lf 918817891968155672) (lf 12819226795) (lf 12819226795)) (node (lf 5704933395) (lf 981901273039798336) (lf 5704933395) (lf 5704933395)) (node (lf 132507192058031) (lf 101164465094664) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5704458261) (lf 136347495268363) (lf 882806693040783396) (lf 5704458261)) (node (lf 9076653868811560468630) (lf 136347495383084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 1080981565829988424) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986667575) (lf 855774093314916360) (lf 7986667575) (lf 7986667575))) (node (node (lf 119857170497674) (lf 136347495432203) (lf 1071965575314260038) (lf 119857170497674)) (node (lf 117111747289221) (lf 1116992771199549494) (lf 117111747289221) (lf 117111747289221)) (node (lf 105785658223678075989245982) (lf 9150548947436481200212) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162391) (lf 5682263784414951669772) (lf 3162391) (lf 3162391))) (node (node (lf 15369281669) (lf 1026943869403299936) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 126450682822714) (lf 1679437) (lf 1679437)) (node (lf 6913040457) (lf 8855473106447699329120) (lf 6913040457) (lf 6913040457)) (node (lf 3342667) (lf 828747003763834900) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 548869) (lf 3539277) (lf 7969687075554907602964) (lf 548869)) (node (lf 6912663591) (lf 1117015862219309152) (lf 6912663591) (lf 6912663591)) (node (lf 51132727140365) (lf 117653516124218) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121016393) (lf 9372026976508780085344) (lf 8121016393) (lf 8121016393))) (node (node (lf 918813498284261508) (lf 3187075) (lf 7305658335394219212826) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 1026904284635660312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 1080980466318344256) (lf 14295916739) (lf 14295916739)) (node (lf 131407411994799) (lf 936825693675814920) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268876933) (lf 100064618348598) (lf 8781505953182282924068) (lf 10268876933)) (node (lf 136351858475160) (lf 126450682822700) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332287234073) (lf 1035947767908483144) (lf 53332287234073) (lf 53332287234073)) (node (lf 17114783975) (lf 90166262005768) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812111373) (lf 112159514787912) (lf 882809986878046270) (lf 1812111373)) (node (lf 1026932878448541828) (lf 1008906378532094006) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332287299617) (lf 8855419056655101018196) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424537) (lf 6493920523659648335884) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597575) (lf 3178841) (lf 6494019607249497178132) (lf 1597575)) (node (lf 3288637449) (lf 1117019159478976523) (lf 3288637449) (lf 3288637449)) (node (lf 1695823) (lf 1035945568885194810) (lf 1695823) (lf 1695823)) (node (lf 59930564976683) (lf 9372063014101892137072) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1433739) (lf 9328656391) (lf 972862188216320026) (lf 1433739)) (node (lf 16107577488) (lf 9371900836136794882072) (lf 16107577488) (lf 16107577488)) (node (lf 119311307530389) (lf 1026943867054456896) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584194641) (lf 81370168852488) (lf 7584194641) (lf 7584194641))) (node (node (lf 118208171548823) (lf 1116992772475125814) (lf 936849888703545382) (lf 118208171548823)) (node (lf 96114251522628260181950494) (lf 1026932871938015276) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 136904298930329) (lf 1080990361923141704) (lf 136904298930329) (lf 136904298930329)) (node (lf 1040507) (lf 882798990016725000) (lf 1040507) (lf 1040507))) (node (node (lf 4228112407) (lf 128652189450312) (lf 972891875030270032) (lf 4228112407)) (node (lf 1035941177349128326) (lf 1144014369366540342) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504023779) (lf 9150639019429028773972) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 7010456379322219577356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 7010456384819777716246) (lf 13221601413)) (node (lf 26941055131661) (lf 1116976278525018136) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 1144039658134208570) (lf 16040714439) (lf 16040714439)) (node (lf 7315742821) (lf 972859990736568342) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288604689) (lf 963853892201398296) (lf 882806692772347936) (lf 3288604689)) (node (lf 101167016476820) (lf 9150593950447406153752) (lf 101167016476820) (lf 101167016476820)) (node (lf 103367511432038389123694614) (lf 1117024657037197376) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974899) (lf 765696601867108360) (lf 974899) (lf 974899))) (node (node (lf 48929945346057) (lf 136348770959418) (lf 909828291207708714) (lf 48929945346057)) (node (lf 4765294659) (lf 1053962166686400556) (lf 4765294659) (lf 4765294659)) (node (lf 104576584825607806998102042) (lf 8265105227498765598796) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204243271870) (lf 12348801032) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 53330676293657) (lf 981901273039798279) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120437257) (lf 9150566945342316298294) (lf 44535120437257) (lf 44535120437257)) (node (lf 107598678076771388835266596) (lf 8855473100950141190230) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 7010501415318493364236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3342703) (lf 7969849206241004863510) (lf 1138699)) (node (lf 3154468903) (lf 1116976278525132824) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353681) (lf 128649974579264) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826438324327) (lf 104465953628222) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403094675) (lf 3892674571) (lf 7674593222366639472676) (lf 10403094675)) (node (lf 105015642841255) (lf 100060390408236) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603593) (lf 1026937269984591944) (lf 48934106603593) (lf 48934106603593)) (node (lf 958549) (lf 882793492458504200) (lf 958549) (lf 958549))) (node (node (lf 828750302635278484) (lf 123154631229504) (lf 936853188446388286) (lf 828750302635278484)) (node (lf 55531042054213) (lf 1117024657037197356) (lf 55531042054213) (lf 55531042054213)) (node (lf 761933) (lf 9150621000632472748108) (lf 761933) (lf 761933)) (node (lf 3260681) (lf 108857959956488) (lf 3260681) (lf 3260681))) (node (node (lf 15235063971) (lf 1117010364392734806) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 8855491097756464660534) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805726941351) (lf 9371981937213971415130) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162439) (lf 7453340366678639755276) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3260753) (lf 6493974571253223391252) (lf 286739)) (node (lf 127005875364007) (lf 1035953267949748324) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947084) (lf 126450682888250) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584129097) (lf 9371981942711529554020) (lf 7584129097) (lf 7584129097))) (node (node (lf 253969) (lf 3416479) (lf 828755800259641370) (lf 253969)) (node (lf 4362477615) (lf 1116976278525247512) (lf 4362477615) (lf 4362477615)) (node (lf 14430134419) (lf 1008923970718318656) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 675621309442588680) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954846693886673028) (lf 954863185621057590) (lf 7010528451209908797478) (lf 954846693886673028)) (node (lf 32439015923739) (lf 112155286896684) (lf 32439015923739) (lf 32439015923739)) (node (lf 103972048106303450790821912) (lf 1026943867054456904) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16577781943) (lf 101166210138120) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279072873855795220) (lf 117656804573256) (lf 936853182406590526) (lf 1279072873855795220)) (node (lf 47833655337027) (lf 1080963973643763766) (lf 47833655337027) (lf 47833655337027)) (node (lf 12986944728738332016672) (lf 8486511196778003169364) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277083) (lf 7305577262904345001996) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3391835) (lf 882806691967041556) (lf 1335443)) (node (lf 1400875) (lf 1144040758518464614) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1053962166686400570) (lf 7449747535) (lf 7449747535)) (node (lf 109412288176133265261412394) (lf 7852507144) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1695879) (lf 83572212203544) (lf 738678306127511584) (lf 1695879)) (node (lf 1466515) (lf 8634040080386325397528) (lf 1466515) (lf 1466515)) (node (lf 118761551708308) (lf 1144037459110920256) (lf 118761551708308) (lf 118761551708308)) (node (lf 16175186128) (lf 747680004065902600) (lf 16175186128) (lf 16175186128))) (node (node (lf 118209782210711) (lf 9328656442) (lf 7305766428382346068006) (lf 118209782210711)) (node (lf 139650796011694) (lf 1117004865827602476) (lf 139650796011694) (lf 139650796011694)) (node (lf 1117012018962530456) (lf 1117021358502264904) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 1007725) (lf 93464796938248) (lf 1007725) (lf 1007725))) (node (node (lf 10805829783) (lf 136347495497735) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453701) (lf 8265096208204882935862) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772475619) (lf 8412697199984778100822) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 7969687071156861091852) (lf 3309867) (lf 3309867)))) (node (node (node (lf 882795696851353733) (lf 3539297) (lf 828750302432985110) (lf 882795696851353733)) (node (lf 59926403964941) (lf 8412535036313332006936) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192781) (lf 1117021358502264890) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194637) (lf 101165808132128) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456909) (lf 1026904286984699928) (lf 1071957877122252832) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 8855464059666025971736) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441649815) (lf 963882476215304264) (lf 119311441649815) (lf 119311441649815)) (node (lf 811059) (lf 882790193923571720) (lf 811059) (lf 811059))) (node (node (lf 48930482233353) (lf 4832362507) (lf 7969849217236121141290) (lf 48930482233353)) (node (lf 13356277955) (lf 1026943867054456876) (lf 13356277955) (lf 13356277955)) (node (lf 14698496154) (lf 8855419052257054507084) (lf 14698496154) (lf 14698496154)) (node (lf 3195139) (lf 936853181466918920) (lf 3195139) (lf 3195139))) (node (node (lf 88521290481808) (lf 1035944469373550603) (lf 88521290481808) (lf 88521290481808)) (node (lf 5973352521) (lf 8634085132875273601078) (lf 5973352521) (lf 5973352521)) (node (lf 125909249589412) (lf 9150666042126304673878) (lf 125909249589412) (lf 125909249589412)) (node (lf 3522875) (lf 7453232280287582666764) (lf 3522875) (lf 3522875)))) (node (node (node (lf 614411) (lf 3359091) (lf 6125039693076896153626) (lf 614411)) (node (lf 7449468967) (lf 963853888912883736) (lf 7449468967) (lf 7449468967)) (node (lf 8855446076609906966672) (lf 981896874993221696) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 110621361578709332299202606) (lf 666609712007053320) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12013723795) (lf 116553870049291) (lf 6494019616045590200356) (lf 12013723795)) (node (lf 135802505322663) (lf 1035927976698888236) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769431) (lf 1117009263874179144) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 972865486348091400) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320454292) (lf 126452897726528) (lf 936856486981271620) (lf 972878685320454292)) (node (lf 97926681079912863791333380) (lf 954863182198292534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69825498701903) (lf 9372062994310682837068) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162383) (lf 111056983244808) (lf 3162383) (lf 3162383))) (node (node (lf 12013887651) (lf 1144031961552699403) (lf 12013887651) (lf 12013887651)) (node (lf 129207314800843) (lf 9372062982216054931510) (lf 129207314800843) (lf 129207314800843)) (node (lf 1108016365720846502) (lf 9150666044325327929434) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293511) (lf 6493929535256949604372) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 7305631310497920057364) (lf 1106053)) (node (lf 1035927981531652230) (lf 1117018061242564708) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082829) (lf 139646433034298) (lf 114912724082829) (lf 114912724082829)) (node (lf 827465) (lf 9150666049822886068324) (lf 827465) (lf 827465))) (node (node (lf 647215) (lf 3539325) (lf 855785094605422618) (lf 647215)) (node (lf 62126769446957) (lf 8486421091800106762264) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 1117010363385823296) (lf 1744981) (lf 1744981)) (node (lf 9372026984762365821102) (lf 792714901499052040) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 47832447000599) (lf 1008906378532012043) (lf 7010555472807673069606) (lf 47832447000599)) (node (lf 11585104749883086422042) (lf 123151745351724) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136903762043093) (lf 1117015860944044104) (lf 136903762043093) (lf 136903762043093)) (node (lf 8121147481) (lf 909818389160312840) (lf 8121147481) (lf 8121147481))) (node (node (lf 1302559) (lf 123154362794056) (lf 891820484667686980) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 963870381587365942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101264032) (lf 9371954912317672259668) (lf 15101264032) (lf 15101264032)) (node (lf 3473693) (lf 666609716973174796) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3539291) (lf 7969849205141493235732) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 1117024658312331376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 1026943867054456890) (lf 6375989319) (lf 6375989319)) (node (lf 131407411765419) (lf 792710508485935116) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7600842271574581133446) (lf 83572212318232) (lf 7969741125347505913888) (lf 7600842271574581133446)) (node (lf 12416606373) (lf 8412697165899917639704) (lf 12416606373) (lf 12416606373)) (node (lf 1761367) (lf 1117018059967332416) (lf 1761367) (lf 1761367)) (node (lf 16174940336) (lf 855766396733407240) (lf 16174940336) (lf 16174940336))) (node (node (lf 7896026205551489900678) (lf 123154631229498) (lf 7453376409769309945894) (lf 7896026205551489900678)) (node (lf 1144019320927797406) (lf 1026937269984591916) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 52233044189211) (lf 1144050653250650184) (lf 52233044189211) (lf 52233044189211)) (node (lf 1711434936395595868) (lf 936845484885409800) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12819095703) (lf 139647037456456) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 9150539923744552026166) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772442787) (lf 8412724221582542372950) (lf 15772442787) (lf 15772442787)) (node (lf 3457325) (lf 6272613637970259607564) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3457381) (lf 7969741119849947774998) (lf 319495)) (node (lf 11068532859376786292748) (lf 9371765728147973521432) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 101553901283135817486237712) (lf 1144050653250650170) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7315497005) (lf 972865488294707232) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027202705) (lf 1053925885017407512) (lf 7969885240535582031904) (lf 14027202705)) (node (lf 101717107957927) (lf 9150620972045170425880) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108004270019068102) (lf 1035940071326974024) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023635) (lf 972862187813158920) (lf 2023635) (lf 2023635))) (node (node (lf 101715094462613) (lf 116557561364544) (lf 891813893100847152) (lf 101715094462613)) (node (lf 13624729795) (lf 1053967664244621356) (lf 13624729795) (lf 13624729795)) (node (lf 6241869909) (lf 8855446073854818779212) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 891820483057057800) (lf 3449251) (lf 3449251))) (node (node (lf 1008894837821472912) (lf 981902375839809622) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663051) (lf 8486529194683838267446) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 8486511200076538052698) (lf 7449927751) (lf 7449927751)) (node (lf 3408193) (lf 7453250294686092181516) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1663115) (lf 3539315) (lf 7231844337501482516506) (lf 1663115)) (node (lf 12819243183) (lf 1080947480969347096) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1080976068271767616) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 747674506507681800) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7748434236364146507923) (lf 126450682658827) (lf 7305703376888051138596) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 4295442476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882073) (lf 1026938369496236104) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800631) (lf 765702099425329160) (lf 8523800631) (lf 8523800631))) (node (node (lf 120407194820755) (lf 128652189450304) (lf 936857586492899398) (lf 120407194820755)) (node (lf 125907840311491) (lf 1026920777309962294) (lf 125907840311491) (lf 125907840311491)) (node (lf 105784551419033653416149022) (lf 8486466160781729382484) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 1071975465952673800) (lf 3293455) (lf 3293455))) (node (node (lf 3020201989) (lf 1117012562409111563) (lf 3020201989) (lf 3020201989)) (node (lf 8634058124478226456714) (lf 119852807749690) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9076870067985174806694) (lf 8634103170363527299168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244363) (lf 6051225691885624573972) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 6494001592850987663380) (lf 1597573)) (node (lf 319525) (lf 1053968765970890854) (lf 319525) (lf 319525)) (node (lf 936861435992506508) (lf 1026937269984591930) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 991305) (lf 9150666050922397696102) (lf 991305) (lf 991305))) (node (node (lf 1302673) (lf 3441023) (lf 7453340374375221149722) (lf 1302673)) (node (lf 16107577518) (lf 8265096191712208519192) (lf 16107577518) (lf 16107577518)) (node (lf 102762974708232082422267924) (lf 1053962166686400576) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584211053) (lf 891794094777597960) (lf 7584211053) (lf 7584211053))) (node (node (lf 84023517546408279781031942) (lf 1035927976698888203) (lf 855785095410728998) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 131948912115756) (lf 69823350956087) (lf 69823350956087)) (node (lf 136903762043033) (lf 1080989262411497544) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712122552) (lf 1071947978161569800) (lf 16712122552) (lf 16712122552))) (node (node (lf 6375612447) (lf 125353654517832) (lf 7969930297422576746566) (lf 6375612447)) (node (lf 118211393151171) (lf 1035927976699035702) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859683) (lf 9371972926716181774420) (lf 1859683) (lf 1859683)) (node (lf 3244321) (lf 6051225687487578062860) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 7674755343157132083220) (lf 1409392645)) (node (lf 128654538793098) (lf 83567715909656) (lf 128654538793098) (lf 128654538793098)) (node (lf 14027448519) (lf 1144037459110920250) (lf 14027448519) (lf 14027448519)) (node (lf 130857655943338) (lf 720657312494387220) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5435957261) (lf 83567715745803) (lf 828759099197227040) (lf 5435957261)) (node (lf 1515685) (lf 8412724187497681911832) (lf 1515685) (lf 1515685)) (node (lf 52232641372183) (lf 1117019159478976576) (lf 52232641372183) (lf 52232641372183)) (node (lf 958515) (lf 972859988789870600) (lf 958515) (lf 958515))) (node (node (lf 13745439023113) (lf 126453166161978) (lf 828759099868315690) (lf 13745439023113)) (node (lf 1441187619047604256) (lf 1026938369496236076) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 104576584825608357357961290) (lf 8486457149184428113996) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902529086) (lf 108863999754248) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830169) (lf 1035940071326973963) (lf 6509830169) (lf 6509830169)) (node (lf 48933166964745) (lf 9150548930943806783542) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778806341) (lf 8486529212276024311894) (lf 6778806341) (lf 6778806341)) (node (lf 3408183) (lf 7305631306099873546252) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1630343) (lf 3457387) (lf 882806692101259286) (lf 1630343)) (node (lf 3288719403) (lf 1026904284635545624) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353743) (lf 119852807815232) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826572574823) (lf 101166881873968) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812127763) (lf 1143997877296545816) (lf 6494001601647080685604) (lf 1812127763)) (node (lf 135802505339063) (lf 9150666008041444212760) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108004270018969750) (lf 1144026463994478664) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1728691) (lf 747685501624123400) (lf 1728691) (lf 1728691))) (node (node (lf 119309428007063) (lf 119852807749643) (lf 7969930285327948841008) (lf 119309428007063)) (node (lf 15235375299) (lf 1117019159478976556) (lf 15235375299) (lf 15235375299)) (node (lf 6510321741) (lf 8855464088253328293964) (lf 6510321741) (lf 6510321741)) (node (lf 3383707) (lf 107758448312328) (lf 3383707) (lf 3383707))) (node (node (lf 2886000675) (lf 1026938372113596502) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 8634112154473037873206) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407143526599) (lf 8486529214475047567450) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522881) (lf 855785093665898508) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5167489029) (lf 3424633) (lf 720660609083113498) (lf 5167489029)) (node (lf 16040452267) (lf 954846689523990552) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 1008922871206674496) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735759) (lf 855760899175186440) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10182981044251920580612) (lf 136348770959404) (lf 891813892295540772) (lf 10182981044251920580612)) (node (lf 12416639129) (lf 139646432919596) (lf 12416639129) (lf 12416639129)) (node (lf 66526426865737) (lf 1117010363385823304) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114800375) (lf 891802890870751240) (lf 17114800375) (lf 17114800375))) (node (node (lf 981871590588432522) (lf 136348770959424) (lf 972888582535184458) (lf 981871590588432522)) (node (lf 125907840311429) (lf 100060390490166) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843297) (lf 9371909876321398472788) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 5903624713299868942348) (lf 3211543) (lf 3211543))) (node (node (lf 125355399856260) (lf 1035951068658057312) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921925) (lf 131948912050234) (lf 44535388921925) (lf 44535388921925)) (node (lf 843877) (lf 9150621011627589025888) (lf 843877) (lf 843877)) (node (lf 3391821) (lf 7010456383720266088468) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155659) (lf 3178833) (lf 6051252713483388846100) (lf 155659)) (node (lf 88859811120685952352403462) (lf 1144037459983581280) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162573) (lf 119852807815226) (lf 59928820162573) (lf 59928820162573)) (node (lf 991335) (lf 9372063005305799114848) (lf 991335) (lf 991335))) (node (node (lf 112159850864778) (lf 3219847) (lf 7453232287984164061210) (lf 112159850864778)) (node (lf 1450033) (lf 1035911484024619032) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1117009263874179136) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485263) (lf 972854491231649800) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117108257235077) (lf 100059853537291) (lf 972867685774458916) (lf 117108257235077)) (node (lf 34638576115755) (lf 131948912050220) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769369) (lf 1080983764853276744) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114783959) (lf 1071946878649925640) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214764557) (lf 116557292929096) (lf 7674737351848366751806) (lf 2214764557)) (node (lf 1026937276495052932) (lf 1026920777310011446) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 12986944728738600517712) (lf 9150566961834990714964) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490073) (lf 828743704692031500) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204363) (lf 3277145) (lf 7010555462912068419604) (lf 1204363)) (node (lf 401445) (lf 1117019160754192486) (lf 401445) (lf 401445)) (node (lf 5436465227) (lf 1117010363385823290) (lf 5436465227) (lf 5436465227)) (node (lf 61030076604459) (lf 87968782221320) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695883) (lf 126452897726475) (lf 6125057710773940551712) (lf 1695883)) (node (lf 3959873587) (lf 8043744270026546003992) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 1053965465221333056) (lf 117112149942421) (lf 117112149942421)) (node (lf 7583965233) (lf 693636807732150280) (lf 7583965233) (lf 7583965233))) (node (node (lf 118209782161559) (lf 1144014369366392843) (lf 972878685722574886) (lf 118209782161559)) (node (lf 140200551833775) (lf 1035940071326973996) (lf 140200551833775) (lf 140200551833775)) (node (lf 1117015867454570708) (lf 1117019159478976584) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1007723) (lf 891806189405683720) (lf 1007723) (lf 1007723))) (node (node (lf 6375596055) (lf 131948912115719) (lf 8781623070961850581072) (lf 6375596055)) (node (lf 1035945575395639430) (lf 8486421108292781178934) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772459235) (lf 9150666041026793046100) (lf 15772459235) (lf 15772459235)) (node (lf 3326247) (lf 7231817308207136849932) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 693636812295585814) (lf 11074183301)) (node (lf 59926672416811) (lf 819738698957897752) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712209) (lf 1080990361923141690) (lf 1712209) (lf 1712209)) (node (lf 7315742797) (lf 720660610626617370) (lf 7315742797) (lf 7315742797))) (node (node (lf 5436088337) (lf 981868290710913048) (lf 891813892027105312) (lf 5436088337)) (node (lf 1499191) (lf 9371954879332323426328) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1144046255204073536) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007699) (lf 792718200033984520) (lf 1007699) (lf 1007699))) (node (node (lf 18143619751945) (lf 139646432919563) (lf 972878685991010346) (lf 18143619751945)) (node (lf 5033730115) (lf 1080983764853276716) (lf 5033730115) (lf 5033730115)) (node (lf 120410684874907) (lf 8412679180088710447180) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114775742) (lf 882809985133166600) (lf 17114775742) (lf 17114775742))) (node (node (lf 87046201075363972919787536) (lf 1008922874092453972) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973286981) (lf 9371927874227233570870) (lf 5973286981) (lf 5973286981)) (node (lf 125909316706469) (lf 9150621006130030886998) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440955) (lf 6494001588452941152268) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106507) (lf 3408241) (lf 855766398881218582) (lf 106507)) (node (lf 4228243499) (lf 1143997876692008984) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670284) (lf 131948912115776) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 61030076833839) (lf 118759604789336) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013707411) (lf 4295327755) (lf 7969741127546529169444) (lf 12013707411)) (node (lf 105015642841239) (lf 954863182198259756) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882133) (lf 1035944469373550664) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 891800691847462920) (lf 2023543) (lf 2023543))) (node (node (lf 972865490711134356) (lf 125353386082368) (lf 972881985465417790) (lf 972865490711134356)) (node (lf 46734143692805) (lf 1144050653250650156) (lf 46734143692805) (lf 46734143692805)) (node (lf 53332690034775) (lf 8855491109851092566092) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 1071965570347876360) (lf 3326217) (lf 3326217))) (node (node (lf 11476983971) (lf 1117010363385823243) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 9150639002936354357302) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407143297191) (lf 8855491117547673960538) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211591) (lf 972854491634925580) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 828750302298767380) (lf 548883)) (node (lf 819750800901554310) (lf 1053967666459263076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939107644646129676) (lf 128649974579258) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 925797) (lf 8855491123045232099428) (lf 925797) (lf 925797))) (node (node (lf 385041) (lf 3441021) (lf 7010528444612839030810) (lf 385041)) (node (lf 4362477613) (lf 1143997876692123672) (lf 4362477613) (lf 4362477613)) (node (lf 14698569923) (lf 1026938369496236096) (lf 14698569923) (lf 14698569923)) (node (lf 9372026984762366017742) (lf 693635708220506120) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237015) (lf 963870384875814966) (lf 7453250308979743342630) (lf 1237015)) (node (lf 11585104751532957909034) (lf 116553870278700) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 103972048137830297584074776) (lf 1035951066443415624) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16577650871) (lf 855775192826560520) (lf 16577650871) (lf 16577650871))) (node (node (lf 1279072873855795212) (lf 119855827861576) (lf 972881979425620030) (lf 1279072873855795212)) (node (lf 47834058006599) (lf 1116992771199598646) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944727638820388896) (lf 8634085149367948017748) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375389) (lf 7453151215494289850380) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3440987) (lf 891813891221798932) (lf 1597587)) (node (lf 58827831877675) (lf 1080992562758418538) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1080983764853276730) (lf 5302214727) (lf 5302214727)) (node (lf 109412288167125515646877738) (lf 720652914045222924) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433759) (lf 819738704125280280) (lf 6494001599448057430048) (lf 1433759)) (node (lf 12282388643) (lf 9150548914451132366872) (lf 12282388643) (lf 12282388643)) (node (lf 972894631594852500) (lf 1035953265466703936) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16175186096) (lf 765694402843820040) (lf 16175186096) (lf 16175186096))) (node (node (lf 6715326495144419672198) (lf 9060286522) (lf 7453340380972290916390) (lf 6715326495144419672198)) (node (lf 139650796011678) (lf 963886874261880876) (lf 139650796011678) (lf 139650796011678)) (node (lf 1117015867454570648) (lf 1144042956669141064) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1007709) (lf 101166881308680) (lf 1007709) (lf 1007709))) (node (node (lf 12819112095) (lf 136348502523976) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964805) (lf 8412670160794827784246) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007363) (lf 8486484176279750525014) (lf 15504007363) (lf 15504007363)) (node (lf 3375405) (lf 693631314737446924) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3375461) (lf 7969714098252183502870) (lf 1105927)) (node (lf 26941055082509) (lf 8486322012608304431128) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 1144042956669141050) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194605) (lf 101165808181280) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940557) (lf 1026904284635267083) (lf 7969849211738563002400) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 9150611964845915668504) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804250415255) (lf 981896874993221704) (lf 135804250415255) (lf 135804250415255)) (node (lf 679987) (lf 891797393312530440) (lf 679987) (lf 679987))) (node (node (lf 10330573015638421454856) (lf 9328721984) (lf 7969885246033140170794) (lf 10330573015638421454856)) (node (lf 13624713411) (lf 1080987063388209196) (lf 13624713411) (lf 13624713411)) (node (lf 120410617757850) (lf 9150566957436944203852) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260675) (lf 972881979022753800) (lf 3260675) (lf 3260675))) (node (node (lf 1008894837821472912) (lf 1080980468130512980) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 48933703852041) (lf 8855446061760190873654) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369535652) (lf 9372026971011221946454) (lf 15369535652) (lf 15369535652)) (node (lf 3277119) (lf 6494019602851450667020) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1155211) (lf 3391859) (lf 6272613645666841002010) (lf 1155211)) (node (lf 7449600047) (lf 1026904284635594776) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898670224) (lf 1026932871938015296) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192090855) (lf 675616911396012040) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161207443) (lf 117653515894795) (lf 7010528450110397169700) (lf 14161207443)) (node (lf 135801968320663) (lf 1080963973643681836) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348761) (lf 1144030862041055304) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147447) (lf 87967238717448) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 126450682822667) (lf 972885284000301124) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 963870381587251254) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69825498701855) (lf 8043744303011894837332) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211535) (lf 972891874627551240) (lf 3211535) (lf 3211535))) (node (node (lf 15235113123) (lf 1144031962425442390) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 4832362554) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071983720075411622) (lf 9372026973210245202010) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342663) (lf 828744804740546580) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 7674566191972782178324) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1144039658134208523) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 1026932871938015290) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121098313) (lf 9372026978707803340900) (lf 8121098313) (lf 8121098313))) (node (node (lf 81605370723245044590002182) (lf 3359103) (lf 882806692369694746) (lf 81605370723245044590002182)) (node (lf 4362477585) (lf 8855355973274968883224) (lf 4362477585) (lf 4362477585)) (node (lf 48933972254741) (lf 1144031961552699456) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372026984762097385646) (lf 101165002031112) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84022336846697872777953286) (lf 1008906381418037302) (lf 7305703377987562766374) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 125351037042732) (lf 1564735) (lf 1564735)) (node (lf 119311441764505) (lf 1144037459110920264) (lf 119311441764505) (lf 119311441764505)) (node (lf 1693419988264583256) (lf 936839987327189000) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214846491) (lf 123151745351691) (lf 7969903274725300846660) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 981884780365283382) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101198496) (lf 8486529211176512684116) (lf 15101198496) (lf 15101198496)) (node (lf 3490077) (lf 8781316788803793485836) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3162463) (lf 855765299369590804) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 1144050653250650123) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 1035951066443415610) (lf 7449731143) (lf 7449731143)) (node (lf 129207851638955) (lf 101164465954828) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187857) (lf 83571943931928) (lf 747685505382268960) (lf 1187857)) (node (lf 12416606357) (lf 8486484142194890063896) (lf 12416606357) (lf 12416606357)) (node (lf 52232775721031) (lf 1144039658134208576) (lf 52232775721031) (lf 52232775721031)) (node (lf 974965) (lf 882787994900283400) (lf 974965) (lf 974965))) (node (node (lf 7896026205551422750854) (lf 125351036928011) (lf 891803991993270310) (lf 7896026205551422750854)) (node (lf 35738356162593) (lf 1053958868151468076) (lf 35738356162593) (lf 35738356162593)) (node (lf 51133398212635) (lf 7896161338824648720460) (lf 51133398212635) (lf 51133398212635)) (node (lf 2089087) (lf 972874282441244680) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 954875280248963148) (lf 1318945) (lf 1318945)) (node (lf 5436416071) (lf 9371900852629469298742) (lf 5436416071) (lf 5436416071)) (node (lf 8634112179769926238370) (lf 8486511197877514797142) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506477) (lf 828750301761896460) (lf 3506477) (lf 3506477)))) (node (node (node (lf 581639) (lf 3359083) (lf 747680007824130070) (lf 581639)) (node (lf 11068532857727317475340) (lf 83567179153432) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 101553901350691461298454544) (lf 112155286896704) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1957999) (lf 972865488697360416) (lf 1957999) (lf 1957999))) (node (node (lf 936845490254913676) (lf 1080947480969019403) (lf 7969903254934091546656) (lf 936845490254913676)) (node (lf 101717107957911) (lf 9371981900930087698456) (lf 101717107957911) (lf 101717107957911)) (node (lf 972895731106496662) (lf 1053954470104891464) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023603) (lf 84668703784968) (lf 2023603) (lf 2023603))) (node (node (lf 119307280507029) (lf 117656804573248) (lf 909828291610361904) (lf 119307280507029)) (node (lf 14161600707) (lf 1080989262411497516) (lf 14161600707) (lf 14161600707)) (node (lf 6241869901) (lf 9150593979034708475980) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 909834881834975240) (lf 3482023) (lf 3482023))) (node (node (lf 123156108083344) (lf 1008923973335646294) (lf 123156108083344) (lf 123156108083344)) (node (lf 58829979623499) (lf 8855464076158700388406) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449927719) (lf 8855446081551400173658) (lf 7449927719) (lf 7449927719)) (node (lf 3440961) (lf 828759097855049740) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155085) (lf 3252619) (lf 7305631313796454940698) (lf 1155085)) (node (lf 16040468655) (lf 1116976278525181976) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1117004865827602496) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735783) (lf 765688905285599240) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1220629) (lf 128652189450284) (lf 7969786163542802956324) (lf 1220629)) (node (lf 9076626847213796245654) (lf 4832313388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 1035945568885194824) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798679) (lf 792723697592205320) (lf 7986798679) (lf 7986798679))) (node (node (lf 86871821664394) (lf 131948912050187) (lf 972886383511928902) (lf 86871821664394)) (node (lf 125908377182403) (lf 1035927976698921014) (lf 125908377182403) (lf 125908377182403)) (node (lf 105785658228184424664121374) (lf 8634040113371674230868) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326223) (lf 130849266450440) (lf 3326223) (lf 3326223))) (node (node (lf 6778363941) (lf 1117012563684425818) (lf 6778363941) (lf 6778363941)) (node (lf 8634058123378647646346) (lf 123151745286202) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584145509) (lf 8855464099248444571744) (lf 7584145509) (lf 7584145509)) (node (lf 3260747) (lf 6125012668180596998164) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 828753600833699860) (lf 1138823)) (node (lf 3288653833) (lf 1080990361923141643) (lf 3288653833) (lf 3288653833)) (node (lf 114362968260748) (lf 1080980466318344250) (lf 114362968260748) (lf 114362968260748)) (node (lf 1925227) (lf 9372063008604333998182) (lf 1925227) (lf 1925227))) (node (node (lf 1433745) (lf 3473791) (lf 855768597904474138) (lf 1433745)) (node (lf 131953275027600) (lf 8412670144302153367576) (lf 131953275027600) (lf 131953275027600)) (node (lf 102762974726246480931749908) (lf 1080983764853276736) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211025) (lf 909808493555515400) (lf 7584211025) (lf 7584211025))) (node (node (lf 100615582834835) (lf 1035927979182309430) (lf 882806693175001126) (lf 100615582834835)) (node (lf 69823350956079) (lf 136347495497772) (lf 69823350956079) (lf 69823350956079)) (node (lf 136904298930389) (lf 1117018059967332424) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905708208312) (lf 792726996127137800) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 2080595991) (lf 126452897726536) (lf 936857580453101638) (lf 2080595991)) (node (lf 127008023044291) (lf 1053942375476953142) (lf 127008023044291) (lf 127008023044291)) (node (lf 6913040483) (lf 8855473099850629562452) (lf 6913040483) (lf 6913040483)) (node (lf 3277089) (lf 6125012663782550487052) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 972858889681436692) (lf 4630683653)) (node (lf 128654337392778) (lf 954846689523761176) (lf 128654337392778) (lf 128654337392778)) (node (lf 16040730831) (lf 1035953265466703930) (lf 16040730831) (lf 16040730831)) (node (lf 129207784521898) (lf 720658411603361814) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 2214731785) (lf 83572212432920) (lf 7010555469509138186272) (lf 2214731785)) (node (lf 1515669) (lf 8486511163792654336024) (lf 1515669) (lf 1515669)) (node (lf 65426780905495) (lf 1144040757645852736) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007735) (lf 82469680496648) (lf 1007735) (lf 1007735))) (node (node (lf 48929945346069) (lf 128652189450298) (lf 7010555475006696325162) (lf 48929945346069)) (node (lf 1441187619047604256) (lf 1035945568885194796) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 104576584825608357357961242) (lf 8634031101774372962380) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902398014) (lf 111063023042568) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4362346513) (lf 1117004867103031372) (lf 4362346513) (lf 4362346513)) (node (lf 4899528713) (lf 9371909859828724056118) (lf 4899528713) (lf 4899528713)) (node (lf 7315693637) (lf 8855464093750886432854) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 7453205258689818394636) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1677860873) (lf 3539307) (lf 972878684648833046) (lf 1677860873)) (node (lf 3288719399) (lf 1035911484024504344) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353741) (lf 123151745351744) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856897071) (lf 101166881923120) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3422740499) (lf 1143997876691730443) (lf 828753601907441700) (lf 3422740499)) (node (lf 101717107859607) (lf 9372062965723380514840) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108003719927611542) (lf 963886874261880904) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135255098540210) (lf 792721498568917000) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 119307817394325) (lf 119856096297024) (lf 8781623053369664536624) (lf 119307817394325)) (node (lf 1613893) (lf 1144040757645852716) (lf 1613893) (lf 1613893)) (node (lf 794717) (lf 9150611993433217990732) (lf 794717) (lf 794717)) (node (lf 3178761) (lf 909835981346619400) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 1035945571099918422) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 8855473083357955145782) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143526567) (lf 8634103167064992415834) (lf 131407143526567) (lf 131407143526567)) (node (lf 3547567) (lf 882806691430170636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5167751181) (lf 3449251) (lf 6272640667264605274138) (lf 5167751181)) (node (lf 12819226791) (lf 963853888912949272) (lf 12819226791) (lf 12819226791)) (node (lf 5839151171) (lf 1026937269984591936) (lf 5839151171) (lf 5839151171)) (node (lf 140203907735727) (lf 882782497342062600) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268876947) (lf 139646432804875) (lf 972878685588357156) (lf 10268876947)) (node (lf 16711622839) (lf 4832362540) (lf 16711622839) (lf 16711622839)) (node (lf 48933972287513) (lf 1144031961552699464) (lf 48933972287513) (lf 48933972287513)) (node (lf 16712130791) (lf 909817289648668680) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214813717) (lf 139646432968715) (lf 118759604600920) (lf 2214813717)) (node (lf 125908377182341) (lf 954863182198341686) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018385) (lf 8265123246295321624660) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227927) (lf 6051198665889813790732) (lf 3227927) (lf 3227927))) (node (node (lf 1368103) (lf 1035951066443415563) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 136347495432250) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121098343) (lf 9371981940512506298464) (lf 8121098343) (lf 8121098343)) (node (lf 3440973) (lf 7231817312605183361044) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p39756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfda10bc05b042d084e02d82128423016c108421580b6085211cc073047108ee039823a847b01cc11e51d180e6474211fc073047d0e9602e83a4825f0164097413580b204d209bc059026d02160378084810f01bc043413380b204ca098c059026105de038817682f701c40bd43a780ba0e9a1d4c05d07510e8e02e83a2a6031bfc38d51ff86aa47fa97fc28325354bf602c81ad02b204ba97dce9f030a3a0a3d1c1ad00b2054c3d152f98b6600ca3dac86b0f69020e0378082a5ef1c0438d52f58b220742979c04325e301bc0658082a5df164423743ab80ba0eaa976c4890a9d4bae33887488ff71f443fd52e981b604ec08b52e781ca00ca967c1ad0169474e0ef81fc998f0edc941487780e6474a3b9cbfd198e0c845c640978ee6025a3bfc0d5087a02d23b8c051012e01443b888770efe4b3c08b52e58fca1d7a971c78b0fcd4b863f387f3910e1fca1fac07507e949d606881ce8fd3025c93a81188edb025c3b68771110a21dc3af87e900c600141ca52df85d60cd21fcc07507f14b7602d827301694b6e1e28452a5b302841514081806a020296ac42700a20d2496a52d780a24b561dc8396a5a7201c22a47778eee025a968c05102820462967c2c7041d4b363b1880aa5971db404b486f911a21bc36852c985fa0bd2963c05100760f2c03152c58b06115a961c31b16e11f3e43087cea4d7004c04b926b0e991eb641f87ac848301cc12052c184ee1a623f7c7d10fdd1dbe3b78096a57f09dc35652bda55a0d02938c1df24e108d61858234a577154c23e85670a7d497602d925ca57309d419852b780d608d295ac28f06814ace18d8338a563226c3e2c88d0f894abe066829aa51301bc0669288a55b21f43eb52ab84e6083a954c73510f6223444547598eb2206292ec27324b911c62388588a54f226c416c88d10594a9614c8338a4a31bbc165822106711eae93b87aa8f871f0c44c925090fb21fc43e47758eea025a951c82310962282409c88d10254a8619c875d8eba1f0a39fc6f30ad61cfa94fc1b30669492e15383210621225e44c889724954a765a4857116814a6e21f80b4a53301640da82db025d1ea611b809724d61ea23d0c8770f411d8e43b8762a52f014c04b927502394a5644c87c2a527034c2c881d4a52302c419a51d58da21cd48ea886ca51f4a2c39f528d8dc2492c945c73523aa225a944c04301054a1e44387a88ea71fbc04b87530eed4a163b88096a507025c1cb8771250321dc3f4527f869212f41cd527d81ba49ca93dc07524f310ec05a5273a4e6025a93bc8770efd49d63bf88770ee149ce3b99205022d498603792608ef722143bd5263812e498c3af527184fe49be02d82d9041d1e36430878ca4db067c08b478b910e1e2a120c1e104811f9644287e4a4d7221c3b7417980e205e2934c09d05351e8e071812e8f031e0443087a2a4cb1dec442875e8ef3221c3bc47a580e649923a8c7510f49499e44d8859911a2162932c27b047905f603880eb02f9498e442876ca4c30104041525f813a027c19a525d83be083a92dc2ff0e3921a602d827f03be08423abc75710d10cbe038817c865b0cbc057832ca4b302c419847c18cee1d123adc75b0f81495e28a871ea4ab07a40f586de8eb31d6444052538abe06f42c452518fa60cea927c12705ed49360b8818ca4971ba491b52398dee0e44260458b8e6a162c91c888aa4931c0c17f871ea48f21243ac92458fb60cea921c1e300651d763ae87d2a4830a645ab523f8dea1cfa91ec33b059a48ee3e987bb91321eea91cc88d108948de392873ea46b111c35647178dc21c5a919c115059921c643886d0a4631e4c40ac87f102948be37e8744a45b05443c3c7590f0d48ae419884b0f9548a6408882b913220aa913c0d105351d563aa87bf059948962608811103b226440e52238dbe00b401785b6a4431bec27781150985487e13d8238a43b09e411d521b86f2106a90cc51f0e35485e1f4841a88e321f443f884688cf119c0508470a42b1bd418e82caa4271b9427284750931484600c802f0705483e0f08238a3d30d548f4520d9a82184c69d520ba4163dbc1db8f62a4170f341dd8f60a41301741d2870b0745481e3f5920590c21e02901c0a7015a00ca900c73510a621fc44741e383c6079436f44d78e16135c02e8441074947fe02e8441074547f60748492a3f71b4c36c84d8a3f30d441a982bb0dbd47de0af8530906f221441b51f582a6038c08651f38136075e05481d283a3075c04e81d0a3e31bf438f51ef815e074a8f6c0d1054547ae22987e5110a201a8f4c07508820fc226ec4dd0daa135a8f3c4d909ae1c2c8f251df80ea0d3c8ef51e5887a478e02e834d0749478621e846ea3bf104c21d83f0a3bb10f41d151db8e6a0ce4445888d0fa947660fd81f90065475e39a882b23ab226444451d384fa08f28e8c1e7047121464468850a39f094c8e6c7350f6a21ac44851cb8e52155c1eb8542a393154c29f51c790f2471644c8896a3871b8437684f50e2d470636a91bf860246f6292871ea3771b6436a85f10bd60a0410751b9a37236442738db8a37313b427c8d78a36f1b843778716a36b12142438032a3671cac1538319061d46c62a987290ace11f429e4c8d991a13b42788c5e991b316c2818c8ca35f325465584eb18d146b614a864f04a546ae225844f1aad) (ReplayFast.packedGroup 6 0x15944de53d1852a09529e5c3e9278315349e5854890bf1ccc9e0885f0daa15242ac89f290bf286c034806d00d61d1c3a183170cae18b442f87cd279f0c4c49d53c1a7821d1c3a18443278f0a0c34953c18dfa28949e38a1ea737287c9df89f327822734372939b137a19349d289ff279e1cac49d53cf80d201b4033888f0f2e200c20684470b2e06dc0c753cd89ce4e7e9548716a7374f044e68a1f27924f342a493cf0e861b9c38386fd13c22894273939f27354f3e9e6854907d2286c1f08a1f279201b403586570d2618b4141885f0e8e1f3437e939b14494f3636a87470e860a0c9e683e907c21a4a9e6c54d27971b543a381b326e94f2632788f4a783287c9e086fd144a4f1e30b89a0a78b0424469539b8dc20fa450d872727364f0e42e8874a73701b4035862f0d9a4e6c49d53c18906152c2a487470e8606cc14184430d2618c49bf86dea77f4e944ff806900da4e4c2a189cd08e611f44f087070a2613542c991e509554e969d288f4a76f4a543c753a5a76e4e94324864f1436287c9dec6710e854ede2af896f276e24ea9ddc7350d7e1c5a9dcc5a70b954ede034806b276e1af418a87cb0f2e4e9a9dbc72b0e6a1e649d353b580d201ac35d86cf11124a549d9c31512754ec64008830a75301b403393a8a75f01b40359398a75b07dc12b53aba73a1e4a9d4c44d08194e9e034806727454e9638389e10dfa28942768709123a01ac4b791b710f61f148d9893aa747070c0c753a1a73a20ba9cfc7c7273b21f438b539b80d201ac18a539780da01ac32b8671272d4e662d0862ea72f18b450d539588861a4a9c9c4770a854a7e13d929ea7231c1c3a5538f80de032c05a538d869a0e8a9c5c04501090c961858324a08f0fd41fc834f08454116822819f271541168239045034e427a823c1a5034206a4823538b83460684833538980a612f4446920702394e1e2d68638a13b00ec1d9839720674b940314fe5a13a40cc0c28fe4a70b00841975383836203ac0bb53818b5a1a529bfc0f102ed4df60d282c9022d4dee2448548a6f303949bbc1ab02ed4dd60bb817901e615229b9c6ab08dd4be62da92f8a6e309dc9b345e38bba178c36f536f8b6e1b7a9b6c13926d703440e65369815e07329b3c6ab05454d963848742a6c703440e680af05354d861ac83570dbd4d7e9478382a6bb10f41d2535b890212aa9acc277255d4d5e33e8742a6ab11dc29e5269815e49a29a9c42b0fe14d461a684cd23b94d3e3838746a69b48ec19c534b8d0e1d0a9a4c01501054d1e2d385c8a68b19c431e534384ee0a6a967c059259d4d0613a9226a67f0a6c99ec0b308d14cee34b86950b5a18fa99cc58508a54cde1a28394a66b19cc05a533384ea0a6a998c0e3026d4cbe0258382a5ff06d402c92fea65b4a3c1c3532b8ac21cd2994c5a70c7d4c9e2d685f0a64b0ad436f4013823248140095323887a11a2990c04305f14c7e1a68382a63b00c41c2531b83c607f298cc4bd02394b4e3f892d28da31f34368531785061a5a986d30d06554c562b292caa6270c348ea5311888a478a987c32d06561c1c986c2830e854c2e1a28396a613038c09753078fba1cd2982c44501694c0e325884aa5f7201c2295201a4021712974c82310d94b6e1a68384a5af033c20c8084a5a30d341c352cb8e6a4b163ee833aa51f0d4c1a886dea51b068c3f8527f8e0e1d0a936c88f1092161a925c0d308d148fe2048803111d472616092faa35f050493642f9819e020a178c2f10dae0be244cc0cb03991dc602d8770912b1c9494744d789ae136211ac06b0469224e06192da912310ac962488d886249fa445c7252519221e64691ae910b0664974477f80ba1dfa43fc19925a121c621492d68103019c040486b8e56492a432c725247d018e02880628c5b1c9c316462f8e4e18ba315c7270c5518a639386288a8b1ca42a245418e52150229ec7290a79171637185c4846f01ac11b417380d205ca1cbc057072d0f6e03683da872b015c1ca439b80ae0e6a1ccc0570731081e02a8206823b014c08e411980a6046208dc0530235045e029811687b301b41ec43dd80da0f7224ec6e50939128637284a0893f1b9424f449b8dca126a1efc06d07bd1cee392873a861f1cac18745438e52150a29fc7290a7d218e39491c8862b1cac18a43138e560c4a188c72b0621126637284988e7b1c9439e486190fe21c2410c87f10411efe43f87be8f0b21fc3c2485390fe214a425c88d11151ff644687fc8f6322343d84791911a1e423f8c88525951f7e44287f08fbb1f7c3ee47cd8fbe1f323dcc7df0f711e663ef87988f131f7c3c4484990962122419c84b1065208e42588229033212c40c48039096200a3cbc84b0f2d2176435885c900321ac400485590d621523a7c8990e9d215e44c88568fa31f4443248418fa22102414c7d11051203e3e8880e907f20fc431483d90c220f2413c861104d1e7e430879e8e9b221c3a647e3910e1f8a39ac8950e69223e44987349117222c39a488991121cd243ac8910e6921ce44787348da321d4368486d90e61b423a7c86d0da1004e3a780128e9b1d34009526d81ba014c93652ab80b64aaa95dc72925751cfe392873ea4af1c0492b521d80e6487290fc073243d483e039920ea3bb01748ee43f180ea0fc2044c06f0111083e02d820e87e701d41f943f780ea)) (q (ReplayFast.packedGroup 6 0x4f144de93cf13c211d427293f50932126c1af8365141621d40c58a2500ce01ac3da88f501f6095c46981f306060b1436d85cca7eb1ffc515872527db206444753cf8e0212249bd84d507ca0f841d253c58ac601a4036806706c2103c4028799031e47060db8594a34715144e686e50ac620d43cc883323464f3c50f51a38ffe28ac392806900ce223c47a8655031e26f40db93b29fcf278427f870111a62476181871e8a8b3e644f987ff145601b403384b3095a11cc240854513c220bc419882d0de615c441088a1108a4fb42619237123a27fc2a9858723463f9c22484171379247636a818b144a1c7c0c58a252382234c08a82ff123947060c58a250ffe28ac8e093c512394fb63ff8a2b0de6062c51284eb09e627fc46991c1123a25bc18e92369f33120c256462d87d24dea0c5c18b27d915163ff8a2b00d201b42398483090227cc4f085710a89102e321862c8317062c9fa887b081627fc7cc89bd28121e443ff8a2b0dc21c940348067109623d4327818f143e06dca05c45f0b2d50262ac856313e6501c4e653e5890612c29eac31b06253e662b293f510f61ffc51586e10e4a4f54425440b9f320d7c9fa887b105a062c3fe840b139a156c3ff8a2b0dc21c9442588f50c924d1c50d4f9980da4fd443d882d00d2062c3fe840b139a24ec4f9855b09f22164409806b093211cc36593e5137a465c7cc53e583164fd443d87fd105a102c4e6855b00da019c9ea840e881701b4033940927ca12c41af8379134226f4224840aa813154c2ae89f3137a501e241940586f212c2a01c12728031c3c26f53ff8e1e0bd29fec481095d4fd63ff8a2b0dd226849fa8716a7f7205424c53f990ea217431753f78db2172c2e4804b06a20e0a9fac18b09c213f427889cd13c24fce24084aca7e30de425953e985520b129d7c8570f5d062e0c593af0ac627329d7d3e913e6120c0c587ff14561ba42b289bd275e1c5c27084ab06f24fb64d0861114154ebe0c58565137a4fa44f984830e6601b4033806b10f61ec442c88f504ae07cc9f683e914364ebc3178a0b0b3a4fbe1bc85cca7db4fa42a489f2a7d703940bb53e98ab2062e07b806900ce062c0c853b388be166a850c70f024e0bd20c5c78f252a01a4035818b13e601b441585430d9e4eca0c5c18b01ee1ffc51586e10e4a223c3cb90a08c5b196c316418b81ee01a4033818b08e6120c24489cd13c2139c9e4c49b10361e640c8418b831627fc2a5937901ee01a4033859703221e543da93c9143e23d422f865513794f862d38638a78b0c744b7418b81ee062c43d87912141465e1f48548a14301a4033819083171ffc515818b139a13e49ef48a78f2e223a2a0c5a90b91062e0c581bd2789062e2a080f700d2019c0c58799109a163c28189a08a834f844e685410a0e4f122a0d3e1139a019c9f4854113e6465c2c188a70906152c2a484a921424de47e150a181ca012420b8085013a05da453c447114e0194034806d214212942a5854901ca26842248611137a282c21183e50b9201049d0c5ab0065465e9f089cd0ffe28ac37487171102212492993c48a831ffc51586e900d201b42b493a10a8142868cb90a1095603942a3817aa7d30f0c4d053e78ad215029f2c06900da11cc241854313e53e6650d8f990c5d4f8e40a849aa7c303dc034806727c221ec3c88190a7c313e43ff8a2b27bf1ba438b53dd84f60cc2423c845108e204c43e849b0d861c5a9edc1c50b1d4e9e22693a58c9a10329cbc5ab0b5200ca7d7c55f274d217e24185488fff1ffc41887b510be4f2450f485fa72e286c3ff88350f9a01a40358faf10be1d229cbd39713e61ffc41a87cd00d201ac9e589bd274a217c97553a5943e19349d253d98daa15229d2d3a511e94e5e9cb8a1f0ffe4f3e41887b527934f24033806b273623d29d2c7ff10621ed4033806b27370a4412a5397a72e4e944ff939b137a4efe22f86aca7371ffc394855727361bf451286e127aa475a9cdc745062e1ffc41a87cd00d201ac9e753978ce2286c7d7c7ff106221749cb8f998c9223d242fc317279d1ffe034806d0ffe11cc42f89f30ab2150a42fc85f274a27fc3ff86d50e8619c433e867f0e8e229c032806900ce123c2448491075627849cd854d07e6117c2cb81af271e02d47d78fa9039612f40988f98a737124436a8747272706cc0bb493b8aaa4e4a3ffd39b139a217c9d289ff114e019403680670ac64efc4f9854b1276111c22e846508be26844de836108161ffc40a921313c21c1c3a3874303664eae33f80b492774e944ff939b139a158c03480670b2e164c0db84e1031e24ec3c9874710fa1c2437e891d236e289249dc317273627342b1806900ce01ac0c7878f12764a54189539ba74a27fc9cd8747062e4eac2cb8593036e1384289851f12de278451293d78dda1c5c9e9d2ad06754eae42f93a513fe4e6c3a1867d0cfe1d1c453806508ca117c05a89bd036615942a593bf13e54e6e37e8a250e12247438389e110be4e944ff93d327564e5c3a493d7273626843ff84f110fa46da9ebc5970b261acc0d7852126d54eae9d289ff10be1bf451286e700d2019c39993d5137a117c2cb8593036e13849d5818ea7ab195447a53d38dfa2894384891d0e0e278442d887d134213c48db539b80da019c223845f137a1594206485fa736217c2ac89f32796) (q (ReplayFast.packedGroup 6 0x126a7f2c72b27d9238e2d0822f07ae18ba168c4830a9d05567f282d12056009c051812f026e0294195815528a601c497689f702e242520aac15902aa238a7f2c2d12056009c051812f026e3f94505c51d14153fe6037807120da3fdc0c38f9e9fcb249418c897c9f73192411783150c561f2642e87c89f4b01bc03980711f4241bc0c38ff89303168c324822f12534f0c3154921a5161cf247cc07500e64d1247bc8f9145e193c47b48f98c86192447c49098e56512a471c06f00e22296484945885a340ac0518027025e0b44452815d02b6055ca2848a5804e028c09782d1026e055c97688a485a3028c013813725da238c16888a4922f1bbc4904909a8ae40440c28fb8914b40ac48886ef054e043c05280a300de0cac4af8319247a0b34a2b83110ae71f143de42d18146009c09b88e327e640ac052806f00e20cac168890902e24d3c494831b1ffa3e940c3907325fa4252168c027014604bc09c8137122e0b4418c946485a3043c0b885590dde0a9c03a806f00ca01cc0388fe506223ff48478fa50f8e1f2c01e81870f7e20cc91e82d112aa2294132847709fa4d3c765853f130202e403184310ae6498a48bc02702e2245c97e945a8eab1d5444e5459a8b241ca3adc75b0599245e0378071122e4012a28c17100de01c48388fa3030e3fea490c2cd0e2e1d6e3ad8882922f41ec0c38fac91c7028c052832b004e028c09b92ed28c6514448b88e300ea01cc324865328be2482a28c027014604bc3d18155026e40aca28817100e24254a32c321269e260248bc0a3004e245c097496588de107a48bc1090146009c09b92ed28c61e8c097815501ee1b84815872b12ca24242ac8171111e1e5c0c681c30b2a245a4b2c6e10e5651442ac895508ee16544b293e2a8c71e8c01380a3025e055409b891128a2257aa30c5690a7d4bb603a807125d9517e994891892cb255427c8964a47b1bbc153831924795156380871ea05751548154fab830e05fc7d553e3a7c621caa2ed3ed0931516e03780712135515601380a3025e05540ac8903026e02940378071065624b4a2a934f12920c74a2b94599ffa061c7d2545782fe06047c45455925a01bc038934f12920c74a2a4fc3830a3f0aa2acfb920e6061480854538e02147438f502b925a240c01380a3026e02941959451125a240c0518027026e0294195806f00e21e8c9a78949063a42547ee818520555146037945328a23f740c090c2a8a701c484a945186320c749a78948a13740c484d81851fc5513e13c81e7042149969639265022d51361399444a89719241178889252a0c3aa24c1ed03de1b7aa23c06b04ba1dd2a22c1df04214b86217834907364b841ef544381ba1fa2a20c06d08621fc2a1fc0bb018a39caa1ec61f047550ee378873ca8730344a1bc1af016950d622283a8a86709c49075431805e503c8da810c912f225c43c542b80b250aa4ddc5a10b89266e025932c9307266c4c183651375266e1b4836113354aa637092a9236d50be14a91daa06740cc1ca542d9f2605147bc52a7a54e14fa414c50f10521d9aa15c05d09b950a62228742a84f034c0658f90a84b0d643a185dd0749508e1dc8398a84314ec1ec541f84fe0caaa0ec849111d506e13f820ea833125c285541781b603747bd541584ea0caaa09c1af06551fa602987e8a823012c01941db83b6092495b540f8b5e4fd638686dea79310dc2ea8396a75b06c40758136900b11044024fe7836609ec1954a2b8a260e0a152c0cd01090a76152809f05392896235859693ff471439d49e18a4a1c8a4e6c47509c6126a4d0c58912df212445048d3902a22723ffc7030e391516244854a83174fd44e68545275a062c512806900ce13843ff89ff0a4a146446989e101f611d49e447ff8ffe3ebc4b747ff89c24eb40c58a250ffe28ac3c98799102a2084426940f037a234c28e89a113c215ac23a92131fce161aa07c799109a1e4c40a878509c24eb40c58a250ffe28ac2c4858f0ad6278428e88d3134203ec25083c502a14fd69d6818b144a1ffc515806900ce1514270851f0a2a148c4ff89e111a615ac0de9253031e4ed63c88844a75b062c51285630abe27344ff851f0a89468e36c85c89fcf13843ff8a2b0de613041d689a09437120c25549f384fa483a47ac51f1f3120161aa83a48a8b20142a280f71342062c51289f30daa1c0425589e1139a11d427286e50ac6126c47a91a327e927ce0c58a25137b0afc38f480591ea151440289bd139a468c1af89a1031628944f984e51fcd282e380891c93e7151407b86e50ac64fd425049bd81ee0de4505810911a626f4329806700d64eb24dec06900ce1edc3cb8189037625ba402c9bd0aca0d7c033806d137a15144f9840f100a1e6407b8069032127ce32386511436282c1c4c2c327710e061c0801d071115164d08545139a27cc4ff93b511e950360678084a8130d3c1c153b58ab61ffc51586e503162894392806700d6468c9fa88750f6a095c0f993b514164f3e38d93c58da6172a9dac7ff14561c942ad84f706ca4ed424c51a38316289432986491416286c2d38723143f0af42e549f3934215144e6806900da468c49d89f3278a23d4329864f0caa19245058a1f137a286c22f85a707d2166c2e592f3083d4f160c58a25134215144e6806d00d2468c49d89f30ac61b943ff8a2b0e4a) (ReplayFast.packedGroup 6 0x2ac05490e3298e244c19989b5121653344a550e3860622ea85ac03b00c60db43f18760a13b41a4485411380b25352088c113022249aa82bc3b9078a45aa828c05d13d70edc1e88f64916741a405490570136075484e9051117627ac459509da0a2163402e8f7307724682830c4750931415e828830322fd414602c9051060647cc0b55051a0ae16341e7906120a2051445d50698e060bfca6150518152026c0ea805920a141862c2814d1195415e2c680a90136017402c8f450606075482b8eb91d520ed44b350578b1a02a404d81d520ae232c2c28eeea0af02a404d81d502863bba82ac29906813cde1a2909c9d57017402d8f1321c6089488b49eba60253124abc21904363cda487c21d1d5522ce02d80591e3241540a090b48b1b16344ab805b227622cc111890e92af16344598957121e016402d906892af22cc25d858d121e016c02e8223226d243e02e80591ee63afc25d8f64916701642c6805d09ba418405580a913ae537c82b89eb12ae53844628301066622cc48754e18152026c09c81c503aa3bba9c0c5f1270217ca4f5c0590b1a017426e94df13d6275c83080ab0152255ca7094e3118a0c04199890f063a419aa71c0a90136016409c81c503aa4142a70c0590b1a017426e895720c2275c054809b0606075446281c5028a436282bc05900ba13744f580ab0152016c89d8f1b20ae0514462830112ae0ccc487831d2265537e2c694dd8dfa1c6a830c58d00b2017426e805b22fe45e4830912909761c7c37f870313be081448754db9e86050c75954d5a092535474b805929b304ec75954d580b2412477050b7804200540865049a09205040a38feea093403c09e904c9453088c82449ff840e1e0408e458d8b1a28a409c88af13fe0afc45b49ff80b601644ff90698446415a514c58d027201644578f4520c20504865491b8272246c4ffc141216d246e02e805920d241441df8966916f016475f8eef02763a92459c0591d7e0b247a848af8152026c0ea458d915e0c0c2c6481d93fe210a2c6c51d0a461634270891313f222cc40e891a916716344fc89130152147429184e1015622cc19991691452535437c8391116d53564da831d129528a64b6831d145122de4f589d713be27042ad8587108647142ea873a916701748bc48af8b1a22cc48988af0b1a237405580a9116e0ccca66c31d22d1244e05580a900b6016419882f091670af42c68719299a244c45b828711ba017402d94d50be6234437888b3216648daa69c31d10ca42ce19c89fb8fba228a489c8cb0152026c0ea88b70386534a459c31b1165241648981c51209259e4ca88bb038a252a2c6d4c109c21632426d4bf070d16362c6884d0376070c4654961a97e2332426c961037a22da2c6c0a90136075437e80ad00ba016c859846f109a16344a588b700c23b9c76e85d90c2a25b4a5f8966909b27ec465458da166163442687dd29b127ee02e805b132a01847738edd0bb218544fe94bf13f5536602d94db1dba0884a6c8edea9b708ac85794d9867e1aac18b922ea9af3b741108edea9ab02ac04d9366a9a7016ca68d0af1dba087476d50af844608ac85750b780b642dc1118eeea99f3a54111901ca167016c77582232165533602d94cd21cb43941118f00a99b016c10e82291e2d532e46888bb07222312a64c21f043643c2a63c6fd0e3953164858205133d530e02d805905520bdaa60c6fd121b0c0c38e481d9216244c487881d121952fe02e805b297b16942f852e98dee4ba491c481d8ab611d491c8587103a210aa5dc01b041d52e63b287eb07720e540028062a96f18d431b85eaa96b48ec19d54b3868a0ebc1ca54b1a4060e92a57c445074952b62d68640a5bf09fc96f54ab869e0fc2a54c7090e89529e92a820e8cd70f6c335883f0ff105ce29d8172a94b067c06e811ca947122ca50c35d0dbd527e0a98130a93b0994103549b834a0472847d08f0cd5526607d833b0936525e40a87d6a8af110c318835d07e517769c184d885cf49fc9a78513247a1654a2b85930f460b9c24084d5095647942ee86dea92b15642b18d84a9271b14360854b0a9205bc1ea83110f9218a2a48c87510ba18a2418c85d1061523e02d8211005202d2a46c67729171c143a154898902521e38786dea90b12242a4880509bd520e24185910a964de47cc49f38b4e4ca44f98638a9030fa4210547f8b9617240259408a8fb195403f947b90ea200420854798e1e1352a3bc5530ad214f2a3ac65303ee0a3c12c5473863a0ceaa38c5211f3151be0228088a8db3c3488f83b3224151ae88591230c4e44aaa34c07500e61b4c31f54678ac603ec7fe47c18e0a1f02503c2a7064224224f7c3171211238e32388e293ab27544ec856913dd27e637f871c93e3281c4f8856b13f1281e2b38571140d519605294638052083aa2fc44d24d9516ea0e8588a8b31464a2a54578902514638384d8a8971b642e5486d90da206424c53c3903221b297ec3d723614a2e32b873c9ff7403c7fd81811f0d48f628993f2a46710cc84ac66d211f20fc3ba5025a00e06047bf4fcf80de01cc7e78185204941ce12482431fb13f167e2824521e5402e03a806f08be107a7dac07500e215327d2c0731f4a3ed40c0818520153ed67d2806f00e63e0c0bf8fb4a0570f5c29e42d180ea01c416850118df648ca7fec47509d2)))) (q (q (ReplayFast.packedGroup 6 0x13c7888ee51e663d1c12f8199018a0cdc3cd81c70afa061c76a84688e9b3a040eb9517004653ac08981630272058406d805b009e1d3473b842f07623c447728f331e8e097c0cc80c51d7139de1d88f568e9b1d34089479d833203143f4474d85fa540a1c7c1a7097a031412f87e88047019c03580ab004641dc11c8e7683b3545c74081d900ce40820ecce812a2e40e4a758ea104be075c08981631dce03140cc813902c2036c027838f0f3a013c7ac8345007e1d340ec82bd1e010e3e3be838f0edd1e767409517207253ac75081d70226058c773813902c2036c01083ad2a1e1e7419b8f4702fe4e4c766479d84be03140cc804f0046071c3ce879b24ee01ac9be8f25243e3d1a810d07720411e6e3ce879b24ee1fc41c7c38f023140e602d90391e2154661d88ee4aa1b02b404d8025002a11a42908382aa1714cc1ec54fd902612627d6c4930dbd3c860c3817f1f59075e74083bf03ae0eec7404ed5882a39fa0ebcf2102c2075c7768e811daa0ec47ad9501030e3a1a76ac16101ee01640b38eed1ede543c2cd88ca83af3a04a7e809b02c23a047908ed503ad42761a0858f1ed721243ed4ed581b602a404d8021002a15f47b981a7086a12f4a898783108215d4299832f1daa061429d8e871ed610540424f2182c204e409d95091dd9044e790816101ee044c09c95089e43545c790909d1e8153ee91e8521118950f629081cc9e43545c74094fb02c20164a8b8eb301b63a04a808e7b007a546c1fd84131e7e10bc1a48f210efa54640cf950d1d913c8602d8f0d0156013c01187f32a160f6ca1e8f20aa33545c0b080591d663a0406d95190231546ea8b8e8102c203dc056809b00b2009400a8469070648f4a8d85911e8605a47a284b71189546e02c95171d663a040b080f702ca2314a8cc4bd1e89545e1df8e80aa2b12f44625513834e12f408c55119f320e0aa80c01525ad538614a8340a1eb16444574eab87960f448c84e819d020174a7094eb057a5404755821b21e90a8622f82a09d033a040b0550f8b064142a85c06b03ba1d32740c05d01520084a85805d002a026c0c280831d015436054802102ed542e0bb8eceaa1302a404d81ccaa0f1b5425655058db212c2a7cc37912cd53be1bc91a309613b9e02e8ee51dd60eb477353499d1e3d541e18f60a0730eb478b50219d0a0eb473f4ea19e660eb479a49e580ce097c05d877682c340840b0805d13ca3a76a7d8f3c93cb408402e89e5057e3a724f2c1612042279274dc05d00b61c2c2f84e8f876e53ba4f2c3b1057e3a6a4e4c6050c22234446689678b4a17222f9c57510821e0a0b0d039139217cc0b083bf004a00541c184a9015a026c02c8e8d12ce12f475084691456147c30e89e482c34d2481c81611d1d44ee10f8f849d1f53e44e485f3077e0fec21a805b00b2013c7508e8d1d26104c74f83490bb222343f387f307b214cc29d913b1d1d53e61db85f2a9d308bc8d954df80ba016436c86d309bd17ce81c934902c201742f98e9ca6934d2402e94f8a6934d24a7489c9077e3a5c01280150706104c79f83fb06920164759805b1e1a10d402785d9111a1f9c3f983d90a76537c76454e9a072017425494e91d2d4d269a49505077e3d02a82c3b7269301748ba805d269145aea828f3d079245aaa82c3bd075e3ceaa73c6ed0e2d45668ac9126a0770eec1e38f54a073017481d90391d3a0eec7515039a0760efc02e83d3207140ee02e903b057e539a81dc2bf00ba40eaa7ec05d077e482a85bc3cb07a6464a4e4c9c9216e0174a7e94e6aa0702ac054832aaa030a1c10f8eaaa9ff08b48d950b793920174a7e903b9e7a0eec7a149c9a07642dc15f8f44936f02ac04d82a29307260c4db8363139145e631a823aa16f40ec85b83b300ba0afc8bc50b7a16e40ea8cac3bf22e905862548160a16f01740108015077e4654a7f917882c3058485b54ff8952058408654fd857e40eaa7dc3b11e7553e6a708f3ca9ef0f441e9919ca07753dc02e903aa9ef0efc75254f58e02146438d54f38fd64a049029285000e0462a78c5d91412288aa77c3b11eb1258646c87170c0a1b9c468861112c153b62d285ca941318143088a08a9d702ac04d829aa9c716942e65021a9c60afc1df805d0be7016c11190208bdf17cc36985ee915f058c45754e9877e40baa73c3d329cd417682e81412189539e1df9176a2b3087c8ac54e5876645b2a71c3bf29c3017402d82232241537e05493eaa9ab0edc9a4c3d11e7941de04d93489f533ea483b81851f793ea60c3817f1f5150162409404a99b1ba439d54c587d218e2a21c61106f223329c2c2bf096145fe0cf9442a27702a49c25137815602a41995117857e3e6275cc2c924e5246e48289139d2239b40c08e8e920b241473981851d8124160c3817f1ce122ce82b8f3c8b1b22cc2c680a90136244c09c81d5120a145475c891b132a53844a54eb98152026c09c81d507a2438c75c813b216e259a84ec05d076e3cf24b3c05d076e3a72482c913222e24144b38115213928a62ad858892cf445c4c64905920a445c054809b122604e40ea896700b601645144905a22e02a404d89130272075402c890512ce3aa2482d1171226241408a898c920b02a404d891302720754777891320d2241288bd0510b193ae602e8059076e3ae2871c05d076e3b9a489c58d20a2) (q (ReplayFast.packedGroup 6 0x22320f4c1e913710e3e213838e9d0306b4a4f49bb8c8a26ea173c70705cd39fe0da92de9cef0c7443249cd8ab62732442c0531109020605c80809abb09e48e84a2b87ea0fcc241834f0961288e1c284aa8d971b2c2a14a0984fa02d2500c759238527f60ef820e93cb147c38f49df8de61cea4edd4790f45272e3d88254939309cc10a476d8eda0004005903293730b5410949b783be084a4c1c6dd05ed25b609a933102d925860678086921f0774a4e45ff8c1617fc61f48dd91ba243c326864b1ab5243e46e8e0f0ca2359a46ec6430c8e19146ae48d99e423f0c83d48d18dee1bb43798e1e919b0354068859891971c3c38683a6918f231469486591a5d231632e865b1a45230e38685a50bd522de30c86031a4d22be90583bf29ed1de630d86191a3d1d366d083691ac91b9e0f081fc8d23120c2a5468f8ab24932310c5b1006516361a691dc871f0d1c1fe83d885a7079c90e41d986624d9419541d781d64a620b0c5b307ce18e2089c68f01661a4207ec273042103160228082804b13a427784f51b25008e74083bf0046016402d8ead0c42243a011d517004a075c0b081131d02008c09d8e8f21ea5462011c0250046075c74080c501fa537c74d88d10b9217ec46640fd918614ba062c0250046075c74080c511b2146446284bd07623d72062c023004a2722056c1190efa1de407e404f8aaa11dc24c4025818a008c0eb81131d02058407b80ad0136016c1c782d3027a1b9c2c68025009e3b7477585d9144628241bc8469247a277c25e88b6809f016c87a8f170bb222bc91e874d13bd00960128015009e07641c2404f827a1b9c2e884a301b603dc02e8059118e137c09e86e70b1a03dc02d804f0a5e542476e8eeb2a02104c22f8e731dd222dc4db842f111a069c76f87ef13c9231e2e880a901361c143869137039a016c76e8eeb1dc6104c0d282c91dd24e2445b46e7804a00541c386e70b4a52fc74d87190a591b9e02d86e70bb23c5c87a8edc8dcf03ec4e5458d8e32147c28a858d097a1b9c30a89da8dcf02b404d805b06f252fc23489df0bb23c5a169c02303ae3a0416986e70a3e1454461d5150b191b9e08981d705a61c641c780c506be008c2708e8100ba01640128015070e230ca5f94cb0a32232c2ad84df08e6126440988450b1d0b4e0118025002a236416983870dce52fc46346e7804a005416983870da61b9a169c02311b20e3c06281d709c20b4c465896111022124426c55f0b1d0e3e1c781610276075c011884d11b215f429794df1d36231e30288d0909b0e3c2be81610276008c0eb8e81004a00542c684bd118a1454a6f83870dcf172c310c2bd02250e3e0b0813b0046075c0898e81004a0054465838f0e32146428f884d29950e3e0b0813b0046232c0cc835f03ae138406d8e81004a005446c82d3070e14b446184b502321e0c4208621071e1c5c21a857510f6155423b94fc8c431b9c37594bf11a10e3e01181d702c204ec46c82d30a5a230c0128015070e0d7c2708e8100ba016c38b887b10f2204c8e2838f11ba1cec32b85ef0baa23421c7c05d00b21c1ca5f84df290a11cc463855509310b4e169802328850b4e01181d709c23a040b080f700ba016c012801507060e14515851f29f6532c46c84bd097e17bca5f86570e0a237412fc73b238e1c5a0ecc5a5143d03161db8e8080473a040b0811303ae545c01181d9076e058c09c8025002a03141c385210a460e3c31082d31ed23bac74280db0156097c9578f3484bf10bc036825f0f3a1d3625e8f7085a704e40b180c5004a00541c385210a460e3c31080db2a023a0c1698e728c43016c78b95011ce90e3e02d898300ee02b404d81871dd63ba4237842f0c421d3476f943f071d1d3602e805b0d5617bca78462184be09b476f86ab1de103160b180c50e9a03140b1813909c2017402d950d07f60de44b689b70d361aac22f85ef1372061c7148e271dd23bc421783490bb209b44e589fd0cd6156c31089d7a83a163a4dcc05b130525b602d896d1307061c76e496d80ee061c76f8ee9287e097c217838f871e067c0d28ec11dc600849c9438f809e061c03b806701b6008493982c91dc64e4c48240c582c604e406d805b018a54047418e731cea0b4e036842f05a60e3c73c42d3aa1a016ca808e7502c639cc02e89b70d56117c2ec85ef13fa070c4b640c582c63bac06294eb1e6903160cc8f69085e01b402d8f170272036c02780c504be49cc16382c92a063d320ecc0232a2e075c089816302c202b404d8025002a0764169838307e6148428b89830e9a021474249839d02260c4dc84bd20a1260e02e805b0892112c4eb8a01072227f43cdc66f0bdd1d360c38eea85a753ac011841703ae0764a8b8e8105a6019c1db8e8485a7008c0eb81d92a2e044c0b182d321c63baa169c023082e075c0ec95170272058406d8e8100b60b4c7428e751cf210a41c742d3830e05820ecc4132a19008ea8b81d70226058c0b08e81015a026ca7581d90e9a54640118469082a0ec40c38e7e804704e40b180232a321e6c06d852113060b4c20a8e77086a061c7444e779cee061c73c4e7781b6016c0c38e75071f0e3c74442d3802a503416949838332016c7888f331eba097c06284bd086a1fa2169c0ad004a0fcc1f88983120a169ca81854705ba0b4c36f479b8762036c056809b00b6) (ReplayFast.packedGroup 6 0x4f32af3c1c5068134fe69f86550c8e2cda69fcd3f0c922c8aaf2c47710c5578e1eb9228abc3006c0188382a7eb16949fa55a58e4e5692a30c47728c1577630395dcabb35764ae255df89f213f42808a82abbb187467355db8dde1bac5d855d989f613fc68a55d79b2a140c67755d597a213dc5d147a38f46479aae9c55b0aaa3762ae6d5cd18f9573e1478338ab9b140c62c55c7975a13f45cc55c5958a2a3427b8aa292cb01bc03a8099014e25929fdc47528b922ee01188ba9e67571c79993fb2b894b7e2ad92dea453155491455c7ab9e5734ae355d18aa6361aae7cd711b2613c467155cd89ce13f467955cb874617baae4c463083d571e68a84e51b7557166bd84eb19d9570e37486ef0dd62f8aae0c4432aad4e7e370939eab7f141c276850314fd56f62409520a5b34b6427a850919e54b6654184f115512ab605992d895232ab41eb8a90ab771ca43938de8a777220c9dd550faa1e1082adcc2710475517e444882b239549f62ae945e96570d3c1f94b299652191c32486431655379e029927c968b2d146f38649168d2d16321864f1689359e6b386490c862d92adbd5b70c8e192459655b796c619546b455b58ad613b4a8a94ccab671b54251871aab6342cc39e55af8b561694a5849df8ae2277aad6c4810a2a12aaad5c5f10bda56a622283a2ab4f52fc18e90b2aa3311f4a8c55a58e4a1ca46f555a38e5255c2ad0c84b2b3f1f541a0559d889a01fc206525386ba17226b3ce210c9e2d8a5b0c56b24a52ca65948d670caa2d82707c34f07ed2ca6326864f16511b2e24086ca8c2f383c30586171a35383e70786111a552d56ace864f0c962d52acece0f0ca62d82866c28f21793f162af8fc4a197430c86687392195566e23e853cab3304547cd4fbd80fe06ec7de5597863a1cfa365c5150d95565633d85ef04e61abaac9cbc519420c746f855918e1a563e2d886deab1b15c42b48dbaab17157c2ac8dd882a301840a85589890612ac7cc834f2b0f01241c255858abe32aaac1c70b0dbd49163cb9244ab0315942af8d569aa7157c2b28d52aaff120c02580470961553618e91daa8770a3c8ed4d3d9b06155c69e52678cca5534933943a9a8736242ab8d429aff15642af8d7eaafb194c425557b88ee55e623a8db2aaef0da41b28cd6aa8f551c1fa45bd8b7a4752abac65106d25172ab6c43b2ad935462aa85611aa155ce0258386aae311dca2e556f89f23402ab6c45f07e954a695f9528aad715ac39d53a18b9e172c1be93a0a57f4afc35a5569a16652fa960d2c10d694f9e424882310321bcc23a856b27cd559e38682f6aacb1f7495a5563860214a438d55618fae1e140a84a298ad628a2a2ec6e528b9557e244955d8e1e049c26c478990361e240a8555b88be164aaacc1c32746091419e55578dfa1d0aa48c65729215556aa383f2aaa7010c04454a186b65282aa8d4ed0bde1ac4461925caa9f07cca764db589ce13e46da4b258c8a2c92aa3c0b30142551aaa6c5a30cca18a2aa5c6ad0d5e09ccaa4c0d50535356e6ad86530ca22ca26adcb550caa356a592c6490c8e2c92aa3c29b2a69103e03f888f1006103aaa2c3830b99550e2b1855f0aca34e2aa0c043010954fe2b28d40aa7b070c965553b863a4b2aa9cc43b0b2554de0e192bcaa6b10ec22186b2aa6710ec1f9543f8c8e50faa98d3ed094154be38585eaaa5b15aca2d552b86aa11041f9552988861a62962d2c511452eae5d5831d1b11549e0118994aa4b0a0c35955238e4e1684322949093b7276c26e55218e0e1b7aa8fc43b08dd547637f85f4aa37070c0dd8abcaa3315c429e55178de615c444a551592de161a48bc115122d543e1fc843b084554360de89d6aa07140c2838a84a5cf01d425584ad069e4b9aa80c1bb29bd53f6305860d1a594e76374939ca9f74de42ca54f7838653c618c9136935f008c4d7494b8046252aa75c1c329bf0c7489b522ba4560c52a65c1b306614af695e8716a73319149cc54bf8dea0c7439e46cb8e02135235dc6cb0d721aec31788310a851b2e44490b710561b2a8ebd1d7127552e61ae834f0b91528e0f781e10b95527e27c84fd1a21527627c84fd1a2505f60d8817ca8fb034c2375477a9460fe2a12c5a52849064e0e18192a887229c0c9543f8b4642daa1cc6f10cba1ceaa12c6ff0bd53306660865d1971507632d86651a493c9627d8f24a7f713b42818cdea7f311dca3b53e7893213041d68586a7a747f436f53b5891a1b7a914c477127648a424c53a98ae236da9c4ce010ad237a29bec82b10854b7e27c84a092db25b40b5524da60e0cf244bc8970e2d48762d186d0a4170c6c6214a298e7e25bc51448c5918a34aa8e8c1c3226f4f4c8db50f58cba50ea871c1ab016942de39393f8a0f7070c4eb50778c961cd2839c4f709f2347a828c1bd14dd40e601189869dd31b8c774502184fa1aba7e2c1c30b1e4ed40c64fc3815e05da7b4c6fd0e8d3cd60e18cc49e6713dc27c84e319f93c9627b84e314fd3c862768a9a9e0306ac0e9485b88ea4fec42d4ef1864221ac775d2b10e793ba639386450b424fe2335c4330cd53b9e2b2947c9dcb132ca124ed5818652e2760d0731f893ae60d39388864b099c1924ea181a2074a74dc3bf216d05ce0d181729d1f09d4a1c4e858aa64f9a4dcc64d275108d613382349123031c448488d80ae))) (q (ReplayFast.packedGroup 6 0x413eb5d904eadeb06bcb5281d4a1df53243584fd3915a0184475424f9d8244fc7e9824f21dd5b3603a96ccade70c7418d8ae0ade30c6c18851078e72441ab77d697290d5bb62ad858eadd70264052829aabd31b54af456e98bde59b48ff56d384e208f2a43c489290d572eb3695caad1b02ccb695479ad1a51e2b73c27104ee18eab72c5a729da19bca19863aadc751fc9f056e184e208e2b6fc22f061d5b76298830522cd585604e9614a06b40d4a6486aeadb706c409856d980961722b6bc6071a1d5b56b529332a67f035499f5343a9924d0ab69c0a105355b460f0823ead9f06c4075812eacbf36ccb2f8dcaad9b0d3c0195535869e54d41f856adad5a302427e8c1aad5b13e4b56554587ee16a41a785cca09f4f842d396a11fe7006c01895449d47413c80c8ea302823fcab65c2051b195b2600387f0ad8f036c08c504fad823af40a3904ead8304ec09e8eecad331abc22e96c086b70d6c1f8566585ee0bcc0da8130ab8f571c2819698ac275adc8acd6a32c2521be8ac8f428a731f144378539062123464689664ad8b049c92793ff2d8709fc10856c185061a628bfc4bd22fd5afe62a831917d95af618d833aad77169c9f0863f03c25a82b5cc55b12115ade1549486ad6b0f9420d564d87623d8aabcd64d2af2361ab4ccb93173213e45d150358d6a5a64357475b8dd21d6c9ef4ab3956640d2b45c70d2d2e1b7ab44d6892d155aceb4e86dead630c6c5b555bf8caa0962878c6071a51086610c90f0a5b356fc96c56af851e0942b56c50318055aae643831b18415aa617b96a781de1b7ab52c09f013a0cc2b51c70f27695a8631f867504715a7e58a84f9161d5a7615582ad00655a5e1579696a5af011496b569b963e2d4427b8b38899f133c26486dea993027c050869884330864a645699887e11a2b4bc2b100655a561408210ad275a4c53e850719c55a4e28084f91505471e37491c684bf1ba412f5617838a1574b0b568b97fe0c845c756178892163aaecc56b1b655716aec95c52c2e364a10cc22504323c32b43c70f091a0ac436f4b718e7a2dc439d55d7ad165a1caeb5691824e557426e848b07492dc6a5f831b16e615a45b8524f8e1e493ab47c6dd05e55a3629894030a4d3bae18d8eeb06252dbe18d831d16dd5756aea8bb4ab9b57346348c8709ee32aaae6d5cd09fa13e462f568b9a6a36ac27b8e06ad0f13f427c8d16ac4f30c48d98bc495672acc83255ff86360c3a533c31914cd2ace09e8f4e9553589c559857115513c9679295fe95632aec2b38ab0a993444ca648f2e8edb015c3b64bf180925a1c1c14b7f97e20c845bf5689863a0c6c5bd568785524a3ab42cca10ad232aab41c7bf11395a0607380e90dbd59563749654acff06bc1984d7d9afa444c1118f2eacfb22dc69286071a6159ee18d915098a7081490a4beb97d60c646295679840a37f29d2c44b274959de09684de9afb08846a8c22b1e1929b6536967709fe13945584a6d9afa2a942798cee94d729acb3c84ff09ca29b2535cc7918b213cc5354d439aa2350ab3cca6909d2316ab3bccff09d22a3ab34c48f07e5599eb34966709fe13a467e56759b4e2b742748dcc947f28fc27e8501147928fe5878509147d2a6e27e8509153535de6bb84fd09ce33e26bbcce909e235dab39cc5909e231e2b38d1c5297d59be23b85550a7d59b638585ecacd74eb40b356699af62a8c2798cecaccf2a342728aaea397316c5be811514d1213e42791caaccb1bc46e35663869a0e9ab30c5a10c5143c677c90df043e43c2b2fc3d71a95597613a8332acb70c7419c565988ee11d4645564f86d2593ab2bc6f5063a595a29fc53f11114a8e37992a30e75595e32d82952b61595637986f51779594e4fd873ca58b0c7496294beaca359442aa85571a8159466c385611a9d593e1b28cdaac9b11dc23e8d7a88c3118422c80b4906320c48e54d7389da35caa2fc7270aae517ab25c70b0dbe18862d78620ac935644019564786e612c2b22c4810962590e02583852c8300c40fe563f8de6045473b92a3a546130a44bc6e9112d4e7639f939d113958f6025931aac7704e4182563986660a0c13f85eeac6f1ec43ea56358ca619145b14b378ca6191459b56338a02139c554539987aa4e62427c84f13754ec69d88408aad30c7432d9568ac63025c41e8574a54f1bcc23e8571254e48dab17c51527e526864d09236ac5b0c0438e562b8e06496ab14c44d13ad2d5e1af842096ab2d5432186490c8a2d5a40ec6f30cb620742c44db18ad215ac6d856278ad215ac55356258b4218aab11c5532c09588622194a107f1587e4188628a60b0174982561d8062124a6adc51526012c965928d5a909f20ac427561ba6c20eaab0cc281294d57feaff8cdf09de29f2b00d60119e613a454151c78e2e471c39e56178a0a33b2b0ac0b108d1584e24591d8ac2303bc099560f8dca5812b06c7050e89582e14c8afeac131f5495a560789165482b02c1c52acb559439a560389161b7a29fc82b0a7d580627284ff155157fe2758505153557f638e87230e0214a2417c82f102a013aa1cc56b287157ee18b8f68a44311f42b39220abf3195caab55f78cb652fa390c3010e4157d61af945cabe70a3ca6955f183be17c2af7c3d5081957b6425889b0e7557ae39287271c45484e1b09212abd31224ad553cd8dda) (q (ReplayFast.packedGroup 6 0x2836506861513456066402935d083d605e1bc950527dd605639386470aca212aac7c7052b1d604e2af8563183560462478548b01f157c63e580d87c21522c05c07300ea4ca2b29c31b2ca65af2c04c55f1095601e141863aa62f110c98b580581b6069c08c5803a5ba17b2412c7e510494b96972823cb00310649c557ff81865d3abfec1c90b295fee9d5927e8b3711942cd57739a1a41cc672459b8396166a563c03f2ee52ac65548ab1158d5fe638682faafef1bd4392832112415fd62d6863aafe719c4aab57f1af36272435757ef8b5a5fb6340863aafd70c64bf4c72b23b55f9e13f94a6afcb0ca409857e38dbe17d4172d25505c95f8634085eaa63b006c98e42e584fe0b9410757df80820222beec37909555c8eb918032aec3120c8cb4cb989120d6a5fdc2052ec12c165828cb9045e2feabedc4810e1e049c26d57d980865032bebd23d0a265f5602484aaa44b418423a9224af9f0c84153830ea05711f481557bf8cb618aab7dc5ad2df53e8ebe797bf1f4503a607280e90a955f4e22f841aafa319bc9c357cf830e3e8abe6c18702fe3e7abe5d1630bb24472b47c6d52d1d32fe65f8bfb06422e22be4c74702255f1e13e823aaf8b1be41029758af8710f41d457c1a3660c64950519b93f651ca89cc59301a6165289ac6e520eb158c4254fbb9f7644d42ea91389f7717642eb919a9f4f3e9c0c2817f1f753e9e7d3818720e940068008f8c9fef3fdc7c053278d2a4c9c34b50059f2640140c09018a00340540c090009fef3fdc0c090089f473edc0bf8fa2af7f061483857bdaf7a181c30986191c115ef6bde8e150c06382abdec5fd0c1e3872bddc6151c29518ea3180b4af7300e403154dba9b605340a0905e9e573cac1dd8f26af6f085410882e124a95ed606e8118af67512411c4f658a763d127afcf650a763d7abd8d449243d5ebe01a8062af5b193c3258b16af571bbc3768b94af530274058846aaf4f03bc09b4b2b88762caabd2c07f14895e8e0bb8fed80325e8a758c2a706213a567f68eb11d295e8e017838483cf079c13c820eadb703acb6d57a19be6365c27c8e0aa1eb11041aa83aaa16743d414c90b2a6734ce465681bd14f14ce60e181bb158d0b3e1da933880ab014c02a82ceaf3f0fa42a7579d81c604cabcdc28104295e660da8134aa7354e42a45797824e05aabcac75929cd5e4e33b85eaaf23157ca2d539d89da4e72bc7c9fb297d5e362d2961329d95e2e2d7839f0be15c2e17e82a92e165b12bc4c6e90e4a4e7abc3c6d90a951e263c484a0af0b1b7436b84d8af0716b42f646738ce618eabc0c55910955dfe153855f27460c643c7929506215df602596ccad8b0bf4b62577b908a226c2c3869f0e755de642587d52bf60ceababc72b2a194ade273975727bd1d5637a875510c949e60d5807101a649e23b7c349085e015c036819f0eee1dbc3fd928707b205c495b5777a4aa084abbac1a709725b1aa59c435296508f62178349072907be11e823903de18e298cc1a726315dce1a283af092e0daa7f6c14702823fb2bb8c5a70c755dbe33886aeaedb19c431d576b862e1d1abb4c6f30eaa1cfabb3c9fb2d795d961ea8638aec718d41f952bb82e24aeabb0c2a705955d7e383805d00b2122426f575da24212f4894575b80b6016436d86d305ed5d66153831905955d5e43d975590264182ba9d5050b9955b6ab690469dab179cb4a432588523b520d0c1a106495d4609d9750acc31914b3056258c8a58926bfc5631afd26e62ae89b8adff1c94b7f4c4f8e4a313a740c0e31d0146fe38191bea86300c4a18411180a60442919c06d246549ce0299272a9e7014ca79575183325b1aba7c3c50076018a819c1411daa0ee4902887f001e000c819557d8dc655f2ba6c58712de48daa98c6e52a615d2e2ab8872ae870124908810cae8306ecb9a4be58dfa1d0c1418f6897bb2f945cf97410cee18245ee4be597ca186c5cf5741ae822e7caab974317cd5d2615f8ea2ae83555cba057478e0a1a343a257458532476aba1c605291a2f72ba0cbe70c322f92909c56124255cfe0248382ae7b1bf4292891cae77034c94d5739835e4c32a09c7430e8e0a0ca0957378a4212b29d5c67d27555cd62ac847701f6126c918868eae67070c2af8588a5834b043565731ae6238843268d68ae63190c3238d6aae5f40c47a1813d20bd5cb62b48864ae5718ec6ae85f4ae5301bc03a8420ac9b3a6cb268f5aae4f04ac17b5725a3420efc7b95723ad2e5a8a16ec2dd0dbd5c8608f82f6ae3f049caae86dd27fd5c7636a86d701e95c6e2d483770b915c662e785cb0b520e0aad1c5552b453ac60a3813b1d615c5e36d86d305e9234637488d0ae2b179436f57138b4632f2523c31b148d413e2d3947f209d5756b3f8164ab8f1c342f85109ab8e5752883d101220e4422b88c1ab065d5766ac695d91bb15afeb5f8cc8ae1f447410d8f389fe716ac7f956038e1e580ab86c56b24d920be41793f8ae17077c92757098552503a4cad039004613e44ca57078cea5b9c3595705845e094ab39c60718c553663038cf6a67f59cc27384fd18b540d681a9343267d41268248ee129b23a5ab81c6550ac250eab80c2430671313e3958727189d5bfe394872b18655bf61bb848509615bee337863aadf35a3435856f78d8a48da99fc6ad267e40d29dac70b2769) (ReplayFast.packedGroup 6 0x2ecb75980b00e658ac518894511fa08bc78f828f12f902eeb7580ba84633ea480040bbafc201e4c05807500de01940398071077622a44928a3112fa05544a2853706323b2c7918e7d1e963cc475a8231045e08cc05d842f0692067c06e876f00fa49aa1ddc079014a00a41dd84bf042e25c449685370bb2136c78743bb9ed20eea2a7c55f20f50eee03c980b014e029425f869907761abc2a743bb814a01e4c0580a70d3200a410b83bb1ecd153e05280a70d322884516891f143a196c18e8f52897f029425f453780e601c479398211d9d0eee2ec83ba897f169437f85f113fa53b2127c06f00e6093a121c22f11f908d6181872280f701bc0398f831efe090c7c24079846a01ec03c84bf066a606a26dc07300e23c241858ec2897f289c19ac2ff298d08d603d8079046a58ac513423580f23bf42ec85fd014a028c0148a1912720cc44b5831b04223c3a03dc0791dfa08d41dd85d9097e136c50e80a501460cd403d44db80ea01cc31e44bf945a247c37a80a5014601bc0388657066a25c449e831d2ca639f40c08eca877702940148217014601cc0388f091d860cd478782a3861624b4481831d129108d611a85d9141908d60528029042e08d40aa8eac846b029401482170e6e3c6c0388ec3033e01d478a8349085e00ac00b84bd0a7615ec41d883925021fcc1ca83d907620fec1c28f10822301d4039863e80f705540528029042e029c039861f0d3201ec08882350bb2247c5168321127908d678486271e39044679186271ea501ee0528029042e01d47a58ebb1e2a3eec164891e80f3029405182a300f201ec386833480f7044408780790546174477e80a5014601d41dd82350bd61b642d684df066a0b1c25f807b1eda12f44f1860f13b901ee037806500e2136c3138e8b1eee01ec76c44db80e601c4c128ec4897f283c3078a2e846b0a8c11a83bb89b604440878079062e0a8c77e80a501460eec36c84df066a496c2d685d100ea01bc032807300e228e44fb8a3113d212ec25f84bd1eda3a2476b8f2d085e0d2431383d7033e14dc7bb89bf0bbe402c78d8a0504ca1b2cba643bb8be201e415183ba89b70a8c03c807500e2153c36a86d90be20eeec0f871d123108d605380a500ea01cc99d41db8902144c26d411180f20a8c03a807300e204447628f291d5e3cb429d82348223044415180790146076cb1c807505b63cfa0edc2a300f208d477e80a3004e076c1eb83bb026e1c3416d82eb2b8e16b438e8a3087770eec11ac0a32c7201d4038870d05b60bacae386d90aa21c744fb41db9dfa0d24217807905461744051802703b608d41ec87f525021e841cd8397096a0ec409b82c705d6243c7884235869210bc2e880a3004e01c41dd8137046a1e9c3f7839707623b3429d8f5c87770d2421785d1014a028c03884b50f160e6a0edcefd00f217440ed853300f20a8c2e88efd014a028c015801700e20e141dd878b8fda1d4411a833487770d2421785d1014e02940518027073612d409b870d05b60bac2f79327201627c47a24235858e0bac4878ec30a763c6a0edc349085e028c0158027002e0f643fa92810f420e6c1cb84b5077604dc0988387058e0bac168890f1e32148c4fb41118ba23bf403a806f0056005c0388ea71cde3afc75d853b086a0d2408883d90fea4a041cd8397030a12dc1d88e8d1d7a3adc0b9c4a9070d044603a8ebb00de39bc015801702e501e61518efd00ae01d403780650056005c0398071123228440aa8111208a076c7538e6f1d5e3afc75d853b086a0d2403c83d902e70fec20083851d6d01e6133830b0ff21fdc3fd87ad0f1a1ddc0b98079001a08d2365c057017a331a0edc6ff142227e40aa81110ba201bc03980710d963a2476b8f2d0616099c3c587e7250e076c782818505823a923c5c0751eda0d2421780711dae01bc74480a3013200ac00b839b072e12ec1d897251eba0e1c90c852303aa060477746cb8dfe174403a802b002e01cc0388435097a1e2c7688f290616099c41e839b068a3d5c1c382d124321b2c4ea483d80e201d476880731e5201bc74187e7250e076c8e48efe8f1717440378071111a1f9c3c5883d1d8e39c418580dd02e520f644687eb107a481425e8435034a01cc0388ec501ba14eca5292e3064215ea763c5d1111a4a0421a81a500ae029c052806500e2099c03d9285017602f47638ed328ca17bc35593268223174403a806f00ca01cc0388e7d1e963b2c7918eb51ea201ee0cf80dd069210bc25e853b1d72223497087e70fd61e2c3f9920502e60f6408c8231046601ec03e811094231bfc92d4919942a18544d942a39eca1f04052809924de531c17f82a328d228444b5891912720a6418c8f30a8d3183c30a89aaa4df51a450a4f65a4de01d479f80711d92531c7da8f6513ed49bec11926ea5c701cc0388ec51d5e3cb444692e302e5609606e8eb91e59608e17f97e1814a028c195526f942a49bc33b94698c1e28d2937c0a5005249bc2f74f5f8e0a16b4bf04efda8d23bf47af582186163d22c0fc0a501460b6419a581d814a028c1984f5f80e23b3c03a8f5e9dfb1bfc38e82ff014a00a41078f13002e08740fe8efca8d32834c0d85fd28d2029401482111e26081417f8918b03717f450a4f5f8a9a3d7c4fb5469a98e1c7405380a5005251a43818699042e3d9e7b385d71e25))))) (q (q (q (ReplayFast.packedGroup 6 0x3bfe02d82e90dbe4a3c07791b509253bf69b083a493ff174413c8f8304e63e141408f9700a6096ca23883f13fe1a8433649ff8e723e523d0c1a500a60b240049285252e1e8400682068013001c00489fe9def081c3c094a49de73e5c21c8f949dbb08a47364edb81da5a9a76cc0d51f223b4e2158f949da33e1c9388f7e9d9f05dc7bd4ecd80d6099c9424ecb82b23e1a763c15d1f0d3b161118f809d870b7c75ec21f1f013ade9b091dc9d5f0d548ee4ead9f0e0b7c7c04eaba51e5042753cf8705be3de2745c0c90d4e115a744c2df1f0d39f611182291f0227f47bf4e7982460bd273ac2d91f0d39c610f8e6c9657104c5954cbf81d64e4a65bd44f1f05312e1128f7e988b157432a947a985b4d5c05a4be397c63d6c1dc919897c70eb41d98f6e97b71c9c6164b75ab8a5a4caef85090a062a72585cfa31ff50cde19b90ba95fb482c65a4af598fe0c6c60e4af3997e312c18c8be295c72f6c65b8319188929e653c8b8706422fe253cc31d06362dd2489ccbf063a244a265c4cb098e1b7a533ca6715c62bd41908b0a94cf5bcc579831915f929565068a6714f128365068a549cdf4324668cee1028a4132663d6892d7d2fde5c2832117ed325e0a2814b029a3fa2092c12502d13226096870f09b130b6394872b185930a682e8f3a976f2edc81e84011f212ede20183fd1f1d2dce0a0811a948f111476a85e700620eaa3a6c74d1c1528d606d9272945f1ce466e4a2d81860f3c22b92cd00c528862af909c943b19bcbc14a19801e0e5250aca150446087477c4a15a1be08a47864a0f941e39e41108e74941f088c1158fc6941b291c52449f1a15e535a4f1c21d04463c1a4eec9d513b3429c1118eda93ab08a410e8edc93870c6c18e8b7293471bc4b29495f84e60a6a122c245299d252615e84be848b09141108e92897f257c25f894912be12fc77b499d84220bea4ccc31d2d6125c65db8c23063232224b5cc29177e0c6464b495f844e08a410e8f0a92930884779493fadce24f633a86ae92731c943958c149267157c2b28cd0924b1944586491f8e0658b2469c8d3009d244e18d8b768fef0af49dc476fa4d21ad2124d47f070101967b883bf233d007e032801f0c3a24c2032c01f00ca18744a74065923e007c03287f71226602c3b786e10c3a0a3c1248925134924b618d97e8924b1ca432487350f725c14aa789a2923f007c30e88ea9233191ca2f49138c0e007a488c4812b051fde00f8613003e18744ce40658fee019400f490585fa4fa2481c2a70632242247cc22f22791dbe00f8fb50edd23662ae9628915322a427384f913b122a64e184ed138d223636c86d52f2520f623a84e7093520e611787f9852a5f023fbc619003d1fb6117807500de01cc038807f1faa3e841eb8171127d1dbe30e89908c4b236480242498aae154c4c2900b133101ee1bc972880cb18744d5401f803e1dbc032824900f627dc31288db140a0b444e984fb01460264013801712fa07540e2810d0f4f03ec80c462585a201d4038852b098e154203dc0650492236c3b78a050146026403881bd039e1e9c5188625147215a403d907c8f4f019412488db0ede28140de80a30132073c039807100f641bc121c24312890926124801f014e00ac1d1878b8a2e04249f942498492019400f80a7005626cc1d2948d0c3628d23a9c3d70c8e587c29e462580ca602c47c8a15146a17dc51386810ea5092600f82490056009c00b8029022216b4a58424980ca1dbc7da8a31140a28e44fb89d30ad21c94372807500e209244a2817121461894b37424980e601c4848807b82e22512032c01f0056009c00b80292962029c015801f07461bfc032851d0e350196053802b003e0e8c37f80a3004e019428a848109b258ac0974065ac5602940518029041e01ec04c876f03a601bc0388065120901ee00b8027021a0264051876f03a6007c3c580170132029c01583a30dfe02940138029053601ec0fe95af0e3a1bfc15a86df098e4c02122c2230456407203dc2491fa6091403d478b814602640e98fa4849301bc038891280cb088c03242458492091480d476f803e029c015876f29ea0e8a3b7c01f0ede1e2c47e900b137e01ccb7d8a31128a08bc7da89f707ae1e9c4a2897d014a028c03a807314720cc418d914a8f4f029c015867724fe0e8a3c6c6e32a451e2e51a861b13651dbe00f802b002e00a401394b08ea701d403994ac8d971b5c36d85ea8af7193ca17453780fe104226dd29523650eee861814120b501e61df8eaa803f01e41dd962b003d0a8e8128ff484673ec48358185200d007e05180a5003e0cac7b44065804e005c08680a30132073403780710465007e03a80710a9a007c05180a701320294a31822309b60ccc03a807300e2019483f910f221a14ec499895f06322442032c01f0146029c04c80a528c6088c26d815500e20ccc822805100ea01bc03282a3210e42147cf9043210610c41df80b9097a099c3a9823c8547029405183330446007c053809928c601d4151912f225a14ec1df899089b70294051833300e601c488891330546422225fc223045608a486e43bb928a0eec5188079045208ac052809900e601c414d88fd045e43b489e908b05823f3a217c55f0e56070cad043bb80e6602c50a85fd0c1e289cb7d8a3484673fe47fb817f017706147d9407980f2) (q (ReplayFast.packedGroup 6 0x3e342f48f7901b209c413a8f831f120b243c0931884db045c7c68e711f0a17a47bc81a7097a025406c805f26da1fa2134ce711f0a17a47bc81a7022e3e3425e809501b2017c13b8633012e4a5c103c2c70ea1025e016806b00da1f3c7c14011812e00447cb85e91ef201a408b8f8d012a0084013805f04ee18cc10380b501a203547368f7d1f220504214917f1f29081e0088f970bd23de40cf8069022e3e340298095084a110c21f87771f1e3e547c887ef069212f47b88394812f3e1404b8e711f01004604b8f810bd23de410382691f0a03040088e6d0592243c7c44269840e045c7c680971f0217a47bc827104ea3e0c7c481dd059209b47ca4207822e3e3404b8f810bb617a47bc805f04d2081c07e875185920e5e1958f88840f17a47bc80971f0200441648f8904d23bca008c1171f1a10dc2f48f79033e025403480530eee1fbc3ba8751012e3e042ed80d924e6081c008839700c239b2134c1171f1a10dc04b8f810bb617a47bc819f00d2025406c82c704d203f608b8f8d0bd23de406c8021004e017c05b8f3f016a3e4421d8f951d723e3a04bc02d012e20fc06080fd1f0920fe04b8fa1005a3e7c41f4fa1822e3e347b6c4351f2920fe08b8f8d0bd23de4034819f01b20254134d297097a3e5204bc16f022e3e342f48021004e017c41f8281012e109421482690169025e2f4811702de20fc14086331ef2067c0348f8d00a6025406c8097240a3e8498c8f94907f5c7436585eb0db203d208bc5e91ef2045c41f8f8105923e2473682c700be243c1954ef380be0caa487c275227520fe7368117058e00b495587708cdb05047be41178bd23de404a80d9005e045c2128441087a3e547c78f91034e01b479f9297096a0e9c08b8f950bd23de421281a7087a3e4479f80d9012a11047c7806d252e014c3bb880f0eea20fc2228f970ba239b41e8869f08ae15ac33641179cda1dc44878f910042009c02f811701aa3d74779490f9f2a3cfc01783a50ba20e8c24684b50bd23de404a80d9034e10ac94b806900123dec7c080f10755045e2f48f7901b200bc08b827304ea09c47c08f891f060e8c1d284b50ba2526c3c0c781121d045e2f48f79012a0364010802700be02d43bf80b701a23e447368f7d0282066408b9273240a00043b28f6c9f4709cc7d0c02d1e593e7e16382128bd317a478f8f8504e63b7278fc22b1cd93bde3188e748bd317a476ecf4b1f0139d62a583f88c670084013805f016e3cfc05a843f1f2117a67448f9e875717842f486de812b096c0168f1f012a083a134cf9101aa3d1204ac3ab1f2e09a47c68edd1e3e025406c802700be0b1c15886330ba23d940778f791f2a4c6475c87831f1e1fbc31a81a11f060edc77b8f908c673c7c12d802d04210eae78f825b005a083c1378e751f1109a678f8fa104d20ac476e8f1f005e09bc1338f971f06179c31996a3075539d673a8f1e9f433c7c12d8f9f805a083a08ec11d240e08f27b8c3b91cd93d9e75c8f789dbb3c7c12d802d04763e0c1338f891da33b747684f658bbe5c5278fcf8104d63e241328f83005a487a77bcf1f04ca3e023a0c7410c661b7a65bc7430da618e2438c70d041617b2136c26d097a176c77b4433885a10dc2198f911f1a3e3c03a877e800f06940298f3f02823d9c7b8875f0ec61f943bd8b73022e12d4003800f1eca3e5c5238f8d085221c476685d1196d3dc679f8f6d87a2018a7b3c1a500a63cfc0008005000600e408b8f7f0f0649dca2687ef0ba221c47c685e71f2e3d96216826f25093d7613b929a9eaf02fc0a680629ea3203c2294f4b844639b279fc0c31cd93c2e2ec8f808fa30eb499b405f9cda017c76247cfa2f23e3a060c0c11cd909a673a8f88832b50cc7c1405f9cda017c7bc80af1f0e3c8c16f89fc80bf02bc13482c71cda065402f814100c23e5c7be8f230356077ca2294171f2a3b542e88f8d263212f421a87830fde0e62134c0af041e077c7918e6c832b39b4057822904563dfc7c38f8513fa0b7c16c8f7904d2489c7be405f832a3df40d6942d00be3e1a0cac14d1f0e3e4c02fc1390cae02bc1118f8100be3de416f820f042a3c2c0f584cd2a5d017e0a08f7d021e50b4029805f0329068625e8398832b06bc7c4826f1f2a1ce421c81ab1ef601a40ca80af012e1ddc3e787d11e7e19b42e88215289e0b1c0d08f829e7f02c404e80af0d3647b47c286a325de3e423b6c00b1f060e6c2e8944e84d339b47c482691f2e08a47bf8f3f1f1a1db47ca4f458ee239b2134ce6d04d21dc61158f8484d339b405f87711ef63e5421c82691f12065405780a9014601441148f7f1f0e077c4fe876d289a0b1c17082d51f1a178436f80f31d563e2c96392652d921d7a79fc0af0bce51123b6c0bf032a027405783bf097a10d43b6903304de09847c88f9726ce3e123b8c2691cda3cfc7c684371e8a1dc279fce6d1e7e3d160ef8f229e7f03741348e6d0ee210b42198f911f1e3c8c1aa8195016202bc054801f1cda27f416392651f16012c8f296cd2d2e1784b5183a28ee303740348195015e1dc2134ce6d04d2098c7c18f8528663c8a796c2c7041d3ca67c880d5044a3e121d5c44507553c9e0da81369e4708a47bf4f1184c209bc7884f1f84ba09a4788cf851f2e035421f92dc9e17083c01681329e1308a47bf8f8705be4972783c0d1259d) (ReplayFast.packedGroup 6 0x38c602381689bab0aa417e924e9b9f0aa4bc64c4b8846107c1a783f8976f158c07d93e2804b00945db85010a0e35c25dbc0251b76009427d8d7a94af159c6e74a559b5e15ac6ea4a2f9bae36c46f74a0d8e1a0bd24f6c9ed158a2a8c2718aae93ff5cbc4ff8fef02963aca4ffc145027e3a5a4f6c9ed2c662a724f6c4f91e41265e36a86dd05e9243e0578210919b3dcc7ba87391e9d20fe5f183c51ec51f3e7178e3128851e862ab864707ae4ec4815459ba6ae166c05a40c180b603023c0d4db1cdd1dc624097dc8edb145c9f9440f8caa103a3a8c6572ee119b616684b910c918de11797ce8c670c74ae745e989ce15e22f2c317238d161629784ac8af311d41b48561093110ce1f4863e872f020c04f80cf242e08ea176c5630abe364a141d5d32ba2364a0cac41b05f21082097c7290dca59ba08dc6db0da60bca07ec42b03521fc206bc283286d017e5068a55063a0c8452b400b818e4d4a004c3e3270d001e20b938a80073b740048f7d000e000c04c8e6d00be3b447c482611e223e147c880fd0015002600180d11e89001e0038edd000639b40048f7f1da63ca2004c1df0006027c73682110ee2000c04f805f01aa10cc7c88f970852179c7c640079e963e047688e6d1d8a00247c28007001739b492e8f228013001c7368225043e00247bf81df1f010026001809f1cda087c1078f80800f3e247a58f81000e01a47bd800900be05da003c2c7000e3de40d28003016e39b4028928524ee035c005877081af001c7bc80031cda002402f94271efa46bc76740c183be3aaa005c0031cda034408d400781ae3e04003812f0182000c00580d11efa02dc736805104363dfc7c382db1f12066c13587f100d60652097c0031db2002a08bc5830af1035e74480078016001c0018e6d025e3e0408b870b01ad04be001800b01a23df4003812f1f1a3e540ce80d51f2210ac2668f930b0a39b41e788cd018202dc0288b99132e080c3f8412f81821f94001800b01aa3e4400384b51cda0ee421485d90731035e06087e50006002c06a8f91000e12d404f8e6d022e1744a5384d11f1a3b64a1140c18006002c0038e6d1e963e0408b870b01823e4c264925525563d2c75640c1800e000c736800b1e963e0408b870b0ebe03447be80d51f2202dc04d809900120f3c0a680c12e9e3dfc7c5925d03be0ba4755400b9cda3e1475e800900be002c744812e8017001c0938f850006027c0058e6c800f002402f81311d8e002402f81370262000c73680071f22509c06a816d1d863e12003c00900be04dc09880031cda035c7c280d11efa05b40038ec481af111c004805f0262000c1438ecb01ad09e60ad813084db0ad475540039e3e000c7c2411b81fa3df201cc2710535000e00185d10071025613b9304800739b4001805b1d89000e00f8e6d0012017c001822304523e047bf8f8725ba49740ef82e105be49c421282d5012a3aac7c583cb04f23e3479b8139023609b213ccf8b1f123e5c220843d1f2a1d2c20e8bb7145d09b69b58f7c84d349541084003803e017c13b80b5000600e6736822304523e04a268f7e8007017c00f80111f2239b42218f8f088a3e3496a87ef0ece3e541e88f3f1e963e042f280031e12018c7bc813926d619b2001ce6d0012000c01d80391f163dfc92e81df1d560b1c1748f66840f10a41d6930a823705047534117939203447be80d51f2203f67c38007858e0b7c16c8f79000e3e22060c0391eae3df411280d11f09025e2d385cc812b007c0608f851e7e3e4402f80fd0efe3e3405f8f7d1ef2045c04a84bb1f26058c7c340959f2a025c7bc801f01823e1479f8f9100be03f43bf8f8d077e0244046811b012a068402d8f0a82371fac902811b058e39f208bc0971ef2007c0608f851e7e3e4402f80fd0efe3e341df80bf1efa4a4c7ca84dd097a29fa04bc0bf1efa3cfc7c8805f012d03f673680c11f0a09cc762409782724a4ca16409580be02dc79f8f91003e03047c28f5d1f2e1dfc05a8f8d087602541a48f8e812b0efc9e4408b833a5102008c0d51eb9002e4fe8c4a8013045c7c68f6d1f2a00b40048f81011609fc79680091f02022c13f85e91ef2069c08b8f8d097a00447bd80f301e2025406c802d26321e0c3f78097252e01ac036800b1f063e3c1cd85d105a6085c31b82ed0dbd025e01680fc811700247c0802d1f12022c04b80c11f0a09cc07ec0fd0ba2084204bcf89040e045c7c680d90bd23de404593190f061fbc93b80091f02069c25e80111ef603c40298095005a4a5c766800b1f060e6c13c85d1012e085c7cb82f527fe1c2439c89ec840f045c7c680d90bd23de404593190f061fbc93b80091f02069c25e8053012a081c94b8ecd0ed9081e0088f7b01e603047c282732f6e174407e408b80123e047d18f8501820b1c2f48f79034e00b410989ff041d00262f48f7900120b240458f88801339c47c281171f1a09a47cb85db0c6617a47bc81a7097a025406c80fd00124a5a045c08b1efa39c47c281171f1a09a47cb85db0c6600447bd85e91ef2025406c805f058e3e1c7f383331f06555c0358207017e39b2103c1a7097a58ec3f4408b9ce23e1408b8f8d04d23e5c2ed86330bd23de40d384bd012a017c103808b00121e841638396840f39c47c281171f1a09a47cb85db0c6617a47bc805f04da081c07e4633822e))) (q (ReplayFast.packedGroup 6 0x1c1c3a397390b294c2e41a88330f9a22849854ff181ee48f20a2ce99028a3fc20a1c1431d194da619882752a494d9e21e8592a6a71b6c36c812b01e94d1611696faa677184c30e8c6097eb15645fa5335a9da16941bb96810c694cc62ca8159035a4c92342c685270d4c9e4cb827f107d4c9689c81cd0b294676289919d24794c662af953ca62b03d4310530d8d8a5bc2985d6f72de14c1672892caa5df157c61d52e3838651ca970c3191d614b562af8d94a55b15143838747200242422eec7010912151428c85dca55744d442286e506c2112427b95310b1e061ca3d529b83865af2949d2770636604a945c6db1f41488e9bf922302ed135e24484d6a50f070cbc852778ac6603a937c623046d2b0655e8645158149ae0e19652a4cb5e1c2e6525b87560bea8d7c45f0d694006244927f0a8a46bc921854908864e0c77294009cef40049ef496f92de39da26bc4d70a91490e24485450e0e177256cc3ab05ed09ae1358acd0c8a2b62905c5450e0e47b63a3909183661f9a135c64b0c862b2a133c26b04ce442a653d091194e06ec56051cd9e7243e4112821b22a2272488e4f359e6a380a26bc48909ae15128e4d4570a9146be24485450e0e1d1ca90919f83664dfa571d4852706151253cca7915c54676a7d8544a337122493f85450e0e217c9c184df290a1a04a9551938ce249fa8c8c47d0ae213025dfc6ef0dd22efa8bfd6550df62fb281ec56708921e82083d5d91be1040608081070065401e069900696e7139481e41a1886a06820ccc19916e545e6379956a87cb0f94c0851758c865efa8acc6492e09425636c9094a297157c9d14fd381aa3f4a3e8c4290fa13ca61758f289cdb1c2c736513d81aa4dc213cc1ad04f144ee05c97aea267145cbed512f84ea59fa888c70b2f15443e09f9774a21b12dca5948d18e6e2342876c70726ad43ae24097d6a1d300aca1845398e5614e2872c2a922b14376392953aa1771b949e6486d8dca21b235dc7290d7542be15896a8a14f1b849dd50a38abe567284ac48f2bd13d8609f96c09eab1c3cb3b4a9b9536599a678c55d274d2f8e2aa9460855f0abcac84a0999e2342c2b58d008be717ccb634983a3fe163420f44458c7218fc2228a088eeb032c9c54635808e490a1cdc19f2f69080e25e8203040a0e6a101c20329e5069602981a50ee9090613e8635048120fe36a8982835306a439c909487830f045f183bd076a0ebc7ac43c1907e3d541e483c11ec13d568c883cf1ea920fe41f9192916722cc8ba50a18da61b6c782509d84fe0852848c1bd038629ca844c72b2499421e2fc8d22a10b184c6cc5083a55a3e22510c1c3144141fe2b5974ca0fb1c0428a871aa0f70c6481241d78e0215147b481d7290941be2b5903292df25bcb994bfb8df22fea82dc5ab0b9541162b58321112911c623894e6a0871bfca1294bd29da0a044fe503d8ab64f9a819c1c31ff540ae10581f0a04b0a9c808501d8dca4f8a4fdc6f306364acc4fd9236a0375e9c99884ac8a7f15640b8853ea03306ecb5e4bb78dca2eda803c43f01ad1e8e3d184aaa00b525cb5e4a018ac603ec500883ca0034ab4b5e4ffba33639da41fc83f23393fe6241957f26353fd689c8fef88d6164a7f4c3811fab0e1c022841e87770eec79c4fd3887e4dca7e7d3750a993eee03f8565239a09627d9c681270d3ec638482f32fca0bda7d4c6e30dca3392792c655301135c61f485490922043402480412901337e31f863904fa1a5a54dccdf09e22a6a66fcd7109ea140466f4d7194fa139c53f4a9d9e4a58046718a9d09e635c23d4c06b0f513e962c8924a82e701240b944d7a706135a3d1c5930f4616527d1c5a52b053e8617a82f704fe09a27cfd0b120a605047864f9782e206ec18c868f276e3ac27cac11520b526f636a84a5137938fe08a8e3e9f2705c47584f918552584a7c7c55b0dca1cacafd924c9f1b48ec165445588521152514c4e314511b062ce86c1251618ea7c5c4330db25e7a7c4c50727bd3e1e18094529f0b046c2f64f83aa921ab27c0c4ed29cd3dfe18d873e9efb34d468b84ed19fd3dee97c863e9ef310a481943978b4e10cc04b948103c2010c1cb4f758e0a1a2c3a14f738a9205ea7b8d36107453db600d802d02193d9e04f93689ec700b401895e127420e1a7aec04926593d2e06580869e8b01149964f3f8e56212a1cdc435097a0e6a412c4350b0212dc1ca88250a153cb638287468fcf4c343a340918fce1d841ca809100c53ca60da941e9e4730240e28bee9e430c641908c6a9e3f10ec1f84f1d886250823e4c0990146074a315c62b0f920c3a788c2a92e125922709c6510c8e384a453c8a70d1d3c2e07297109e1301040424f05a6c20e9a779c6131a413b76992871c9db3124424791d89da74ce40e890c897032dbc5c04ed19a9e19545a44ecf863246cc3ae833c9d9b57647034ecb806208e411f827d02c13b1e1f493449d8b00b400c81fc9d871cac9cf49e386ba0fda4ecc9e31e3a08a487549d593aa276475e858321c93af687482231e0927564ea8229043a3c6c2c18f169d7319c43a24eb3afa25bec8f494b68ceb19d499a4ead8db207ec1bf85cc86f70dec2584ea785520bf408282c49d130aa417e90a09cfb06ec98a4e718d861afc2b193e29cdf375410682a905fa428428d97fd066139b62d7839f0bd5) (q (ReplayFast.packedGroup 6 0x3012364c9390dfa243449c872b0e52301c52c86c91e46263460181d11c9e0bfc5b5920b180a045472093ad0d2126363958a590d923c8c0e880fb1c9e38f41608e49045238a2364c72b15ee005439589390dfa24c4aab95230a3230143938c0f0ce230447b483170d920a5419c87d70f7e404419a8b6a930f3f5490b458fa48e163a4a5c373095524be06a92dc9217038c09848e99db604c245dc34506d5211e23a901c8157159c29f409b88ee2eda02dc47510d9005600a80ab0136016c14d89488eb3486428f95068b7b4fdca00449d93e2061c50743bb88520e5219fc1bb226d0cce754813f1d210b2618c97012365080e394974a8153462c833408d863a28a202ecf6b067d016604680628047139cbca85632c3100862de945c802b41a44a5805b00b2008c4d783330152270400a8109117606ec7cf904d19a2127448582c9226d00564e080f7135e008c02e805b00b240e400a9527132a156c423802103865ccc82690c721623b8424e858f086a069c1a2890b0186080a010c059027214c43c04015a07227044d78021002a04344e080f7004601640b584e10a3626342b194e70eb220f2054c0a901360eec0e6449d80b60164178975b062e008c02e805b06761f5c43e95c70e2e1bac4cf43bb80b2016c24e82f1062e0eec0db894b20d226bc0119403131a261c9eb449d877606dc83489af0046252c485892f09c212721ddc10929fa14848f94333929641a419983bb0152026c0e69069066626bc4c788e92071263e4a5906906660eec02c805b107e02a404d81092e6e074a1ddc9af00b227041dd816b11d240e429084a92a4e070c86248e9aeb6016402d883f0046530cb5b8709131a158c95b89b487772704bad805900b620fc45d8781077612a4b5b852c87770164614433380b20ccc1dd816b0f0222ea1ddc0a901360734011890b036e01640b4810920d226bc377894b07764af424ed42b130d0eee011828f11d10cce054809b07761274199852103a50cce1dd81b720d226bc011890b0dde138438b887b102640e4027898f066626342b19060866741a44d7802312161bbc4a584e10e2e220c3ee80ab0152016cbaf8333136a0c7479c911d043e0cfa24ed509077701644e083bb207212a40848f3b20ba22ea1ddc9c101ee41a44d7802312161bbc4a584e10e2e21ec40980ab01520164027849d25be263c23a9527131a146cbaf88bb066626d418e83ba938301640b29049117524be01194f1125d261e4c384fd09e227024c3c98d09ce261a834d069015602a4a6383331296531c02e805b0046242c4da831d0e3a1bfcbe5899ea807016402d883f00ba500ab16c5591e7d58a6a62961f8db2465ab0cc4e720c13c661128f18ac27462c8325471821251c2365c6cb1c16185469346cb8c1217f468f45f18db61b5c36e85f12c321b2aa7ec05902d1305e6008611182d457e8ff93e0a1c7084c80bc5ab03be172a151c329269d08ce11982a29f833f040c28181202d3f06001817f1f811a9e34f86a722bd185e30b8e1129fa38827cec07121c508ce119818702fe3e723bcd6130c261de430e8d1cac27584cbdd8d30ac27183c3bc5603a8f65a6ab00cde10ad237e265cc441197247faafdce03293a3642af4d4ed070d57960b88c5cabbf0ba409395831dfd379e0348de68117160c04552a782e24a9a21bc4370731574e3be87e306d9047625e811caba30a3c14c8b64ab8b1b8c3728d9a977f1bb45df55afa36a12c2ad6c345250527b6b019722804b00944f6518ba31612f425c9188a317462c25d918ea507015c21b9282ab431c34964559dad865a54a54559182f203d2964c2a9259131ee23e8c7aab071b7cab5c491091e00caaa7cbe9198a0c6462853158db24c52a9fc42d0d46115aa9ec30323e154ee326844d2bf21aa28f1c701260256b424091e309a9136699884d88d0b169c3428cdeaa4b129c8fe46598aae168c32c8752aa471d1c2ca90070b2553ce18087030a461c7aa6dc0b107e1535e23286b2a99f027404f81d90e9152ce392872b18a9385e8dc8e031b9a138c6d34dbf9bee36fc2b58e16a96314bcac454ad98ce070c68954a59aba1e941794d558aca157c6aa549b88865d8aa4bd1fb2cd94a36034928ca5f712e41cd408b884e031c04592fa944b027c0598a24a90b0274058846ea90315a42b38cfea8f713f427c8b14a8d31594669546589e213f4597546389121362a30c27b300d469e2b1953ea2bb469c350915c85bb5a5c16e5207a40e0e6aa2fc4b525b234542778a8ca887117c35a841f019a0312a20c1bb2ca550de96c8aaf19fa14146dd5063896e12e483154318dae1b6c2f640c5883e031420d542fa85e357c32a8b58a85f194c3288b2ca85b58d45ac86491c21509e3268888a8471c243a3542187d24e1aa0fd7dd0db24fba974c4eb08fa159c9744f8d9f1a0cea9f3c1bd27cd505e0e1941182e21f0a9f3c4fb2e694f360b892e0a69b0c649a697c4a7930c649ddd4b52f894ede97093b18ae65f12453c17b02f205f4079802f01620e9426f48638a2a1dc2188c7c5105a0c443678862825f11dc0b8872b025e4f8c2c088a68f870c643e192e082a314140a853a78dc64c629d1c707069a50a41d253938ab234029bec34d095549164cc8c148d1f49143475373abca4df4b994acd80ee452a135cacd04d64dc6227854ea6db) (ReplayFast.packedGroup 6 0x5ce4a05471582e24eda364cc0b291a17f460645d38b464f0a204ccd1081210763a08ce4881333440278fa90d9210246bf841d2b9a580c7ea86530ba655bc68445d39e661c1c3a186710e2910766bf85d31f52260420e8acd18d1107620e865320d22c54338817126e6159c3a187071621260635f8c61162e34340b893730ace523467a8d190e0e1d0c32b86711302346a7ead0731a191e3611d97c704f61d1238acf3321da1c1c5ba84e10d7e1c540b888890e864a5433b92e12d222e8a38acf3321da2dd427084770d7e527c2d088730e2a4424a469690883b11dc35f841d18d234540b8854f2b46222439a844706be20ac3cc85430f1a452a20ec41d159b52342fc8c62883b11dc35f95a306be17e420e84470a9e5234687441d8d7e1cd43cc8889105605c42a183d5291a10745668d0e88131b24668804f1f5241347ea90692ab6138481c8408a0d3194c3228b1aa0731afc0b89038a09b117c826505d8b5a5caa7eac45f1a062c5c0b88fd508be1afc81c86491a36413633886aca073155423b888928ba20ac1af854307aa5f4a364ccd118161b246094fd589c2164a364c5f90d913e06116863a9db7159c5ca4cd199a23926675860f19c933463bc8fa91272531c35f82ff060633446838d1d18ce2c745d08a8b0aaa194c48185fd2c0a34ac6928d131f663d7ca7a91fe99a3183c35f8d0318c22c5c5cd8555063215ea607c3192631246618c974491bb3184686817127ce2a1418191f109c214749b9856719e9218602292f08f1b01dc1ea841c86d3192c3298b1c85cb2e843058ba283db319c3058c68809f013c0f68fa905ca333c6008ccb19a65fcc66b86450b42155435f95570cae24a41178b0c85cb013c0f682e519c23394bf988dd19d10b9602781ed1f521e341b485fd05c90da61b4865119a11e36a468d030ac23464bf98d1b0b46555c1eb86470d7e5242027c1ed009e52343c646418f8219dc38285ad0c825f423c6ccdb19a617e466a4715854e1bbc430404f83da013c2e9cd03081334242fc82e5a91a3412027c04f03da3ea42ab82e50ca210242e98ce907ae168485b822f161d174ea468fa908ee1afc38a8d2d1a4e16841eb86510aae42dc3c68919061a174c8ea47158ca21afc38a908688130b940f684090e8333b42fc948d19cd19068f4835b2fc51026172836903da19c432885571f521afc356844706ba0f5491f435d8ce232da172c557009e07b47d486bf19ca347c23b82e51a36191c1eb8919291a346437585a3262650fa172cd1f0c0e0d7468c404f83da302c6098c0718060da42b08651009e303c1eb95a305ca1e32027cc07180619c4320804f103222042fc91b7181a2dac38285ad2fa20aa41ad86de83db07b4669860f19b107b63a081ed0c1e341a0f6c741081207b446ec3d70aae57e43c641ed8aae1d040f688dd081224e47d48ce91a5655dc23b8c650d7e517427091f10532476c17f8319173d1d060f689391f521d046724939981620063078c10881339242048ceb19ca182c676440983da23747d486bf0bee1d042048d071a5634c438ac5a107ae11dc1b4856128ba24647748715262510267d481ed0bee1d04204860b1a1110267d481ed0bee1d0446e83690ac23ea435f942710ea215c400861707ae598434f84088e83346c681847702e224622fbcc0b1822182c60942e58cae19020f6c1ed06b63ecc7c085f712723ea41728edb1faa1d0276dc2e512723ea47ea8d0685cb24e476d8fa905ca31827b5c02d2c390b962b082e492730d74bde46419806139c93f8c0486bb3d7c8f48fb286b71b549a5835a85cb346468e86bf284e1eeca6397c505fe2e6a0f6c1ed23d21904ae083f106ba24e437e86df0d025474172922e8bef33ac67285f719cd24e67b589390bfa349276dcc0b182217dc6064e4999b633643058cd28c8307b48f48f5f2f7907b60f686411db639247c0ccd50bfa334a724c6411c9219047d48f811faa40462fe8ce69fab155c72083691fa9334666895a29fab1afca6e84e127da013a7c0c6411ed724e468e4edb83da5ef4320c5ad0d021902727d52324fd07b60f68e4f0dfa48bca248e578d1208e2727cfb32f7939266818d070e8317dc68241ed84f608e40f781ed0e81390632686511a3938f6044946f008212c2714c08928de010c04b4cd189c25372614cced2c9e347a514c6d90da61524318874293e31bf428f899e9383070c54149b5802a4be24cfc0151f6a548c3a149958a2e3e624c7c1cb0b2d2636a2f94369273180c3078d188d7f1cac35f8bee8e5f1a04a4546c9a91a303235fc72b0d92304c3938c0f0e52301c49c872f0d8e1afc396898d1812263c38b887b0ffa204c4ca81b70376165c2ca8a59088e1484601849b030e1864608940b0ce23004af78cb6932b1cbc39586c918261cb449c8729180e2634604898f214e1f743938c0f0d7e4af44ca833a931f13842ca85932486520c60284e71805263639581c30afa1b246098729180e263c4c68b6b133e1384b5689af82123e624cfc72b0d92304c3938c0f12721afc95e9137132b0a6418b92eb182126364c782fd1319263e39581c30afa1b246098727181e1ca4603893914b207442838e570a6214bc316919a931b24e438481c30afa393c0e8898d2ed60cea4c6c72b0d92304c3948c070e5e1cb43eb87dd10fa429c7c084e12abe)))) (q (q (ReplayFast.packedGroup 6 0x236418c93190c1e344a2fbc64b182233ec6898a8b25ce2e82172d3d70d7e292c0dd977883db1afc52c86171e465de20c6c4e1031a17dc0f68d1f18c23434a7b8b9a83db1b8c66882e503da4e8418c93c891b3157c5cc46178abe30220c6c04f031a138417385212f7a17dc7ba891725ba185c17281ed054e0c6446c860b151a2c7c0dd822f27570a5476749178d024eaa46ccd3119f6245c54548018ab2301a0c6c4e1009e06343bc85150a46147c97c89330dc6200498988d927af0c6435f884b0faa0cec8ed82992959236646c8ba0a7431afc6348d1527424c629e4d1370c1652b29e1d7a90b2d4ede2cb97a90fcd4eae0b083a31ebd4e866098c6906322e8a8f7c09f23dd4e5e3a481af03b14e3e0d681349c83028405881cc831b39040c68cd2a6e750f40e948d991b2292a9a5cd1f150a13d467a5335a66a2c5246cc6bf173223645c8533595ca2c449738a3ca62b0c9cba353138c1e319a2b9c31925c215cc81252f9981631846868b9b19ea2a14973c319038a52d481252dd98164b7468d48d9838a236296fd58910bd1e9643b87a50e954b7668e8c61173620e458b4cd18c9630446988cd117414b4e68784ed19ed4aa647482fa823b069c06d811ca4f703340434015802a577a93cc0152b5d3e7600a8f9ca47f0054ac15217802a55aa8f9c015262947c600a952293db00544f64635802a18d2080c0150201476600a933485bb005416e4445802a1112803c015200d3dee00a8f7a9b9f00546e74ed9802a3b627b1c0151ec5188600a8620a3770054b2551b5802a5aca788c0151e21166e00a859a8ceb005433a519b802a49ea755c0151d5509b600a826ca3170054bbe4011802a004206bc01501ad30b600a8c2ca2970054b4550e9802a4e5a872c0152ff5429e00a973aa10f005493c5039802a4eaa7f3c0152d993f5600a90e49f230054b774f8f802a3e4276dc0152d39118600a84609d8f0054b4b4e8f802a4e82727c01525cd392600a90e899d300547474b97802a4e3a3a0c01523b102d600a80b48067005401946c9802a46d2238c0152375107600a86fd0a32393a189c1bb06810a2e2b38470831b19443258cd8809f107462c8ce5062606340278fa90d7e0a4c6748e490c8a0a2c671441d883a1b240c6804f06261d047248ec7291a41a476d85fd03862e5c58c4ec7a91a3ae62fe8d0e9c93005437e93571f6a1d1ca468ae313ae117ca058e8f0d692b8e0d981770922488a4ebc54b2cd2153220ecc61009e1b24189841d1a1a070c3a08d1b162e19245cb4741809e0a4c0c6454f8caa2c5a20ec56318c21bf42ee899f0e8e33d42708525062e11d454281bb29310c4e1898ce50e820632189c04f031a206c027818d062607bc20e85630d923ea435f8f3313ae184c6348cfd1a2a34b423a86450a9e5174223835f08360f54774822f163d275e027818d0626107479985631f521afc68f8c611a1a33d45008475150a07bc58b8d1b0c92153ca2e93e32552111c1af80f71736108c35a92891209107600a8fb508be5234aad940b0bd214b40e581c927561ab20f7c67107d23b1ca6281ef0da609ec75c4313831a0c4c20e45f58e12267a2dfd1ff0be90c4e0c686c9009e0c4c2df948d0c261b2a492c653124916fe2b18d1f19a63f542df8cf5103752342f445bf8dda2c5c32a8ec28627158c0c686c9009e3ea4149948d0bd22c9418985be902f19443228cd68bd31c1c5714313802a52341498fb506261c249ab8743133e1d1c33f852d065202d4232898e8b7f2c9435f94691a36346458b85a3045e24a485b865707aa15e69ec874286270c4c35f88731112205494a857918ae31a42f48c5a8af315e411791b317462e442f48b948af3335c69685e919f10c4e58f85f916310a4e338874314524bac36a87092eda3f9c2a5428b8abe070cbbc418d9c9215e41fd87790d923ea435f818d0ac6205c4d489a71a3a319c68994ad163a194cc0485bf11121cd43ea91f1252a1e6427089d71f1e516c149828b08563da49698317034655641894817902e183c63048178c1e06343648fa91a1a5eb458b8295085d16fe32985bf06062a2a2dfc55b0d7e58120c6c5790ef2013c37e9557133e195c28c85250b7e40e46338a8b19f6158c0dd80fb1ffa205c40d885d0f3206340b7854d07aa0fa4b308d2aa0e70fa42a650398ef2013c30785be8c5708bc3154ff585b65e622dfc6fd133e149428c84e10d7e347467a8a852f5a16ea2bcc7790d92013c7d485bf1fea33ac66c8e410ac215e463386bf295a5de22bcccd90dfa24e43a384e10a32149418b8cfb151615e440887bb204a0cd45d050118ac615946654ff58c1e16fe3bc804f1f52339463086bf19a615847208d1d1096219c2df8d0d053254ea436c1c5150916fe6698e410d7e24e427085190a4a33d454285bb88ea2eda010c6ed08ea0a9c01085bb0b7e21b2668cc67063252b489b4939933e3fd436a95388d931b2449c46d18d7e55f457b447785523dc2027ccd1009e3394a4690108813167c368404f809e10246688fa90d9258ac23b4b97851e3e3a23bd48d08ee31746808d05172e070c9e448dd840a3e3223bc8dd08ee3b6e2fe8c6288ef11dc4c0cd0f282e2e7223bc4770d7e167c0b886d117324f9c525830323e2138428e8edb26e51b4615386f90da24b82027c04f08123344b1586fd1ed2) (q (ReplayFast.packedGroup 6 0x13c44c86e103ba13840c1875b18c21afcaad85950b26315ca41865115ee31723adc4e10c264704132c7c319c22b320c1cbef2382302c0c188012ab64b7a0eed3df10f621e43e281dd1d723ac4af293df10f61f1475888791d72537c0db81bb02e216542908a8083bb2fbc8e194df0a42470206ec04f1de5015602788990dc21afc5d28b9b16d62df402a8b992632194c572405580aa138406e91c12d79037637087d52ab62e4432885651e7d015673b81b70376070c5258b990a421652010c7790042015406e81dd048f184cbb941dd89c2013c44c81dd0c260a9c6728c6109ce33d4123886b0f8e1f143df87d524a1091e0b78545159907763708c0b18062fbc2b191c103071afc96586512ab6300206ec0550dde00843708779009e1afc60a8d2119de31ac273856319fe037497087c70f9a1efc39a85f92eb2191469481ff1a5e1c2c50e40dd82de05c42a28d0a80ab184c5cd4021809e22643bc91170dde1ea438b887b10f2220c3e288130f761f7466e8139209a225c8e38439226e0a9c43597cf0eb601541658069033e03740ee8265048e0084a6f8339253605fc0c1879d107a338a010c6ef0e2e21ec37086bf24ee3164761957d004249bc3d5839aa26f2fbca758c08a09b31ac8e88d1699bb1de43d4804f11320cb4b6e47a9a22e1bbc02788990d7e478c66e93df112e471c43d8879110610e43e287bb0fba4134153886b2f9e1d6c02a82cb033e077413282470f52537c19c81bf0306511c761957d0f5a49ba3d4c16f0dc21afc62c81710ac63174010854518b5091e9ef88830fba225c8e3843910f61afc6728c61226a537c19c8623048e06fc3d4504d8d7e302c6018bef226a537c32881b72099337637786e1009e1afc60a8d2119de31ac2b191371d8600840db865119fe337428d93b2a3c71bbc44c833f27be225c8e3887b10f2220c21c87c510261eec3ee91c3054e21acbe782cd059601a406e826523c6537c959950114fa1e740c1817f1079478e0b791cb02e2151462e51c397de540452c433f98d60cfc5475117809e2e945cd8b6b16fa2e4c37485631cee3b0c0db81c30ca22e64a058b9099e728242b4857119e54136a058c00a04b3ae44448fb9974631a42af8d1519c206eca388a8c9d730c8494a8eb89e430454bb44eb9999e3ac2670c7c3199f05bc3484af782e2156457b4b1383ce5ba257bc889252a21aa566c1711a050da61b497ad1a3926662b1855919c1226644c8b7d11323c845f74899a48a0c644cc8ba48b7f16fc9c347cf845e213a3e0d449047d154e0e1828b80fe1f3a027c28b2c56013a0c6c6bf18122bdc603962314b1013e14586fd009e063456687e6831b013c1458ccf162606342a98eb9291a1f0444c8c5c9d730a2c0c6804f21da14548f147c18aa61f04371948d2fe641a475c842f051e4cd23e0c5232a79154e37186bf17de302457b8c070ca60a3c2a991db062e17f43e08c0c999f0a2c02786fd24312c4e0c6828b18c2302c58b8b13162b58ac5cd4b13851e0c6419c97c10fae08b411787bf1a365f14b7d8d1895c7027c234462b863218aa566cf69130306cc34848998bfa2604631483182e211f4418484f87ae11f40b8922b0a850a2e14588991a3e213c48bc653163d213e58f86e3182634542af8f3f0faa31a4204c1c325690a2e44c804f05ce33f41458a8d0a42245c684847d182606340b88d1f021212cc58f840906be07dc696955b109e336a471c28f1f752266309818d291a15ce3038d18851715cc1458d150abe31a468f86e30d7e2c7c320c6532c090a2e09c857303a2013c145855f0ab2317c68081bb255a2634297911721910a2e2b9818d11322b340dd88e30c820a2c83481ef1249238e38388e3232641a2471c6e10d7e5dac965428b837604e44c686410ca62c54588828b1625226609c857318c2333c0dd8b17051e063495e86eb291a34622b9c5730aca15640278139031a22646848cdb0906117cc06854b28163d9c7ce80d10d6922660c68899159a318244cc57311c6013c173818d11324c4c0dd84f50dda470c95e887b050e21648d785650bee30045868cd7045e4e6442f48e3831a0a4c82685f6913306ec2b98559009e0b9c09c818d269651a46818c0b29e2117c82684830b2e2e6c2a5948d03561c2491146418dc61afc0dd884b259621ec18b91c30bf21f0467b45739f72238c0278c1325f20b9c67e8b1f031a190414984830a9615cca468ba30e122b8a320c04f18264be41738cfd163e04e40c68d0908fa1024696857310622e8c66d870908be4d5c44c8c4a8813013c1738cfd1a1211f46098c690dc6063435f904d277a19043848d2708122e8a571cae30e8d2266384874728160ca444c48e3809e0b9c7dc902527420632418c83111c54e8637186bf109621ec8e193138bf2523467b5025a74206327dcc04f05ce04e435f8d1f269633d4376939f031a2c5c32a8649262515ce2b982a718ca16841178fb9062a195c3e387bf0e920c5c81253a1924a4134834531399a6413468d52f982de05c43488d08a5bb5f243a251f1890246ea0c6c18d29ba1de2791c6c9095933468f88742999f347ca818d0c922f120c7cc94fb0a9517de2ac8565199d0b9638286210dbd06360c694c70ef107b60848904831b063417f8778831b013c0c685150a46147c97c93130bee1b8c35f81ed05ca) (ReplayFast.packedGroup 6 0x6dcb29904d182e2c9427a85652f1113d627a85091809076e2f28ce3031a076c2908ce30e1a0634123820d20ea3b0c93486ae8da3042c60a41dba77e288c0ed45e5831a1c4c17586d10a5a21c4671867b0cf2195c17e948d18060aa4386801f10da179417a486d8246056c4364871831a338c40bc70d2a96091a368c18d05d6338c99d955b07021b4467186790cae5234601870d238e0c6c23b964d10e11b46671859308ba1c340c6955b07020baca468c030e4a4f7c23b85eb2c9a16b4368955b1cdd1b468e088171a35185e30b86d11815080e5928203180e185461541db8e1a17ac0ed848526f9288e36c85af1de6288a568cc030c3a33ca438c613181521b605a84650b2d20fe20d8f45083d0bae30e861319ea139c67242478bde17b42d781dba3ba1ab20c6c24705d6063489985e71ba9063667182eb0cee300c32b82a9048e12040ed933b0e1a471c18b831b204a144c0c685e715a2137a0c6cce30cde0aa4240870d0dc2007c17d812b2d6e3c44085837b164a515c42f861d03190bae1238ce310e2145c15484810e1a523460182eb107e0b7c5db96b6907f4cec1238ce31cda20fc438851703b6300c9ef88830fba0aa42f784cd2ff20c5c3ce833a85d7338c1238e6d107e21b4240870d15ee350c26f82eb03a21e748654d438bc2132a57bc3ab09a921b6386943115ee0bdc09590ae907f43ac289935b277e0e12123c24703b6338c00f948d055220fc33d886d0416179c2ef89ed1a86049c17e8e89020a57526a1c7130a62137416f81d10f3a4322436cce30cae0aa4a468c030e26471c18b97f91f763ee241fcce32a96338ca468c03048e076c3898dd50a62525c0e8879d21b6436439c90c905b6433a3ced33b0c2618744368d0c848f0aa441f8ce3048e19bc386879d0bce177ca438ad109be122cb108d431c27117c6b0cfe92fa5350e154879d048e177c41f851b290e338c337948d03b62c947384ad1855213247b2479d855220fc67182470cde19e4a4681db26761c3400f91110f3a0bec56891af19d2502a568c51b0cae0c5c8e38ad10dc20fcc9bd95a51a8606ec9658e130c2635823cec83f0a36338c123866f291a076c09684cd2b8e1e74759d1af26d6502a3cec6e128ae4decad28b250f3920fe12382a919c620fc75982df210b179c26e4eb399c619e433d870d003e44e405a812d05f6035c2ca4e71ab4a1b843cece6f1ce1091e1548ce3048e146c38687131d6608343ce851b025a3b0c83ac45d2df13b0e00f80b508ca1ac49b585968f3b2edc3ce4eb3848e0aa438685ef099a0bec75990749ce31c5c9ef8ad11ce23b0a83ac01f20ea4d04934877f0b2d41d63578ce29d6744dc6714e6f8e261b8443d9075241a60548424bb78db2178426f4af78e1a17bca1884cd05ed091e386801f19c6523473781db2272164c22e8af7016a04b4644946308e6338caad870d1d6656942c9845d2272007c05a933b0b2a06dc0d78b25048e5e245688bb71d852bde671948d1cde02bc99242479a861ba4466822b2579076e27081db048e2bdc154902589021c342f184d495ef076c12384e110e339b400f8af727e6040c310887100652bde2408ef283b713843868ce32ab62bdc81285af22220e7c0ed82e912212bde671948d1cde338c270955b15ee19bc30e867b0cf24cec386801f227202d40969463222d470640b864719a52bde2708ce32ab639b48128af6a26f09d43575025a1d6409257bcce3291a39bc671861d09c2164c22e91392ab64cec386801f15ee083405a812d28c63acc88bc6bf09c21b842ca81b7147e2c944cc956495ef138457b949709c24cc2857c481003e59b43108ef3afaa12b2123c7130c3a091a41fc67b0cf2007c89c80b5025a322426e85e7107d300e30e8ef295ef338c270801f2cda17bc36c83a11912164c23280b515ee35f257acaf50c22300a826ca590c222972812c38526b53eee36c84d12b8d3ee62f194789f0b18d42584ec399de18446ce4ad195a218445474e7181f639c275cd1d30d4939de072817a9a03072c06b4ce38e261de266ec6551f753056081803298030a3c9594ba5a12a5c225b5c6d90bd92bde386827504ee3e12566c2b12e4126c610595c68d3b15ac370869c935b141c3748f89257a2204115922c8d3b5dec34e884a922f1c94490489781c61892400c0e305ed1a9685796648d3b1a9434e95b48f8f3b1c36f47ab9aba5fba3d4c48b23751e8e072810c8f3b14b4265952e8eb70c84b96856902e20c4444d41dd8042304c5d18d1f009e34d463481dd1a2a070c37183210d7e4c6481987c30ca219142b5856902de336c6968cfd1a121224bcf41dd8042347c48b804f1a6a31a460986e317460c8435f81dd09c22bdc68482650ac63ee46764265a3824b2a0eec0211a3e1de448b804f1a6a31a460986e3174626b44d886bf15ee0774684902519d907762b1857d0dc60c8437a8af721ba476cbfb8873112a06dc0dc81bf04c610e440a96312816593c83040dd890203720c1c51326b5037691e85130f4501562b1855f19c500863bc804f1132008402a80dd030607743ad826518be3234283878b14d109963098d0d038609923adc1dd09c21b8435f8c0b17de302498c9033273a15a43288c05180e300426b8373143507769ef913710f621e444187c51d721f74758817118ba4a6c680418380aa))) (q (ReplayFast.packedGroup 6 0x13d2245c01f12ce53b4025848b005e0d44788448b92ce53b402585a50e1a007cad582471d8e082c9df91af288648fc3378679251255b2174c18d01f2007c26f8127025a3acc280818d01f2137c093812d05d23acc24586ad0d6a091c2d393428917063407c801f08be122c280c01d0b523e3cb8c448b831a03e426f82e908be097c2a0835f024e3e2412385a72a664dec24585bd0a12140467a45bd8e4a1b849ef978910f634fc07d8e888a83007c0c6812b0b92173c2d48740891740442b186051a790ba638785a51806444424582e90dbd137e0c680f9003e137c2a086b50d5a40d498885bd27723ee67dc8efe8b7b1e1c2de5035a68e4d0a2a0c45f08ba4fdca0083a523ca150226fc70f18060e7c24584de980753b481a86b525122b444b3804b0e1e1694601801f048e3e448239442a06b1694283870f1806007c22f846527ee091c05a839f1ea93ee62d396869a8b13e42738d449def1b642d58a1c912f5b6c44b412982520472466c2fd0b963a9c4664ec3a1d21722744c8131096128469f411b8b56084408d4c238e56308a466c01f023a047c87445078e1a19ec10685ec866306ec0e18abe848f172499785ca81f30054163825f048e0cc47c485070c3a59cc303818b01f2343a198ce891d860cc437488cc9d871204aae4e898dd2138428b88cd8e2e187444096731092181c6878e8919ed141e28385092dad0cc630e860725a5091e0c68015048e413c81a411d8db60472171c01f0b9e172c1bf90e8848f0cc477b92d91d8600540c681d11f123ee4b6d824705ae0b8c46682c103f207ec7dd80ef0dbe169c31280832512118c8774fbb803e43a475585c8919b3bdc1988fb9031a005476192d91f12091c16d82df277212fc12f92d9268623341149106848f07440c6824705863eea123cf432062051c8644129803e1b4c8748129204a046cb52824726d14096b4a954a9f773b4c07193e89f730cc400a8f8903a23b0c77b92d92e921e027c4c6070c3a2a1a7a2c37923465f7208ec6d302393bde761818d003e3bdc0958ed31dff1d042d48f8e9def007c8fd8f8f0b953b4e00f8e8f8b9e0dd47474ec386621c4c0c6801f0a625c6c1bc94ef0b9239c62d586d086630bf41984cf58c0e339a198c01f031a33d41ba837d1d8e005419887130ee2149c7388ec3023e1d02761c01f1d8e39c40b480ff0e8139c600f85cb1d1e1b64369811f1f41047617b811d05e933d600a818d0b921b4c36d86d9003e39c4874811f19e93a262b597329ce30634737c1fb0b9d1dc600f971b06f253bc2e485ab02010cc60c683310a2e1dc2198c0152e16005400f818d06620dd41be8ec71ec65b12727c2732f6d116e231845b01690cc60c685cf002a5c2a12fc61d21e1047680b96c2802b063400f870d12ce53b42d2804b1c92393c7248713031a259ca768331002a4b64297804b0b4a1c34163824907064fdc908834d021a52f446193f50cae0b541748ed322ee45f47a1903120be097c1df811c802b012c2d2870d003e0054727d71b174b2e94ad5401580961694386801f2bc20e0c9fb8527069a52f49fa91f9002a0b540b443319c921c4c0c6896729da012c2d2870d003e0de41ba85271e6656ac763820b247e00ccb4093f51dfe03cc72781d10662436481f817f2149074e05080b103a5393e0c6896729da012c1ba801f0e1a169472495ab041600cc763871306f2149cb40923f1dfe0bf40b44e49831a373e00f8dce9ae716947c74d5382620bd24d6c70906521d1a3c3d3bf08be54a4a21456d8ce24d9214bc3d721ad03e67c488830fba22044248787038a5ccc18989ad0ade15b42b5822b051a0a5c07c9297029d33d617e8fa0831b06342b94ce38e565dac9264c178c0e5e8260ac031003a07f22b9c6130c3a15ca603d3e52f461a42601c679074217aa5d2c20b10f92bde15f82f695eb128c36f4ad18cde1ab2175c5b105d5288e24186de943b1b44258487d8d92452a438d7551135205e6b98d8a8c2f5bec6ae8a1c8c233b142494331a3fa3a8c55842478552007c08d82f7036a4bfc95c86ae8407123c24883f326ee15320edc01d1c9106363868ce30dc2007c0c682a903b6080c1238109120a3b147fc948d102e300cb7f8ad10cae19ec33794cd11360cc47b291d301821214021950f164a212c6a986111265091e0ed818d25b21c4c297820319c6523460182470cae097c56884830d22217c15785e59de6393a123cce303b60634389852f04061c3400f8247041a082c2f2861705d617aa30bc0a1087a0a6c35845e584161c3400f82eb08ee17aa175c6d90b5e1b442564203831a076c154887119c619dc33d870d0cf211dc10183311eca195c23982fd18061c4c29382eb26764f7c8e3917710f60c6c57a9293102612641d8861686630bf4154870d05e60bdc0da8330840706340ed82a910e2338c33c870d08ee0bac32b867718064cec12f8ad1238e0c5c1018f6508e64f7c43d881306362bd4826929301f6126a101c2a90e1a571c84a8ba505f65b6c77b855083b70aa43868ce3003e17940ed81090a425cdc48284b32ab6121c98e8eaa83b7338c0ed867b040621b68d784f5a44e502a101d33b19c65234601818d0bca076c33784f509c24f7c32b91c706360c5c43e82a904065b6cbfc8f65090e120c0bd42038dc21a441018c1689eb195c374955b0b2a) (q (ReplayFast.packedGroup 6 0x139c280860700aa1afc5ce85091a1e339c37784f9273d181637686ef177514061bc94ef0b9e040c280456180fe1582273c0230ae50ba636988c2825300543038b9c8047008c30e80150e2604a40ee94f905d2187409484f10d7e1b842738889252a181474491b30c32304219fc2a7109d0ba630c82e38aca3362094c61d00460054370801f05d252344b394ed29f25c6c1bf81f3161a07e436886c905c62efc4718ae3025212b466684e10cae22648e3833e95c70e8cbd587130d7e1b844998ae3273e222432b8c8d2ce23df2471c6bf15ca2df44718b90961b335c58686471635335e324865519ad34de8348b170c92346a67fc5650ab23532677d19f0e8d01e603c9348999753548ca8f408edb45dc1df8f42820304043b64ae38b4a572caa88ae3041d2efe05986792d1a083c358843d0bdd008e0118bbf0c3a18646754bbf8046187427880150c0a186435f86e117422c742b19135051e42ec3ea91db2cb633ec18b934f1a65158607d800289fb12343a044f189e234ac3248b1c89cf005427344f18c86193c58d44e78c322e82011c2e929da07cc4b3835f0e260054370802309ce13841718d77267e3ccc393955b1a7e13c458788e3199513c637084f128ca0f347738d3689cf0ba4011948d002a0b8c5df871711061f7400a861d18b233bc5c98633161d008e174948d002a1c4c17180231aee4cfc79984e109fa139caad85608047005417482e329da259c1af948d199a195c30e8899238e008a171d4ed03f2259c025801f0b4a1c2c17186df091a3aaa363c6c7093115865888cff0c921582666c6af24ba3332724c2a70f9d008e0118cfe999b1ab42c685ee8ac31c9427086e109ce2e542b08ccc99f30714b764561863a158413242e9802a0086389861d00410b8e00f818d8be20e7c76d401585c60ba400a8709031a007cb8d82a903f207ec36886c90dbe171c93c42e3831a0ba42e580150b9e0de436d86d905c61c2408193e9135a230c0bc80f505b61d1a63ac5c715e92fc6720859891871b648e4874288ef0dd42e44337865239e2174c2e9174a392400a8bf1066e00540c68e4929da0aa49fa801f1db23dd43848477118658847ba82a927ea007c98a89ad27ee118420f8b970b2d0cde1748ba51c92005419b8bf19f6647fc7af4a01ad02043219bc18d055200549fa85a505d23924507801f0e121c4c2e48527112e53b406082d301de0cdc16c8a00866f31d414e95a11d12074419b4a019d12451a466c20b05e5225e2d294bd069a56aa19bd14d066e450a174c01f031a0054384948d119a07e481281fb05523eec017889726ca392438995dd05d214b47c48bf1065240e489c8a010b8e5a0447490ca9403007c00a818d291a4d945f883170e1207e481281fb05523eec01788971f12392433e961b0ada1b8481a964d0d7e1504b398a011cfa191c67c4bf1831a0054384948d03f2409415482bd05e523360c6801f002a523446685cf26ca3924384871305d214b47c4904d065240e489c907524222fc409890cb83a23a8a83ac18d003e0054a4688cd0b9616ac81287091c924d9433e82a92c363acc22d81d1115e59cc83a89dca06b3acca118329206942be30e9672a14b12042d296b6a0eb181c198505f8e124b72724c18d003e41d46019075002a39245d2801f031a417c87685c90db216a41d29400a0eb413400a8e49031a007c2e785cb20ea04ac16d90e900924fa283ac5cb0db2173c9d19400a0bf171c7c7504da8460052823c619207f181c65d5035803e116c35a928908453ace193867f295116f61bb85bc9ce30de42e44c758c3a181234ec55f0d392c9e327864d164d03e663a8655160d005607c8ba501f200547388eb3031a3e162d2870d003e5c6c2e495ab041616f277bc6c902513ace0c6801f0902144c8758ba5095616941bb914a9ce339c407c8ba49d13186430e8d2b182208bc58e4e718c32063407c8dcf0b4a17241af870d0b9607e4154801f03f648fc30e899919d634cc95b8cfa802b03e400a8ba49b3f181c5ad4d3d8c32181c6fd84f91b3d33d62d48e70991302bc14fc09d053d046e36986db0db23e840718131015e06d408d4c0382563bfa236c09f016611b25d2c61d0e2622dc3038d24941f18648dc489785fa2b343a046058c32319a2dec5a506fe21f227ac5032bf5137e720859682530404b9b40f981f204a495f825f8d6a489c2cb412981f2117c0c6844702525c6c00f84df04be1c9427a835f1dee172227ac6e109e915063038cd48a13348c3248b188a035c6c00f85c90db21b4c7c244df88ba1194b8d801f0e1a259ca7685a50096141c05a8ba5091712042898c8885af0b5c9af42e9abba187427394d88253063426f904f031a04a4018801d09be022407c82e909164094280861d0c0e283c58c807f19a914060c681290b5217241af84df01f20ba4245825f0e4a1b84b4692c1088e13d630e860716323b9c66a4247857a5c62094c713031a03e4174848b09be007c12386db0da616ac2d3902509ea04a435a86af08ca11744b092ff0d320bcc05782fd039a2a6c2968897026104a60c680f905d2122c26f824709ea04a4908973f0b8e241493481308253063407c82e90916137c12385ab0b9e07ec15e812889eb16ac81285a70da61b6c17d84f52d321ad227ac27505365a3423292c089bf03e49df91af04ee) (ReplayFast.packedGroup 6 0x361a4b8c97116fe0c6c18e8b6ca4a31b4c8fc4f038c7e3c0c31c524d86c20d946af51ab86c60d946a0517ba35645ea922c523095948b637186e5153d48ae0de81bb195517062e08ca482231b6408886c8a4372b140e18a76a41b0ecc86351fb98322ea46a78f9718ed27064e08a68a3f35a8431c518f80be463a538c33114e1463e558918ea3db55ec80e51e38d0e1d228e8c3ef10bd4726394872b18612816394872b185d27a6700856b1b9522a645489d3140a138c4f451c79b4e2b746f6973518a147061f3863e94ab29546f285671b91466652a8dfe9d9b193c3298e14820f576476681070ace37421cfc39f0be140eeb8d8740a02b2a04547856915052766462811313b13ffe25497429f4f07dc58f4f5999b633b45468561163d3a6e03f95be817702ec48d44fd809647021e6d5212c0e13f21e1c3c307a60f1c1e68f58888b169c222449dac9a3a6c81d4245893a09127b7c23112360ecc7d380031ede06047ff47a9a76a1ea40195013900a52bc9f040ad81b602b27b7d0130766405251fca3f167213fc5224957805e0e1a08dc5a502350f0e4ab83c307963dba8bdcd3119b6113468a4b138cde5f4458996faa0bb19bc82e42338b56173210dca8b14f6113454140bb8466086c05d4ac38aca55f254bc46b00f12a4e54b8ac308962a4a8b5d1ff286a4f82339c67307e13c4e7898f0ca2ab56a4358511b9a9635b42b88d4e916f008c45b50e7a53a2d9a4c6caaf157215c456f48c7814a5112279c4f31319231646388c4952f11242278a969eb70dcc4b286d089e74b642794f19a2d63d0a373c6e70bae17648bd46e7a2421754895463d8c7a01cc37389b522225b8a78bc6e70c793c4e89083b922493c0e13e82388c7b18ec31e80751369255e8cc83d11eb5087e78989571e06087c87b4f13a2363c6487349a5809228024c8c5a3054e4ba24c2c049070d24c678983b71e2d23ae4d28985126223ac3f68990a2a745548a983b31e5d470e69586191a594706b208386a2db00bc00e810c94af119c52b9110916f22dc698505787460f02679d36124063dc2504ccf31412520468b4e05806e00d400148c7918e38120e3c0bf038d140636c86d50a013d068b683d107863cea459c8b320ae53947a044f389e614142758aae89e72b142798dba94af0264053846e945f295c51751bba86a555a8dccd7b022a2ed28b7d7990e8d3d0e7a1916e9c0b50746994db9845e2ce26d8c4491ad528be6dc8e050ae228ba52bcdb114ae28ba82bd057075a3cea37dc0b32521174e4e684750dca1bec15385d2a34745ec2ec912aa33f158c395901ca32b0d847734f439e860ecc8bb516d9e820f2c8b648c5918a34ba27ad49d09ea33aa8c8d81722ff0de4b7e950f0086020c05080cf07f2486a8bec9ad0e12402c759859a98db15942ac8c6ca2bb26b438487431f9e110c1f989d7229b00bc0bb51478ac615646c0498f935a3dd498a8461131e02d2310d40f0c42452a8a1c52f1f3136d62b18db49fef149c8934efd89125142436c70726ae52349a7851b261e3fdc77e886c9aef16946bb513786f207e40fd9278a2670c649524c79acb231e288bc521095a05b40b48487039204da772c7271dc9444623b87411d1d441e1bc8a1aa1e30ddc76d50ef8daa1d1a875c2052161436e10f9150a14749fc59b843f09bd414609a81ad0b2d3b96324980899eb4fbc03d8cf5302d3296a8d9051194933468518ee4976f1b4c5db46cb8e0e33422b9c5730d950326064953e8ddb1bb48bf50d98de646427b1c0291ec5045e2158116859f031c1674f79817e3de2677c6d719dd435e24580dca197117c21150bb86a25492851c707285134860278d2088ef16a423b50758dc25712336c6f30cd924a63938928a0db157cbab440f8aca103a7eac6d91fa93d8e00d8f62801706740054117833a045a3a9c5570ea50b3e21482cea0d30aa4b625035a06a5a6a826c655214540d6b4f947b0a062cca7fbc51b269e4c3c0da978485571b7415b82aa9f13217c1f980b127d61a42677c6dd19de152a7bec0b1180d3d7e23588ae9e4f1b7c94784a72e7d3a2653c865314cd39f6240923d21d6040c8dd44f58e2613d273cc51b26d916be2d796069b6b157c6c74c338ab230ca6b7c5591add367e36e82abac8e0aaa63dc48323da152a155c2ab0da20dec76d4c7998f631e2620d4130b2d2bce30c8d9e8d4f1a9c8ae446d88da2bca2fccc470bf231026ccc65b22f135de382923e9ac712143a04d3d9a7a1c5a69fc1092479335e018835708e133363038d62991b04ccbce8487095914fe23e85710a7d30fe01783f2961b05ac5868f26982f0a0480b820e977f1c144cf44f9979e13e45d94ba78e4e211a5c8c5630abe36325b5c5630abe364259bd34f278e49fa586c16d01c605aa579c43f0d29244e4898af281773fdcbe680bb20d92b8e9cf86c30dde1bacaed8ae3174d205e6da881695c755d45ea46058dd6181252aca550ad24ea2471c6130c0e30fa461c6130e26305a427c5ef2a56213a436c1b509b9213e2a486d516d519ee2b1855f175915060b895e2835310e40d445098cf617ba280d5f108e1139e59b8b350c923662094c55f0ac6362a011c023174a181c30e84e700462c3409485411632159435f86e110961f54b3995cf06323032273c02309ce1e1c9df867f10d9139e00a80230c3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3144aa78be91f2637b2575c0ff020a2bac7da815f21d2165c2e684132781471e662967515ba06ec8e344fb959e13ec9694ffd94ee51847fe53a38db63b6c1be85cc9f373e6c584500da77a1e92195d27f269e19fc19581af28151e9e012852b201a50dc0dd87a69dbf4e849d18edea8cb40340dd93a0a8c7267c2ca86d5264a06ac2a5546194ee03ec643545f97ca1a4aa2dc079009d47e63728c7e995330e46548319179d3dee2b28d649a771b4c36a94611ef530a669d8c288ce719cc8fc52018dc6480257ecafd1c314aaeac08c771956321c9558c68a8a317eca245265a4ca173403890e89fcf1b5436985cd0a9257847f347cf8f9e3122724cc491b8e378c5f08d651c922d729a5d34b0a961b54a2354499892378c9e68be0893f127c6d046bb964a357c7088c431bc247040b883d70d75240e65a8e1118862f644818b58a38347047085435a86a484c6e59449177949369268bd8a8932d04a748c268f9f371c6f18d650f9e2d72926ce11188653a45ac40d381a63c022d9cd5f18862f646fc8de116b201fc92643858db216cc1c284b09f1318fc31c8689241d27de7c494a110bd154e0e88552937f28c44a288fd137e1fb44fb44db89b62222a23d413276d50fe6e08acf25a613a46cd540fa87e1b8ca07543fa01a212c0dd959ea7434b2c9d0954e8ac3158453b543d967201fc6a05437976a35ec61092e71b2550d65da8da5167253a46104ffd992a3ff4643542b8b8a26ec2cf8e1aa8535f0c24e536d95ba2a6456a8aaf15722b1456d847d0ace196299dc1d116122e3c99d8c768aa7154c53b533b992a4be403f95989f372bc499d8b50851747ecac081d103760a2a739c72b263130fe14982030a5a1652101ce410406275c2a48c3f26ed04f61ae93bd26da1b4cbb6400380fe000c739813d1f35509e6ab8c1917524b9c6a54c6d96122e3c63b8c9517fe31b46508e491985507611883bf123515865848c770ac2321a2a9d581148a2a642a98ac4a73b0744ac0939ca7c74f8c9f254179c4235ac5f48dcd16ca33fc6f68e4918a1503e65a8ca527bd500e36a854a89f7366c27d8df8a7db1cac3938c4ca7c73df442f53df9bc2310ca088bd8a01b2b14806931894a714c45ba8ea29073299456e8a4514a629dc41c8adaa66b4cd465a4b37966e4d3c058930ea78704d40d693c2a7b305e40d593c2a7af04bc65553c998760c645e8539da73a2c229d4d3a91dbf15ec76f92ca9c7f07443718dc1194a2b3c71f8bd8a78f314456e8cc517d237349738e02a7534e8c9d0539598a22b749ca8cc4a74706ec80653a18e6a4b2c3ee94e115f60c64578539d98ee4be4145539996122bec5228af11f2e2d2299ad3351bf14e565f48f971bd932de3699395196e18ec13d8748a72b007400d86890d0e08e41f8863ea533123494c87469feb3fd43a3504b82f206cc3a3427ba43e09ec195803129b54036532831914a53b7e0dd8a449d2b19543278d6a87d70fac343863895273a548068edf027a412a10dca9304354df61bb86d0a6f743c4ade4fada51e3eb28f1d1e307e140e64d69038a6931274027533f80560e1cb944f7ba996152a1f7c03307de3dea78fc6711e3e4ef435986d32dc25db2928c67124a25db43698742a4a3487c9754f1fa77a3c7c92851d1a3a21b4272bc0ff1cad4c4e4d693249caf047c0b449b5936a395c36f803123f9395e4da8033294218e472b863e86e70dcca508194a5ab0b449894f8b8ac64b52365c51b0d952fdea1189ad26ca0c9c9ca8fce95d733bc2ca899f058a1b549bc854a8bf317e49a48717273e21ec5fb933f0bfe53dc5754df7a5c23e2c8d945ff9bee193c5a645f98bfe17e29b6c6712ede1ab4b7080311e3d4d2e9f5937927852bae575864f17ad2b8e3958ae2a67f192cabe933f15f253c457753498dd61bbc5ea86eb0dde182c5ef533f83864a4a5fbcbf70c9e194c6594bf7960e192c5814b358ca21cd24e1cb3513862fda96ec6e30dea212c49087bd25b94cee57d8a4525ce2d0299acacf17b2310c9738dc09f1708b40b78f8aa65f5324a6b531580fe38ba989c9b514454be69158a76a5d3157c56252dfad7a594c3ea86570f8a53fcbb84b7986360c745bc52dd8bae5d6296cc6572c5116ee27485ba986712a494e42178166085a5fac52d23ba12725e3c4cb0a592e0e2ac8b83194630cc18c8bc697072e0c18e832117e92e0e9618b82a5a72b3c6cd8de118865d0465a52b795ba15ec53b4ecd9d9a2d943258b58a30350d4be186aca13f282484f4f479d560b121d8c3b11e8e0efc8c043b187960ec47a4529da2da261294bc66f2df65b8435752938ca6192c5a7529182ea152a84fd03721a205fc84f520da6ce0ea226fc4df075143c61bf90f0a383310c1178b58822304442585199aa3e10828c7c32d231d3df67078f7d1455431609b81649b7336e460c4ee19dc24834862512d9b4e211c6e64ecb9b4e15546f64db998ee2ea459694e91ad132b66d28da10cca36aa61ecda51b7230825f9c5d70baa44b25e9c531115d2e062d98ecb23812cd661e8cad06322f4a591c09f01421a5a4b5c96b17020c845b78bf294ab1c94af649eb94aa4662032c9eb00c9249659a86510ca62c8a2a7c9250a9e334a937cd931b4e11346a0524d82e25dfa8d5cda70cb636aa69dd1ab249a366a59acb350caa34ea5bfc5630ab2) (q (ReplayFast.packedGroup 6 0x3ed43fb8307057a44442e584910da64a42183c939288e058c36a8597144a152421d846b0d26533a0aec15d060e0cfc437c5ff004607744378609197921bea168ca9051e21bc4c8842f03861b8c9ef49919bfa17f46fc486f8c1231222ffc6712ede1ab406a933325d516ce13d802317b650b4636958b0b6632a437185b50b0b1cd43ee840884f719c49de86d32eda09ec31c433f82ba01bc74a815d060e04f40118c6d067e2dfc708886f0bfa392219fc5ff00dd04f633893bf02790c1e0ae806f060e16140118bdb067e1dc47998dbb1942321c5c78cbd192a2ffc6558c6919861b944c84dbb99520a3c5ed82030dca21bc3248dbb085e1c566ec8bd10e2a37f26ddcc31184e30ec2b3928690df21bc626433f860e01bc0ae85850046562cadb8c6d2a8e32a41478fc7057a3fcc10982030cfe1b94437842f045e37645e88dbb067e355a7e3c02318da32a478b975303e626dc0118c6d051e19fc4379159045e1ebc41592951b7246ccb138bd125fa2ef278bc02318da32a41af8fc700463c5a7e3cc311832309c6268c3b207a304a78bc28f10de08bcbe08bd117462ea45de903d178921be4378be68b0b19c478f85a7012e5dc49f0834f23be1614b8386b30ee2489c11c92690a4e00b409b8166860f057403783071d2b556c0b1940a8b3721bc626430780de057478b8e95137e31b42cd8ca916fe0c1a5eec7cf136e15023e7cff32a8a084c2a0cca9051e080c33f8541054e21bca7493b10f9d15065d18ba9177a2f145f3836109ca1502437cde90e2a386a33fcc4916f630c460c8c4d040a0f5c03f911924f63f32183cc6d239256dc14782030dca55ec43a8735111e476c3da87cd10322f74a248db910de168ca1a807f23aa304c18382548b375cdc29086d50db23ab436482bd2ffa40342cd81f10cfe09fc3a24f17804619c49df8e958ce24f84bb8827b84f64baa733d1c91cce32d45848c770dc607dc66e82911989399eac58ecd239216cc37181c3274117feb9b85210daa5ff43f345f98e6617fc28185f882bb0574bde4ca995e22d7457d871516912d3e5a78ca92b9d31e630d967c815747246508c87192a2ffc6558c790dca02aa0aec2bd02b92f765ee8c4c996f081403f8fc68407361c5da8da10e2a30820aec06f04064ee40118bdb1ace562c0ae8cf50ff255ec79995f50b9d057610193b90046562c6b38bdb137e31b4a0b815d0ff21b94515c7350f9a180ca2447a7838638020aed75306fe172c36c86d321d212b4825815d01e9161613d91e284070a7410185cf07d73d8c10984be8407512cb9b406f80de0fac18282c5196e080c0e885851d8a04cc515802327da50b471f91430a5600943d34a2b8ce207bcaa98a2b2afe14ac0128e9494573b1478b4585858a080c0e885850a5600941498e668407080c7628a2b08be502c6209031a6ee500a515c29327c630fa101d4631db2152410191370a59080e1498203187e28ac22e85969fc7590c9f24e9583a23f8c8188187219101be038806f0132028c0e68305161521be36287cf0dee1be45de48319d2a2cb43268b648b6b2d446dd8c3b1bb238044188d5687d70c1416283eb03a216d4295802510de18f4733c02327da4a4c7cd86491cce1e9e3d390308c7b19c478f8ec524a2006c31e4f1f83f24942437c29d004a14ac4db830510dd16d62b9858583f207ec364858487d70c1416285b5005e30540bd96fd07d63ff478f8f438a5a556a78fd5530a5a2a6c84d43eb8b6a0c141628c150b522e041f589f329564d1a2dac5b51e3e3ff42b98023060a0b140fd852d15360e9caad955307063d0c7ac4ffd80461fe46b386e51ff93c7e2da8305058a26dc65b8573060a0b140fc81fb0e8245fc3649553095a3c7c2c89051026a49a46be505181ea05e493482449e3f1ad482892692b2132de1828bf5858a26dc9e645b5860a0b145fa85a70b6a07f402580432f7a432c78f4bf5a7860c1416293d921ea07f4762804b0086124c36f8cb708462fd40ee50f5860a0b149e193d924a227cc9a390f523be14b4457967ca7b307840fc976d2f794f0e18282c527861b6436985a70b6a12c49ebcec51e8d4f0e9eb8573060a0b140fd874124f21b241bc86df027a4f0c9ec971ca7af0c1416289b703c25db49e6c29d1af94eae08591f0a5234a443f34e159c2a2d648e08df9196a310c5ec81c327551e9e3d39460931f3ed49b2898f0d0245725eecbdd279a37a27fecb7f27da223c40c8ffd27da2dfc76f91c69f2f31345ee8adb1f2e37a28fdd1fb153142467ba870521214b9e63b942715314a4e6268adb1986372c5f392e71c0142464eb90911e5917fe94985fea72f070c767522188b61ac28f6c461083d46e62b18da485070a0c012888f23da208c5da8aa31af6364c9108d869c8b1b9472291b915451fe66108bb5190e2ce46d38c3d0ff14b866288b652a9e380cb5c8e20a5a7472414191eca49b156461843378e120cda90ec3f9288519f683a82ed120650b402785fb25a632f21fcc3f9281602cc33e93969c23472483a8cb51886382c6cd8bd9249a3844abd86f9054e4872969d1c90dc61cd43e69450825f472417688730e6a04bc4474db39f5a1732097c81510661f349699437025e4f5c6d9412fa86e36cc097817125c22f426d9cdb3139a3762a1bcd7b1b0e4aec6c952d39842309c4e68c3a9f27) (ReplayFast.packedGroup 6 0x32aa037c57300de0ae4097415da80e4642097c6db0b9503e65a0807f1a9501be0ae80f900de03dc174812f051607bc1f082ed20ea0a4c2ce890287c31fdc65a43c1851e10ba0f7c02303de550c30283c111862b8c47143c1924a0f0440b86511a890f0638b887b102620f41e0861316790f0632986551a8d0a2ebde80f982ba04bc17485b300de03dc07c828300460f841e083e51e66149c1d382c307da3ccc1f0802305da0e24147828a87db45dc87f83ed16ba2d041c88b1e87db1924147824b17ce31343d38ece87c3008c9f68cab171e32f464a8bff190e174c66143c1804656dc17680f707120a3c799828a8713008c9f68b390dca0f02145d3ed05161b9442391db177a0c64613428b9b2630845da8c3d272d0a0e0f783ec81f303e4145828314490cfe17687f90dca287a141c5a705050a2e07b80f905da20c41458cab192a2ffc64386e51fca2732145c0f92fbe0a2c70b90e3067d0a2e07c90e3092103e601185a701f20a0e1f4843329463c0a07cc6052a8603e4823829d05061cac72f83f912710a0e507939e81f318141f08e1701f20f8438b827b90f2220c3dd87dd0cfe4ad40e18b4e82bb04bc17485b300de042442f979d03a2057413d82831c7e4cd47cd8653051607bc161859d03ee4be4854428b9f360744bce80f72fbe4b9c2a9933b037601fc7db428380de16cc174812f10be057413d8109004607bca58427b85a2042c08190e9058633d42e68377052655520aed7bd053a0b44081810902ba008c9f68d67278e3e6c13d83e50e8233d213dc0f72fbe4e74ac09465052a39720aec2d123a207e49dc412f85d204bc141815d050604bc17485b300de03dc13d828b00463ccc1ae874d0c9219f21aec02317ce166c661428b8b4e19c41ae8f1f012e5db420985272e0e1acc11c9269244e25b47b6427b85d20a0c6bf812f00de09ec0118c6d05861f3a141c12f05d201bc0848283058633d4437428381ee5f7c13d802318da4e64adb828b0aa504bebde838905d201bc07b8283020a03fc4c889b50046359c09749b5b0162e044da8741278926461c482e900de03dc4c88831025f04bc05586e504052646037828301fe04141c480230b4e602c4da93c528fe3e2233ed2d3040602aa141c38905d201bc07b979d0a5600945d28f9b278e4724722864f05050e261c497bc8c7b0b0c67a438980de16cc1748103021203dc297967d1e8a295c45797df22d618f2174c57300de0ba433e82c301fe3b4a174c06f0cfa03fc08481050712264417482c324ca3f9c79349918046469c9f695b718da080c3728a2b282e551c5ee474d99522c2233fcb0715f22d6cbe28aee8cfb01bc33e82c319ea4ee433f852d28c519fe7a18ffc8cfb16cc03780f72fbe0e2433e867f187e03a4a31810b05863ffc932467f804647ec63693992a8e3e5c147899113925b4c3a6822f0cfd1d367e8874d228926468ab8fd70e9b0f5c0aa467dafbe03dc9a5863d853a008c9f695b723f631b4a0b939905323f5c72e81550aae3b7a1c4c38900dd16ce15f806e82bb17fc33e413d83ee04f4a15415580fe353a09ec5fd0e9901be037815d058a04f40aa85b320ea5ef431e802305da240c3fb859d80464fb4a16859d078119f6011867c8b673b14bde85b310de120c9f2854908261ad495f9269244e43122d9cfe30b65055609e815d058a01bc0fc81fb13222c9c78f852702d205549c18bf5242e152a5facf330a4e26dc0118dbb224e2e3c1028cbc964f26440ae82c503f607e409e806f0ee25bf4593955510be008c4df8f1724f12c9e2d3976d127e08e22a0cc5117d2369c15386e525c10cfe14e829909220cfc3018dc709c63682248c29d2a8612421fcc2991cbd0f863038b26827b0574162806f07c23b1460a97bd0a82117c09e8c412062165a09ec45f027a556c1fc85211ac115060ae82c507c25ef460a8541052655549e0454180de057416283e12f7a26dc09e80232a8e31b488b854087c30574162806f03f207ec4c88c0f08be402ca218c79196e3b642cb83e117ea152a65bd25107f131e622f834f21964bc42cb4c0f981e3ed476c82930a9615249d69555005e4ddc0b24c0fa22e26dc78f80232a8e31b42a0cb7f0a812fd60e592bf1f3926465fa815d82ba15ca3fbc5fd197916761478991085e17f462443c195e22bec5848c0f16a10c1e06a846882bb1fdc037815d060e31e43b881ef0a4e3ccc15e8cb71c223ccc29383e5074e008c176816707824e0c31243c187aa105420b83c10b9a304c6968b1f19da1674324822f0dca42da708c1672706153265bd1ef244e085410f4c7980de057418387f71c223ccc037815d060e1fdc7088527057a3fcc109821f24d23a8493d966b0c490fb633885a72ee24f8463c83ed196d3846b7e82bd2772555442f4cb7813e11a4b834c79a41e3fcc11c47f78fee5ef249cc28f15f11fde037815d060e1fdc01189390ee228963fc82ed0dca287c0118cbd0c06331250fc02327da359c9d08f3503864f24ba24939853a24e4011958127da359c3fc92ab0dca31e479a93a09273120c7cc93e50d22058ca37824504265edc0168fc2892320c41a08da72a9e314470186e51ce50d064188299067e070c510834124de11343ea86e51e7e306219fcb5117a237f465b8d56860f0c1c19f857308be0ba450f433f8b2e058c2c94307af7a))) (q (ReplayFast.packedGroup 6 0xfe22cec06f0e120aa49478245135a1b7c2ce85b724464c742a5921d07f116760378709097e4ef414e424580de0aa438486df27ea16acace862700de0aa438486df0b3a12b42d393f50cfe171c0fd8f05093a22dc75982450536033406a84230bf109160e886b505f2091233fc06f05524fd4384859d0c4e12b433e8eb303a24d5cb0d84bf05360354457801513ba31a454681c51a2919f60128651853a087a313c59d0bed1816b4a85ffad861d122fcc0231eb117de989806e8b3b01bc15487090dbe16ac9fa959d0a5e01bc15487090dbe169c2ce915d0ba70574296459d80de0aa438486df0b3a171c2dfc4b10a5916761fc859d0b675bac25f459d80de1c2415493570b9e1b7c2d485a7243a51bc75989ad02f202d423286b526d602ea2cdc0a70d2515062a0806f0e121e922a0cd5d00de1c2415485410db2166c0f0920f243e02bc954459b8bfe35741fc45858db21734251852c8a831c24bd897b30d1252a227cc04f093a4d741e1804e89b7119ca2d440996c62c245b287272e890fe614e84be87eb2d8c5a08ba716710f96ae88cc507835744204425384a658dcae7435d8dca49bc731434b81fe0414019432bafb201e2185cc7719860f5c650427b83c64dba101c6890d0e02d20f7c34b25050556be28af0825f0f5c6d2406f80de1c1c09787470fce06cc2a2412f84f652341e0806f02aa1e2c13d886d0e0e008c10186e5025e562c5ed835d0e9a192418581ef171e070c1478ce283df1b94ac582a703de08bc324958b09b65c4c494430b8c921b942c28bfe83df195c4f7874482ab01bc956827b291a0c2c13d806f0e0e0f04011820302aa0cac0e8812f07ca008c5bf8305209640340f743e5860a2ffc53283e5038603ec1098f6d201d05561e0806f04f643b41fa8023060a1c1c93f934f261e5e6c04e83f90046412c806808706ba1d341179145211a3f448a4853b02a90fe660c8c4916f630c4626820507ae448a1e0c27b232601ba185c27b00de206c13d948d06150c365ff931918750c2e03784810e0e5ddc13d904b05ce0c140e8900d2326008c1e0812f07ca07be0e881ef20e242e4726817106160c346f4890916910f965ff8c4916f6070c875433f9bc62b546d093e71bf909ee19f806f04f60f94011870724fe482c825829d10ee0f8219fc77907f20cfc30d8c6888130a44584433f87f2102413d806f0532150427c833f0b4a4fbca0282bb122113e6037934f05ce482c18b8b7f1ace13e22a0c29907f2102403787070a820a6419f829d2b025cc49f684810f82119c8bd91411cc6212c39a888f10ce1f34401861b0d5236e46968b1f1a2a189c8264541ae6201bc9a782e7062e469c27cd3ed23b61b943fc440984f60f9403743f984f601bc01183e58d0249fa1e0c5e92b150d06326864b18dd09ee0378b3707ca09ec1a0954f1c3a2fa46288cc51e6a4eea1a0c27b07f20f9413d806f068218b4ac583c108120f9413d806f068218b43a682912392562c1e0878b0a82503a1a0c27b06820fe63018cbc86830f9413d806f078256041fc829d0e0e102424492432eee13841a09553097d102609782032392070c37293a087f30f9413d806f0bd21504733812e878320c4327862d0e9909ee1f2806f0dc218641fc862d140a09ec1e088731afe15042b9427b87ca1864204903f04f62f7c57784f9179e1bac2a9c28f2a6d09ee377827b1a79102630c806f07f218b450283e50a8217e40ee43f987ca18643708d5507f20f043eb88730e5630e457c840917f90f0637087bf0c0e19fc6fd8c47078232ea1fcc61907f115062d3980b26f64d1a1fccaf30caa33321f2c06f24fe5e6c14e8e7907130c146be42e98aca15646a742c985da366c6e08acf01f6211a08ac6db23e501be037948d022a01bc16483e505d215046b393ed05da0e243fc833f05221b945c78bff192a330c6558735054e08bc23a84e30f721f3418a8255030a467a1f2c70500461a043d580230b5a16fa164c11500de1c1439782c91f6a31048488f2d0fce06cc2a5854d08261de436c8ed90b990b2614e872f00461c143d2904b05920f820b3d3ed052215ec0b343e196ca31447108cc51bda08bc0b8828f21150b2601187f90dca2dfc6b393ed05922c24578891915f50b2601187f90dca2dfc6b393ed053a0a440b3913510ea222430d87d50f6a4a548e18ba318260b248ac416797fe330c1f28ca0822b0454a46806e822b045417483e100de1c1414e816709060b441fc810927ca12447fc93e31b3e563c25f941b1eca1d12248c2d10b4a43c451143f9853a0c140e893c71f3620e4148922b2179059e08a82e907c2359c9f6958b02ce38543718889252a183c7c941679ace059c14e93ed0ee231b4a0b83ed8532562c233917b1cc6222430d882b1826342468a92bb19f9059eac5829d1ace4fb418281d1278e3e6c1488e5d217a4ea497c41158ef201bca45806f0e0a31ec7ba82e907c21a3408a85210ee20424bfe901b02ce072c4df80b4822b0f84174806f0e0a1e9463d829d060a45bc1f681150c362e8a08ac3ed1072359c9f6811507f20c6414c8e5d23b6186ca7c85f687f32c24661829111f10fb6a0b939501ee057208acc2718a22ffc92681151c863b7a1f2c22f02e2422a1f0c02305d31cbc03742038406321a097c12f18750a2e0e187c283df070c97c412f8e2a) (q (ReplayFast.packedGroup 6 0x25c0b3853124fe117c338940b172e312a0b3c0970a6201bc012815d012e3acc151816708ca097a0b3d0e5002e5c620aed7bd02ce0574037802503b63bf49768c0283b70574085c06f004a007c0854167af7a057403781670049042e1548eff02163e3a0b3c70905520af417982f7064e04ac26787431dfe169c2cd415daf7a009404b85cb0b4e428c0ae8b750ca1057601290a30a61042e3849353025605e419482fa812f009424085e900de0aa4a448709012e0a8c0bc93530216057460a919304f5057687682e700de501477f80992dd611a435a410b80de1204154948927d24fcca118cd105b65002079cf830d5d025e012848100de0aa4a4483f903ca025c0fe837b2c89025e012848100de0aa4a44807b8b8e12c2012c0f3058601bc0128eb301e601ec7b68167042219dc9b2407b80de009407982a9020601ec67a82bf1f62508c1948f29291a01bc154870902160dcc15f8eb31f42084425284a70052116c9ab871480f70094a4680f300de0aa43848025277a27dc73b8eb3012e084492a84a5094e08cc9899423062e01ea04bc06f05521c240798103057e599203dcbdb164a008cac086bb0b6a1b8c0e89319061a2c2497c8ca103ee05c4835402581e60b0c037870901e601ec0ed8097048a0aa411f80f702ba009401182ec804b00942958b55053a008c9f683f5059244b40fb83c121ed057603d806f02ba1c24296899e82bb03cc03789ad27d6025c154870900f6076c11f824516aa059c169916d23fa3d94b06831702b908fe8b685ad1ae24f4a0aed075053a008c5bf815c812f01bc15481db012e3574bf780f300f608fa122c5a5134a173204bc06f03b603cc03d8f6d0e120aa404b97ef047f45b48ae91fd27ea19f204bc239243e025a0edc06f01e601ec7b6959d02cf01bc0798709055226b44858af6812f025c17d415d87c2059c2044097815e242a03dc0f3021601bc38482a9048a057403d8097047e0b4436c81db05823ae20edc06f0e120aa4079809703b6057411f82e50f4a091416884a70db240acb9486d085cb1cbc04b42d180de0aa4255958f1eb508fe03782a901e6025c0ed807b02ba1c2411f86d90e5e1e94168820b20560b0435242d185a21b4211fc09700f6057403780f30216040c38482a90dbe563c17285ad047e0b4204bd7bd00f701bc0ae81d1048a03cc08182a900f60d6c0ed93f50906129c04b84f905821d0405181310f02230445688d511921fb445a44f981e6040c03782a9048a01ec1ad93f5094e538a03dd7dd283e01ec6b1435b81e6042c081806f0e120aa41ad92d513ed0d6e079810300de1c24154835b0dbe121427c82c10e82231c35244f981e601bc154870906b61b7c85d85cc86b703cc085810306b505763bc80f3020601bc154815d03b609142fa93f52176538c249c01f0e810576079824500de26b408181310bea124c0ae90bb090a13e20aec15d00dd124e079806f0e12091415481030bea042c24986d92176121404b905f0b9e0b0443486a4812f602c3a08096892701bc38482a90dbe0d6e00f90e885a30b44038859c848b01bc15480f3094a09149fa8778848b03cc081806f135a04c4252815d8e120aa415f8fa081e703cca4685d30ae503ce3bc824506b619fc34394ed0ac219fc3438541048a1b641ad97ed02ba01bca7681fb16ea07442c287090552124c07980ef14a6189404182f901423dc45e980151519124e2a082450db20d6c33f97ed02ba124a2b0c9651db1124e88883ed804e00ac249435b86b652343bc835b291a17e4344802503a20d6c2c2824529da554c1f68ed900e218921f6c54106b65fbc5ed85f90d120a74a7695531652008c8e383ed0ac11a261228ead0112120c243817b0bf207442c284f30c4917e6037824506b6161436c85f5291a17e43448a9b2aa601bc14e85850bea1c248258707238e0f048148fdb030a424a383c54106b65fbc011468980de1c2415486888bf30d6ca468f750b0a091424284870bf21d0404c8fee8bf353b41adc573048a0d6c2fc801f1db10d6e12286d900de1c24154870706b63acc3449445057a1a921adc541048a0d6c38386870b0a2ca414e802503a2008c9b680ab2ba206ec860470780de091438482a9090e3ab4a2581f91f751a266d992110b991a1e2c285f68c233054308467faf7a174e2e9824486b70d6c99445f9a89609122e9c06f0e121b644d688e90cfe172a2c2c06f0b0a1c2412286871eea0aa47b885f88b0b1a1c2a086890ba609142c286871eea52342a0868900de457429684850946121c81d83a301322a5c47546898d025dc2343c573048a161403787090db226b4474867f83f20af433f4203b016080a33fc6d905521a9499382108b3b0a7400a95810d76183c1f04585848a16742c2852c8cfb457433f45859eea161424283a30bf322343bc459d848a16142b9424580de09142ce86870552563c2fc81fd00960af438345f980de0aa4343958f0b3a12b42fc8689291a19f22fcc06f055216dc2fc471780de1c2492a96950bf11c1e1548ec51f621c1c79494228e2b415c027470785521c2415e8ad926911a262ce85f68d0f09142b9459d8b3a14b233fc015238e183ca1f46278096474a2fcc06f27d20b64a54459d8a5e09140378709055212c4b1e93e90b3a0b6492a94a90b6f3d94b4a459d8b3a3dd49c685ef0cee) (ReplayFast.packedGroup 6 0x1bb61b093fa8d97148477b86c906ee12aa363cb6519ba35aa35dcf6f15151a9638189e48d3b195c345c5a729891a265b988a08d0f34842b48d028d0b0dd41be8ec68cff1c0c1bf84a306ee1f1a127c945004a28e44be981d0636093c47e467d88be312a33bc1032755158638685608ce319d4356466d863615a426781712615185e38686168a83495c38194c70a8119662af85631665194615487030e3e14a43288103137a4954b3246518ca25b0c40096648ca30bd4179890f121518968cc846688b30ac4b934385a4461a4212fc25f0d224fac0bb80190709041e08384670b3a13cc29791a487c702841f1845901891846395872714c1181636c86dd0d4917feb6d86908b6b1b8c32585b48bf346bc1c080788bef1c9461145f38e4a5c322f4c87122f116d637b865d0b69174e27b86f1072215ac91245b7a3fe260c21045b58ad629522ced17b1c0636c4698459b9a960e446b2458593d2388a2b6c10d27d11586ab380e32cc9059e0b397d08a830aa401380a3303a354a295c017267d13ee05780b10d3113e604b857289b70fa44c343e787ce00ca267c17117c512963ee863289234b64a5f44858ab2157c6eb446fa38a1eec336424fadd6093a010c01500410a0e03f9474837f08b4aff41b98dc21c9486e831d23b606e40df82831116098c21c908e88c711f432c4445b016111222dc4b50dd91026242894a87eb5cf401242658e4a09921f6c6f30d390f86326927c878347644b343738de641121aec70d24b506a613781a886b7067c6f3433f81661a1219bc6f320fd0ca624089da864f4534a9943179c9e0bea186c47d0ea50b9e77c83b321f90b960958fa085b7195cbb242d38caa3532119c81304650b4605992588593082c17d42a38db24a2a12fc48304be288a08ec11d0b950a0e37086e9124109ee338977084bf4dfc2a5424592d622641c88912839707240e58674826f05b40b481ad026d08fe1f494c519be2c8c21f80c484671b1c42541f1841640acab3968f02464f72010c10b004107ae2778b6083a75c3c87c4167a3fe41720aecebd0452087478d413d834e17ca085d3b9004502ae33785ad0d5e24fcaa48ad0812f16b4589406f851e44fa012c097291a009403780ab012e43b40938dd505fa1e2c75982a9066e1c24834944f291e3e840f584892eda51dc80b810b08c620fa085c06f004a0bf404b80ab0f16375483482a9024e1c247d08029289e07acbb684890d96405c6bf8bdb00461aec592907510ea215409e85fd16b902ae04b948d0ae601bc1548097015607e40fd8709004a0bf47599445159a3eea082d40b13ad02ae04b806f004a3acc055815d00de241407f81091d4e0bf438482a905ee055c0858283294a041487481f1247d042e0378709055236cc8748105add622a410f40ab804a01bc4828109012e3acc17e80ab042208fc5758ff2815701bc01282fd055224140848ea7012e1c2417b815722fa5c6204bc0250466025c0378dd5024e02ac10582fd0552042c12281fd020a012c718816503a651f40b3804e848b01bc1548233004a025c6ea810b05fa049c055820b0b5e24141a587c902d601bc15485af1baa082c482834b013203fc7539203024e02ac0b9804f08de059e6a18078821701bc1548233004a025c6ea8d5d2fde049c05582fd0f164fd4a76847309123f545ed8d7f11ee1f24bcb816509c203dc80e89d312aa273c4e389890dc24dc2055d27f0a36421204bc24500de009417e87090216025c8e98105009602ac0b493491e52291c3a24097848a042c03782330416025c15481fb003e35da055c23300de1c240128245012e02ac4c78526815704247fc849127c9025e12282c3048a042c119806f004a1c2415493651eca177c2f386812c42059c308810b046601bc1548025048a4d947b2870905fa177c2f386812c42059c1f68bdb08e61a2c1068d5d053a0cdc0bc85c9012e0d7c08f8e57259205942708317036e429c9798d01189635fc594945d002a02ac1f083c118420d748444167890e12140b391d30086012c21084b30a42136a0b3c7410b921dc463a8166812f169404b85c8848b0094119806f120a042417e82a91d4e03fc3bc87090b4a36cc2e6872f26be263ca528965205635da119c2332f7908fe48281090e1208fc79487452d2a3dac92a423f85fa0aa49648fa11ed65b0a119c10b00de1c24119886903f25a543a5423380de009408589051d4e03fc2e581eb21d202941084167814e02647af88ea821701bc012829d05fa35f204bc5c71f59009604b948d0ef201bc04b8dcf0049025e01280970216077c43496952721042e085857282bb405c108410b80de042c04b870902ba3db4302415da8961c5a085c097004a01bc38482a9291212040f585b70bfd025e04b82c3012e0afc50a4097812e01bc0128709055205740b3823f2002042c83a8c150bee091413d825f062e008ca1684fb17b608ca12fc7092d1e4a6417d4245a326009211fc15d02ce00940858c1500de1c24154927f0ce209ec26482bd05ed042e012806f2002042c0b3c1670ae508ce18685fd067d07962c886b482cf01bc0ae809702ce4c4c0f28b750ada01bc01292ad21da3acc1198c4b08c60a6c10f4233a55e087a0f2c06f004a059c98981d105464ab40bc80970b9e51bc0edcb750c49059e012806f255a05748768eb30546)))) (q (q (ReplayFast.packedGroup 6 0x1afc18280550dfe059c69b815d14fa28f453485632875057615f804f11320cb42a78529060a015437f815d0b223adc2329595053613a4549415d8a9e14a40ae86b48b830f0c75b849c84a70a3c129454f860a4c0402a421b80be2ac410d918c89d3089c1158efa866742fc82c81411e610aae36f8cd72b5508c68aa85f8843b1afc5348c6118ce316462d864b0b75015600f82bd00a907a686990d507663bb209dc1d1009e22640f48a09065a2004b679067206e04ec86841e9809e226419684e882270f441db8f4880ab0ccc02a83050226153c3a18719043a0afc0f492d70946170415584132f861dbc2a482308edf5ddc318813484635ddc11880f502f218c693484be84633dcc11845c1a5ae5f0c7f6961502ee08c60e8941c83d30afc10e83050e861c64270854f066601540f4811327ca08c415597f10fee1e1a12fc6ab2aad08c6be196150fce170210ec3050e861c642a7833300aa07a408987cf230201e4251977704620aac35a86ad257e1b7c14d97b3255e5724318821c8463460403c946f1fda08c42a48f7d0ede097a118c1d102f608c23e7c2b718663c1403c474386660afc25983052b6612b22e1c6fd0fcd153e1998305057e1d6226fc2bf09650cce15f8055060a07a408984df03a22a7429491810a9e170c1f58133066622bc209871b29ba1b542a4918e8b8714a43e7454f8226015426f852907021f3a26fc055060a07a4089854f0e324604bf882430702137c2e087430d5612fa2e0c32d0762244c2fd8a7889bf137c03c454f80aa07a4089814b0a9e117c457454f82960e0424e414b87525f0c5f8413f827e2aca0a2c6bf150a4e9c5414055857e0154089804f03d205141c083eb0266052c2948243a35e117c0aed3630b2d052e19688992cc6556c0e88a9d066646248328a7f097a118a0a2c113009e0afc02a83052b661d6425687192eee12fc934815d1412301cbb08242827f05140a5813f1d6913a60e8909e80ab07a4089804f00aa0c1415f8899065a170429497f1097e13a49df9359219513a60278899065a12fc9b189dd24d204d4808854f107213a40dd91cb1d691706027875927ca074450485c089d3088c11490e080ab044c0f482bf09660154aad97f109d10156027832d1132074454e80552202460c8678ca50b8607dc41c81bb15fd13a67d490110a9e13a42ca4839809e226435f8a85151e292c5438a6925ba2962274c6bf1ece489c41c821f161e2c442748a3c907306dc7b39227043e559453541e9822620e40f443eb8032255a112c6fd282507a60f483eb057a044c18282bf0eb20744027832d053a12fc10a8213013e02bc00d802d010605dc11241e9857a07a241cc61b0c1218547044225809e226445241e98226089415f83050e3220e442a83f903d23c1419683b10c12244a42ac7f907f120e60278899065a0fe410a8213013e02bc7b3801b005a05dc40bc08311491e1e3c3832d2dfe3c141d880791d12017c53c89c31706111c371950c8f0f0cb40e88a09113217063c391030b8246123c6d4850fcd089608982bf057a12cc1828225153a0c14a6e878d0f9f50a41e142258966537438d86d5241a0a7424e8fa9044a0da444c878d14d629b41328999232e40423c6c32d113244041148f4e8f0f42b41148eee82270c1408987cf0f1a20e438c82bf10aa0af429497f12772172c40b87870db24b5c595859124223dcc05d48558a3e43c41bb837f06f2128c63a86df277243a440b95552c2a04d441ed37501e920e618282bd279d118e51e8a8f149657cc53441138f9e044c1828719053a118c1f5c2bd07d5118e87884a318ea5ddc25f4113857a4ee415e83050f1a1f3c15f811307d70a741f541138226598c1bc8f990eb2119c45788c514123ddc2319041029646a240dc09f2679205e35693430d690896089832d118a22648ad9105044a3d4a231ca89150e29fc5408a8b08c629ea400ca81066205c452c478d860a1fe43c694dc86673a8c5358c9703760cca3fcd09d2f3648ba3c6c3050f1a555c89e89488fef555c89e84be8f1b1e343e7c2bd0b9d1e3618286fd1fea46ec3e785292b6643c41bf84a90dbe31d42d585a721d21e3407a816f03a2087419889dd0fdb06f40dd8c5e8663292c5418a690516296210ec21d03a227743048a70843b0744030893113ba182410e8331160a3bd2383d2690fcd08c648d8707077208c23e7c3050dfa31023e4c0b5259e06bc4cb47c78e061c7a3ddcfe11cf60ecc7ef47aba05e3a5c1d9902c85cf0b9c87d47a7887e1a5a302c6d50c090e1689084352251090e241838480df5bac039897d1472251447e8243063601ba121c243146109ae537826b15790b963d3804703f20b947c747a785520b140fc81fb05ca27b23d2c70d0e391d4e14792408ddb1d1c58f433da9661d4c19e8dd11a6a1bb46b6433d8dca52cc19e8cdb0e8e31a219ec6e52966223c40c87a5051e1b9443a87b504b21cd43ee8cdd1a963064423831b030e0cf23d2cc77242632523a9cb41163e1bb4596474d9b5652cc6438d412d562ce4a1e828f19ba38e4b6a8e328e8f0a3c66e4673927e483c3394651a9e61a94328870305520b140fc81fb24f231d438f47459c322bf49538c428e2f3dbc63042a38da60a8a38ad45f2aad1c1e7e090791f823eac80142e58db216a43878ec705ca00ca22cc70f08b1) (q (ReplayFast.packedGroup 6 0x34cc63385e517420c742ff9151051e2c722f2cc67027217fc1808d33163a0a741478c110bca344c0e290bd2dea59ea338c6f505965a0c432462b8b4a1bfcad589fd01660a041d194248bff0c0469982ff17421bd4633831d090e1c041818a8b0e3641f4a7a84e119d6344c0e2855b134215a468384890bfe5ddc3158edd0b4e2314962462ba77227622ffc5a51dba53b2180cc1106022e843158b1c86030c042ff8a8a8c57319c14797c1269a08bc6928d2b0c231a04aab43018602531a2ffc5e51a2606f409c82ff18ce074458e829d219917e6bb38f7e8bcb17e42f28cea8bf30cd469991bf15160bfc63394590836519c0dd90048bcb0bfc3524421802a347a20dcc5b084233dc588828f08362e549a68c048bbf0bfc243454fa98e0092280c6490c5513a637f84dbac560fca243c30300a9108620d84210dfe0fca210ccfd004616b430c8b1319f5106eb15801519f90fde8af942487e7243402a871c87e31b5448e43ef8ea60fba164c6dd0daa0b221f7ccb305222c0a198c28f168d040669a8c690636304a074c075020252e407483f707e20284058867081d3040435a94b900ea10842a3848701d2259c2d2804b22964974b7283f30886213a074c0e92972413cb4683f282eb381403140e9890e513421083890836040403a86ad257e110ca2b86990b924c4495f94332afe05bc0fc83ef01d205d407580b5057a034417881652092332c19844c18ad627ea243c1010b96515c35643178da61b6c18b971688435e1c2e580751db2152a1c4c1010d5a515c22185c9295651fc3568443257e1ad42cb80d11f3a1a42080c075087611542d39347277252ac1a7810108ca092449f8691233605d43a042e1a8661aba080c455268e4ee4025834f087652ac2d380750492206c92584830d2203c408081df2316179407280eb13fa19fc7c882e102ca14ba080c455277210ec9a394ab0b4e0924080869103f2462c0758420820311549a3834f0876169c9dc94ab0492120c34880f124121e6c23480d50836040438883890e3235f21c4c1f90bc9040622a93b903f204020f1cf3904464472080c4550b4e4d1c9dc843b29560924241869101e21c041a7846901aa01d4080838881e31b7c0f180f123151156a998b2b24a510d615e87228847108c11582232229108e79882211e1d108615e82f088374baca5c83f308861d221d8c0cb2a8108966938d350cca34b210dc4cd026505e6012821b298e0c0c1c98025298e0c0c397948d29da015430886fd0e36138483e804f245a05e210dd48d29da009410d82250761086e37e821b1ed10ec6027829d1526185430d875319650e4ea7a8054871f0bfc9f4437b836a242a19fd4af26ba1ab2199c3c326ba12720f0c1e1047250cc49e96d085f308bc8ac93af2c490aae36681bf0d810a7e994833f241d09d67258f4b1c6509ae23a86f10ab615ac27191790bd24a8c44d889d1142204c4108849139a13042c4803f110a0e4cae94231948a08bc5324229880647ac103421d8772458a10dc1b50fcd083e21383fd112507661d6845482cf02c49c6415d8fbe0e3a0a4c77b0fca12f421a8a192a2505160a2815d1475050e7518c9702863d840a48ea88287325c0a18e9082bb0a641478a42828b0a441478a748153418c054413ba82a09d414f413589d23cc411490f280ab0af402a4115856a1bfc76e82ab0a0227f40598f7080ab0154a76815d060a153c15f805505661bfc0b384a3022a3dc41d5968d097d04560b384a30dfe1b7c2d685b10eb204ec0a2829d022a12fc2ef9556822b16b408a81351656152209ac13500c905e630a826a826b186c30a8dbe822b0764233948506f6259409a817902290766032861b145d051637f86df0b6216b409d87592b2a083c0e889dd0c2a329209dc75903a204ec0278d370bfe0cb444c81d9053a13a4549814514d1076644c81d12b2a083c2f784bf13ba195c7e99339194e27546048c5f1506524ca2041678eb2074437f93e5096204ec66b848702f608748ff8f711d6e56a405980a10162106c356955703b2021c0b3821a843b11c403c801b05f23dba0aec2b302b9059e030891a82bb0c1402a82bf0a9e08740ae85290dfe08c47b1838107d64a3c9968045130611c436f85ad02ce165c5958f73283908c615f830500aa153c10e815d0a521bfc199823108460ec409a8ff52c2202bc05894a727010ec629486ff0666108c10e8231053a0ec439787e71e5a4edca458be5013a06cc21084bf2836006c041861b0d75108603c829d152610842a6841509b6185438b44db8c2a1d4a210c079053a588421082f90036083c25f44239d6e165a118c529291a0ec47b893611d6e5a3411843b1865a0ec430a8a78866739042c88f7100f1087637f85cf112e3d8c107828101664e34a12415d85660afc0278899065a153c294830500aa1bfc0ae928f1ec60e041f5932d008a260c23886df0b5a059c2cb8b2b1ee622920b3c3eb1c8216449bb8e751fd1057615f804f11320cb40ae96cf026604d400c809d035a205a0aecfa90d7e0c142a780550dfe057410e836902ce29645458a4b14fa158c48c4167853a013c44c832d0a52059c2c8833282cf0a740278899065a059c199c4e90665059e027821d06d23ea435f81b71c823d9c9658f7113324044b5a84db08461a5497894bb0bdd057602788991f52) (ReplayFast.packedGroup 6 0x449404e800b0196224440588070ec6032441b913b0cd2045c09c8f9f028e12d42e240cb8126444c06890b1033a3c3433d912508561b1405b80a10cbe198c114911f0192202c41d84530aee0fec29994aa81931b1404e92810ec610dc0d0913b096a414c09c81470b89002e786803521620674033867b224a10ac36280b7013a002c942875f100e4a0489d8f5708a6051c89383fb203e0e7c02484a92811024e03380570cf6449421586c5016e098c06488070fe203f494681a7223a1a148404081819a1962029d12900a6032c89180811f920334889826304ba44ac885824104310206894867b224a10ac36280810ed21dac3b1880f0d3a444c06890b11e1a44ec38c8147203d020689480531e1a032c89180812226034485880930513061c80f408186aa098c12e912b2216526c1fd82890101024e0659123012619ec892842b0d8a02dc05087190ebe1d9c41b880f08a60fec20191e90e2e447a38cd0b1006a1b1404e87192275032e33d912508561b1404e80cb10161d8c6a89113019a03447e490b11e1a061c01a913b203e1c667ab81391f3e449c266890a81971b1433d9125016e114c1ff8fc9019a3a2c88940538cf64494894842b0d8a014c7e480cd0196444c7458f0d00a242c433d912508561b1405b880700024a3409c814d1f3e420489384cd2db50006028880b100e1d8c005800100c51a76362867b1d164492029c67b224a44a421586c5016e0284033869d20a6014c0d387f10eee201c420845307f6100c1ff911f224647a438bc5330aea12d49c6469d8142027c04c869d21623c1c32c469d80ce19ec892912908561a7425a87170016014478647178d8a19ec89280b7100e114c1ff86f9a3fe448a34ed129033a019c33d912508561b1405b86f90fe258c4403853308a60fec1ff869c8df306dc362867b1316264c26685988d8b19ec89283d11e191a768f491228d2f0edc89046959e1a0efc89046938796447a1cfcf0d216244ec09c8f9f028e407c48584b5099a0e7c8904685997e414a33dc0d50cb3354488945c59216407a24fd0b11e1a3e7c0a39309203d0d7618c92a11bed0aae381871b2b2a50c4266835c822b1964155868516d6550c6bf85c50cae04547c5867b24ee0c7424f84911b6a1abc14383390faa1f1431b98128d0b171432b81151f16550c6bf865d0cb62e44a108db48b8b49dc08a8f8b055619eca5f8659093f228c3ee81151f160aac319867a82530af44fc4115855635fc01286fd0b8a04a424f8b91255a1694a7681150e3917162e2860f16d51716a468b91093f0aac33d92770cb2604c1bec28f26990c3e38189670b4a0df434286df247e405c84a42abac560aaa176c7032ac61ffa155c01505d9096637f870b0a5903d67208f671f3a4b3c07a42038d2e080c349424d82c60742125cc490d2a2d7412c87d3238a1f543d8824b1ef635941268cbd063607dc147865500fe382c79f82550d6e08b4117873d0ea2386a12cccbd18022d72125cb5d049a07cc65e831b0e5630040fb87d50fa6382c3e291c519ea368489a824b0c924f541878e1b02e21b146f1869d0e79093665e831b16ba1be4600828f0faa1f4c3d887c5238a456470d82ab1d36359438b8dfd04b2194c70585a7049a094411697710866195c6f195b102e24c32126cb5d197a1be41478c010faa1f4c8e287c506361ec48ac8e1b05561c5c6fe82590ca6382c3998e9b1aca204c03b824d21964f54187835f06f20614367849e84b31ec474d8d6510a21cac89a82591b4201dc865835f06f217147054717997a2d741478c010faa1ec474d8d6522b2386c3e991c506360c447bf8de30c5a371a188c56902e20c4237ccb5d197a0a3c60087d50f62456470d87d3238a0c6c39b8a271c3a0a748d6864f045a096403b97bd0b4e5dc49948657262e56c4a5f8ec111a23e3c5f046c19cc25fa235dc1f30b9d0b6e2b493f905b6295234cc8d32e591a560128e1e8d030c6c129467f8e4a5532333c35f2fa630a22ffc6f90de22fb22f2cd871a9e0d8468440a98152584a27ac4b709e9176e2b5951522f113d61d7910d0fd6209c28743f189460e1a1f1c1bd1099087610e916487b7199c1ed439fa66e0e648b885db223d0c06015839f0f510b8e08483f1248906e663381b91a26070c1808d31004a34cc4d5801500461de49dc9347174207e481994df0ad2138427a8d0726fa3e620dcc3011a62319c0128d331352269c1f1801500461de4b3e86071742187c0dc856305c653e467543e3860234c40128d330dd2319c00a80230ef259f45d085a7063a2c7432a828f19b256c423b83e30cae572c237c1e72ee10c062f28d13060211bc68e86e30d7e319c1b493188bcb319c23786bf0bca149428f8519151633ac20d83690b7517962f292491741179618082c70bca2a2c2ff80dd0b2a4c9420d8487191a06bc7ca45ff8602179454581bb06761f5423786bf19d60da489a45e58bca106c18194588bcb0b1c25a84870e450c0660883011a660c6c633446f98ce0c04699846f06363042237c5e5151611bc7c38c67060234cc2f28a8b08de46fc689841b0e7e228c3ee95cf163911be2f28a8b0bfe0c046998ba118220a9c1908c67065a19fc20d86810fa64714237959722ce149468946818602319c6998c1118022c7233fc5e5151617fca2945e58bca0c04196829d0602))) (q (ReplayFast.packedGroup 6 0x22c405880d00021d8c3cf913b2f72071c7e4828d21be4a248894199affe1d9c40780e11125045e7e48d7d25122852070c00b07f6045a065d13b00e349847e44005819601c400290b102be57f407040059e1a001488f819907960a6a0ccc005223e002c1fd8f091f92100c0cc9124853701c404589c102ae414c070851d0836531c002911f096a0b3c1a2829a859f12d40458f0d000a447c01d80bf00c61d7c3ef82cf224247fc8919129141210c4a8542cf81163c34002911f007602fc031875f04830524894419980160fec20096151036466c89140e180e21384002911f0196022c293853123ee12d40ab90b11e1a414c05f803b01c21a6c167806304821d7c3b3877b101e0e6c0cc80f70c2631a47e28d14859f3c340028692848300ec05f84b50116002c031875f0ec21d9c3f2877b0fc6203c43f800f06da0fec0cc91252646448410dc385266d0666448912881c3001488f8071019614c4786803b23ee42c405f815720a6149c25a84e1022a03dc045821b00c61d7c3b0877b0fc6066443f800f01c21de42dc90b506de0fec24d84671032449444091b70b39086e002911f00160904a3691e1224901c60658071224e2dd4799800b1baa0094ae690352212575c18e911d26660a3c8894071a252515403841a18b0220a47ab40718e26449c002911f0196022c54e80712162160427a930122420ea438f80b10e0625b2038ce811e1a414c1e484b9083500160389121000a06848939129096e086a0d0cf0d01960014294815720a601c48909129019312f41df841a800b01c489084b5000a3c340d082cf02be055c85890531ef2449440d80c8859f00147ff81a1896a01c48908f0d059e4494786808b08323f242099123077e0682167c005096a01c4890808b07720b3c8588f792252414c2c1815715050b3e0458071224212d41929205059d001625a80712242449c78683db07f60e7c90283dd224a001485882cf8092032c045800b1e0242041cd91f520a5001621483bd059e202c9408763072a00147ab43dd811610642098fc90306448a1edc0712242032c045800b2e7e0d3c891818307774e2c7e4439f8eca022c1de83252276449420c8fc88687171c50a421b8436106a038c04901964b441a6838307f601c48408177005a039c0719053068616949da96810dfe3ccc7fb4343869a022c40283a7074a4c448099123096a02cc2129129073614ec3be87f307ba08eca354177803e0124968834d02cf44441c140718196012496880e50686449c03890e9069a3b6c265816702ed0d0e00580cb1e0213849c180e5009205ac0864329897244a2133c267224d053604597ff0ece203c3b288270a16083c25a86f881973c340a69127019644941e7808b225215fc0848a8285770334045913b0eca209c28582678afe44a20a6c0cb224a099c1fd814c84cf032c89284a9223e090424a808b04ce145c786803b2ffe1d843f188bb06d60a6e89083470df1099e06591250952447c120849501162a0c786803b2ffe1d7c3b0877b0fc622ec1b583712242003c1a385b92246013c8ff8a8f096a1334894856f0232414a120c3c51e190536254911f0016045e2018f091f91032e045800b0196045c88f814d22460d1c991846708d2448421f912910be0904a3682670836282425e955720a6055c29742678a2e43b480a4241a252448424a808b224e0ebc25b882508360ca4858422995222a9a0a6c0cb001610ec23441178196002c99191210952449c024808b2c2a206c8cd9129224612dca068fc903063c32065c0cb0812045c890843d029a0124253837924124c6c50a414d89561b5436e84811d6d045e0658409224e053488f84ab0902045a0c1c3bd034105362099123029a42c40659127092a060c10dc3bd1e19060e1a4808b104a44a20a6c0cb224e022c0a68419094e104c1bc8fc92246060c0a98f0d20a60ef425d81a1a5ca44ea0c1d1270116002c78683bd03aa013c0d581ad151e1a4489491e715510536893808b223e12ac50d84811e163a04894908120a612e4903910c81970fec24a84a90212074488f8f0d21620f2c0654117a3ba44841d7841b019b12dc89440cb817e00ec04580630ebe1d843bd87e311760dac8908343001e10f41d184b5099a21fc829408b8cb204e404593632161024e13c905281173c340db8139028e05347cf901f224e038c0458093099a086c098856101620ea2049c147203e024c05780c980160b0c14d82188127051c80f8139036e3e7c0a69127012602dc7e4804101c604c408684a9030651b43f640b783024202049c1b7028e407c7cf81b101c605da045c147203e0aec50a408182fe4202029c4272245002e33d91252252002c2c1808a801744a4029912101023f24005808ba162034432c400b80ce015c33d9125085602dc0ce800b250a022c786400b9e1a067400586570cf6449421586c5016e028472c8e5b0116202c41d845307f60ffc20284070806448c88f834f2956526c29982670aee15d43798920811700d40db86c50cf6449404e809925021d8c89d8f5702723e7c0a3849f224e407c071890b096a1c3c26487d10776447c1a18049095218d42b6400b80ae19ec892842b0d8a02dc8958093222603448588f0d0016448c1a483ff08a6022c405880901921fcc1ed400ba256024c8898f0d01a242c402b86c50cf6) (q (ReplayFast.packedGroup 6 0x47fc890400f875a10a4a8984bd0f061fbc99b4007808e001480f808b000e3f2400791ff2242014c89280bd030e061485890811e1a3c4c0ba875f01ca090482940e581d609e2029c053008d032e0058086808f44a4065912507aa3c3406180468197032c7e4841512c1032e1ea91291e1a02e4023d1272246001480f8f0d006e022c0239125079e15fc2158063145a1d7c3f280e50196447c24b910d029a4482072d12308861a7c89540cba24e011c892857f1e1a0f3c215808b000a407c01b80630ece203c22983fb0ebe1dec88790530eca209c516869b00ea014400594ab1f32020405a825b251a420407583812bc2032c8c59121021612dc2874081800a407c0d681b1010242c2023c00b0876011c2348005203e002c20a8fc9030e06148588f012101011e8938005203e3c3401b808b0afa011c1fd841308be447c1e4849700c606e43b087650fc6209c1b8860b0a21011e7868005008e477c7cc80e4808f15f48938005203e00dc045911f0792125c031875f0eca1f94413910d008e142a072c24906860e02071d2e500c50386138954881970fec0dc80cb070247fc226804b096a042c28740cb869e54448f44095800a407c04584b5099a601482940078016001a007c4b5000a407c045800f012a13348949053034e5b1c90287650195003e007912500a710ec20980531f4a42c2007cf0d000a407c01e90b1001e015e0c29080807b0014144400f896a448434b80bd0116001480f803d00c610a43af87e5072a003c0709053036244a402b806700ea002c0718443016a035c12d80fd2239038e8908429096a022c002901f007a02f4031875f0fca1b9c1cc40e181160c9490280c9aa2644a204ad129012a0d3c2209209100a47fc002800b019247a4a958cb90a6616b407880e1224a11a4a76923d0701038625a8005203e022c005844708560db4829813d08a202dc1dd40c9a3fe12d42208413082e44947e480bd085602dc1b69052816f019c002901f0116002c06d81a70fd2096c7ce818721610256002901f2102025420b81851f9102568ff854523d101c60d1912880a7001480f818712c23f22023d121096a3aba01dc01f0016115c745869f222602548954035affe4b3410740058016014c88f8047016e448421e803b20a6038c00283a32412134400f863514290016002803500a602dc89083570956007401d905323ea00ac071872300e24ecc761877880e300d4002872300a6447c89380b722420d5c2558f0d07920d548918359087a002c784846b1f92172433384010c26334a01dc035224e022c01d80e5210201c408b875f0ef60ca41cd407180a6447c01a83c7224d00ee029911f006a449c01d83c91e1900ee01d9128808f44940708f0d019201c201dc03b210200d4893808b25f648143b28f0d0116039a01dd379225200d489384b9021e014c88f80050afa022c8588f0d02d600ec08c81a10eca209c2858495021a011c010411980763d5a05bc00b00e200d48938053223e0ebc0458f0d22761d7c3f2910d2251014e01a9127011602dc8908053224a4b5c7e4811922463c340668182823302dc8908035224e3c341de8053224a3c341a7841325ae3f2405b9121011644ec3b2882702321254b9f4119806a449c002857d011603342854053816e448402981191015032e89d8f0c80a702dc89080cb00a600d489383b5085200142be8f0d0186114c1fd973e80a700d489383b508520d3c891811910163c34002857d0186014c14d8452823300d489383b501161d8c78680e7a2760d12065c495224200d489383b50116002c78680cb006a449c1da805305763f2205bcf0d016e00d400280e7224a1634a2c8177094e046422f97dd0ef1046605b8177094e47942c6870b00924b6c00f83c081cf0a347e4834d006a03241fd83ff224611048f484d7074503260458035224e0f3c89d8767101e02e4002857d0192114a05bc035224e022c06c80e301ca414c840819f016e3f2419481190f06203c7868053a5ae44940058f09006a449c002857d01860f3c02940b781c6414c0729081033e036401a912701160ca408c92050eca3c341e9913a806b02dc1468035223e0124254834d02ee4b44b9f80e70b6e60640bdc5a5276900d60028f0d051a3f2405c808b033244942c890b1225200d48918431068e10040c0908102f61fd40e3c763258d05ee072912307b214cc0bd4035800a06648929129016e3c348ff851b038e44ac21c83cb000a44a42c890b1033a002c786828d1f9200d405c806700a2022c0318a3d14d21d7c03f828f0fe229ec889825b0541071e89e8d7c83333c340cc80c9885644a205bc00b000a3c342be808b224202dc8928f130852030c0cc911f095203241fd84530197202c3b180ca8193066488f80c3000a15f4045800b27165cfc7e4834f2276448c3b383ff1ea102de89080051e1a44a40e3911f016e055c28d80c920a502de96b8fc909520124002859121621e8c05b41c7800a16448589129033a3c3405f83852242015c2be808b076600ec031875f0eca1d8c3f281490f3e4cdc82981c7096a038c0ab979d02620dec45e89ad223a4a1418f8a8e833300142be808b0331014e1fd841700a6114a1b6d1251e1a0f3c78984cd224d0d161468fc8822f3c34045913b022d0b3e96b8fc885370ffc7e4428d80164982000c19d018e) (ReplayFast.packedGroup 6 0x1ba031c6d900f501660f980511ad62d9439282bd2aa601fc71b83e50d8d015e15f811c80a30094712403fa6c2135201ec6572b6100ee4b394ed2086012c98f4037966631f401f8037175a306c18c81150e5600f46c586e3007650ea01fc03b006e2eb460d83190e5604546c986e1287500f601b8bad18360c643958115051e00fc01e8d910af65f0419c86b7045a08bc3eb8d8f0f7e5fbcb659758807f00dc5d68c1b0632365437a95b12f82195c116822f2ee2363a01ec037175a306c15397f3291a555c6c78d8d0cae168c280403b806e2eb432986490caa193c6c58d8f1a72364401e8d9327725fcc9a396bb1b2a104c37a86b5050e00ea01ec64f1b22195469c86491b1e194c6c58037175a1bbc147803b975a306c18c97c106720d7411687d304f65dc48e28d950cae2dc201bd62b002a364a01ac28f00230c74ad8400f8dd617fa005c5d72345001e66390c2800b027c13b980280033c34008911f079644a401a800f000202549028765022d000601a8011223e003c00390b10002448c002901f0116002c89393fd092e29f40b484d3006e0fec2008fc900760ff4991912480770fec8de8ced0762008201bc0350116001400893fd203e447c893849714fa05a409081250002448c8948431068e3c3401b836b0fc21f7c1ec8f1d0a660cbc8404035807600d4894403b8022447c1e58f0c806b003c01a83a3003a3c3400390b1011600ec89d92f11f9100ee0009123086200ec0078035074600bc008911f068e001c858875f0fbe0f6478e85332e22420201dc00f006a0e8c00e8011223e0004891800b07f610040428fc8806b004488f8f0d001e0004891808b087a449489483c52ffe00d420d875f0ace0572008cf0d001e0d3400884b50b1a0e8c8928425225200f489383cf007500f6007834d002212d41d191290b1a4494ad496631e1a001c85880012246022c049803d02b65b6c9c786052102154429d83d1150100f600791291e1a12d42c69125018644ac21285d100a20004891806d0116414c0d3803d22261a8c13181a9246649cc88e8737058e1bea01ed12b22523c3406185d100a2001c8588001224601b49a0911d03521a6c556403b8afe00fa008cf0d001e00048918005203e002c01d9125087a004482998011f9202e48948431016e015a008c00f23ca163421e801f069a3c3400390b1035a4d4405e9455007a01640088d7c80b34474894800f241244acae5874b0e7216b40118d34807b003c21e801f000e0324858403b800a407c7868037001e001c85880012246022c21380c307a2018c20d8767101e00f482981ad099a099c01d403d81163c341e88005203e00dc06180630ebe1decb6381a72251003e01e91210002448c002901f0116003c8928f0d1e2600dc06180e2801f00f48908007216200048918005203e022c007857d0b22449c7868183077a3f2411e92d70fd6447c4139418801f00f400390b1001e06b4000912322420d24002901f0116002c0e78f0d02b600dc8938183077a3f2411e809125ae1fac3f1911f104e2b1c24b83fb0a1a5504010403da24200f40669126807f001c85880012246001480f808b006e030c01a8063223e1d9c407845307f60ffc3ba8fc8807b12d400390b1001e0014005827902b6009c07780ed01e9003e82991210002448c002901f01163c3401b803d0d2a003c11e403daeba414a007c7eb0fde48143b380592d8d001e01e8fc9000e447c022800b0105001e0079129224a160c00091230116001a007c03f00e2447c0009123225210c40ce806d0116003c7868051038e4a1201fcf0d00e2447c1e58071019602fc25a825b000a447c89481b7001600fc890843d23ba0ea40158357016a02040b284b104b212c438e852c807f022c002901f007e023c031875f04b60004891843100160e2c79b81490ba2414c039911301021b9c21f86ab0f4e080c02740bf811e001480f8071223e00fc0009123011602fc8298f0d01960364890946d01c5036626683cb0835032e786911f036e001480f808b224e05b424b83c9096629f2039c00b04c20974131911d221644ac03992fe817f001480f97511e1a48143b2808f00e2447c04592c6817b0f4c1df912726a24482038c005203e061c167405380a2498c7ab404780a20f2405f92630231003e05f8f0c800f00d47864001801e42c4000803d1f9100060658415224a001c88f808b017a014c0658415224a001c88f83ad0852003c85880c707f644a42c1845300023c32007c047001e3f24038843b082a3e92038d12501ce01c402940c999d235f2038c08b000e447c78697ff0ece203c3af87e50ec6030c02880e7001e3f2402382070192414c13c80e5035a0064840806900e210a4003911f00ea002c942825b016a110c895865f04c6076488983fb0549032602380e70126022c003911f1e1a5ffc3af877b0191024e002901f01b2036c04940e7800e447c04580bd817a1d7cbff8f0c817b12d4003911f008e1f943bd87d122420254894400f801e01dc003911f008e022c78680b9017a44a404a92050eca4b1a05ecf0d096a001c88f800501164484a3681750ebe1f9410d400f800a407c02b8067008e001480f808b01ca414c06d9129034e003c843825b23fe44841c284bd0fd202e4786400f808e03948299129000a407c06d8007223e022c892800f00a7))))) (q (q (q (ReplayFast.packedGroup 6 0x578407a90250006026c06c80fd001653d404a80c31c1e043408980f501da106c1df811104522aac2ec8f148223000c04d80d901fa002c04a810d0221044e07680d901fa0254061809b1c1e0d7c001800b01ea044c1df83b7072204445698ab7152a1e841eb84bd1d75044600180f729ea00fc08841138006026c06c80fd01ea03dc04a80ed06be53d4005803f0186032c088c5df2091032e0658a87150229f45448a7b0b4617542ab8647061a18a425b885a821b4844a7a81330ffe1c0c16b40f5a9ea02544fc93010dfe147c44b935f05aa00ea076c0d901fa000c04a809b29ea007c07689f926021bfc28f889727ee00ec90882d50c4103b600194f5230203c407685df01b203f404a80c30136383c005803f22e6431c79e81470196332ca0681871fc103c606c82c30b9503b600194f52302177c81740d981b2000a066cdc31b5e0f5c6a440cb95022a241eb8a7a8137000ca7a80cd0b91022628985948007030c01180250016025401f80c30d3602242cb859512c2144c0018305065a331c7ee80ed22d1022617480252b4a56dc04484e10196026c55c8d870bca03eca98409bab6e026c5468aa306c2568a04dd5b70136321c6768b39051e06ec03083131c4e4c1a04dd5b70135032e54c8d4f01363502044d5a50b32111c22a8961011203c40658a9919b613fc6a040f19572361c27f8d088197032c51f807f01e22a8c372919481e3018427f812f1d05032e5468b1f1a5a31a40dd807f07ae3efa044c2e901122a346848d2d19b631a40dd8296811356dcad2808901962a6404d8d4e81971b94ad283612ae23b9c5a44089954650f40308e868017032c36985cb057a03d406580890e12148404a86d30b921b5c9fb93f501865784812807b0112000407a852501961b5c04a852127ee4fd436985c901fa0e0c1a680c30016008c125408981ea148404a85250186146c06586d30b96172407e80232ca255e4add835f03e6138408687052b6e0224078410d81ea146c0658525004a1c42065c10d012a03d429093f70195043607a810d022600fc088817d02ca148404a82468227043407a8521012a0b0cb8c411181ea148404a810d2e321b6c9af85a50a364284061852509c200fc011965102220cac7b74111ae3207cc6768d2d19b6191c012833c821b39bc07a8095009601142d485212e7e006401f80c313c64fdc7b985a50b56409405d40fdadb2172a07ac03f0b2903c6a2e874c81db439c03f911a81cf182412540cb8b960ae436f4095807e502a02bc22f0d0100fe0768593007e015c00f900680af00fc89c93330d5d00fe02b8593007e032c078971f0392039c0fd82c302d2047c00a845d227201cc05a90e90a0e02541259181000235f4355800a807f032c07880c32ab6039c02b81b7004603d43a486af24ba5bac0fc81fb05720b0c36593f7007e00bc9088967066603ac125403f8046331c0b48741026e39b401f824b09a65f2a07ac59301e21aac60b8d7c8197015c89c80f101ce07340d6802505720b0c4ff93630d5e032c5068c1700be078a078c2bd00ad039ea7a80e70b22177c39140ed8b22039e35a80dba57e489a02bc0570b960366a7a80cd8da6136a054c32d083625ac037405780ae53b4085824b004a03340e481b7018602a42c881630a3603ac9b48f3923020872054c593019a0724a7680c308be03647e780a926ba479406d40a98186117c08595b7019a015ca76824b004a039c0ac82fd09ba0cb40548dcb1ba2597c93340e78216033403980c3036e53b4012824b01d6015c07340eb844a34d463489a31825039e22e802501ce340489786ae81cf459c8b183bd1e71015e0858025019a53b466382fd27d2054c02b40e587ae408a071c6f12b61036e1ac85cc81b354cc59585a90b9903369b180cd0d661644a6b8f67039a06bc0d6845f021653b434d80d9060a0aa406d8ff30422087c17d870f1535036e245800281b3042c06c82a92e2e0bc49ff85cd0422000caf040d9842a0862066d4ed004a032e061932f09f60732061c0c3235e032c06185a708be5c1c91340cba816030a064c6bf19b62c7c634807f051e38cc37640c3a772030c4f940c7af4a2a62061c0c30d5e602c35a84650cea169c2e4838904922604a9a40c381860e249a085a72dce55242cb40c38b4e18fca1993b8817f0a3c95e40bda1b63ce205cc2e12ee102de57d8b6706362c2204ac2092049024e11d95b92041024666481c31c0d023e15687412745022e2d68f80810b1b643d4408389de15ac40e40818de615ac23a84e30e4a1b94a9688470be6223c52a88950336031c411842d04de28d426140718bb23faa037c113230e0efc7a640638d12565a02cc2050001000e02c8063004a01bc02c94ed00b2018c1258071004a0afcba9837f20b61b240018f6726c65edc25f40038006598ca378609163e336c5468fbd18d1000ea37808101060b7c00190250371020e04080bb2706534493492b9062e172a001c3910b362d040018aae810302041c88a8d037631a2040caaf03763252038d3e90236172a031c2ff0a8253b4328405980b20bfc2a087a50ca1016602c82bd058600940fc81fb05525bf4031807103c201cc36485bd1e461b7c1259181204a14bc000800b00f619cc31f8d3b071101ee9a18d7c80e70094037d80b00dd01c601281f903f649e4088806fb03a) (q (ReplayFast.packedGroup 6 0x1cdc25a857d0106226ca1c873b1b32195c08e8c6507ee318a041c82d25760394082831b02b6157c2b586f30236035c0f581bd0106210c8e2873b0cae31743458c6482370c6c19085b90e6e15f408e8c5d129e226418794f318c6316432e826a820b157c2b587250e7e226c450884903d60414b998337089e00143b88c5915fe193c89a41058e7e228c3ee889b0622138427184eb253631748838c5881cb041408d80e4820b157c08d8c6f18ae0d04371844f09d617ca072c1a30abe12d40828c57089e13ac06185db01ca31ca0d1c15b0abe1a6c2be8cdb0b3a13ac19b831b18ed056e392815a820b1bcc0828cd50cba49ac62b41058abe113c30084eb066e0c6c63840d1889e13ac2c340bf8dc64c0a05cc0bf01720014304810514bd02fe06880bf14c5034600281a314ba000c05c80d1096a1824176803b14bd03460d18a5d017222d452d8701000a182497b962b01a2297a0d1c615000902fe30d80048173299405f8a5d0046068c53180b90cde181c52f41a38c32299205fc61314c900160d48a69034e2a340028a89034604642d380d70372000c45f802502163e3c54789c1147a13cc37480be8353069c54680051512035c0dc80970c0e2a1a0d3ca69000a2a2406b81b903460464bf98a8f2c56292c51e80350cae02e20d1c0d70372001454480ab0bfa2a1a06bc0d70c322a3206bca3d14d20a6434d80051512193c14e8a592c56292c899934d06321f5454387c51d6218440b78a5914d2292c18c8463065a454436085df0a6a15145404005834600140dc8643147a0a4406b81a7149629a401a8a8f298e04dc2ef907d14fa045437297eb14b1069e0d180050372180c5088a8681af00140dc81a30cae196caab8a8e80af192402b400581ae195c0d188bf147a19240d3804f02322a3c3718665150e1bfc35786ad050e0354534954924d25a3499982732b2a0014a188f710db253d46ad82ab022a19fc52541a781ae195c0d188bf2aae1ab43578a8f0cca2a1caa492692d1a1bfc2d2800481af069c06b8a3d023229a414782f914b1069e0d181a7151e28f453480352c56292a0d3ca3d03461bf40d581a9034e29a20d5c6e514fa41f426d41a98006157c54141a7800619240d186bf13825de20d1c61f00462a320d0d07d0bbd067e28f83792fba26f4259419d8b4e39c20cdc5cf0b921b4c15e871c833335cc1724183a14a3e1201ac6f5006905f61a883f0829315940a441778a0a585a0bac55526a905b62d889b080131a0c004415d8dba07c20adc4ed07d90566372823282a71bd496f414d8e5214fa0a4c6550a6d051e32793d0828714942ca41419e421b3cb1f413dad7a48ec83d413785fe53d4243413385fe0b04b178486825f4c0428c84e8822313e43bc40d9856a132a01dc11112ce03641bb803a824b0a748a841218f8a06fa08ecd151a6a304c634811b838617e208ccc0b0232347c00a81dc823331846908b1718021f543eb87c50f7e2c5408c8d21054e46cc62994e9045a3464b7d8d1a8233318408e8421023a046460583690235046608e8c0b1a420c6c0dc804f1a1a046417f85f908360a647c381d1218642f464492b8823b302c0ee8b9b06d2047468c86ff02423434a7a83f28243348418d86bf20664c640e1868719c23ea208dc6bf023a046c68c411d9a420c6c85981b882371c3400a8d1f237e53d490c8a85083616ec67241198386343205cc0b92771045eb3c8bd082271adcad84111a9da11dc315410d86f21b2450e40f1ab9e272c3ea40d7950a07dc51e40cb82260444078810d186e035c06582ec82230444089cc3b0c3a3022088c0f120fa5c6cb1580d9186e04363048c08820b356c27440f58a460b8a078cc090c2a30d206bc96720860d3406c907d01ad03b637f890c81cb195c1fb40d98c5653b2065c7010e3a0bfc60480cb01af4bdc380893501a316944b3803b208603f41ba84c72369032e3048c36813b389418d8cc4807f009404e948b0e5e3cb45df8f750e0a3ed44f88525083a00fc8038cef1ee2032c8ae830f009e034494e82ff1165034604e870529163dd439789f11f6a3cb401f900719de032c8ae830f009e10747b882ff071e266c45940cb813a522c7da803f0e0a3cb48038c40807f3ed404e8f7529161a34065872f0b2e118401f89d6819702745df85251f6a10744d68055298d02767da809d0b2e034401286fd1ed22f9406b8465185a06cc06540d7813a165c0128f6901a21c5406b86fd2c561f9a06bc1b320e65ea2068c43b087e15e2066c00308d5032e1498104813b009404e85f50b2226b47da89f1083a46ec0658a2927963f3c124947f28b5032e04e8bf71f6a4d9481c915d01a246ba04ec09d0a9a15240d586d50fcd027604e95570049027622180cb019a02742e18024819b3ed47ce80d721de152a065cbe50049030e32d85da812b16849004071853224b201fc32726e9000e01f8003012a01c42a4409b82860afc3c0403fa97200fa038c48327ed00fe04a803f018654cc2cb400b81f606ec3c44003807e000c04d80d901fa03d4005851f0b29002e00180d901360254af090250222002c0618e0f01fa0434076835f29ea00fc07880cd00e2032c1df8d231a0a335411180e481973a9425e8e8c80e317641c8807120123a4c0a080ca819b106c1df8e9f1d2617640664111812a000c04d80d901fa) (ReplayFast.packedGroup 6 0x19c035864f273505860c4894d031201a40338143117203ec2b181910f1e1e4c40a808900da20ac49d895d28ce25642ee89630f0a030a0a1c1890346241c034800d12fe050c3c7929510d624aa0a1c18900d2019c0d48963028603dc08481910ac6254a0a1c1890346241c0448303237a1bfc0c582050dae00344bf8067058a0cb40b089b71f964bcc0a141a9831200344bf80890606068c483806b12560584be787cd11461cfca298958834f062c2fe89688347247c0444189811201a403581a3001a23fc0c481a911c246fc0d388f28353068c0448189035206dc0e1814311e506a60d180690f8623920c4c1a3001a23fc044806900ce22ac0dd81a911c251cc3ea87911f5e063c0c488f30ab2158c07b88f111ea23b20d4c1a3115606ec044806900ce0bfc0d488f30d4a1f1ca2c88ed09c223bc2b180fb08ea126c918818e8353068c00688ff00d201ac0d3cfaf0f1e4a549ea88e4834701a4033806b051e068c0d482550e66063c3cb87db2569068e14781a3011201ac0db81c3037606ac0d397c10195069e04481a3034e06dc0e181bb035607dc147806700d606b4467800d0006237c46b831d0c9e03c20d6c089036e050a0d5c915028622c20d3c28f00ce01ac12881a90376069a0d4c7b50fb24ad20d3c28f00ce01ac12887b70f2e3ebc3da87d90346022400681a70606237c31988b0834f06a40d388b0835300343da87d90f5e4a5403591b30c66251a0d3c9e112290696034806b051e07dc50b893727aa1d7495941a3ac5602220c0c6e31669056e3719076828f01a4035894127aa25da06ec06d00ce15949d2408991f625ec0448a3300ce01ac0a380dd0f5d02264bd808914063ebc3c780dda52a0372044c97b011227d401f8a370006284c03588fb128607dc32986808113022441a87cd01bb056c4a140898ab201a4036893b0a862744239847d13ce144c04490d701ba44e4aae81cc82b725ec034806b27aa056a0bcc06d00d6192431786b90e69058618e83211255056e0068a36829b25744bf803f12c504ee1c6866a8237465cac3410598ee070c6ab4007865a001a03ac07507cd0396915921a81bf123415883ab08b1035eb2a845b1ba10346282844f07c5030e0de815081470e9c1d48031042d01f66e087451bc100962b18d6e801b009400683f50a9e0bfc1c9404f9cba476a006c02529820032023c1b90522582a006c04701a2153c02a804f004a003437e807d098e3da409d97e7097d01f6051804700fa173a051c07d01a2009400686fd0f1a516a03ec0d10a9e0154012804f01061bf403e82b51336171c1e680a30fcd01f6012804f01a2153c02a80c30ff201f2061c0250dfa030c66884cb098e3b7415b81788187009404186fd0be216bc06b94bd1f46030c7b1847081af55cc0b9817881a30cd401240c3804a0bfc93887f92e8e27f203ec00d07f1013ea6e8024801b523401286fd29ba153c17f830305665fcc3fc808300fa011c02a804f03ae00348769477097e097c03c883f0701020e17f83030a2a0152040c2ff0606146402a407d804a153c17f86fd0e0e00942a782ff008e53b43fc84be80a71b8c8fc4047857a153a006c0250a9e0bfc181805521da1bf49b0948d074900262af856b0de61c942be800907f61934226808101061974330866301860f840a688951e7e222444783730b1613bc27583230636207c40181c1137200340b7830903020d6c0688cf108e611fc1ea83df0aa21fec4ad8776801b15ac2af80090c9a11342be86f307f6020404186610cc61c9406183e1112a0dcc2c584ef0646223c40181c11372197427587971e7e207c27184e1029a0034678841103220f541af80472b5a0d1c07b8a35098a3afc1ef847327061fec2578551138a1dda006c56b0abe0024326844d0afa1bcc1fd808101061984331872501860f8444a83730b1613bc1918889252a223c40181c1137213ac03e807f00a6003475f93831dad034626281ef0e9d00360d292730f5a003406f82370629030e00483fb089a15f42b5869b08ce39a2041c55f0ad61bcc8bc8a55113e1d5c354822b1c59020634d87370c3e196c52a8e6b08da39a2004c00902b6157c2b586f30e4a020c371864b017e225452a8373108a0c6c32d81eb0102330c53994f3171502062af80090106192c37183730ad61bcc44a831b14aa196c39280bf108a07ac4b980811905020e00480830abe046422784eb01860cdc18d8cb080130344072855f0ad61bcc25a810501ae16b400486ff02c21b8c325811b14a90586068810501ae1bfc07280090b5a12d4041855f0232113c27585db0237195c0b0863b0c720e8ca5b40d781ae020c08d889b1efe32bc371864b029a326a08dc0d70106157c392882d017e4aec6ee410581a20394041869b0e6e15f4082961f047d04161f486ff232e1b74241883f290a3f3a068c0e501ae020c0ad855f096a15f412580d107d250848cb86570daa1b74241883f1e66111c2ed40d182b6157c2b586f30e6e0414422889b246e2bf4371864b029a0344684410582b6157c392882d017e4aec6f040d78106157c2da86010231020e072810506360c840ad869b0abe15ac25a8083089e180427580c30bb6161c422882d2576195c06b8ca10d16330a06bc65701ae25d46608c9d061e2e2a06bc68b07ee326a041c0e5020a0c6c0ad856b0de6))) (q (ReplayFast.packedGroup 6 0xc405085a5018a3fb200bc4cd003a006c095812d005249241a683a50b5a169415486d90756232c016838713360e040158017008a027c9c18e7523da107c5ba877f043d00b62d286d92c7a16cc175402ba4920e1c4c28045270607342ca81da80531b641a688cb0552029c05983a124063aac108924926ce3bccb4680ce803700741a6801b005200b401585b121d220141d2935d263a0284062402b805a0d3446582a9005600bc01884d10dbd00c69c680b1026100be1a688cb0552003417e8127271a598c16888cc805700b4014801b069a232c154802b027200bc57a83870e8215b417f8bc6805f00ac09c8029069a0aa401780311c8207441d28e7d074500c61a695e111960aa400688610dbe3d9cc0c967f059100be04d802b8052006c1a688cb055200bc1d2820b05ee0bec01582dc805f00b4014801b069a232c154800d05a20bec96482f50182082c17f83a700da52240858386805700b4014801b069a232c15483a50746082c8f88dd505ee0e1c17f806d1faa042a00ec041006200bc154802b06ae0074310835913da0ea4058809901425f0c9b08703078614b429793730b2d02660208359003a0aa4015803113da00bc1ab86212f860bf47a0404181be00340a682d10746131c1d2804101320bfc15493f50bc65b540bc414d91960aa40a685c1029a0e8c058804105fe0bf4465852d031223a448595048313010417e82ff029a14b41d180a7074e56a404c88cb05520bec1d5820b0d923ab4b4681798d621de20a6c8cb0552037c26684c705f605e41d280b304d1037e1e1809991960aa48ee935d01be053404c820d2ff21344b5b85e30b5a1f0414241798552133426585e12ff1026602091dd26ba026421e80df029a0bfc15482bd003e538c05a812d2ff2179c0b5c6af0ef1053606f804126ba477404c82a92a9249a410697f9099a4cc417f82fd03aa4d6c5ba801501ca434c1e58eec81bf0034b6a8041057a010416c84be81bb1ea42d281fc819f2dd410f4099a6ba4774154800d01be026409596a52ff1026604c935d23ba0aa400680cf0066188426896a50591033e02082bd019e037402040df819e02649ae91dd00820aa410585e10f520af406ec2bf00990106465800d1e8247749ae80dd2d4a0034465935d23ba0374c0e80df055205acab3814d09a23c44021804127d105ae465935d23ba0374006981d087a0aa42f0820d075639fc26587c902d649240b0c781002a01b20a6c8cb26ba477406e800d303a0aa4ab3924f25fe06d426692b90d5e07342ca862481bb0aa49ff80dd05e5051ebfa824a8287003419640f185220a6458040839a16020c30e8df08107046c5a5808301e1046e3048de480eb193c0e1980900e903c600680f11bdd040e0e890bc81e3003430d8d0a81071bfc0068ca313f224340559301026e020c55d95a51bd6376c08a8d890c92583a027ce5f009d037626883aa81a31c0c39040c78dea3bc2044c29d1c9501d63ea94e080db02e40068adf14ee0c6c3928a4518020a3c3ea87c510b201d455186e5018e2b3c0368adb0c9208c4b6f91db0d9a4ba48ba800315b901b60638acf00ea2a8c372806d14ee291414780b9001a2b7c18d87250112034495b80030c5a2b143368ab881a300340368a77148a0a3c0448075154615543168ab8818f01d4551806d14ee02e40068adf148a30043ea831b0e4a55f40fb86530bfa1554063407580da29dc05c800d15be291460087d5063601d456786e303ee194c2fe962d018f015c129824b15722b6c11685ad086501d60368a4514ee02e40068adf11b633d41bc81f303f607e493c8057032a040c03a8ada80db29dc05c800d15be291460087d5051e0c6c54c865500da2b3c06385651e7e03c435b822d046256c43a88ada81871b94995408995be2abc3798a7701720c6c4fd95b125b22632036ca4503ee003456f8a990dc629dc035c7250e8d01a679583d3077e453a033c06d002a01a4033800d128d019e03387bd00da030c03580890dde0342044c00d124d01a604480dd00d201ac061806d0dd23bac32b80670faa4acc14386a10d5e248a06ec06b018601b437480670f7a0346bac82212f81022604487cb0f2e030c0688faf01950346033806d0186240444d94bf0faa184c49b80032cb61a844a0408980ce030c480889b297e1f5404480d125c6596c06586a10006051a033c11b0f8a03443d880c300ce0374a3a88e481bb00343e280c300d201ac9ea80dd034a23fa068c0c300d201ac068411b8f62030c036806700d6042c0f9800d01ba5abc47240dd8f8a1ec4061806900ce01ac9ea96af11fd034649b800d27aa285a061c06d0c3a2532044c61300db01a403680670312239c0a188b902c2254c006897f0e4a02244bb819d034607444b1855f037a063c3ca878f0f322174415873502f23a147298e471c5e25cc4ae83e90a8e38f2044c0c301ee06240b08953028622e4044818b0f6e200c424860f12d2253406880dd12c6254428f93f0818706240b08953011201a4036806700d6030c4b1851f034625dc0c587af0f6e215c3cb81910ab215944ae814d12a2286c2418f9908165f74204811b12e5068e044818902c2254c28f80032602069a061c189028622e403480670abe06443c98785018625320cec18902c2254c47386490ca619544b98969033a25420c5c18911ce) (q (ReplayFast.packedGroup 6 0x64002801d00061fb40e8801b03f207ecb1586bf08ee007c00a810d18d22c7c6968d150a622dd408a86491caa581200ed62b003607cc00b81190c260034016401bac56006c00e829d097e005c00682d9002a040409a401d802e0034010801700320014006801518d2092c0dd80eb0bfa4ee408c401b802e006c50a80270ae6005c00d8a15004e04640068617002a0072013c5cb29da16ac812401980323a9c48280ff123e009c08585cb00e643a2013c027123e15ca013c0170032247c00d800d004353b430b8119004200767d3802c80370074b3e40198032034400d80290036006406880172cf9006e00c80d1002e003400d970b083600542b980030239006e00c80d103e6005c00680ab005d00660f98017001a006c013801903be00acb159297005f0054016cc691a6a34b458f8057182500aeb15802a80330bf4154800d003100ae0138029853a005c0dc82fd0d7e0aa400680471cba007c00a877918d2040458f93f51db2060c5bf857a804f006c17e80170552003400c81df204a247cb3e401b80361c0c17e8017001a35f4b6a81e3002a040200dc0170e1e1c3438182fd05de511404f80af0036149cb3e80030ae5006e084937302c900666be96d505e5005e01482bf00520af400b870d0065005e01482ff00360064016802905fe0bf40208961009a00ac0138017055253b40b6802f087e1de42328031003e49e405a852d010a3d52020c027005a00a417f801908be173c3bc402f8bde17ac16f86d9176e16fa016c019002e01e2015c019002e1272013c029057a00a417f82fd005a2dd401581d1004e006400b81e8805b00ac014801909bd00ae01482ff05fa0064297853109024e12013c0e50216009a014c029058600ac00c80171e3222cc01487ab26421eec97a81871dc100ae00c8017116600a4016802b0f564c843dd8185030e00bc0698ee0805f426484b83b31d9100b600c80171e3222cc0148591005605949c19321161500ae16180298ffe00a400c8017004201b40308e9c8053006448f85cf0032005c9f48f1902ae0b9c00685732b425a94999822722a500661548019005200ac0178ea7120a07b40ab932d24921c34016402f805600a4154804b005e042499687030e1a15ca017c0290056012c0fe84fd29e600bc0be82af0ae500be01482fd003200ac0208123001a12b4b4792b91af900ae01482fd005e0064154928f05de1c0c1a7802b002e01144f98015001a092c03d86e6808b0aa401793c5251d00be00c8029023e124c48281ed0216055cb9f9249049e3a3a015c2fd023e0aa4006870d0b4a4fd494789f909262414085815d049e0d2a014c0290066005c386801900560b7ca5e402b8b4a1c3415493f5251e03bc0158493058900ae25389a4805300cc3868017055205b4017801f005600a49eb402f8066005c0248031005e4b5c95786b4805f00cc508806900320b7c00b80490f36571c36c835302e61c34b1e85ef0cf24e0c022802f0a5e024c348867c81273fb43188130805f1c34b1e923d03a200ba022c387070214b429880450a8a19f2034c033002e006416f85ef009222bc3558948809300cc508877880830aa416f8627058900ceb15801a805f009c4ee4029a51e1b447ae40278f3a039200ed4ed0ef1006600e82ff0032005400f8017005e05b401394ed0ef2185c049802900d218548e0402980524d8c0f281d080530aa4a76870d001a00a401984a30a62502c1c0402980520bea019cf650d5e1ab4b469269125d00c61068508805f007417f801a804f0af400ec0190552003400e870d2ace0bd4105981d00561ffc013402ba51e0b1402486d1140200cc2d283ea804f082c38680170552030401383eb03322a6c296876c804f16f4762401d8032005c154801d05ea265c9ff82f10e06513c016804b288a332c052809f015e02cc14091d3004e5dc45958f6702c200ac41e402da78a15ca00ec7ff05460074434800d2daa35f2015c4a90a59009e88880cd08d10066006802705fa006438687030da6005c665801d058605940b4967f0b2247ba013c0190e1a0bf417887030da6005c665802b005a009c0b2402d82be164448291ef288900ae17e8169004f0b0c00ec5cb0ae5006e00a80e680334b2417e82a905ee09fc006981d2cfe059408480491eba03fc9478166802f0aa4006801d069a232c00d801700320bf496482f7303a09fc1a595d48033005c00d801d069a232c154800d0032009cc0e8eab006601247a382d900535b5425f4027803a0d3400682a91196006c00b802700560e9400c82fb05ea178476a820d05fe521c4888029003e09b2014c34d074a57a402280fd04720e0431d8c4b2a9205aa013c019069a232c154800d271a47fcad491dd19e602c4025804500920e3c72086ad0b2e3f3c20f8021020d00661a688cb06be0aa40068027003200a49c6966323fe56a48ee80b3014202c416882fb05ea17841d582ff247e21f423996ff070e0e0c54d852d088a257c91086a7002a359c765945d1b4d00a61a688cb05520034014802b81660b441d0899c805312341a68019004e232c154800d074a0eac17d96a52666037425f4017803600741a688cb0552005c01496a700621344b5b4029869a232c1548028802f006c00e834d11960aa400b8029824e047c679804b1d4d005e00e834d002e4e34b3191ff23ba) (ReplayFast.packedGroup 6 0x11437a831d007a012401681b905324a94ab480110faa344432b87c52fea08b4be780ca805b003c274802d14161f5400287ed28e50106022800d009e00140e2831d00920cec3e991c5007a1f547fd856b083600b40dc95f7297e195c0e880630b5a4e1c032804107d224ca032c31d06761f4c8e294bf0cae1f5c3df87d50d7e4b2c05f86bd1ca2046490a86fb297207fcae540638372071458d855f21ba0a54044402d801e1afc0158d5b1f5200b2027c04901da003a022c04503722b9414a803d001a003c14e806301ea0c0c08a8899009d018e022829d03722b9414a8b99007a00140e295e70faa040c02488d9001e1afc425957d0dca04645c9813329d901165cc803d001e012437f86bf005604643718ae509d22434022804dac0a001201ec049001e00f402681b9005602ac08c8645173d01363278ae4807b012400786ff063a1bd4026836909e2011c01e801a809b003c01580ab1a6d012600680391a522e7468780490232318c18e86e300721afc58c86532631012e37186532875012600680391a52343c024841b0ad62e748198c628093003c83e800d007234a45ce8c63063a003c01581b90d7e045467386e50af62c62022d07d022901062af93928073003c2fe81190056180c0dc40238e361c8c38085de801f00e40078022807734bc3248b20801f00ec01c86190372005404b800e807700540ee4039963e003400a8d3518d22e8c14780350c66195c3ea87c518260774be08637045a5dc4696403394821924565403182ea566c6bc402f8e525e02016c1151095008600681f71c31001e01086e529da07cc001800729f200b459c80571841001ea7681f90dca259c02585a5058e000c0038383006e2ce418095f30ad635ea003c003000e1cdc1638109005e00c4019832d01d2217a019d5d92be500c6b8d94ed12ce012c2d2870b09021b7c00f8eda805f2d4481985690ad62d244ca8b408043259ca76804b06be000c0fc802f00420454a7c9580805f1694adb94f908ee00b43248b5111fa2c7c81a8b39011e1a640318b4916821c2c91f402d88ee1cdc5b18a312be64444047817b0b09008639280210e4a000c98c8b508043129439a400f801e42bc010400f8042003c2d3893f01e6195c016802f006a181c30e8b18805f005400695c30006181c5ce8aed1796140c2a9402d801a008400a8003005a181c5af402dab860a3c3038d291bfe140ca9b4021801e169c49f80f30cae0054bf8802b001a092c010802d0c1234d2016c0150056000c0168b5115e25e3c971402d805600341478cc701c500869dc802b002a2e3c10282bd0001003e01580230496003c3048c68801f00ac00a800d0046092c00797f1065a331c010802d18aa2fb41be8b668043195c5f986ad0d5e0384010402d8e7a038c44e828f0f7e055457d4007802a00340e88305000d00ae00a802b001a00c4505803b2fe246040169343005e0c0c3738912805f00ac0068031141600ec934965d2fe200ca016c02b24d20034b2e802d01d200ba016c02b0062282c01d97f124d20034b2e802d00670c0c0f1402da68e0d7c01585a7127e552401880330a46282c01d918124d20034b2e8003121a1b548cb802d113100ce11a8031833600ac934800324ea010401997f1227a035496b80392ee22cac01885cb0db21b4c38e85df0a92229c15f80ba806300cc015968d000600c418340338066010601d930129da16944fc80d9208500ce01592690d5a0034b2e934327725aec00180e900630de415e95fc805f5aec9dc402d815201bc08a889912e2244c4e180650ba6159c08d402b805610d49e7402b80561abc00a8c17005a01546be402d8d5e005460b80030a2a2524afe402b8d5e247c60b83031af9001e0728006805315a40654027804e36f430a841a804f2cfc0138aab005a092c0158dc5000600340148db721063722016c0271556324459f828f005a3714001800d1b6e37240e295e70fae1f6c3c2884908361414030815102ee053c07b8d49021e53bc29482ed065a2dbc09f402d8c36106a013cc91167e009c0018dc5052a193c015829d237e2eec648800d060603d46e48e5d1aea158c33f402b8c32092a013c0270496187420d4029801a37246488c011849009e59f8027123e2eea013cc911b6e070c95a87d3238a1f54147800d01ea37246ba872529a61b9479289eb1dca35242488dc28043000c8c08805067e0e749948477060e4b0200ecc590032186c642401b8b4a11bc2f64019803232043048c588033255400c8c590036185463f401b89d227e42d294ed03f203f415a80dc8033005464380970045004e0338012802f300406540158032006c00e80170372183c08c81f903f6005400f80050d7e0aa401082ff2cfa2c7c9fa80dd0c9e1b24013841a8043005c00d801d0372183c08c8019053a011c00a801f03e6001435f81991cba106c01087ff2cfa2c7c37685a50c9e336c73880278b7633b2010c01d002e06e4301801518d22844631401d802a005c00c8005003a008412187ed001a58ac4d98c691a6a2c7c68a92b50faa1f6c424801b002e006400286bf0abe07acabe841b1f720462010d62b003607cc00b8019000a0034aa9801518d203240dd9363004d007600b962b003607cc00c8005001a007400181d10fda0084aa98015004f31a469a8cdb163e4c540354021802e)))) (q (q (ReplayFast.packedGroup 6 0x3e01e800e807300f401c403b807a00ea003c03d000d008601e802082d700f4a1e406d807a01b206bc03d01ad041601e8104813b00f404e4117807a045a07cc03d01f1039601e80e480a300f402840b7807a02da048c03d012105a601e824a82cf00f42c24165807a0c2a0b0c03d2ba1057e01e91b882bb00f4977415b807a20c20abc03d2355055601e958482a300f45bf414f807a3b320a6c03d1959051e01e942c827f00f4a59413d807a0f9209dc03d1e6904e601e91a6826700f4a174131807a331a096c03d2d1104ae01e96aa825300f49c44127807a5a12092c03d2bd5048e01e8d66823f00f4adb411d807a563208dc03d2b15046601e9580821f00f44bc410d807a3732085c03d1779041e01e8bfe820700f46554101807a331207fc03d175103f601e8d4a81ef00f46b440f5807a31da079c03d1ad503c601e8d5681df00f466140ed807a3692075c03d1c4103a601e8be681cf00f470040e3807a372a070c03d171d037e01e8bb481b300f459c40d5807a2d92069c03d16a1034601e8b08819f00f45b140cd807a2d9a064c03d1c05031601e8bd0818700f466440c1807a389205fc03d1ad902ee01e8c54816b00f46e840b3807a381a058c03d17d902be01e8daa815b00f462640a9807a3062053c03d15f5028601e8c50813f00f45bd409b807a308204cc03d15e1024e01e8be8811f00f45a04089807a388a042c03d1b4d020e241801080fb0a3c5c6407b8c5a004203cd3e5002101d61d391ff2fa101ce2a4801080df1a44008406b88fa436491c813b2b3501a6272800480cf4ac47584039996a003470c80391bf22d640338c4280732d6401c800d00d200442ac8e19188601f4600851b1a7e1f5483a962d1d9a556ca174039801a01a4008806d037601ac6218afd00de00e4347406b801a01a470c8df92c0240cc035406f801a01a4008855918862bf403e8ff10d1d01a670c8c4315fa01cc6e086f30e4a01a45ac87d5051e56c432b806f0906366c89a942f2c5250b2037c0690faa1f142a5816f00dd01ce6218e190a8a05bc03487d50f8a01be435806a80d330045ac4067996a0c6c2be828f2b9e13043ea87d31b821f148e280671abe01a42178cb50636573c0338d5f0fa6471414784c11b8250b431680112e5a01ae00a8bd880d332d418d86b70d7a41d491b95ff090258048cb91c080cf1f4c8e287d50f8a1f7465a831b0e4a15f432a855d0186212c6cd86b70d7a48dcb788ccf2c0101360268045191d01360268065807a3252031c6451095013e01f8010809b00ac00d8c9280971b8c320402d982e00b2024c5050009010600a80548077195c32e8146804b112c002401f86ca0012008c011007a001400f86151bc1007e00a8005002200340418725003e0104181803b0092139427b804d141600945dc8c8b16760c74025404d9b5a51646e94049803e2cc400680830022007c00e80151756360402083030e4a012c4f0811480770104181801f002200ec6c089f90bfa360a01dc0050c2a0104181801f002a00440068083178232648a3831d007606dc0e18dd30a4a51645869166807700340418c99002a2f0418e86e521ba51cc3ea87d70fa61f143df91c5297e30acbe78bfb00763772022c6150009010600f8015000a004400680830c2a2f0464c8ab51b020c740dd84ff01f60184ab0833a803f0014008801f0c2a18246ee89f901ea005402a962f056e19da008c0450022010400d8cfe8083004400a8005008a186c14e800d01061c945a38bc3193e0cc4020831d2876011e1968e60802300f402280050022186c6f64011808a004400d8485033e525200dc61b0009004602280050022186c64f4011808a0a7400a803d001a020c392801100360f940238d871cba1dc4182401b802a00140068083003601245a38b3121660de44b38b4280930034041861b17863614af988631e8a147c517401b802a003400d80828023003404180150022006e18e92c2802300340418725007a011400a86e5008e01245a38ae901e242ccba286f500222d0c5a286570dfe006a024c00d01061c9402280150dca50ecae7857b168a1f545e187c5006a195cbb8822d2f9e30ba023cb491bda564c2bd4045807a003404187250056000c5a48dd92b16001400a8bc52b26328437a95f30c6641bc2b795d90faa1f5c3ed87dd0f7e212402280471b0e1b947728de9012e039a023c63d280901163d8879116920a3c6a78ed100fe3c9406181771d36064c35e81f5015a0b32020c2d3168d00f630e8004807708b432b86232fea377a01cc0fb1b3500b60f397f4801f46ac6d2400986364b2a002c00f007200240068015000a149407a83030e3e1bfc6948c63173a339c2b1831d0dca099401d8b190056194c08c40058012003c01694590836001400a800d007213a46948c63181a2e740dd813c80770054006832d1132011c092402d801e177c00794f50013005401d803d005a002408c81f715fd00f6006832d1132003c87c8303000a07443f690aa80770124094800e801300b462f8b7d129e00346358049001e00ac2d280fd03722fbc004875b08363174244818d1f4500b6006802d1a2e012400786bf038600ec08c802b053a06e4590804700ea392c72e830303a100ee0e1855f001e1bfc35f86e3007a06e4055890d164200ec026403da0aa1f740ad402d8082) (q (ReplayFast.packedGroup 6 0x133c04f4029851e57cc9a6802880cf0364053866d01a500fe0068131000600f432480a701a2034c066809901ce1bd4153800702be3e32018c02d029200c403d8122806302840b880510202028406a8c010faa1f14435803e805b00b401e86490062019600680150132036404780d3019a0344073808c809f005404c403182da00b60a487330b4e00b4042810d08ea019402780690b9a00340a385710062195c4ef889b105a14f41ea8066806305240168085021a0194027800d028e15c42d387330c720f540188149005a02140868065009e00340a385710de620cc4509237029201d2034c149005a02140868065009e1ccc1af806920c22044415809d07aa5464028409d8e660524016810d06be0214034906110224714032804f27c2195c4ef8050809f1ccc0278011019e051c9f0806906be1bcc32b90611022471439e8075813a0282032c149005a043404280c900ea00449f08657019e0d7c0328050819f00449f085a70c7e09f490785cc80eb05240168e17010a169c399807506be172203ac0c9021a159c830881102820592016c0030a4e3ccc0068b8100ea005404b8131005a0cb40b4913123120814067810a82ef15a403d41498d3600340a3813d0c9e0344321803d002a0264ad3803b045a5f040a4417592c2398a0b9c7271c6a38a401e40e583a203948644095807a049404a416f801a41f400a8131065a1e2c036830500c23ce20b3c09125690546372815082cb05a437b80cf2449057e102816882bb18cc04941558cba05a20a8c55523ad050641591c50b5a0324086814107aa18e47d9865722f203020a4c0a70c9e02820a3c0cd0c9e03020a0c0c92362043209dc0bf00fe033209cc1c31c5d04a6277856b063a0502093c0830959047608e80b30ace02d208dc725111220ac16d93f90de20f54be8816880e7020c039400587a2001208cc3bf000901860308004822f1824002410f87960012077c4ff000903b6275800480230fa400840eb89120042032c4e300c900b601690e281d300346ce4067ad760a7a032c55b0bd1015600a8130809b1834002400f801e003400a8131065a0014033806d00aa018479c400f801e0134a38806480cf003c026919d00cb1564008405782d217ec002403f802a024a007c04d00ae00e40018139001e00fc2b180d9002a007401a80de80af019401e805703ee158c06c406580ce183c0324067827205441f494430099015e01f85630136007402b80d8807f01340a8803f0ac602ba032c5630109003e0268151007e195c3458563001d0136031811b023204541bc8397007a013439994f902ba217c0b483d524ce0c6c0aa4063808a00e2026c00d0abe02ca009c0050206004c01e80630c2a00e2009c103002a0384006809100ca039c32a8105009a004a032c103001a02443928005003200e437180650b060134033810480cb006401c86e3020600340488725000a0194082844900cf0d8c77380e680cb040c0068091002a0384009c01300221d6c0834063803219240734013801a024400a80e10dea0394031878b003a04c408392370026019a031c155001a024400a800500ca018c074803c80c70554081800d01221c9407280eb113622845b9801d0ee200e4371806281d703bc04840e9910e040c00283e9232e58a442f848f0cae56a400e85270bd2176c1d691a0809b040c093856b0c5a013200cc01b027600340488725002a001407481c301c2055437a80eb00321b9489a8735111e226c3e68b73009a03b4093854502de04c4758810681db003407640eb802a003404880e501d2070c08480eb01ef049c2b58995009903ae006801501d2024407281c30ee204240028105089203ac44d80ef81c21bd4076c131246d03ae073810500fe055404887250ffa60240a4840d06be4f9409381651c5238ea074c00d01221c9407280c502061bd418e80d30c660a3c3ea87d70f6244d43df80370ee20464082884b1d361af40f982cb29da045a073c1c301a1004e0028013018a040caf980d2802713dc00980e12e66070c923401389ee125408a86f510ca25bc4d0889b1142043c0cb81bd02fe204c5b9849b01ce1b3c23d847906ce19c43aa82010025039e27b8495022a126425086c302fe2682071c6e517aa2d4c7068caf1ab21c9418e9702819f0e4400240ad88920012044c00d01664c64061403d807a006c075406b865a454201ec06b09c2038c03584e1019e00f4077800d011203dc07680e7000a005428280e900da40cc4d7812880d703bc067806b01ee159407680e7038602b2076c56501de00340928003007206043dc828280d701ac071d55b01c501ae03580e382e6039c077800d011240cc094815f02cd02b600280ef001a0224224858f063a05ca035c0ef019e00f4006812500061484289803900da038c0dd806b01ee2b0cb04406b800600e43718005028e1a6c077803d001a022409283fb00d600440568ce102e501ae3798559005e15c44449517103e2954415831f00d500f601e801101da048c05681470006039c077800d0112070c2fc80e302e6057e0778545015a05bc14540ed819e03b4372815f015a003409280ef10961f546008088807b00340448533007a04a406780ef001a0224af98173802a03a201ec03d028e05b60018122807b03bc06780ed0aaa1b940068089024a212c3ea8c010159) (ReplayFast.packedGroup 6 0x148b24007802a000c4fc8003000e00ac14e800721c635f2003c00d001d00060008015001a001c007c04514f1001e0018001002a0034003805f00c2003c015812f053a299c4db89131e5e0164148807c80030054006832d002a003c000925d03c500060078003025e26dc05e8000801f000c0978003000e0054006832d28b2003c28f814b239a0054006824500be018479e400f8006001c00a9459001a003c4b8824500be018479e966301460ea479d8219003e2ab40158a78801f0054006832d001e0b1436e86d72eee074a007c007002a00341968f6d0426074a003c9e10007018c003816f001a005c00180250022003c06180bf016a02cc056828f01da2882007c011005a001c0108109004a018c00b8003001a05bc392800f023a01cc0418079024e0f5471e835f02c6004c078807f081e195400c8e2e8027004c008802d0042001c084816f00c6005c001800d001e0474093816300f20d7c01280831c7a1c942b580fd01f202b409c8c448027003c00380210212018c00b8003005d003e00680550022018c00b8003001a001c0b7801501ae48dc45188a10fba212400795cf0025003e03180170006003c003816f0676040c44385888023018c00b8003001a001c00a816f019a0044014402d801a015400a832d005a45440128031051e03d2018c00d000e018c010810900aa00541968e65027e005c001800f02de035c32a808928762254017c0f7020500b60038063002a00341968055004a005c001816f24d23a8486191690032024408286550021008603180170006001c00a816f060a13cc010402580c6005c001800702de1dc42978f44802f00340038063002a04f414e80170ee20c1402a806a802f005c00d80d4802f00c40ad829d027a00340078007002a05bc00b80f501fa03fc07995f32cae0c7401a867f0ae200f4730806f253e00ea00bc0250036005a012c0250062056c14e813d001a003c00a810101260c7433f8e611c66497c0434025805e00b414e813d00c6009401c86bb19b900e60ba8e328063003400d80c0805f0a7409e800d005e018a016c29d027a0034031800706f200b4017c725027605ca016c02d00c6001c1bc815b001e0054425801b0faa0404028815d01a900b614e813d001a005402a80468053033406880d320660262010c00702de14bc072401781aa01fc079401181a615ac04740078052001c0078011010a04043728161001a0144392807523b50046010800f0052004400e800d015e0a6404d801700e24acc32b86bd20ea1f5409097708023003c014802d0dca00340618107002a04c400880e0805b0034014813f00590086006803d005e030c01086e50052196c00781072fee019a017c029004200f4393802d8dca003c02a97448043001c01e80af02ae005e00e800f0052026c0958299022601c2008c6f50022055448b40118dea1cac4448917252a195c32d97cf011600f2003c0070006018a003c02d001a00a408a8011024a001c06c80d30dca212c3ea800d019a4a6c0534007801a00b40088125002e0454014803f0dca41d4003801501bd001e0068035063a001c0a64017822a00a405786e510961f540b34011822a00b4018800d0052005c06680af0dca0a3c01797d12df600441168729239e07cca768020805f005c016803102d2016c00680af0dca033408a8029009e575c3ea8159005e0d7c0674017822a00b4014801701b200e435b86bd20ea005400c809701be05a418e88dc80731c94014812b2875005e3928115005a00c401486e510961f5401c97d10b5a004408d801701a500e63928115005200c43728889105605a4378806901a6015c01c85a700ca0b6c03d40578b72015a034c1690e4a045401486e510961f54016804f00b717f401c4057802a0442027c019256900b6014801d009e00e40018115001a030c392802c809f00340688031005207dc0838057007a013c1178077001e00f4774809507aa2d5a02bc01d006200a4083800d01861c9402b97d107aa00440b88150809f03440fb801d0052041c11782570f66214c00f89ba8063018c01880290006016c06c801d02d600dc147804f038609d493d92691d4238ba02dc0310052016c392800f005b1b9439a87cd10961ef40168067802a038202dc7250006003c372884b0faa013c053929b01a5013e392800f007f212c3ea8c01256a070c0654031801a033400680bf015e1b94061828f005204fc05d842f0166000c0108cdc805b0b1c096810701a22fec31b97cf02d24d1401e4029805200340ad8133023e000c0168655019a029c018808f014e034c2d380d101ce019c0a980eb2d6e0262018c003007e034a016c029001a02fc08f813302b6000c00a80ff01ea04140a980a8805301b40348031001a00a401c8645007a194c399872d01b2033481a80d3003e0234be881690b3e1bc4027805b011e03343788015016e00b404c404f854e013a046c3d5105e0042036c069006200a401c8645007a194c295845f01b22e0470983d50022023427080ef276601b40e586ac811b00e400f8171245101a601480390ca6029a01fc0d101ce17e2018c029029d00b61538731040a2fec33887bd0a7201ea014c031000600340168015007e025c03d81690052040c08380c30eb60382014c131005202440589411017500a603395cf0faa00a441680c501be))) (q (ReplayFast.packedGroup 5 0xe400a8f670429006e00d80fb00030084000401b80360054006832d00460a74008c1350062004481340238ee62de45f54007822e008c014804500121cdc5648caf16a60c7414786330fb621240038df3038a04a4013816f1b2e050c01780612dda3cc477184470081001e01e955b000e038c01f8d9680530114001803b0052045439b832d09c2025c01c802314f200b45fc80531962281c581402d822a195c0168df5019600dc15386e512122d32016c115005a04543928033038a4c12019c11500121c94916943b148100b600486af0d5a0a1c22380510065008e08b87370cae00b40118bd5170e00ec00184e1179200240148a4d14f204540e292350b1d008e0168657022e008c01d80290006045427080970dc61cdc02687391386012c5c586450d5a1c94223926c8097000c39b8097009a270c01d80290012017c08a87250636012c570404d807600a408a84e100121b8c35786ad050e111c026805700a2294402a80b880af1b8c5e680cb00ab1914bf44051838a01749ed404d801200ec356844709c21b8c5b48b8b14922e14322906c80472ddc5c48009149e1abc3568287088e4acc3ed884900461384014803d176233e45e5402d805a01145eb402d8e6e0024026829d065a293453c83ef00c23cc200cc0610031001e0168006809f0934003403d807a001a024c2b5000d011e00a81428083036c14e4039800e00ec0b1804103a100d601a8038805b00d4016401f92e2007c53c4003825e000a011c023000500ae0158002808304dc001403fa432000a01ec081000500ee980800280731c6c00140358e02000a018c2c1000d00be0778049006d00b600480408053000c0b78523004b0104003402180060684003401981de3d3a004c0030606001a000c001000612d40044001800204542ac8013002d00060008017003203a400e8015175e0c7401080370386009454f81d100c2050c77140259416000a010c003175e51640978d97040a0c0c0748baf0dea007418e8a9f03763e341538c1c80330054001800d000e050c181801b000625c42fb802b003a2ecc6d48c1f15421bd4153901903760184a2087d502a638ac3e2884b1b46188caff4017800600262ef80068003000c0048037026e0002009c00328b2146438080eb09b10026004801d038615f4001800d000e0bfc18181d1154a050c03089711dc50026392801d0386002400b8b2e80130054392801d03861b8c00990dd00122db200bd57d2c11004e2dc801d0ca6139c4928ae702ee3fea008c22b1d31001e00a800313f2050c0038f390022043c8b04011800e050c79c801322c6479400840138286001c08c8f388023) (q (ReplayFast.packedGroup 3 0x2ac011801b0002001402f801f00c2002a002c02b00021b940048017000a01146524005801a313c004801b0046011c9658ee3000a163c56040078002003400a81171226004400b802b001a002400a8ad7000e004a00bc02b008e00240308019007a013c0228ca51dc5004e00b8009002a293c05c80c70dea49ac0b88013157d007e010801e8047008408a401d8042007200dc02109c200d454e4011804e0a740068015065a002400d805f026a0044021801513fa02940ef89b70092002406e802480230054013800d0012006c02f832d053a008c0088145217e061c7ec4027853a002400d8015001a017c19684228047) (ReplayFast.packedGroup 1 0x20044015800d002a003c015801d0012005c0228a6e8003001c0088039001a002400a802b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39756 : (runProg 6 (evenMask 217) (s39756,get4 s39756 0) p39756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h52 h64 h68 h84 h90 h94 h100 h111
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s39756 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,Z7061,(R u1 Z4 1)⟩,⟨(R u20 Z919 20),Z4662,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1931,(R (R Z5521 u93 93) u100 100),Z1931,Z1931⟩,⟨(R u52 Z2672 52),Z5848,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z270,Z3863,(R Z7322 u28 28),Z270⟩,⟨(R u71 Z1174 71),(R Z4841 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),(R Z5612 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2862,(R Z6724 u68 68),Z2862,Z2862⟩⟩,⟨⟨Z470,(R Z4315 u93 93),Z7535,Z470⟩,⟨Z1430,(R (R Z5239 u86 86) u96 96),Z1430,Z1430⟩,⟨Z2258,(R Z5680 u100 100),Z2258,Z2258⟩,⟨(R u121 Z3047 121),(R Z6801 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4468 u96 96),Z7769,(R u14 Z654 14)⟩,⟨(R Z1759 u100 100),(R Z5434 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2461,Z5762,Z2461,Z2461⟩,⟨Z3427,Z6888,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3719,Z7100,(R u65 Z25 65)⟩,⟨(R u52 (R u20 Z977 20) 52),Z4700,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5549 u93 93),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2722,Z5869,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z322 71),Z3885,Z7373,(R u71 Z322 71)⟩,⟨(R (R Z1232 u86 86) u96 96),Z4865,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2162,(R Z5630 u96 96),Z2162,Z2162⟩,⟨(R u52 Z2885 52),(R Z6743 u68 68),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z523,Z4356,(R Z7590 u28 28),Z523⟩,⟨Z1566,(R (R Z5257 u86 86) u100 100),Z1566,Z1566⟩,⟨Z2281,(R Z5697 u100 100),Z2281,Z2281⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z6819 u28 28) u68 68),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4495 u100 100),(R Z7827 u111 111),(R u7 Z719 7)⟩,⟨Z1808,(R Z5451 u100 100),Z1808,Z1808⟩,⟨(R u57 Z2512 57),Z5781,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,Z6920,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R Z7171 u111 111),(R u65 Z66 65)⟩,⟨(R Z1075 u93 93),(R Z4778 u86 86),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2016 71),(R Z5574 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2771 u125 125),Z6175,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4008,Z7440,(R u7 Z340 7)⟩,⟨(R u90 Z1328 90),Z4885,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2210,(R Z5647 u96 96),Z2210,Z2210⟩,⟨(R u57 Z2939 57),(R Z6764 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z551,(R Z4411 u93 93),Z7638,Z551⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5283 u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2319,Z5715,Z2319,Z2319⟩,⟨Z3255,(R (R Z6843 u28 28) u68 68),Z3255,Z3255⟩⟩,⟨⟨(R u14 Z773 14),Z4554,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1829,Z5482,Z1829,Z1829⟩,⟨(R u52 Z2576 52),Z5805,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3579,Z6941,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3823,(R (R Z7254 u28 28) u111 111),(R u20 Z161 20)⟩,⟨(R u7 Z1137 7),(R Z4822 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,(R (R Z5592 u96 96) u100 100),Z2071,Z2071⟩,⟨Z2833,Z6497,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z402 1),(R Z4195 u86 86),Z7492,(R u1 Z402 1)⟩,⟨Z1376,(R (R Z5208 u86 86) u93 93),Z1376,Z1376⟩,⟨Z2242,(R Z5664 u100 100),Z2242,Z2242⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6783 u28 28) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z588,(R Z4442 u96 96),(R Z7733 u28 28),Z588⟩,⟨Z1723,(R Z5307 u86 86),Z1723,Z1723⟩,⟨(R u62 Z2365 62),Z5742,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3352,(R Z6864 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z843 65),Z4603,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,Z5501,Z1899,Z1899⟩,⟨Z2655,Z5826,Z2655,Z2655⟩,⟨Z3632,(R Z6994 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,Z7069,(R u1 Z13 1)⟩,⟨Z954,Z4674,Z954,Z954⟩,⟨Z1945,(R (R Z5525 u93 93) u100 100),Z1945,Z1945⟩,⟨(R u52 (R u20 Z2676 20) 52),Z5854,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3873,(R Z7329 u111 111),(R (R Z298 u78 78) u86 86)⟩,⟨(R u20 Z1183 20),(R Z4845 u100 100),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2121 121),(R Z5616 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2866,(R (R Z6728 u68 68) u111 111),Z2866,Z2866⟩⟩,⟨⟨(R u90 Z482 90),(R Z4320 u96 96),Z7563,(R u90 Z482 90)⟩,⟨Z1459,(R (R Z5245 u86 86) u96 96),Z1459,Z1459⟩,⟨Z2262,(R Z5685 u100 100),Z2262,Z2262⟩,⟨(R u121 Z3057 121),(R Z6806 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R Z4476 u100 100),Z7778,(R (R u14 Z673 14) u30 30)⟩,⟨(R Z1764 u100 100),(R Z5438 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2477 u64 64),Z5767,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3439,Z6892,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,Z7124,(R u65 Z29 65)⟩,⟨(R u52 (R u20 Z986 20) 52),Z4706,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u7 Z1984 7),(R Z5558 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2740,(R Z5971 u68 68),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z327 71),Z3966,(R Z7401 u28 28),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4869,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2177,(R Z5635 u96 96),Z2177,Z2177⟩,⟨(R Z2902 u64 64),(R Z6749 u68 68),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z531,Z4368,(R (R Z7594 u28 28) u111 111),Z531⟩,⟨Z1598,(R Z5264 u86 86),Z1598,Z1598⟩,⟨(R Z2290 u100 100),(R Z5701 u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6823 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4503 u100 100),(R Z7850 u111 111),(R u7 Z725 7)⟩,⟨(R Z1816 u100 100),Z5462,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2541 121),Z5787,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,Z6925,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,Z7189,(R u65 Z70 65)⟩,⟨Z1082,(R Z4800 u96 96),Z1082,Z1082⟩,⟨Z2041,(R Z5579 u93 93),Z2041,Z2041⟩,⟨(R u62 Z2781 62),Z6295,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4020,(R Z7449 u28 28),(R u7 Z344 7)⟩,⟨Z1358,Z4889,Z1358,Z1358⟩,⟨Z2219,(R Z5652 u96 96),Z2219,Z2219⟩,⟨(R u57 Z2944 57),(R (R Z6769 u28 28) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z559,(R Z4420 u93 93),(R (R Z7649 u28 28) u111 111),Z559⟩,⟨(R u1 Z1672 1),(R Z5290 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z5720,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z6849 u68 68),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z791,Z4566,Z791,Z791⟩,⟨Z1833,Z5488,Z1833,Z1833⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5810,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3594,(R Z6961 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3829,(R Z7275 u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z4826 u96 96) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2078 u100 100),(R (R Z5596 u96 96) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2843,(R Z6677 u111 111),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4206 u86 86) u100 100),(R Z7498 u111 111),(R u65 Z422 65)⟩,⟨Z1381,(R Z5214 u86 86),Z1381,Z1381⟩,⟨Z2246,(R Z5668 u100 100),Z2246,Z2246⟩,⟨(R u57 Z3019 57),(R Z6787 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z596 u68 68),(R Z4447 u96 96),(R (R Z7738 u28 28) u111 111),(R Z596 u68 68)⟩,⟨Z1729,(R (R Z5418 u93 93) u96 96),Z1729,Z1729⟩,⟨Z2404,Z5748,Z2404,Z2404⟩,⟨Z3375,(R Z6869 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),Z4616,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,Z5506,Z1905,Z1905⟩,⟨Z2659,Z5833,Z2659,Z2659⟩,⟨Z3645,Z7038,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,Z7073,(R u1 Z17 1)⟩,⟨(R Z966 u84 84),Z4684,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1950,(R (R Z5529 u93 93) u100 100),Z1950,Z1950⟩,⟨(R u52 Z2680 52),Z5858,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3877,(R Z7340 u111 111),(R u7 Z306 7)⟩,⟨(R u20 Z1195 20),Z4850,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2128 121),(R Z5620 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2873,(R Z6733 u68 68),Z2873,Z2873⟩⟩,⟨⟨Z496,Z4340,(R Z7575 u111 111),Z496⟩,⟨(R Z1470 u30 30),(R (R Z5249 u86 86) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2268,(R Z5689 u100 100),Z2268,Z2268⟩,⟨Z3069,(R Z6810 u68 68),Z3069,Z3069⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4484 u100 100),Z7798,(R (R u14 Z677 14) u30 30)⟩,⟨Z1773,(R Z5443 u100 100),Z1773,Z1773⟩,⟨Z2498,Z5771,Z2498,Z2498⟩,⟨Z3452,Z6896,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R Z7133 u28 28),(R u65 Z33 65)⟩,⟨Z1038,Z4716,Z1038,Z1038⟩,⟨(R u7 Z1992 7),(R Z5564 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2757,Z6043,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z331 71),Z3991,(R Z7413 u28 28),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),Z4875,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5639 u96 96),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z6753 u68 68),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z541,(R (R Z4376 u93 93) u100 100),Z7601,Z541⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5269 u86 86),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R Z2294 u100 100),(R Z5705 u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u62 Z3188 62),(R Z6830 u68 68),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4507 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u52 Z1821 52),Z5468,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2548 121),Z5793,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3528,Z6932,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R Z7199 u111 111),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1097 u30 30),Z4809,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2048,(R Z5584 u93 93),Z2048,Z2048⟩,⟨(R u62 Z2789 62),Z6313,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4030,(R Z7458 u111 111),(R u71 Z368 71)⟩,⟨Z1367,Z4893,Z1367,Z1367⟩,⟨Z2230,(R Z5656 u100 100),Z2230,Z2230⟩,⟨(R u57 Z2948 57),(R Z6773 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4427 u96 96),(R Z7688 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1694 65),(R Z5296 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2347 u111 111) u125 125),Z5731,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3326,(R (R Z6853 u68 68) u111 111),Z3326,Z3326⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4583,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u52 Z1837 52),Z5492,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2613,Z5816,Z2613,Z2613⟩,⟨Z3613,(R Z6972 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3837,(R Z7297 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R Z4833 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2082 u100 100),(R Z5603 u96 96),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2853,(R Z6715 u68 68),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z430 65),(R Z4223 u86 86),(R Z7512 u28 28),(R u65 Z430 65)⟩,⟨Z1388,(R Z5220 u86 86),Z1388,Z1388⟩,⟨Z2250,(R Z5672 u100 100),Z2250,Z2250⟩,⟨(R u57 Z3029 57),(R Z6792 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4452 u96 96),(R Z7747 u28 28),(R u14 Z609 14)⟩,⟨Z1738,(R Z5423 u93 93),Z1738,Z1738⟩,⟨Z2413,Z5754,Z2413,Z2413⟩,⟨Z3385,(R (R Z6875 u68 68) u111 111),Z3385,Z3385⟩⟩,⟨⟨Z859,Z4624,Z859,Z859⟩,⟨Z1919,(R (R Z5511 u93 93) u96 96),Z1919,Z1919⟩,⟨(R Z2663 u116 116),Z5837,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3661,Z7044,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,Z7078,(R u65 Z21 65)⟩,⟨(R u20 Z971 20),Z4692,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1963,(R Z5540 u93 93),Z1963,Z1963⟩,⟨(R u52 (R u20 Z2684 20) 52),Z5862,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u71 Z318 71),Z3881,(R Z7355 u28 28),(R u71 Z318 71)⟩,⟨(R u20 Z1200 20),Z4857,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2157,(R Z5626 u96 96),Z2157,Z2157⟩,⟨Z2877,(R Z6739 u68 68),Z2877,Z2877⟩⟩,⟨⟨Z515,Z4348,Z7582,Z515⟩,⟨Z1554,(R (R Z5253 u86 86) u100 100),Z1554,Z1554⟩,⟨Z2274,(R Z5693 u100 100),Z2274,Z2274⟩,⟨Z3107,(R Z6814 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z710 7),(R Z4488 u100 100),Z7808,(R u7 Z710 7)⟩,⟨Z1790,(R Z5447 u100 100),Z1790,Z1790⟩,⟨(R (R Z2505 u111 111) u128 128),Z5775,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3458,Z6901,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,Z7154,(R u1 Z38 1)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4732,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u7 Z1997 7),(R Z5569 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6065,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z3999 u96 96),(R Z7424 u28 28),(R u7 Z335 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4881,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2196,(R Z5643 u96 96),Z2196,Z2196⟩,⟨(R u57 Z2935 57),(R Z6757 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z546,(R Z4400 u93 93),Z7622,Z546⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5275 u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2308,Z5710,Z2308,Z2308⟩,⟨Z3231,(R (R Z6839 u28 28) u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u14 Z761 14),Z4518,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1825,Z5473,Z1825,Z1825⟩,⟨Z2560,Z5799,Z2560,Z2560⟩,⟨Z3534,Z6937,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3803,Z7239,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z4814 u93 93) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2058,(R (R Z5588 u96 96) u100 100),Z2058,Z2058⟩,⟨Z2826,(R Z6409 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z387,Z4042,(R Z7483 u111 111),Z387⟩,⟨Z1372,Z4898,Z1372,Z1372⟩,⟨(R Z2238 u111 111),(R Z5660 u100 100),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2961 121),(R Z6778 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z578,(R Z4435 u96 96),(R Z7693 u28 28),Z578⟩,⟨(R u65 Z1701 65),(R Z5301 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5738,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3337,(R Z6858 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),Z4596,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z5497,Z1893,Z1893⟩,⟨(R u52 Z2623 52),Z5821,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3617,Z6983,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3858,Z7302,(R u14 Z261 14)⟩,⟨(R u71 Z1167 71),(R Z4837 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2091 57),(R Z5608 u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2857,(R Z6720 u68 68),Z2857,Z2857⟩⟩,⟨⟨(R u14 Z441 14),(R Z4244 u86 86),(R Z7522 u28 28),(R u14 Z441 14)⟩,⟨Z1392,(R (R Z5232 u86 86) u93 93),Z1392,Z1392⟩,⟨Z2254,(R Z5676 u100 100),Z2254,Z2254⟩,⟨(R u57 Z3033 57),(R (R Z6796 u28 28) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4461 u96 96),(R (R Z7751 u28 28) u111 111),(R (R Z649 u78 78) u93 93)⟩,⟨Z1755,(R Z5428 u93 93),Z1755,Z1755⟩,⟨Z2426,Z5758,Z2426,Z2426⟩,⟨Z3413,Z6884,Z3413,Z3413⟩⟩,⟨⟨(R u90 Z899 90),Z4648,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1923,(R (R Z5515 u93 93) u96 96),Z1923,Z1923⟩,⟨(R u52 Z2668 52),Z5841,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3668,Z7056,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,Z7063,(R u1 Z5 1)⟩,⟨(R u20 Z922 20),Z4667,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1937,(R (R Z5522 u93 93) u100 100),Z1937,Z1937⟩,⟨(R u52 (R u20 Z2673 20) 52),Z5850,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3864,Z7323,(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1175 71),(R Z4842 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),(R Z5613 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2863,(R Z6725 u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u90 Z476 90),(R Z4316 u93 93),(R Z7536 u111 111),(R u90 Z476 90)⟩,⟨(R u90 Z1436 90),(R (R Z5241 u86 86) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2259,(R Z5681 u100 100),Z2259,Z2259⟩,⟨(R u121 Z3048 121),(R Z6802 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4470 u100 100),Z7772,(R u14 Z656 14)⟩,⟨(R Z1760 u100 100),(R Z5435 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2463,Z5763,Z2463,Z2463⟩,⟨Z3430,Z6889,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3722,Z7101,(R u65 Z26 65)⟩,⟨(R u52 (R u20 Z980 20) 52),Z4702,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5550 u93 93),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2723,Z5871,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z324 71),Z3886,(R Z7385 u111 111),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z4866,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2164,(R Z5631 u96 96),Z2164,Z2164⟩,⟨Z2888,(R Z6744 u68 68),Z2888,Z2888⟩⟩,⟨⟨Z525,Z4359,(R Z7591 u28 28),Z525⟩,⟨Z1569,(R Z5258 u86 86),Z1569,Z1569⟩,⟨Z2284,(R Z5698 u100 100),Z2284,Z2284⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z6820 u68 68),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4496 u100 100),(R Z7837 u111 111),(R u7 Z720 7)⟩,⟨(R Z1813 u100 100),(R Z5452 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z2518 57),Z5783,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,(R Z6922 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,Z7175,(R u65 Z67 65)⟩,⟨Z1077,(R Z4781 u86 86),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z5575 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2774 62),(R Z6193 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4010,(R Z7444 u28 28),(R u7 Z341 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4886,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2212,(R Z5648 u96 96),Z2212,Z2212⟩,⟨(R u57 Z2940 57),(R Z6766 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z553,(R Z4415 u93 93),Z7639,Z553⟩,⟨Z1659,(R Z5287 u86 86),Z1659,Z1659⟩,⟨Z2320,Z5716,Z2320,Z2320⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z6844 u28 28) u68 68),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z774 14),Z4556,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u52 Z1830 52),Z5485,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2579,Z5807,Z2579,Z2579⟩,⟨Z3589,Z6942,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z163,Z3824,Z7258,Z163⟩,⟨(R u7 Z1139 7),(R Z4823 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2072,(R (R Z5593 u96 96) u100 100),Z2072,Z2072⟩,⟨Z2834,Z6513,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z415 65),(R Z4196 u86 86),Z7494,(R u65 Z415 65)⟩,⟨Z1377,(R (R Z5209 u86 86) u96 96),Z1377,Z1377⟩,⟨Z2243,(R Z5665 u100 100),Z2243,Z2243⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6784 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z591,(R Z4443 u96 96),(R Z7734 u28 28),Z591⟩,⟨Z1724,(R Z5308 u86 86),Z1724,Z1724⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5744,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3353,(R Z6865 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),Z4612,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1900,Z5502,Z1900,Z1900⟩,⟨Z2656,Z5830,Z2656,Z2656⟩,⟨Z3633,(R Z6997 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,Z7070,(R u1 Z14 1)⟩,⟨Z958,Z4675,Z958,Z958⟩,⟨Z1946,(R (R Z5526 u93 93) u100 100),Z1946,Z1946⟩,⟨(R u52 Z2677 52),Z5855,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z302 7),Z3874,Z7332,(R u7 Z302 7)⟩,⟨Z1184,(R Z4846 u100 100),Z1184,Z1184⟩,⟨(R u121 Z2123 121),(R Z5617 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2868,(R Z6730 u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u90 Z486 90),(R Z4322 u100 100),(R Z7568 u28 28),(R u90 Z486 90)⟩,⟨Z1461,(R (R Z5246 u86 86) u96 96),Z1461,Z1461⟩,⟨Z2264,(R Z5686 u100 100),Z2264,Z2264⟩,⟨(R u121 Z3058 121),(R Z6807 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u14 Z674 14),(R Z4477 u100 100),(R Z7779 u111 111),(R u14 Z674 14)⟩,⟨Z1765,(R Z5439 u96 96),Z1765,Z1765⟩,⟨(R Z2478 u64 64),Z5768,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3443,Z6893,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7128 u28 28),(R u65 Z30 65)⟩,⟨(R u52 (R u20 Z989 20) 52),Z4707,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u7 Z1986 7),(R Z5560 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2741,(R Z5993 u68 68),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z328 71),(R Z3983 u86 86),Z7402,(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4871,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5636 u96 96),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2914,(R Z6750 u68 68),Z2914,Z2914⟩⟩,⟨⟨Z535,(R (R Z4371 u93 93) u96 96),(R Z7596 u28 28),Z535⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5265 u86 86),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2291,(R Z5702 u100 100),Z2291,Z2291⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6825 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4504 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1817,Z5465,Z1817,Z1817⟩,⟨(R u121 Z2542 121),Z5788,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,Z6927,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,Z7191,(R u65 Z71 65)⟩,⟨Z1083,(R Z4801 u100 100),Z1083,Z1083⟩,⟨Z2042,(R Z5580 u93 93),Z2042,Z2042⟩,⟨(R u62 Z2783 62),Z6305,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4022,(R (R Z7450 u28 28) u111 111),(R u71 Z362 71)⟩,⟨(R Z1363 u28 28),Z4890,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2223,(R Z5653 u100 100),Z2223,Z2223⟩,⟨(R u57 Z2945 57),(R Z6770 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z561,(R (R Z4422 u96 96) u100 100),Z7654,Z561⟩,⟨(R u1 Z1675 1),(R Z5291 u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z5723,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z6850 u68 68),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z802,Z4570,Z802,Z802⟩,⟨(R u52 Z1834 52),Z5489,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z5812,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3595,Z6962,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,Z7293,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z4828 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u100 100),(R (R Z5597 u96 96) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2848,(R Z6705 u111 111),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4208 u86 86) u100 100),Z7500,(R u65 Z424 65)⟩,⟨Z1384,(R Z5216 u86 86),Z1384,Z1384⟩,⟨Z2247,(R Z5669 u100 100),Z2247,Z2247⟩,⟨(R u57 Z3020 57),(R Z6788 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z597 u68 68),(R Z4448 u96 96),(R Z7741 u28 28),(R Z597 u68 68)⟩,⟨Z1734,(R (R Z5419 u93 93) u100 100),Z1734,Z1734⟩,⟨Z2407,Z5750,Z2407,Z2407⟩,⟨Z3380,(R Z6870 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z853 65),Z4618,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1909,Z5507,Z1909,Z1909⟩,⟨(R Z2660 u116 116),Z5834,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3647,Z7040,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,Z7074,(R u1 Z18 1)⟩,⟨(R Z967 u84 84),Z4687,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1951,(R (R Z5530 u93 93) u100 100),Z1951,Z1951⟩,⟨(R u52 (R u20 Z2681 20) 52),Z5859,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u7 Z314 7),Z3878,Z7349,(R u7 Z314 7)⟩,⟨Z1196,Z4852,Z1196,Z1196⟩,⟨Z2131,(R Z5622 u96 96),Z2131,Z2131⟩,⟨Z2874,(R Z6735 u68 68),Z2874,Z2874⟩⟩,⟨⟨Z499,Z4342,(R Z7578 u28 28),Z499⟩,⟨(R Z1471 u30 30),(R (R Z5250 u86 86) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2269,(R Z5690 u100 100),Z2269,Z2269⟩,⟨Z3071,(R Z6811 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z4485 u100 100),Z7799,(R (R u14 Z678 14) u30 30)⟩,⟨Z1779,(R Z5444 u100 100),Z1779,Z1779⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z5772,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3454,Z6897,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,Z7139,(R u65 Z34 65)⟩,⟨Z1041,Z4723,Z1041,Z1041⟩,⟨(R u7 Z1993 7),(R Z5565 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2758,Z6057,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z332 71),(R Z3994 u93 93),Z7418,(R u71 Z332 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4876,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5640 u96 96),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z6754 u28 28) u68 68),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z543,(R Z4392 u93 93),(R Z7602 u111 111),Z543⟩,⟨(R Z1604 u96 96),(R Z5270 u86 86),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2295,(R Z5706 u100 100),Z2295,Z2295⟩,⟨(R u62 Z3191 62),(R Z6831 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4508 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,Z5470,Z1822,Z1822⟩,⟨(R u121 Z2550 121),Z5794,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3530,Z6933,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,(R Z7217 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u30 30),Z4811,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2052,(R Z5585 u93 93),Z2052,Z2052⟩,⟨(R u62 Z2790 62),Z6325,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4031,Z7464,(R u71 Z369 71)⟩,⟨Z1368,Z4894,Z1368,Z1368⟩,⟨Z2235,(R Z5657 u100 100),Z2235,Z2235⟩,⟨(R u121 Z2955 121),(R Z6774 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z573,(R Z4431 u96 96),(R Z7689 u28 28),Z573⟩,⟨(R u65 Z1695 65),(R Z5298 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2351 62),Z5732,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3328,(R Z6855 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4584,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u52 Z1838 52),Z5493,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2618 52),Z5817,(R u52 Z2618 52),(R u52 Z2618 52)⟩,⟨Z3614,Z6973,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3840,Z7298,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R Z4834 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z5604 u96 96),Z2083,Z2083⟩,⟨Z2854,(R Z6716 u68 68),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z431 65),(R Z4227 u86 86),Z7513,(R u65 Z431 65)⟩,⟨Z1389,(R Z5221 u86 86),Z1389,Z1389⟩,⟨Z2251,(R Z5673 u100 100),Z2251,Z2251⟩,⟨(R u57 Z3030 57),(R Z6793 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z625,(R Z4455 u96 96),(R Z7748 u28 28),Z625⟩,⟨Z1743,(R Z5424 u93 93),Z1743,Z1743⟩,⟨Z2417,Z5755,Z2417,Z2417⟩,⟨Z3386,(R (R Z6878 u68 68) u111 111),Z3386,Z3386⟩⟩,⟨⟨Z864,Z4631,Z864,Z864⟩,⟨Z1920,(R (R Z5512 u93 93) u96 96),Z1920,Z1920⟩,⟨(R Z2664 u116 116),Z5838,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3663,Z7049,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,Z7084,(R u65 Z22 65)⟩,⟨(R u20 Z973 20),Z4695,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5544 u93 93),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u52 (R u20 Z2685 20) 52),Z5864,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨(R u71 Z319 71),Z3882,(R Z7358 u28 28),(R u71 Z319 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z4859,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2159,(R Z5627 u96 96),Z2159,Z2159⟩,⟨Z2878,(R Z6740 u68 68),Z2878,Z2878⟩⟩,⟨⟨Z518,Z4350,Z7584,Z518⟩,⟨Z1557,(R (R Z5254 u86 86) u100 100),Z1557,Z1557⟩,⟨Z2275,(R Z5694 u100 100),Z2275,Z2275⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z6815 u68 68) u111 111),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4490 u100 100),Z7822,(R u7 Z713 7)⟩,⟨Z1791,(R Z5448 u100 100),Z1791,Z1791⟩,⟨(R (R Z2506 u110 110) u128 128),Z5777,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3469,Z6902,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3753,(R Z7155 u111 111),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),(R (R Z4771 u86 86) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u71 Z2007 71),(R Z5570 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6089 u111 111),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4002 u100 100),Z7430,(R u7 Z337 7)⟩,⟨(R u90 Z1322 90),Z4882,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2198,(R Z5644 u96 96),Z2198,Z2198⟩,⟨(R u57 Z2936 57),(R Z6758 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z547,(R Z4403 u93 93),(R Z7627 u111 111),Z547⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5277 u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2310,Z5711,Z2310,Z2310⟩,⟨(R Z3232 u64 64),(R (R Z6840 u28 28) u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z770 14),Z4530,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u52 Z1826 52),Z5476,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2561 52),Z5800,(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3572,Z6938,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,(R Z7248 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R Z4817 u93 93),Z1129,Z1129⟩,⟨Z2059,(R (R Z5589 u96 96) u100 100),Z2059,Z2059⟩,⟨Z2827,(R Z6411 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z389 1),Z4044,Z7485,(R u1 Z389 1)⟩,⟨Z1373,Z4899,Z1373,Z1373⟩,⟨Z2239,(R Z5661 u100 100),Z2239,Z2239⟩,⟨(R u121 Z2962 121),(R Z6779 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z579,(R Z4437 u96 96),Z7704,Z579⟩,⟨(R u65 Z1703 65),(R Z5304 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2360 62),Z5739,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3339,(R Z6859 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z817 1),Z4598,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z5498,Z1894,Z1894⟩,⟨Z2632,Z5822,Z2632,Z2632⟩,⟨Z3618,Z6988,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u14 Z262 14),Z3859,Z7303,(R u14 Z262 14)⟩,⟨(R u71 Z1169 71),(R Z4838 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2093 57),(R Z5609 u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2858,(R (R Z6721 u28 28) u68 68),Z2858,Z2858⟩⟩,⟨⟨(R u14 Z453 14),(R Z4247 u86 86),(R Z7523 u28 28),(R u14 Z453 14)⟩,⟨Z1393,(R (R Z5233 u86 86) u93 93),Z1393,Z1393⟩,⟨Z2255,(R Z5677 u100 100),Z2255,Z2255⟩,⟨(R u57 Z3034 57),(R Z6797 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4463 u96 96),(R Z7753 u28 28),(R (R Z650 u78 78) u93 93)⟩,⟨Z1756,(R Z5429 u93 93),Z1756,Z1756⟩,⟨Z2427,Z5759,Z2427,Z2427⟩,⟨Z3422,Z6885,Z3422,Z3422⟩⟩,⟨⟨(R u90 Z910 90),Z4650,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1924,(R (R Z5516 u93 93) u96 96),Z1924,Z1924⟩,⟨(R u52 Z2669 52),Z5844,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3670,(R Z7058 u28 28),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3679,Z7064,(R u1 Z7 1)⟩,⟨(R u20 Z926 20),Z4668,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1939,(R (R Z5523 u93 93) u100 100),Z1939,Z1939⟩,⟨(R u52 Z2674 52),Z5851,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R Z295 u78 78),Z3866,Z7325,(R Z295 u78 78)⟩,⟨Z1177,(R Z4843 u100 100),Z1177,Z1177⟩,⟨(R u121 Z2117 121),(R Z5614 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2864,(R Z6726 u68 68),Z2864,Z2864⟩⟩,⟨⟨(R u90 Z480 90),(R Z4318 u96 96),Z7538,(R u90 Z480 90)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5242 u86 86) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2260,(R Z5682 u100 100),Z2260,Z2260⟩,⟨(R u121 Z3055 121),(R (R Z6803 u68 68) u111 111),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4472 u100 100),(R Z7773 u111 111),(R u14 Z657 14)⟩,⟨(R Z1761 u100 100),(R Z5436 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2472,Z5765,Z2472,Z2472⟩,⟨Z3434,Z6890,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,Z7107,(R u65 Z27 65)⟩,⟨(R u20 Z982 20),Z4703,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1977,(R Z5554 u93 93),Z1977,Z1977⟩,⟨Z2729,Z5872,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z325 71),(R Z3922 u96 96),(R Z7392 u111 111),(R u71 Z325 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z4867,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2166,(R Z5632 u96 96),Z2166,Z2166⟩,⟨(R u52 Z2890 52),(R (R Z6745 u68 68) u111 111),(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨Z526,Z4364,(R Z7592 u28 28),Z526⟩,⟨Z1579,(R Z5262 u86 86),Z1579,Z1579⟩,⟨Z2287,(R Z5699 u100 100),Z2287,Z2287⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6821 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4500 u100 100),(R Z7843 u111 111),(R u7 Z722 7)⟩,⟨(R Z1814 u100 100),(R Z5453 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2535 121),Z5784,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,Z6923,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,Z7179,(R u65 Z68 65)⟩,⟨Z1079,(R Z4782 u86 86),Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R Z5576 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2777 62),Z6217,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4014,(R Z7445 u28 28),(R u7 Z342 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z4887,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2215,(R Z5650 u96 96),Z2215,Z2215⟩,⟨(R u57 Z2941 57),(R Z6767 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z555,(R Z4416 u93 93),(R Z7646 u28 28),Z555⟩,⟨(R u1 Z1663 1),(R Z5288 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2321,Z5718,Z2321,Z2321⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R (R Z6845 u28 28) u68 68) u111 111),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z777,Z4557,Z777,Z777⟩,⟨Z1831,Z5486,Z1831,Z1831⟩,⟨Z2585,Z5808,Z2585,Z2585⟩,⟨Z3591,Z6950,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3825,Z7261,Z194⟩,⟨(R u7 Z1141 7),(R Z4824 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2076,(R (R Z5594 u96 96) u100 100),Z2076,Z2076⟩,⟨Z2836,(R Z6533 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4199 u86 86) u93 93),Z7496,(R u65 Z418 65)⟩,⟨Z1378,(R (R Z5210 u86 86) u100 100),Z1378,Z1378⟩,⟨Z2244,(R Z5666 u100 100),Z2244,Z2244⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6785 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z593 u68 68),(R Z4444 u96 96),(R Z7736 u28 28),(R Z593 u68 68)⟩,⟨Z1726,(R Z5310 u86 86),Z1726,Z1726⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5745,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3355,(R (R Z6866 u68 68) u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z847 65),Z4614,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z5503,Z1902,Z1902⟩,⟨Z2657,Z5831,Z2657,Z2657⟩,⟨Z3642,Z7003,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,Z7071,(R u1 Z15 1)⟩,⟨Z961,Z4676,Z961,Z961⟩,⟨Z1948,(R (R Z5527 u93 93) u100 100),Z1948,Z1948⟩,⟨(R u52 Z2678 52),Z5856,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3875,(R Z7333 u28 28),(R u7 Z304 7)⟩,⟨(R u20 Z1187 20),(R Z4847 u100 100),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2125 121),(R Z5618 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2869,(R Z6731 u68 68),Z2869,Z2869⟩⟩,⟨⟨(R Z488 u78 78),Z4330,Z7569,(R Z488 u78 78)⟩,⟨Z1464,(R (R Z5247 u86 86) u100 100),Z1464,Z1464⟩,⟨Z2266,(R Z5687 u100 100),Z2266,Z2266⟩,⟨(R u121 Z3059 121),(R (R Z6808 u28 28) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4478 u100 100),(R Z7788 u111 111),(R (R u14 Z675 14) u30 30)⟩,⟨Z1767,(R Z5440 u96 96),Z1767,Z1767⟩,⟨(R Z2479 u64 64),Z5769,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3446,Z6894,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7129 u28 28),(R u65 Z31 65)⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z5562 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2743,(R (R Z6017 u68 68) u111 111),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z329 71),(R Z3984 u86 86),(R Z7408 u111 111),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4872,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5637 u96 96),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z6751 u68 68),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z538,(R (R Z4372 u93 93) u96 96),Z7598,Z538⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5266 u86 86),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R Z2292 u100 100),(R Z5703 u100 100),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u62 Z3181 62),(R (R Z6826 u68 68) u111 111),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4505 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1819,Z5466,Z1819,Z1819⟩,⟨(R u121 Z2544 121),Z5790,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,Z6928,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3764,(R Z7192 u28 28),(R Z87 u68 68)⟩,⟨Z1086,Z4807,Z1086,Z1086⟩,⟨Z2044,(R Z5582 u93 93),Z2044,Z2044⟩,⟨(R u62 Z2786 62),(R Z6309 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4026,(R Z7452 u28 28),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z4891,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2224,(R Z5654 u100 100),Z2224,Z2224⟩,⟨(R u57 Z2946 57),(R Z6771 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z564,(R (R Z4423 u96 96) u100 100),Z7656,Z564⟩,⟨(R u65 Z1689 65),(R Z5292 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z5729,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3319,(R Z6851 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4571,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u52 Z1835 52),Z5490,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5814,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3596,Z6965,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,Z7294,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z4829 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2080,(R Z5600 u96 96),Z2080,Z2080⟩,⟨Z2850,(R Z6713 u68 68),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z427 65),(R Z4215 u86 86),Z7501,(R u65 Z427 65)⟩,⟨Z1385,(R Z5217 u86 86),Z1385,Z1385⟩,⟨Z2248,(R Z5670 u100 100),Z2248,Z2248⟩,⟨(R u57 Z3021 57),(R Z6789 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z598 u68 68),(R Z4450 u96 96),(R Z7743 u28 28),(R Z598 u68 68)⟩,⟨Z1735,(R Z5421 u93 93),Z1735,Z1735⟩,⟨Z2409,Z5752,Z2409,Z2409⟩,⟨Z3382,(R (R Z6871 u68 68) u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z854 65),Z4619,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1911,Z5508,Z1911,Z1911⟩,⟨(R Z2661 u116 116),Z5835,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3649,Z7042,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,Z7075,(R u65 Z19 65)⟩,⟨(R Z968 u84 84),Z4688,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1954,(R (R Z5531 u93 93) u100 100),Z1954,Z1954⟩,⟨(R u52 (R u20 Z2682 20) 52),Z5860,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R u7 Z316 7),Z3879,(R Z7353 u28 28),(R u7 Z316 7)⟩,⟨Z1197,Z4854,Z1197,Z1197⟩,⟨Z2136,(R Z5623 u96 96),Z2136,Z2136⟩,⟨Z2875,(R Z6737 u68 68),Z2875,Z2875⟩⟩,⟨⟨Z503,Z4343,Z7579,Z503⟩,⟨(R Z1472 u30 30),(R (R Z5251 u86 86) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2271,(R Z5691 u100 100),Z2271,Z2271⟩,⟨(R u52 Z3079 52),(R Z6812 u68 68),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z705,(R Z4486 u100 100),(R Z7800 u111 111),Z705⟩,⟨Z1787,(R Z5445 u100 100),Z1787,Z1787⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z5773,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3455,(R Z6898 u111 111),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,Z7141,(R u1 Z36 1)⟩,⟨Z1044,Z4724,Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R Z5566 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2761,Z6059,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z333 71),(R Z3996 u93 93),Z7419,(R u71 Z333 71)⟩,⟨(R u90 Z1316 90),Z4877,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2189,(R Z5641 u96 96),Z2189,Z2189⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z6755 u68 68),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z544,(R Z4396 u93 93),Z7612,Z544⟩,⟨(R Z1605 u93 93),(R Z5271 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2299,(R Z5707 u100 100),Z2299,Z2299⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6834 u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4510 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,Z5471,Z1823,Z1823⟩,⟨(R u121 Z2551 121),Z5796,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3531,Z6934,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,Z7223,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1100 u30 30),Z4812,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2053,(R Z5586 u93 93),Z2053,Z2053⟩,⟨(R u62 Z2792 62),Z6333,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4036,Z7470,(R u71 Z370 71)⟩,⟨Z1369,Z4896,Z1369,Z1369⟩,⟨(R Z2236 u111 111),(R Z5658 u100 100),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2956 121),(R Z6775 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z575,(R Z4432 u96 96),(R Z7690 u28 28),Z575⟩,⟨(R u65 Z1698 65),(R Z5299 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2354 62),Z5735,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3333,(R Z6856 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R Z809 u96 96),Z4592,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1871,Z5494,Z1871,Z1871⟩,⟨(R u52 Z2619 52),Z5818,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3615,Z6976,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3841,Z7299,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R Z4835 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z5605 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2855,(R Z6718 u68 68),Z2855,Z2855⟩⟩,⟨⟨Z436,(R Z4235 u86 86),Z7515,Z436⟩,⟨Z1390,(R (R (R Z5222 u86 86) u93 93) u96 96),Z1390,Z1390⟩,⟨Z2252,(R Z5674 u100 100),Z2252,Z2252⟩,⟨(R u57 Z3031 57),(R Z6794 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z638,(R Z4456 u96 96),(R Z7749 u28 28),Z638⟩,⟨Z1744,(R Z5425 u93 93),Z1744,Z1744⟩,⟨Z2423,Z5756,Z2423,Z2423⟩,⟨Z3388,(R Z6880 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u20 Z876 20),Z4643,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1921,(R (R Z5513 u93 93) u96 96),Z1921,Z1921⟩,⟨Z2665,Z5839,Z2665,Z2665⟩,⟨Z3665,Z7054,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,Z7096,(R u65 Z23 65)⟩,⟨(R u52 (R u20 Z974 20) 52),Z4696,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R Z1973 u118 118),(R Z5545 u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u52 (R u20 Z2686 20) 52),Z5866,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u71 Z320 71),Z3883,Z7364,(R u71 Z320 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z4861,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2160,(R Z5628 u96 96),Z2160,Z2160⟩,⟨(R u52 Z2879 52),(R Z6741 u68 68),(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨Z519,Z4351,(R Z7588 u28 28),Z519⟩,⟨Z1560,(R (R Z5255 u86 86) u100 100),Z1560,Z1560⟩,⟨Z2278,(R Z5695 u100 100),Z2278,Z2278⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6817 u68 68),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4492 u100 100),Z7823,(R u7 Z714 7)⟩,⟨Z1802,(R Z5449 u100 100),Z1802,Z1802⟩,⟨Z2507,Z5778,Z2507,Z2507⟩,⟨Z3471,Z6918,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,Z7158,(R u1 Z40 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z4772 u86 86) u100 100),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u71 Z2010 71),(R Z5571 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6111,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4003 u100 100),(R Z7434 u28 28),(R u7 Z338 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z4883,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2207,(R Z5645 u96 96),Z2207,Z2207⟩,⟨(R u57 Z2937 57),(R Z6760 u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z548,(R Z4404 u93 93),(R Z7633 u28 28),Z548⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5279 u86 86),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2316,Z5712,Z2316,Z2316⟩,⟨(R Z3233 u64 64),(R (R Z6841 u28 28) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z771 14),Z4535,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1827,Z5479,Z1827,Z1827⟩,⟨(R u52 Z2563 52),Z5802,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3574,Z6939,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,(R Z7249 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4820 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2064,(R (R Z5590 u96 96) u100 100),Z2064,Z2064⟩,⟨Z2830,(R Z6493 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z398 1),Z4046,Z7490,(R u1 Z398 1)⟩,⟨Z1374,Z4901,Z1374,Z1374⟩,⟨(R Z2240 u111 111),(R Z5662 u100 100),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2963 121),(R Z6780 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z582,(R Z4439 u96 96),Z7723,Z582⟩,⟨(R u65 Z1704 65),(R Z5305 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2362 62),Z5740,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3341,(R (R Z6860 u68 68) u111 111),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z823 1),Z4600,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,Z5499,Z1895,Z1895⟩,⟨Z2651,Z5823,Z2651,Z2651⟩,⟨Z3619,(R Z6992 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),Z3860,(R Z7304 u111 111),(R u14 Z265 14)⟩,⟨(R u71 Z1171 71),(R Z4839 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R Z5610 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2859,(R Z6722 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R Z464 u26 26),(R Z4248 u86 86),(R Z7524 u28 28),(R Z464 u26 26)⟩,⟨(R u90 Z1423 90),(R (R Z5234 u86 86) u93 93),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2256,(R Z5678 u100 100),Z2256,Z2256⟩,⟨(R u121 Z3045 121),(R Z6799 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4464 u96 96),(R Z7755 u28 28),(R Z651 u93 93)⟩,⟨Z1757,(R (R Z5431 u96 96) u100 100),Z1757,Z1757⟩,⟨Z2454,Z5760,Z2454,Z2454⟩,⟨Z3424,Z6886,Z3424,Z3424⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z4654,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1925,(R (R Z5518 u93 93) u96 96),Z1925,Z1925⟩,⟨(R u52 (R u20 Z2670 20) 52),Z5845,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,⟨Z3672,Z7059,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3689,Z7068,(R u1 Z12 1)⟩,⟨Z943,Z4672,Z943,Z943⟩,⟨Z1940,(R (R Z5524 u93 93) u100 100),Z1940,Z1940⟩,⟨(R u52 (R u20 Z2675 20) 52),Z5852,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3868,Z7326,(R (R Z297 u78 78) u86 86)⟩,⟨Z1182,(R Z4844 u100 100),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z5615 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2865,(R Z6727 u68 68),Z2865,Z2865⟩⟩,⟨⟨Z481,(R Z4319 u96 96),(R Z7561 u111 111),Z481⟩,⟨Z1458,(R (R Z5244 u86 86) u96 96),Z1458,Z1458⟩,⟨Z2261,(R Z5684 u100 100),Z2261,Z2261⟩,⟨(R u121 Z3056 121),(R Z6805 u68 68),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4474 u100 100),Z7777,(R u14 Z663 14)⟩,⟨(R Z1762 u100 100),(R Z5437 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2475 u64 64),Z5766,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3437,(R Z6891 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,Z7119,(R u65 Z28 65)⟩,⟨(R u52 (R u20 Z983 20) 52),Z4704,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u7 Z1981 7),(R Z5557 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2735,(R Z5969 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z326 71),Z3955,Z7398,(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),Z4868,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,(R Z5634 u96 96),Z2171,Z2171⟩,⟨(R u52 Z2897 52),(R Z6748 u68 68),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z529,Z4367,(R Z7593 u28 28),Z529⟩,⟨Z1597,(R Z5263 u86 86),Z1597,Z1597⟩,⟨(R Z2289 u100 100),(R Z5700 u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6822 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4501 u100 100),Z7845,(R u7 Z723 7)⟩,⟨(R Z1815 u100 100),Z5459,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2538 121),Z5786,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3506,Z6924,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R Z7185 u111 111),(R u65 Z69 65)⟩,⟨Z1080,(R Z4799 u93 93),Z1080,Z1080⟩,⟨Z2030,(R Z5578 u93 93),Z2030,Z2030⟩,⟨(R u62 Z2780 62),Z6233,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4018,(R Z7446 u28 28),(R u7 Z343 7)⟩,⟨Z1341,Z4888,Z1341,Z1341⟩,⟨Z2217,(R Z5651 u96 96),Z2217,Z2217⟩,⟨(R u57 Z2943 57),(R Z6768 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z557,(R Z4419 u93 93),(R Z7648 u28 28),Z557⟩,⟨(R u1 Z1666 1),(R Z5289 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2339,Z5719,Z2339,Z2339⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z6848 u68 68),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z783,Z4564,Z783,Z783⟩,⟨(R u52 Z1832 52),Z5487,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2596,Z5809,Z2596,Z2596⟩,⟨Z3593,Z6960,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3827,(R Z7262 u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4825 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u100 100),(R (R Z5595 u96 96) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2838,(R Z6553 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4203 u86 86) u96 96),Z7497,(R u65 Z421 65)⟩,⟨Z1379,(R Z5212 u86 86),Z1379,Z1379⟩,⟨Z2245,(R Z5667 u100 100),Z2245,Z2245⟩,⟨Z3018,(R Z6786 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z594 u68 68),(R Z4446 u96 96),(R Z7737 u28 28),(R Z594 u68 68)⟩,⟨Z1727,(R Z5312 u86 86),Z1727,Z1727⟩,⟨Z2402,Z5747,Z2402,Z2402⟩,⟨Z3359,(R Z6868 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z849 65),Z4615,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,Z5504,Z1903,Z1903⟩,⟨Z2658,Z5832,Z2658,Z2658⟩,⟨Z3644,(R Z7031 u111 111),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R Z7072 u28 28),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),Z4680,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1949,(R (R Z5528 u93 93) u100 100),Z1949,Z1949⟩,⟨(R u52 (R u20 Z2679 20) 52),Z5857,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3876,Z7334,(R u7 Z305 7)⟩,⟨(R u20 Z1193 20),(R Z4848 u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2126 121),(R Z5619 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2872,(R Z6732 u68 68),Z2872,Z2872⟩⟩,⟨⟨Z493,Z4334,Z7572,Z493⟩,⟨(R Z1469 u30 30),(R (R Z5248 u86 86) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2267,(R Z5688 u100 100),Z2267,Z2267⟩,⟨(R u121 Z3060 121),(R Z6809 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4482 u100 100),(R Z7791 u111 111),(R (R u14 Z676 14) u30 30)⟩,⟨Z1770,(R Z5441 u96 96),Z1770,Z1770⟩,⟨(R Z2480 u64 64),Z5770,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3451,Z6895,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R Z7130 u28 28),(R u65 Z32 65)⟩,⟨Z1032,Z4712,Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R Z5563 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2744,Z6041,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z330 71),Z3990,Z7412,(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),Z4874,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2186 u122 122),(R Z5638 u96 96),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z6752 u68 68),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z540,(R (R Z4374 u93 93) u100 100),Z7599,Z540⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5268 u86 86),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R Z2293 u100 100),(R Z5704 u100 100),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u62 Z3182 62),(R (R Z6829 u28 28) u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4506 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1820,Z5467,Z1820,Z1820⟩,⟨(R u121 Z2547 121),Z5791,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3527,(R Z6929 u111 111),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3775,Z7198,Z88⟩,⟨Z1088,Z4808,Z1088,Z1088⟩,⟨Z2047,(R Z5583 u93 93),Z2047,Z2047⟩,⟨(R u62 Z2787 62),(R Z6311 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4027,Z7457,(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),Z4892,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2225,(R Z5655 u100 100),Z2225,Z2225⟩,⟨(R u57 Z2947 57),(R Z6772 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4424 u96 96) u100 100),Z7669,(R Z571 u28 28)⟩,⟨(R u65 Z1692 65),(R Z5295 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5730,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3323,(R Z6852 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R Z806 u78 78),Z4580,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1836,Z5491,Z1836,Z1836⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5815,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3610,Z6971,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,Z7295,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z4832 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2081 u100 100),(R Z5602 u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2852,(R Z6714 u68 68),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z428 65),(R Z4219 u86 86),Z7503,(R u65 Z428 65)⟩,⟨Z1387,(R Z5219 u86 86),Z1387,Z1387⟩,⟨Z2249,(R Z5671 u100 100),Z2249,Z2249⟩,⟨(R u57 Z3022 57),(R (R Z6790 u68 68) u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,(R Z4451 u96 96),(R Z7744 u28 28),Z599⟩,⟨Z1736,(R Z5422 u93 93),Z1736,Z1736⟩,⟨Z2411,Z5753,Z2411,Z2411⟩,⟨Z3384,(R Z6874 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z856 65),Z4620,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,(R (R (R Z5509 u93 93) u96 96) u100 100),Z1914,Z1914⟩,⟨(R Z2662 u116 116),Z5836,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3651,(R Z7043 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,Z7077,(R u65 Z20 65)⟩,⟨Z969,Z4691,Z969,Z969⟩,⟨Z1957,(R Z5536 u93 93),Z1957,Z1957⟩,⟨(R u52 Z2683 52),Z5861,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z317 7),Z3880,(R Z7354 u28 28),(R u7 Z317 7)⟩,⟨(R u20 Z1199 20),Z4856,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2151,(R Z5624 u96 96),Z2151,Z2151⟩,⟨Z2876,(R (R Z6738 u28 28) u68 68),Z2876,Z2876⟩⟩,⟨⟨Z514,Z4344,Z7581,Z514⟩,⟨Z1553,(R (R Z5252 u86 86) u100 100),Z1553,Z1553⟩,⟨Z2272,(R Z5692 u100 100),Z2272,Z2272⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6813 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4487 u100 100),Z7804,(R u7 Z707 7)⟩,⟨Z1788,(R Z5446 u100 100),Z1788,Z1788⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z5774,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3456,Z6900,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,(R Z7142 u111 111),(R u1 Z37 1)⟩,⟨Z1046,Z4731,Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z5567 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2764,(R Z6061 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z334,(R Z3998 u96 96),(R Z7420 u111 111),Z334⟩,⟨(R u90 Z1317 90),Z4878,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2194,(R Z5642 u96 96),Z2194,Z2194⟩,⟨(R u57 Z2933 57),(R Z6756 u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z545,(R Z4399 u93 93),(R Z7615 u111 111),Z545⟩,⟨Z1614,(R Z5273 u86 86),Z1614,Z1614⟩,⟨Z2304,Z5708,Z2304,Z2304⟩,⟨Z3211,(R Z6835 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z758,Z4514,Z758,Z758⟩,⟨(R u52 Z1824 52),Z5472,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2556,Z5797,Z2556,Z2556⟩,⟨Z3533,(R Z6936 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,(R Z7224 u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z4813 u93 93) u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2055,(R (R Z5587 u96 96) u100 100),Z2055,Z2055⟩,⟨Z2825,Z6335,Z2825,Z2825⟩⟩,⟨⟨(R Z386 u68 68),Z4039,Z7475,(R Z386 u68 68)⟩,⟨Z1370,Z4897,Z1370,Z1370⟩,⟨(R Z2237 u111 111),(R Z5659 u100 100),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2957 121),(R (R Z6776 u68 68) u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z576,(R Z4434 u96 96),(R Z7691 u28 28),Z576⟩,⟨(R u65 Z1700 65),(R Z5300 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2356 62),Z5736,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3335,(R Z6857 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4594,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1879,Z5496,Z1879,Z1879⟩,⟨(R u52 Z2620 52),Z5820,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3616,(R Z6982 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z247,Z3854,Z7300,Z247⟩,⟨(R u71 Z1165 71),(R Z4836 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R Z5606 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2856,(R Z6719 u68 68),Z2856,Z2856⟩⟩,⟨⟨Z440,(R Z4240 u86 86),Z7518,Z440⟩,⟨Z1391,(R (R (R Z5223 u86 86) u93 93) u100 100),Z1391,Z1391⟩,⟨Z2253,(R Z5675 u100 100),Z2253,Z2253⟩,⟨(R u57 Z3032 57),(R Z6795 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4459 u96 96),(R Z7750 u28 28),(R (R Z646 u78 78) u93 93)⟩,⟨Z1746,(R Z5426 u93 93),Z1746,Z1746⟩,⟨Z2425,Z5757,Z2425,Z2425⟩,⟨Z3390,(R (R Z6882 u68 68) u111 111),Z3390,Z3390⟩⟩,⟨⟨(R u20 Z877 20),Z4644,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1922,(R (R Z5514 u93 93) u96 96),Z1922,Z1922⟩,⟨(R u52 Z2667 52),Z5840,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3666,Z7055,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R Z7097 u28 28),(R u65 Z24 65)⟩,⟨(R u20 Z976 20),Z4699,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5548 u93 93),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2719,Z5868,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z321 71),Z3884,(R Z7367 u111 111),(R u71 Z321 71)⟩,⟨(R (R Z1231 u84 84) u86 86),Z4862,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2161,(R Z5629 u96 96),Z2161,Z2161⟩,⟨(R u52 Z2884 52),(R Z6742 u68 68),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z522,Z4352,(R Z7589 u28 28),Z522⟩,⟨Z1562,(R (R Z5256 u86 86) u100 100),Z1562,Z1562⟩,⟨Z2280,(R Z5696 u100 100),Z2280,Z2280⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6818 u68 68),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4494 u100 100),(R Z7824 u111 111),(R u7 Z716 7)⟩,⟨Z1805,(R Z5450 u100 100),Z1805,Z1805⟩,⟨(R u57 Z2509 57),Z5780,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3472,Z6919,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R Z7167 u111 111),(R u1 Z44 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z4774 u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u71 Z2013 71),(R Z5572 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6173,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4004 u100 100),Z7435,(R u7 Z339 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z4884,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2209,(R Z5646 u96 96),Z2209,Z2209⟩,⟨(R u57 Z2938 57),(R (R Z6761 u68 68) u111 111),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z550,(R Z4408 u93 93),Z7634,Z550⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5280 u86 86),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2318,Z5713,Z2318,Z2318⟩,⟨(R Z3234 u64 64),(R (R Z6842 u28 28) u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z772 14),Z4548,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u52 Z1828 52),Z5480,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2572 52),Z5804,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3575,Z6940,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3809,(R Z7253 u28 28),(R u20 Z158 20)⟩,⟨(R u7 Z1135 7),(R Z4821 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2070,(R (R Z5591 u96 96) u100 100),Z2070,Z2070⟩,⟨Z2832,(R Z6495 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z401 1),Z4047,(R Z7491 u28 28),(R u1 Z401 1)⟩,⟨Z1375,Z4903,Z1375,Z1375⟩,⟨(R Z2241 u111 111),(R Z5663 u100 100),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6782 u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z585,(R Z4440 u96 96),Z7729,Z585⟩,⟨Z1712,(R Z5306 u86 86),Z1712,Z1712⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5741,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3351,(R Z6863 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),Z4602,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z5500,Z1897,Z1897⟩,⟨Z2652,Z5824,Z2652,Z2652⟩,⟨Z3620,(R Z6993 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3861,Z7320,(R u14 Z267 14)⟩,⟨(R u71 Z1172 71),(R Z4840 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2097 57),(R Z5611 u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2860,(R Z6723 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R u90 Z469 90),(R Z4251 u86 86),(R Z7527 u28 28),(R u90 Z469 90)⟩,⟨(R u90 Z1424 90),(R (R (R Z5235 u86 86) u96 96) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2257,(R Z5679 u100 100),Z2257,Z2257⟩,⟨(R u121 Z3046 121),(R Z6800 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4467 u96 96),(R (R Z7763 u28 28) u111 111),(R u14 Z653 14)⟩,⟨Z1758,(R Z5433 u96 96),Z1758,Z1758⟩,⟨Z2459,Z5761,Z2459,Z2459⟩,⟨Z3425,Z6887,Z3425,Z3425⟩⟩,⟨⟨Z917,Z4655,Z917,Z917⟩,⟨Z1928,(R (R Z5519 u93 93) u96 96),Z1928,Z1928⟩,⟨(R u52 Z2671 52),Z5846,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3674,Z7060,Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39756 ok39756)

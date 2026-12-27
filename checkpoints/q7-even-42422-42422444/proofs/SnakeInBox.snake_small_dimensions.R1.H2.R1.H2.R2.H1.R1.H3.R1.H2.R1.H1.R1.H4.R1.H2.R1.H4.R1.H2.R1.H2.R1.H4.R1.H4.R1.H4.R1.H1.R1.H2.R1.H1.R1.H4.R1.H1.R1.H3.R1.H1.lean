import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s45424 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293463) (lf 155653) (lf 155653)) (node (lf 8191210140627843104918) (lf 7822257242551085383708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015844192414) (lf 9150666024534118629430) (lf 105015844192414) (lf 105015844192414)) (node (lf 12986944728738600452128) (lf 5682263784414951669772) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 647215) (lf 3162443) (lf 647215) (lf 647215)) (node (lf 100617059377319) (lf 125355600674856) (lf 100617059377319) (lf 100617059377319)) (node (lf 114362968260748) (lf 123159932829786) (lf 114362968260748) (lf 114362968260748)) (node (lf 8781695141208057757862) (lf 7010555462912068419604) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 99516339626117) (lf 3457393) (lf 99516339626117) (lf 99516339626117)) (node (lf 3288719399) (lf 8412670155297269645356) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 8265096220299510841420) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584211047) (lf 7010483408616565243930) (lf 7584211047) (lf 7584211047))) (node (node (lf 972865490711117960) (lf 116558433779736) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691405351) (lf 8855392017465150701620) (lf 3691405351) (lf 3691405351)) (node (lf 52233044189267) (lf 9150666042126304673878) (lf 52233044189267) (lf 52233044189267)) (node (lf 8121147447) (lf 8781587021274110623786) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 4630618117) (lf 4630618117)) (node (lf 123705863905425) (lf 116558702215196) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377182341) (lf 125356808634426) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806307) (lf 7231799293808627335180) (lf 6778806307) (lf 6778806307))) (node (node (lf 5435957257) (lf 3539285) (lf 5435957257) (lf 5435957257)) (node (lf 57727112241161) (lf 9150666016837537234984) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966989007) (lf 131956831289446) (lf 14966989007) (lf 14966989007)) (node (lf 13282160193960349040680) (lf 8781623037976501747732) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10256777044238889312274) (lf 3219847) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 12819226791) (lf 8634085127377715462188) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748167) (lf 8855446073854818779212) (lf 119311441748167) (lf 119311441748167)) (node (lf 1080995317913796814) (lf 8781695098869074690074) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 120409073901723) (lf 128653061865496) (lf 120409073901723) (lf 120409073901723)) (node (lf 1107989974220161174) (lf 8855464075059188760628) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122060489244874) (lf 8634112177562782056544) (lf 122060489244874) (lf 122060489244874)) (node (lf 13872496543863466164312) (lf 8191327243009885143088) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1188972293469110281) (lf 3211569) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12013887651) (lf 8043735265026314502172) (lf 12013887651) (lf 12013887651)) (node (lf 15436726471) (lf 1753174) (lf 15436726471) (lf 15436726471)) (node (lf 13134604255219359170628) (lf 7010555458514021908492) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 1543675923) (lf 3375457) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 1409068) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 123159530176596) (lf 123709085573325) (lf 123709085573325)) (node (lf 1925227) (lf 6494019608349008805910) (lf 1925227) (lf 1925227))) (node (node (lf 963870386419851410) (lf 85772107743256) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 132503030849709) (lf 7822257255745224917044) (lf 132503030849709) (lf 132503030849709)) (node (lf 8191327264458147414166) (lf 9150548947436481200212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507192074449) (lf 8191237162221244547104) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 85837127663780156267462668) (lf 8265123213309972791320) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1405189058061467672) (lf 125356540198966) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 1826911) (lf 972854493178429452) (lf 1826911) (lf 1826911)) (node (lf 2040049) (lf 8191327254005001420868) (lf 2040049) (lf 2040049)))) (node (node (node (lf 112710479126669) (lf 3473723) (lf 112710479126669) (lf 112710479126669)) (node (lf 15369347205) (lf 8634112140179386712092) (lf 15369347205) (lf 15369347205)) (node (lf 1053962173398221003) (lf 136353133035596) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 128108608643271) (lf 8781695091172493295628) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 46731190542357) (lf 3309929) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944579064430763) (lf 125355869110316) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14698586323) (lf 125359358771296) (lf 14698586323) (lf 14698586323)) (node (lf 130857655943338) (lf 7453367393773962166294) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5972893705) (lf 8264916047727113371672) (lf 5972893705) (lf 5972893705)) (node (lf 12282405043) (lf 116560312827956) (lf 12282405043) (lf 12282405043)) (node (lf 12691900407449987498008) (lf 8855491114249139077204) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 13651122103079349665842) (lf 7969786164642314584102) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2080595991) (lf 7822194192156302082076) (lf 2080595991) (lf 2080595991)) (node (lf 102816283967642) (lf 8043699250522946633782) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245099679) (lf 7969714090555602108424) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195149) (lf 8781695125257353756746) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548883) (lf 3277083) (lf 548883) (lf 548883)) (node (lf 53328528777241) (lf 1277980) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294659) (lf 119859250413626) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 6493920523659648335884) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1695889) (lf 3457357) (lf 1695889) (lf 1695889)) (node (lf 127005875298467) (lf 136350717116456) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 131956025983066) (lf 5436465227) (lf 5436465227)) (node (lf 1908841) (lf 7969786154746709934100) (lf 1908841) (lf 1908841))) (node (node (lf 6641530511650192507012) (lf 3424627) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243499) (lf 9150539918246993887276) (lf 4228243499) (lf 4228243499)) (node (lf 972894631594852500) (lf 8855392030659290234956) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7449960527) (lf 6494019610548032061466) (lf 7449960527) (lf 7449960527))) (node (node (lf 50031738724379) (lf 125354526933016) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691307031) (lf 8634040095779488186420) (lf 3691307031) (lf 3691307031)) (node (lf 51133398212635) (lf 9150593986731289870426) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986798679) (lf 8781695107665167712298) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 13221568645) (lf 13221568645)) (node (lf 1008894837821505680) (lf 125354795368476) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125358554259588) (lf 136351925076026) (lf 125358554259588) (lf 125358554259588)) (node (lf 15369789603) (lf 8781325796003048243212) (lf 15369789603) (lf 15369789603))) (node (node (lf 9731940489) (lf 3490135) (lf 9731940489) (lf 9731940489)) (node (lf 7046766601) (lf 7896017206044386557996) (lf 7046766601) (lf 7046766601)) (node (lf 16040714443) (lf 136355548954736) (lf 16040714443) (lf 16040714443)) (node (lf 136904835916005) (lf 7674539171474529533974) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 100615582834835) (lf 3441021) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 8855464070661142249516) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 9150611993433217990732) (lf 122610110881943) (lf 122610110881943)) (node (lf 1080995317645164718) (lf 7305703374689027883040) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 981886983952629915) (lf 7896161310237346398232) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3691421737) (lf 9150620987438333214772) (lf 3691421737) (lf 3691421737)) (node (lf 999919527894007962) (lf 9150639026026098540640) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 136905708339416) (lf 7305793463174249873470) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 83572548509828) (lf 3326257) (lf 83572548509828) (lf 83572548509828)) (node (lf 15369314467) (lf 8634031075386093895708) (lf 15369314467) (lf 15369314467)) (node (lf 1663051) (lf 1884262) (lf 1663051) (lf 1663051)) (node (lf 15638241477) (lf 7969876222341210996748) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (node (lf 10994736874783114616866) (lf 119858310889516) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 132505178579089) (lf 131955623329876) (lf 132505178579089) (lf 132505178579089)) (node (lf 61030076604459) (lf 7231916392896497319958) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 18143619768329) (lf 8412417942723020161048) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833297) (lf 9150422829054728552500) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798001593970114710) (lf 8855419056655101018196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507191877809) (lf 8191246169420499304480) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86322065875085) (lf 8486511163792654336024) (lf 86322065875085) (lf 86322065875085)) (node (lf 32439015923739) (lf 136351656640566) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338135) (lf 972881980969123902) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 8781560015069509140550) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112711552835717) (lf 3244351) (lf 112711552835717) (lf 112711552835717)) (node (lf 1026915284316078212) (lf 9150666010240467468316) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 44535388921925) (lf 125358553464916) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407277777063) (lf 7674521155976508391444) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 86321931657363) (lf 3441003) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538393350187) (lf 136350985551916) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698569875) (lf 136354475212896) (lf 14698569875) (lf 14698569875)) (node (lf 7315742821) (lf 7674737329858134196246) (lf 7315742821) (lf 7315742821))) (node (node (lf 88520954929289) (lf 98966247473176) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550856883) (lf 128654940913716) (lf 12550856883) (lf 12550856883)) (node (lf 123709622509721) (lf 8486484176279750525014) (lf 123709622509721) (lf 123709622509721)) (node (lf 1859795) (lf 8191327237512327004198) (lf 1859795) (lf 1859795))) (node (node (lf 6375596055) (lf 8855211860285916020764) (lf 6375596055) (lf 6375596055)) (node (lf 4094124061) (lf 8265096208204882935862) (lf 4094124061) (lf 4094124061)) (node (lf 1008928926708908190) (lf 7969741112153366380552) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162383) (lf 8781695128555888640080) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1335429) (lf 1335429)) (node (lf 10625756950164884652048) (lf 119857237147676) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 128655343566906) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 7453151215494289850380) (lf 15101272273) (lf 15101272273))) (node (node (lf 113261375897744) (lf 3244369) (lf 113261375897744) (lf 113261375897744)) (node (lf 1035927981128999074) (lf 128654135607336) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5302214727) (lf 128657893703776) (lf 5302214727) (lf 5302214727)) (node (lf 66528037642343) (lf 8781532965983954173972) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7822230220957683957892) (lf 3375481) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 8265123224305089069100) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 8265123241897275113548) (lf 52232775721031) (lf 52232775721031)) (node (lf 110620845065368920025317422) (lf 7674737332057157451802) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10404369013426501148690) (lf 136349643374616) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 105015642841239) (lf 8412697181293080428596) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287955625000986) (lf 8855473103149164445786) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 16712130743) (lf 7305793455477668479024) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1220741) (lf 3244331) (lf 1220741) (lf 1220741)) (node (lf 2886000675) (lf 136349911810076) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 8634085135074296856634) (lf 56630687948871) (lf 56630687948871)) (node (lf 1053968771944571042) (lf 7010483400919983849484) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 10805715081) (lf 3391835) (lf 10805715081) (lf 10805715081)) (node (lf 97318121824393) (lf 7527091331768779194412) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125297862) (lf 123158993305676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905372803301) (lf 7231844335302459260950) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 118209782161559) (lf 3359103) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695639569) (lf 9150620983040286703660) (lf 62125695639569) (lf 62125695639569)) (node (lf 122609976631495) (lf 8855491109851092566092) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129856913489) (lf 7305766425083811184672) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143888236565) (lf 8634031073187070640152) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120623145) (lf 102266795671606) (lf 8120623145) (lf 8120623145)) (node (lf 6241869853) (lf 9150639028225121796196) (lf 6241869853) (lf 6241869853)) (node (lf 892989) (lf 8191327250706466537534) (lf 892989) (lf 892989)))) (node (node (node (lf 1155085) (lf 3506485) (lf 1155085) (lf 1155085)) (node (lf 12148121769) (lf 8855419025868775440412) (lf 12148121769) (lf 12148121769)) (node (lf 12175328519692063703115) (lf 116561923440716) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 61029942616103) (lf 8781541968785162420236) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12013723795) (lf 3424613) (lf 12013723795) (lf 12013723795)) (node (lf 102815948431523) (lf 128654404042796) (lf 102815948431523) (lf 102815948431523)) (node (lf 1080978823360118928) (lf 126458199326806) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 13355929156955920744490) (lf 8781442895090918227990) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 48929945346057) (lf 92369177608216) (lf 48929945346057) (lf 48929945346057)) (node (lf 8855234388183685070992) (lf 117659824472116) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106603545) (lf 8634085149367948017748) (lf 48934106603545) (lf 48934106603545)) (node (lf 16174948529) (lf 8781587015776552484896) (lf 16174948529) (lf 16174948529))) (node (node (lf 87971467575436) (lf 8634112137980363456536) (lf 87971467575436) (lf 87971467575436)) (node (lf 11584834533905444192282) (lf 119858981978166) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6376087639) (lf 5903624711100845686792) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 8191327255104513048646) (lf 3350935) (lf 3350935)))) (node (node (node (lf 918828891648401540) (lf 3547567) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 136353669906516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407143526567) (lf 8781343814799604269076) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117108525670547) (lf 3162479) (lf 117108525670547) (lf 117108525670547)) (node (lf 11068532865973856059404) (lf 8265060173910305767468) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51133264076869) (lf 136354743648356) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584194637) (lf 7674755344256643710998) (lf 7584194637) (lf 7584194637))) (node (node (lf 119307817394325) (lf 100065759117336) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824083) (lf 8633995059783214399540) (lf 12550824083) (lf 12550824083)) (node (lf 136903762026649) (lf 8412724221582542372950) (lf 136903762026649) (lf 136903762026649)) (node (lf 991349) (lf 7010555475006696325162) (lf 991349) (lf 991349))) (node (node (lf 12819112095) (lf 8633886960198017777692) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 8634058111277509328950) (lf 1564735) (lf 1564735)) (node (lf 53332690051161) (lf 8560081958509419560968) (lf 53332690051161) (lf 53332690051161)) (node (lf 3293455) (lf 8781695136252470034526) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 872488965) (lf 3244321) (lf 872488965) (lf 872488965)) (node (lf 123705863954589) (lf 128653330300956) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953940561512599404548) (lf 116560715481146) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1013431976446263456) (lf 8559955859918876213260) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 3288473613) (lf 3391829) (lf 3288473613) (lf 3288473613)) (node (lf 26940786663433) (lf 8634058103580927934504) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 128658162139236) (lf 7449731143) (lf 7449731143)) (node (lf 62129454227497) (lf 7674755343157132083220) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 47830836387863) (lf 3473785) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 8855419034664868462636) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 9150566957436944203852) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192058063) (lf 8191327230915257237530) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 102814874558611) (lf 119856968712216) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322647) (lf 8412724202890844700724) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 9150666044325327929434) (lf 122610245066955) (lf 122610245066955)) (node (lf 1117028512710705334) (lf 7969885249331675054128) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 9740061028098951421956) (lf 3391789) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1859747) (lf 8412634117704157593628) (lf 1859747) (lf 1859747)) (node (lf 1468229559387799623) (lf 9150639005135377612858) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 59930162520133) (lf 7969714092754625363980) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 14027071633) (lf 3195229) (lf 14027071633) (lf 14027071633)) (node (lf 15637815465) (lf 102266124582956) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192781) (lf 131955086458956) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080992019110461608) (lf 8191075027137100775446) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 819742003801809042) (lf 3473791) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11216124826914795126800) (lf 100067638165556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976533143) (lf 8265105231896812109908) (lf 122609976533143) (lf 122609976533143)) (node (lf 13577312605488510992464) (lf 8560145022098342395936) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 33537319477269) (lf 8265105198911463276568) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120606745) (lf 116560447045686) (lf 8120606745) (lf 8120606745)) (node (lf 6241820749) (lf 9150666050922397696102) (lf 6241820749) (lf 6241820749)) (node (lf 210014640652382) (lf 8781541999571487998020) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 9887797121270329483268) (lf 3277113) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 15369412777) (lf 8634085118581622439964) (lf 15369412777) (lf 15369412777)) (node (lf 129207314784459) (lf 125358016593996) (lf 129207314784459) (lf 129207314784459)) (node (lf 65427854647335) (lf 8560262104693537964044) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129205167055019) (lf 116559775957036) (lf 129205167055019) (lf 129205167055019)) (node (lf 5839167571) (lf 126458467762266) (lf 5839167571) (lf 5839167571)) (node (lf 131407411765419) (lf 7969849206241004863510) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5972893717) (lf 94568200896536) (lf 5972893717) (lf 5972893717)) (node (lf 1466419) (lf 126455917625396) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 9150611997831264501844) (lf 66526963769429) (lf 66526963769429)) (node (lf 974931) (lf 8560289137286418513952) (lf 974931) (lf 974931))) (node (node (lf 2214846491) (lf 9150666008041444212760) (lf 2214846491) (lf 2214846491)) (node (lf 102816351084699) (lf 128655075131446) (lf 102816351084699) (lf 102816351084699)) (node (lf 105784551419033653416149022) (lf 7969669054559328321544) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260681) (lf 8781650087062056714310) (lf 3260681) (lf 3260681)))) (node (node (node (lf 385041) (lf 3227975) (lf 385041) (lf 385041)) (node (lf 10847144912193109426215) (lf 116559507521576) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 114912724082829) (lf 126458199326806) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407143297191) (lf 7674566191972782178324) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117108525703317) (lf 3342703) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686285) (lf 9150503889449974857772) (lf 11879686285) (lf 11879686285)) (node (lf 102762974726246480931749908) (lf 131957099724906) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7315497005) (lf 8560262110191096102934) (lf 7315497005) (lf 7315497005))) (node (node (lf 7969714099905612644488) (lf 102264782405656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363716799950764785684) (lf 8265096207105371308084) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1117012018962530456) (lf 8855473100950141190230) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 2023543) (lf 7674728333653995716650) (lf 2023543) (lf 2023543))) (node (node (lf 14966579355) (lf 100066027552796) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309487) (lf 8486511180285328752694) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332689952801) (lf 8560289124092278980616) (lf 53332689952801) (lf 53332689952801)) (lf 3162391))))) (node (node (node (node (node (lf 286725) (lf 3326231) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 8264979100320919928860) (lf 1318945) (lf 1318945)) (node (lf 105015844126878) (lf 1523770) (lf 105015844126878) (lf 105015844126878)) (node (lf 12986944727638820388896) (lf 5903624713299868942348) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 1216014783430770704) (lf 3195211) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 127005338443943) (lf 126455112319016) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713499443340) (lf 125358956118106) (lf 112713499443340) (lf 112713499443340)) (node (lf 9076843046387410583718) (lf 7231916391796985692180) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117108525670533) (lf 3482023) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228259887) (lf 8486457131592242069548) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 8412670172889455689804) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584211023) (lf 7305631313796454940698) (lf 7584211023) (lf 7584211023))) (node (node (lf 1269787) (lf 117657945423896) (lf 1269787) (lf 1269787)) (node (lf 3691405335) (lf 9150539922645040398388) (lf 3691405335) (lf 3691405335)) (node (lf 52233044189259) (lf 8412724223781565628506) (lf 52233044189259) (lf 52233044189259)) (node (lf 974951) (lf 8191327239711350259754) (lf 974951) (lf 974951)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 9463472261) (lf 9463472261)) (node (lf 725166411895472272) (lf 117658213859356) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125358554316997) (lf 126456320278586) (lf 125358554316997) (lf 125358554316997)) (node (lf 7181492323) (lf 7305586270103599759372) (lf 7181492323) (lf 7181492323))) (node (node (lf 3288604689) (lf 3359063) (lf 3288604689) (lf 3288604689)) (node (lf 3288670217) (lf 98967589650476) (lf 3288670217) (lf 3288670217)) (node (lf 16040730831) (lf 136354877866086) (lf 16040730831) (lf 16040730831)) (node (lf 13282196222757368004648) (lf 8781650059574266019860) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10256777044239291973655) (lf 3375485) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 16040452263) (lf 8855446056262632734764) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748119) (lf 9150593979034708475980) (lf 119311441748119) (lf 119311441748119)) (node (lf 1080995317913796782) (lf 6494019613846566944800) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 120409073868947) (lf 131951596797976) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107986125593821334) (lf 9150611980239078457396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122060489244826) (lf 8855473106447699329120) (lf 122060489244826) (lf 122060489244826)) (node (lf 16712130777) (lf 8560262124484747264048) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 92919001325701) (lf 3244337) (lf 92919001325701) (lf 92919001325701)) (node (lf 15235113123) (lf 8265096193911231774748) (lf 15235113123) (lf 15235113123)) (node (lf 15436792007) (lf 1785946) (lf 15436792007) (lf 15436792007)) (node (lf 13134604257418382426180) (lf 7231916387398939181068) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1812111379) (lf 3408225) (lf 1812111379) (lf 1812111379)) (node (lf 58827026571307) (lf 112161729380396) (lf 58827026571307) (lf 58827026571307)) (node (lf 132505178595533) (lf 125358553464916) (lf 132505178595533) (lf 132505178595533)) (node (lf 61030211084387) (lf 7305676347593705472022) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 1253401) (lf 85772107743256) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 8412553066105004310580) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798002144061571222) (lf 8265123246295321624660) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192074417) (lf 8781532972581023940640) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85837127663781805736230924) (lf 8855419023669752184856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 126456051843126) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 999887086058979360) (lf 53332690034775) (lf 53332690034775)) (node (lf 2040033) (lf 8560262135479863541828) (lf 2040033) (lf 2040033)))) (node (node (node (lf 112711552868493) (lf 3506491) (lf 112711552868493) (lf 112711552868493)) (node (lf 15369412741) (lf 9150620974244193681436) (lf 15369412741) (lf 15369412741)) (node (lf 128657491853515) (lf 117661971955796) (lf 128657491853515) (lf 128657491853515)) (node (lf 128108608643239) (lf 5903633724897170210836) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 46732801155093) (lf 3342697) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053944578930204834) (lf 126455380754476) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14295916691) (lf 126458870415456) (lf 14295916691) (lf 14295916691)) (node (lf 129207784521898) (lf 7674728322658879438870) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 88520954929301) (lf 8412490000317058220056) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550840499) (lf 117659824472116) (lf 12550840499) (lf 12550840499)) (node (lf 123709622509781) (lf 9150639019429028773972) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023651) (lf 8560081975002093977638) (lf 2023651) (lf 2023651))) (node (node (lf 4228112411) (lf 7895981168451274506268) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 8633995060882726027318) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008928926708973774) (lf 8191075019440519381000) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244301) (lf 8560262142076933308496) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548899) (lf 3293467) (lf 548899) (lf 548899)) (node (lf 53328528744465) (lf 112160655638556) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033730115) (lf 123157785346106) (lf 5033730115) (lf 5033730115)) (node (lf 15101321425) (lf 7010429357724455305228) (lf 15101321425) (lf 15101321425))) (node (node (lf 1433759) (lf 3490125) (lf 1433759) (lf 1433759)) (node (lf 127005875364007) (lf 123156577386536) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465223) (lf 136354072559706) (lf 5436465223) (lf 5436465223)) (node (lf 62129454243941) (lf 7969849205141493235732) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7822122132367603810436) (lf 3473779) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468971) (lf 8043744281021662281772) (lf 7449468971) (lf 7449468971)) (node (lf 117112082825364) (lf 9150539935839179931724) (lf 117112082825364) (lf 117112082825364)) (node (lf 7449960495) (lf 7969849208440028119066) (lf 7449960495) (lf 7449960495))) (node (node (lf 50031738740763) (lf 126454038577176) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 8855401024664405458996) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 8855464095949909688410) (lf 52232909840411) (lf 52232909840411)) (node (lf 7986667575) (lf 7305766433879904206896) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 10000375941) (lf 10000375941)) (node (lf 1008894837821472912) (lf 126454307012636) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1026937276964839556) (lf 8855392020763685584954) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15772475619) (lf 7010456379322219577356) (lf 15772475619) (lf 15772475619))) (node (node (lf 10805715085) (lf 3277145) (lf 10805715085) (lf 10805715085)) (node (lf 11879653543) (lf 8855247897879028072492) (lf 11879653543) (lf 11879653543)) (node (lf 14966972615) (lf 116561923440716) (lf 14966972615) (lf 14966972615)) (node (lf 128108608659625) (lf 8191048005539336503318) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 118207768879251) (lf 3473789) (lf 118207768879251) (lf 118207768879251)) (node (lf 26941055115281) (lf 9150611975841031946284) (lf 26941055115281) (lf 26941055115281)) (node (lf 135804250415303) (lf 8634112166567665778764) (lf 135804250415303) (lf 135804250415303)) (node (lf 1076488969238724782) (lf 7969786161343779700768) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 981886983818403986) (lf 8043735262827291246616) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3691421721) (lf 8855491096656953032756) (lf 3691421721) (lf 3691421721)) (node (lf 6510321755) (lf 9150666047623862812768) (lf 6510321755) (lf 6510321755)) (node (lf 958557) (lf 7969885257028256448574) (lf 958557) (lf 958557)))) (node (node (node (lf 92368641532036) (lf 3375413) (lf 92368641532036) (lf 92368641532036)) (node (lf 12148121763) (lf 8855392004271011168284) (lf 12148121763) (lf 12148121763)) (node (lf 58829979623499) (lf 1917034) (lf 58829979623499) (lf 58829979623499)) (node (lf 127558718603460) (lf 8781532961585907662860) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (node (lf 10994736881380318601250) (lf 123156845821996) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 132506252353681) (lf 136353669906516) (lf 132506252353681) (lf 132506252353681)) (node (lf 13355938164705535475786) (lf 7305703369191469744150) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 2214797335) (lf 8633778871607937433624) (lf 2214797335) (lf 2214797335)) (node (lf 132503030800529) (lf 1474612) (lf 132503030800529) (lf 132503030800529)) (node (lf 1777753) (lf 9150566961834990714964) (lf 1777753) (lf 1777753)) (node (lf 16175145169) (lf 8781541979780278698016) (lf 16175145169) (lf 16175145169))) (node (node (lf 88521223348365) (lf 8855446045267516456984) (lf 88521223348365) (lf 88521223348365)) (node (lf 11584834534455804051498) (lf 112162400469046) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332690001951) (lf 1071978764957499486) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195139) (lf 7969930297422576746566) (lf 3195139) (lf 3195139)))) (node (node (node (lf 112711552966797) (lf 3277119) (lf 112711552966797) (lf 112711552966797)) (node (lf 1026919682362589316) (lf 94569274638376) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 44535388921869) (lf 126458065109076) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805324288199) (lf 8781325800401094754324) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 99516071190675) (lf 3457387) (lf 99516071190675) (lf 99516071190675)) (node (lf 26941055131661) (lf 7822338316140471222316) (lf 26941055131661) (lf 26941055131661)) (node (lf 981902380739747986) (lf 126459138850916) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7315742797) (lf 7969885235038023893014) (lf 7315742797) (lf 7315742797))) (node (node (lf 119307817394327) (lf 98966247473176) (lf 119307817394327) (lf 119307817394327)) (node (lf 12282388643) (lf 131953475846196) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043033) (lf 8634058128869695373398) (lf 136903762043033) (lf 136903762043033)) (node (lf 1859763) (lf 8560262118987189125158) (lf 1859763) (lf 1859763))) (node (node (lf 6375858207) (lf 98966515908636) (lf 6375858207) (lf 6375858207)) (node (lf 4094074925) (lf 8634031089679745056822) (lf 4094074925) (lf 4094074925)) (node (lf 1008928926440472734) (lf 8560036922513145774088) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211535) (lf 8560289168072744091736) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335443) (lf 3522845) (lf 1335443) (lf 1335443)) (node (lf 10625756950164884619280) (lf 123155772080156) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042021443) (lf 131953878499386) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709622460577) (lf 7674512144379207122956) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1187857) (lf 3293521) (lf 1187857) (lf 1187857)) (node (lf 1035927981531652258) (lf 131952670539816) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6375989323) (lf 131956428636256) (lf 6375989323) (lf 6375989323)) (node (lf 62129454243881) (lf 7674737328758622568468) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7822230220957885309060) (lf 3408249) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 8412697176895033917484) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 8486484170782192386124) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192090855) (lf 7969885237237047148570) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 87421711769747) (lf 112160387203096) (lf 87421711769747) (lf 87421711769747)) (node (lf 100617327796375) (lf 8634058110177997701172) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287955624935450) (lf 9150621008329054142554) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 16577781975) (lf 7969876242132420296752) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221666949) (lf 3260715) (lf 13221666949) (lf 13221666949)) (node (lf 1368227) (lf 7822338307344378200092) (lf 1368227) (lf 1368227)) (node (lf 1468220762757849154) (lf 8855446063959214129210) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1876069) (lf 7231844329804901122060) (lf 1876069) (lf 1876069))) (node (node (lf 11879456905) (lf 3440987) (lf 11879456905) (lf 11879456905)) (node (lf 128104984289447) (lf 7822239236948668891180) (lf 128104984289447) (lf 128104984289447)) (node (lf 1712209) (lf 125358016593996) (lf 1712209) (lf 1712209)) (node (lf 132506789388457) (lf 7305631311597431685142) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (node (lf 11215841098488869093392) (lf 8855491092258906521644) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976631447) (lf 9150639015030982262860) (lf 122609976631447) (lf 122609976631447)) (node (lf 62129856913457) (lf 7674701306558673305632) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143888236557) (lf 8855392002071987912728) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120623129) (lf 8633913996089433210934) (lf 8120623129) (lf 8120623129)) (node (lf 6510321749) (lf 9150666049822886068324) (lf 6510321749) (lf 6510321749)) (node (lf 761917) (lf 8560262132181328658494) (lf 761917) (lf 761917)))) (node (node (node (lf 42334217805837) (lf 3522869) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611218053) (lf 9150566931048665137180) (lf 11611218053) (lf 11611218053)) (node (lf 12175328519692063694914) (lf 117661435084876) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 57731273252903) (lf 7969930265536739541004) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161207443) (lf 3457381) (lf 14161207443) (lf 14161207443)) (node (lf 129204227498147) (lf 131952938975276) (lf 129204227498147) (lf 129204227498147)) (node (lf 1080987069898670224) (lf 128657222615126) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13355938164155175485482) (lf 7231979443291280621590) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5972893719) (lf 9150341748868272947224) (lf 5972893719) (lf 5972893719)) (node (lf 1080961229026328720) (lf 119858847760436) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769431) (lf 8855446078252865290324) (lf 66526963769431) (lf 66526963769431)) (node (lf 1085498367650955440) (lf 8191327234213792120864) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 86321998758028) (lf 9150620972045170425880) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911276715) (lf 123157516910646) (lf 105015911276715) (lf 105015911276715)) (node (lf 6376087631) (lf 7969660047360073564168) (lf 6376087631) (lf 6376087631)) (node (lf 3482023) (lf 8560262136579375169606) (lf 3482023) (lf 3482023)))) (node (node (node (lf 918828892453732493) (lf 3178821) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10846928735012546469922) (lf 8633913988392851816488) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 100344827939107644646129676) (lf 119861129461846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 127008828350631) (lf 7010483405318030360596) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117110136283283) (lf 3244399) (lf 117110136283283) (lf 117110136283283)) (node (lf 11068532865974057410572) (lf 8412634126500250615852) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 51132995510293) (lf 128658296356966) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584194605) (lf 8191291199919214952470) (lf 7584194605) (lf 7584194605))) (node (node (lf 119307280490633) (lf 8043600154838469885976) (lf 119307280490633) (lf 119307280490633)) (node (lf 1482805) (lf 8855355988668131672116) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570708) (lf 8634085150467459645526) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 958565) (lf 7231916403891613597738) (lf 958565) (lf 958565))) (node (node (lf 14966595743) (lf 8855247889082935050268) (lf 14966595743) (lf 14966595743)) (node (lf 4228341815) (lf 8855419040162426601526) (lf 4228341815) (lf 4228341815)) (node (lf 53332690051153) (lf 7969849198544423469064) (lf 53332690051153) (lf 53332690051153)) (lf 3326223)))) (node (node (node (node (lf 1409359877) (lf 3277089) (lf 1409359877) (lf 1409359877)) (node (lf 88521223381137) (lf 131951865233436) (lf 88521223381137) (lf 88521223381137)) (node (lf 125908377247941) (lf 117660227125306) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 8781316788803793485836) (lf 1859683) (lf 1859683))) (node (node (lf 5435957261) (lf 3424597) (lf 5435957261) (lf 5435957261)) (node (lf 57727649128487) (lf 8486529186987256873000) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449862223) (lf 131956697071716) (lf 7449862223) (lf 7449862223)) (node (lf 66527500738601) (lf 7969930269934786052116) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 47832447000599) (lf 3506553) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 9150566939844758159404) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 8412724216084984234060) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192058031) (lf 8560262112390119358490) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120407060603027) (lf 123155503644696) (lf 120407060603027) (lf 120407060603027)) (node (lf 135801968320663) (lf 8634085131775761973300) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 8634103170363527299168) (lf 122610245066907) (lf 122610245066907)) (node (lf 2039929) (lf 8781541988576371720240) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1188963496839159812) (lf 3457325) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11476983971) (lf 8486421093999130017820) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504854511682) (lf 9150666026733141884986) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 59930430971973) (lf 8191075021639542636556) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 14027202705) (lf 3244383) (lf 14027202705) (lf 14027202705)) (node (lf 15637749897) (lf 8412553061706957799468) (lf 15637749897) (lf 15637749897)) (node (lf 12396644407632502292496) (lf 136353133035596) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1117020816129425576) (lf 8560009908611962896406) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 963857191877664914) (lf 3506559) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11216124826914795094032) (lf 7896026217641687826484) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653068439) (lf 8412679184486756958292) (lf 135804653068439) (lf 135804653068439)) (node (lf 13577312605488510992432) (lf 7305793446681575456800) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 51129505521677) (lf 8486466127796380549144) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120508441) (lf 117659958689846) (lf 8120508441) (lf 8120508441)) (node (lf 6241820701) (lf 9150666053121420951658) (lf 6241820701) (lf 6241820701)) (node (lf 210014640652350) (lf 7969930296323065118788) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 9887797121271134814221) (lf 3309881) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 15369314437) (lf 9150593952646429409308) (lf 15369314437) (lf 15369314437)) (node (lf 129207314800843) (lf 126457528238156) (lf 129207314800843) (lf 129207314800843)) (node (lf 108203214782563847118798918) (lf 8781623033578455236620) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1220629) (lf 3408231) (lf 1220629) (lf 1220629)) (node (lf 129205167022243) (lf 117659287601196) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107603027) (lf 128657491050586) (lf 6107603027) (lf 6107603027)) (node (lf 129207851638955) (lf 8191210135125922136086) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214797321) (lf 7822194189957278826520) (lf 2214797321) (lf 2214797321)) (node (lf 3691421747) (lf 128654940913716) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332377) (lf 8634112170965712289876) (lf 53332287332377) (lf 53332287332377)) (node (lf 811091) (lf 8781650066171335786528) (lf 811091) (lf 811091))) (node (node (lf 2214846487) (lf 92369446043676) (lf 2214846487) (lf 2214846487)) (node (lf 104466155454634) (lf 131953610063926) (lf 104466155454634) (lf 104466155454634)) (node (lf 123710025195735) (lf 8191029983444245594120) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293449) (lf 8781695123058330501190) (lf 3293449) (lf 3293449)))) (node (node (node (lf 647185) (lf 3260743) (lf 647185) (lf 647185)) (node (lf 10847144912193109418018) (lf 117659019165736) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 112713566560397) (lf 128657222615126) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805189808295) (lf 7969714097152671875092) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 99516071190661) (lf 3375473) (lf 99516071190661) (lf 99516071190661)) (node (lf 96768634470540) (lf 7896161321232462676012) (lf 96768634470540) (lf 96768634470540)) (node (lf 102762974726248130400518164) (lf 136355146301546) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1957999) (lf 8781623039076013375510) (lf 1957999) (lf 1957999))) (node (node (lf 972865490711134356) (lf 9150422813661565763608) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12148170901) (lf 8412670159695316156468) (lf 12148170901) (lf 12148170901)) (node (lf 1117015867454570648) (lf 9150621006130030886998) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 991351) (lf 7674737340853250474026) (lf 991351) (lf 991351))) (node (node (lf 12819095703) (lf 8412535038512355262492) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309471) (lf 8855464076158700388406) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287299617) (lf 8781650052977196253192) (lf 53332287299617) (lf 53332287299617)) (lf 3211543))))) (node (node (node (node (node (lf 548869) (lf 3162395) (lf 548869) (lf 548869)) (node (lf 53328528793629) (lf 8633913981795782049820) (lf 53328528793629) (lf 53328528793629)) (node (lf 105015575691422) (lf 116560715481146) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025179345) (lf 6124985642184786214924) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1302673) (lf 3244363) (lf 1302673) (lf 1302673)) (node (lf 127005875314855) (lf 128654135607336) (lf 127005875314855) (lf 127005875314855)) (node (lf 114362968211596) (lf 126458467762266) (lf 114362968211596) (lf 114362968211596)) (node (lf 9076870068535266164902) (lf 7305703368091958116372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136348821) (lf 3359091) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 8634031084182186917932) (lf 7449485359) (lf 7449485359)) (node (lf 118761551708356) (lf 8486457149184428113996) (lf 118761551708356) (lf 118761551708356)) (node (lf 7584210991) (lf 7674566195271317061658) (lf 7584210991) (lf 7584210991))) (node (node (lf 32437673631771) (lf 119856968712216) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309031) (lf 8043744285419708792884) (lf 4228309031) (lf 4228309031)) (node (lf 52233044189211) (lf 8634085152666482901082) (lf 52233044189211) (lf 52233044189211)) (node (lf 974935) (lf 8560262121186212380714) (lf 974935) (lf 974935)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 10000343173) (lf 10000343173)) (node (lf 8264866511433774596240) (lf 119857237147676) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 116561924366468) (lf 128655343566906) (lf 116561924366468) (lf 116561924366468)) (node (lf 15504023779) (lf 7453160222693544607756) (lf 15504023779) (lf 15504023779))) (node (node (lf 5436088337) (lf 3408215) (lf 5436088337) (lf 5436088337)) (node (lf 7046832169) (lf 7527082324569524437036) (lf 7046832169) (lf 7046832169)) (node (lf 13893198023) (lf 131957099724906) (lf 13893198023) (lf 13893198023)) (node (lf 13282196226605860044840) (lf 8781695095570539806740) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10256777044239291965458) (lf 3391869) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16040583343) (lf 9150593961442522431532) (lf 16040583343) (lf 16040583343)) (node (lf 122610110881991) (lf 8634103159368411021388) (lf 122610110881991) (lf 122610110881991)) (node (lf 8855513644349823500462) (lf 7010555469509138186272) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 837756402579759250) (lf 136349643374616) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1107989974220062870) (lf 8634112153373526245428) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122060489179290) (lf 9150621011627589025888) (lf 122060489179290) (lf 122060489179290)) (node (lf 136905775456473) (lf 8781623053369664536624) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 92919001391241) (lf 3260721) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611218083) (lf 8412670146501176623132) (lf 11611218083) (lf 11611218083)) (node (lf 126458200178887) (lf 1835104) (lf 126458200178887) (lf 126458200178887)) (node (lf 13134604257418583777348) (lf 7305703363693911605260) (lf 13134604257418583777348) (lf 13134604257418583777348))) (node (node (lf 1812127763) (lf 3440993) (lf 1812127763) (lf 1812127763)) (node (lf 58827831877675) (lf 116559775957036) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353741) (lf 126458065109076) (lf 132506252353741) (lf 132506252353741)) (node (lf 59930564976683) (lf 8781415873493153955862) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 18143619768341) (lf 7822122132363240767512) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318390276241) (lf 8633913994989921583156) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076770979996205891734) (lf 8412697198885266473044) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175194321) (lf 7674737335355692335136) (lf 16175194321) (lf 16175194321))) (node (node (lf 88521223397525) (lf 9150566928849641881624) (lf 88521223397525) (lf 88521223397525)) (node (lf 33539064422427) (lf 128655075131446) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510338139) (lf 1071944680097038368) (lf 6510338139) (lf 6510338139)) (node (lf 1974497) (lf 8781623064364780814404) (lf 1974497) (lf 1974497)))) (node (node (node (lf 95118293049477) (lf 3522875) (lf 95118293049477) (lf 95118293049477)) (node (lf 810742502202294404) (lf 8855491083462813499420) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 128657491869899) (lf 119860995244116) (lf 128657491869899) (lf 128657491869899)) (node (lf 135805726957799) (lf 6493929535256949604372) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 46732801187861) (lf 3359083) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944579064422562) (lf 128654404042796) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14698602707) (lf 128657893703776) (lf 14698602707) (lf 14698602707)) (node (lf 1071985919098699946) (lf 8191237156723686408214) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 84122774184073) (lf 8633850929201975492632) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170915) (lf 123157382692916) (lf 12148170915) (lf 12148170915)) (node (lf 136903762043093) (lf 9150666041026793046100) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023635) (lf 7969849215037097885734) (lf 2023635) (lf 2023635))) (node (node (lf 6375596059) (lf 8043555121041219354652) (lf 6375596059) (lf 6375596059)) (node (lf 4094124085) (lf 9150503894947532996662) (lf 4094124085) (lf 4094124085)) (node (lf 8265145767599913156766) (lf 8560009900915381501960) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260685) (lf 8781623070961850581072) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1161964990027153412) (lf 3326235) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 10625473221738958618640) (lf 116558702215196) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5033746499) (lf 125356808634426) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 7231790286609372577804) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695903) (lf 3178833) (lf 1695903) (lf 1695903)) (node (lf 819750800968704162) (lf 125355600674856) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 6376005711) (lf 125359358771296) (lf 6376005711) (lf 6376005711)) (node (lf 66527500755045) (lf 7305793440084505690132) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7822230220957885309074) (lf 3506547) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228243495) (lf 8265105209906579554348) (lf 4228243495) (lf 4228243495)) (node (lf 118761551593620) (lf 8043744298613848326220) (lf 118761551593620) (lf 118761551593620)) (node (lf 7449927759) (lf 8191210137324945391642) (lf 7449927759) (lf 7449927759))) (node (node (lf 10404224882845128286226) (lf 128653061865496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93696104730988573316399126) (lf 9150548929844295155764) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 50033349713947) (lf 9150612001129799385178) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130791) (lf 7674701315354766327856) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1155205) (lf 3162411) (lf 1155205) (lf 1155205)) (node (lf 1008894837687255184) (lf 128653330300956) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1630279) (lf 9150539925943575281722) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 7969687071156861091852) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879456909) (lf 3342681) (lf 11879456909) (lf 11879456909)) (node (lf 11342766217) (lf 9150395803058917769260) (lf 11342766217) (lf 11342766217)) (node (lf 16040714439) (lf 117661435084876) (lf 16040714439) (lf 16040714439)) (node (lf 132506789404841) (lf 6493974572352735019030) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 100615985504407) (lf 3506557) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695672361) (lf 8634112148975479734316) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441649815) (lf 8855473095452583051340) (lf 119311441649815) (lf 119311441649815)) (node (lf 1974385) (lf 8560081971703559094304) (lf 1974385) (lf 1974385))) (node (node (lf 981886983952621714) (lf 8412670144302153367576) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120623157) (lf 9150639001836842729524) (lf 8120623157) (lf 8120623157)) (node (lf 6241869909) (lf 8855473108646722584676) (lf 6241869909) (lf 6241869909)) (node (lf 958525) (lf 7969930293024530235454) (lf 958525) (lf 958525)))) (node (node (node (lf 92369178402948) (lf 3391797) (lf 92369178402948) (lf 92369178402948)) (node (lf 15369347235) (lf 9150539909450900865052) (lf 15369347235) (lf 15369347235)) (node (lf 58829979639883) (lf 1966192) (lf 58829979639883) (lf 58829979639883)) (node (lf 1892455) (lf 7674737324360576057356) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3375461) (lf 14161191059) (lf 14161191059)) (node (lf 102816082665643) (lf 125355869110316) (lf 102816082665643) (lf 102816082665643)) (node (lf 1080987069898670284) (lf 123159664394326) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13355938164705535475754) (lf 7674638250666331865110) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 48930482233367) (lf 8855139800492854706200) (lf 48930482233367) (lf 48930482233367)) (node (lf 797232803100295312) (lf 112162266251316) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287348821) (lf 8412724220483030745172) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175145137) (lf 7969930276531855818784) (lf 16175145137) (lf 16175145137))) (node (node (lf 720662262378037388) (lf 9150593950447406153752) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11584834534455804051482) (lf 116560447045686) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510338127) (lf 5460866824533992112136) (lf 6510338127) (lf 6510338127)) (node (lf 3252619) (lf 8191291226307494019142) (lf 3252619) (lf 3252619)))) (node (node (node (lf 774704907479523460) (lf 3309887) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1026919682631024772) (lf 98967321215016) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 42336231399437) (lf 128657088397396) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608413863) (lf 7010456383720266088468) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117108257235091) (lf 3506539) (lf 117108257235091) (lf 117108257235091)) (node (lf 59926672416811) (lf 7896125292435443646508) (lf 59926672416811) (lf 59926672416811)) (node (lf 1744981) (lf 128658162139236) (lf 1744981) (lf 1744981)) (node (lf 7315742765) (lf 8191246163922941165590) (lf 7315742765) (lf 7315742765))) (node (node (lf 119307280507017) (lf 8855247886883911794712) (lf 119307280507017) (lf 119307280507017)) (node (lf 12282388627) (lf 136351522422836) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 8855419057754612645974) (lf 136904298930389) (lf 136904298930389)) (node (lf 1728691) (lf 8781650069469870669862) (lf 1728691) (lf 1728691))) (node (node (lf 10805829787) (lf 7822230220953321111580) (lf 10805829787) (lf 10805829787)) (node (lf 4094074909) (lf 8043744286519220420662) (lf 4094074909) (lf 4094074909)) (node (lf 1004422578034032798) (lf 7010555456314998652936) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244303) (lf 8781650096957661364312) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 10872832132) (lf 3178785) (lf 10872832132) (lf 10872832132)) (node (lf 10625756950164750401552) (lf 125354795368476) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 55531042086981) (lf 136351925076026) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101272225) (lf 7969660049559096819724) (lf 15101272225) (lf 15101272225))) (node (node (lf 1140957193) (lf 3342673) (lf 1140957193) (lf 1140957193)) (node (lf 1384489) (lf 136350717116456) (lf 1384489) (lf 1384489)) (node (lf 7449731147) (lf 136354475212896) (lf 7449731147) (lf 7449731147)) (node (lf 66527500754985) (lf 7969885233938512265236) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 8486484153190006341676) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 8634058123372137234508) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192090831) (lf 8781541976481743814682) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 102815008792731) (lf 116558433779736) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642742935) (lf 8855419039062914973748) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765561280206010400794) (lf 8855491117547673960538) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16577781943) (lf 8781532981377116962864) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1613957) (lf 3309867) (lf 1613957) (lf 1613957)) (node (lf 1400995) (lf 8043699236229295472668) (lf 1400995) (lf 1400995)) (node (lf 1468229558850871362) (lf 8634103149472806371386) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 59930430972003) (lf 7305631306099873546252) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 14026940553) (lf 3473755) (lf 14026940553) (lf 14026940553)) (node (lf 128104447402121) (lf 8043600165833586163756) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412365) (lf 126457528238156) (lf 53331750412365) (lf 53331750412365)) (node (lf 136904835899561) (lf 7674566193072293806102) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 118209782145171) (lf 3408255) (lf 118209782145171) (lf 118209782145171)) (node (lf 11216124826914795126824) (lf 9150638997438796218412) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 118211661586583) (lf 9150666036628746534988) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856716849) (lf 7969849211738563002400) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 15944730714125) (lf 9150539907251877609496) (lf 15944730714125) (lf 15944730714125)) (node (lf 3557105689) (lf 1490998) (lf 3557105689) (lf 3557105689)) (node (lf 6510321741) (lf 8855491124144743727206) (lf 6510321741) (lf 6510321741)) (node (lf 1711431637323710524) (lf 8781623061066245931070) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 9887652997286160605188) (lf 3408183) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 15369347241) (lf 8412724189696705167388) (lf 15369347241) (lf 15369347241)) (node (lf 120410416455883) (lf 119860458373196) (lf 120410416455883) (lf 120410416455883)) (node (lf 56631493189671) (lf 8781587004781436207116) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 12013756563) (lf 3506533) (lf 12013756563) (lf 12013756563)) (node (lf 129205167038635) (lf 136350985551916) (lf 129205167038635) (lf 129205167038635)) (node (lf 1080987069898653840) (lf 131955757547606) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 131407411962059) (lf 7305766419586253045782) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214797333) (lf 6641602569237720039448) (lf 2214797333) (lf 2214797333)) (node (lf 1080961229026295952) (lf 123157382692916) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332287348761) (lf 9150593983432754987092) (lf 53332287348761) (lf 53332287348761)) (node (lf 958515) (lf 8560262115688654241824) (lf 958515) (lf 958515))) (node (node (lf 87971467526284) (lf 8855491081263790243864) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015911276699) (lf 125356540198966) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087583) (lf 5903633718300100444168) (lf 6376087583) (lf 6376087583)) (node (lf 3178761) (lf 8781623065464292442182) (lf 3178761) (lf 3178761)))) (node (node (node (lf 918828892453707908) (lf 3162439) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10847144907794660253730) (lf 1376296) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 100344827939109294114897932) (lf 123159664394326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 135805726941383) (lf 7231844334202947633172) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 86321931657349) (lf 3285391) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879686315) (lf 8633995055385167888428) (lf 11879686315) (lf 11879686315)) (node (lf 102762974726248130400632900) (lf 131956831289446) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7315693645) (lf 8781587010278994346006) (lf 7315693645) (lf 7315693645))) (node (node (lf 119307817394313) (lf 9150404799263056248856) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557187605) (lf 7896161325630509187124) (lf 3557187605) (lf 3557187605)) (node (lf 1008925627905638552) (lf 8855446079352376918102) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 958549) (lf 7305703380186586021930) (lf 958549) (lf 958549))) (node (node (lf 10671579287) (lf 9150395794262824747036) (lf 10671579287) (lf 10671579287)) (node (lf 4228341791) (lf 9150566945342316298294) (lf 4228341791) (lf 4228341791)) (node (lf 53332690018385) (lf 8191327221019652587528) (lf 53332690018385) (lf 53332690018385)) (lf 3227925)))) (node (node (node (node (lf 4630585349) (lf 3293473) (lf 4630585349) (lf 4630585349)) (node (lf 123705863938201) (lf 136349911810076) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747289221) (lf 119859250413626) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 5903633720499123699724) (lf 6913040483) (lf 6913040483))) (node (node (lf 2214731785) (lf 3473749) (lf 2214731785) (lf 2214731785)) (node (lf 2751782921) (lf 8855464068462118993960) (lf 2751782921) (lf 2751782921)) (node (lf 14027448523) (lf 136354743648356) (lf 14027448523) (lf 14027448523)) (node (lf 66528037642281) (lf 8781587009179482718228) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10256632915856673923090) (lf 3539321) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12819226795) (lf 8412724198492798189612) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 8486511192379956658252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 131407411994831) (lf 8560289133987883630618) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 120409073885339) (lf 125354526933016) (lf 120409073885339) (lf 120409073885339)) (node (lf 855784546461073558) (lf 9150593965840568942644) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245001371) (lf 8855464099248444571744) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121147497) (lf 7969930285327948841008) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1188972292932182020) (lf 3522861) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 12013854883) (lf 8855355975473992138780) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 1671244) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280644) (lf 8781370831999322030092) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7674638256168252833928) (lf 3318163) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 128104984289417) (lf 8855274919476792344620) (lf 128104984289417) (lf 128104984289417)) (node (lf 12396716465226540220432) (lf 117661971955796) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1117024664621465768) (lf 8781370837496880168982) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 963870386017198226) (lf 3539327) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11216124826914660876304) (lf 8633895980591412068404) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804116066455) (lf 8486466160781729382484) (lf 135804116066455) (lf 135804116066455)) (node (lf 13577312605488510795824) (lf 7674728328156437577760) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 33537050976269) (lf 8855401009271242670104) (lf 33537050976269) (lf 33537050976269)) (node (lf 1405152774043533336) (lf 119858981978166) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6241755165) (lf 666609718516678668) (lf 6241755165) (lf 6241755165)) (node (lf 210014640521278) (lf 8560226106682844512324) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 112709673787525) (lf 3359035) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148121733) (lf 8634103132980131954716) (lf 12148121733) (lf 12148121733)) (node (lf 119860593524939) (lf 128656551526476) (lf 119860593524939) (lf 119860593524939)) (node (lf 108203214782563847118798886) (lf 8560289126291302236172) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46732801122323) (lf 3457383) (lf 46732801122323) (lf 46732801122323)) (node (lf 837765199746654370) (lf 119858310889516) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6107619411) (lf 131956025983066) (lf 6107619411) (lf 6107619411)) (node (lf 130857656139978) (lf 8560145016600784257046) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 48930482233353) (lf 7895981166252251250712) (lf 48930482233353) (lf 48930482233353)) (node (lf 3959857203) (lf 131953475846196) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865689) (lf 8855473099850629562452) (lf 66526426865689) (lf 66526426865689)) (node (lf 811059) (lf 8781695102167609573408) (lf 811059) (lf 811059))) (node (node (lf 4228128799) (lf 6641602571436743295004) (lf 4228128799) (lf 4228128799)) (node (lf 104466155454618) (lf 136351656640566) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025195727) (lf 8559964864919107715080) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326217) (lf 8191327257303536304202) (lf 3326217) (lf 3326217)))) (node (node (node (lf 385055) (lf 3293511) (lf 385055) (lf 385055)) (node (lf 100616656707747) (lf 119858042454056) (lf 100616656707747) (lf 100616656707747)) (node (lf 114912724033677) (lf 131955757547606) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266394310) (lf 8781370836397368541204) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117108257235077) (lf 3408241) (lf 117108257235077) (lf 117108257235077)) (node (lf 1433647) (lf 8043735273822407524396) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 136355548954736) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856929895) (lf 8781650060673777647638) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 972861642219094152) (lf 1245208) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12148162708) (lf 8486457135990288580660) (lf 12148162708) (lf 12148162708)) (node (lf 1117015867454554264) (lf 8855491115348650704982) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 8121147495) (lf 7969885246033140170794) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966579351) (lf 102265050841116) (lf 14966579351) (lf 14966579351)) (node (lf 860289795624386718) (lf 8634112154473037873206) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12986944728738600517712) (lf 8781695088973470040072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227927))))) (node (node (node (node (node (lf 286739) (lf 3195163) (lf 286739) (lf 286739)) (node (lf 53328528793625) (lf 8855274910680699322396) (lf 53328528793625) (lf 53328528793625)) (node (lf 860289795624386718) (lf 117660227125306) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321433) (lf 6272559594774731063308) (lf 15101321433) (lf 15101321433))) (node (node (lf 1433745) (lf 3342667) (lf 1433745) (lf 1433745)) (node (lf 100617059360931) (lf 131952670539816) (lf 100617059360931) (lf 100617059360931)) (node (lf 1695823) (lf 128657491050586) (lf 1695823) (lf 1695823)) (node (lf 9076870067985174806694) (lf 7674638249566820237332) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136283269) (lf 3391859) (lf 117110136283269) (lf 117110136283269)) (node (lf 3154468903) (lf 8855392013067104190508) (lf 3154468903) (lf 3154468903)) (node (lf 118761551708308) (lf 8634031101774372962380) (lf 118761551708308) (lf 118761551708308)) (node (lf 7449960551) (lf 7969714100451206758426) (lf 7449960551) (lf 7449960551))) (node (node (lf 32437539397651) (lf 123155503644696) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228309015) (lf 8265105214304626065460) (lf 4228309015) (lf 4228309015)) (node (lf 51133398278219) (lf 8855446081551400173658) (lf 51133398278219) (lf 51133398278219)) (node (lf 974903) (lf 8781623050071129653290) (lf 974903) (lf 974903)))) (node (node (node (lf 1122437) (lf 3260711) (lf 1122437) (lf 1122437)) (node (lf 1008894837821505688) (lf 123155772080156) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 125358017388676) (lf 131953878499386) (lf 125358017388676) (lf 125358017388676)) (node (lf 15772459235) (lf 7674521151578461880332) (lf 15772459235) (lf 15772459235))) (node (node (lf 5436219409) (lf 3424599) (lf 5436219409) (lf 5436219409)) (node (lf 57727649128457) (lf 7822230229749414133804) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966972619) (lf 136355146301546) (lf 14966972619) (lf 14966972619)) (node (lf 132506789404901) (lf 7010456384819777716246) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 87421443301523) (lf 3416479) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 8634103141776224976940) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804653084887) (lf 8855464088253328293964) (lf 135804653084887) (lf 135804653084887)) (node (lf 1080995317913600174) (lf 7231916398394055458848) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 981871590655615122) (lf 8412634115505134338072) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9076653868811560468630) (lf 8855473082258443518004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410617757850) (lf 8855491120846208843872) (lf 120410617757850) (lf 120410617757850)) (node (lf 16712016089) (lf 8781695110963702595632) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 756688309946753156) (lf 3309873) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12148088995) (lf 8486457122796149047324) (lf 12148088995) (lf 12148088995)) (node (lf 126458200178887) (lf 1867876) (lf 126458200178887) (lf 126458200178887)) (node (lf 15369789637) (lf 7969786150348663422988) (lf 15369789637) (lf 15369789637))) (node (node (lf 10134659219) (lf 3473761) (lf 10134659219) (lf 10134659219)) (node (lf 10994520702001000833058) (lf 117659287601196) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 123709085556881) (lf 128657088397396) (lf 123709085556881) (lf 123709085556881)) (node (lf 61030076801099) (lf 7010555464011580047382) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1677910037) (lf 8043483061248158040088) (lf 1677910037) (lf 1677910037)) (node (lf 132503030833321) (lf 8855274923874838855732) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061472918) (lf 8634058127770183745620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175194289) (lf 7969885240535582031904) (lf 16175194289) (lf 16175194289))) (node (node (lf 88521223397517) (lf 8412724187497681911832) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576050203) (lf 131953610063926) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001999) (lf 1071950177655177258) (lf 53332690001999) (lf 53332690001999)) (node (lf 16644964576) (lf 7674755370644922777670) (lf 16644964576) (lf 16644964576)))) (node (node (node (lf 112710479093893) (lf 3162431) (lf 112710479093893) (lf 112710479093893)) (node (lf 1026919682631073954) (lf 9150638988642703196188) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1679437) (lf 123159530176596) (lf 1679437) (lf 1679437)) (node (lf 131407277777095) (lf 7305586274501646270484) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 83417800140907063963435012) (lf 3391851) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1417261) (lf 131952938975276) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 131956428636256) (lf 14430134419) (lf 14430134419)) (node (lf 7584194667) (lf 8781532967083465801750) (lf 7584194667) (lf 7584194667))) (node (node (lf 119307280507029) (lf 9150359763266782461976) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170899) (lf 126455917625396) (lf 12148170899) (lf 12148170899)) (node (lf 119311441764505) (lf 8412697199984778100822) (lf 119311441764505) (lf 119311441764505)) (node (lf 2023603) (lf 7674728331454972461094) (lf 2023603) (lf 2023603))) (node (node (lf 4228112407) (lf 8412490002516081475612) (lf 4228112407) (lf 4228112407)) (node (lf 4094124077) (lf 8043735279319965663286) (lf 4094124077) (lf 4094124077)) (node (lf 1008928926708973726) (lf 6494001586253917896712) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293453) (lf 8781650092559614853200) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1204357) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 117658213859356) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5570617411) (lf 126456320278586) (lf 5570617411) (lf 5570617411)) (node (lf 15101321377) (lf 7305577262904345001996) (lf 15101321377) (lf 15101321377))) (node (node (lf 1695919) (lf 3211601) (lf 1695919) (lf 1695919)) (node (lf 1035923583082487970) (lf 126455112319016) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 7449747535) (lf 126458870415456) (lf 7449747535) (lf 7449747535)) (node (lf 57731273498665) (lf 8191237155624174780436) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468967) (lf 8634040091381441675308) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 8265105227498765598796) (lf 1761367) (lf 1761367)) (node (lf 7449927727) (lf 7674728324857902694426) (lf 7449927727) (lf 7449927727))) (node (node (lf 10404368998033204142098) (lf 131951596797976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015642841255) (lf 8265123228703135580212) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287955625001034) (lf 8634112174264247173210) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 16712130775) (lf 7969849220534656024624) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 13221601413) (lf 13221601413)) (node (lf 1335331) (lf 131951865233436) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 9150566947541339553850) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772442787) (lf 6493974566855176880140) (lf 15772442787) (lf 15772442787))) (node (node (lf 14026940557) (lf 3359067) (lf 14026940557) (lf 14026940557)) (node (lf 15637749927) (lf 100067101294636) (lf 15637749927) (lf 15637749927)) (node (lf 16040845519) (lf 119860458373196) (lf 16040845519) (lf 16040845519)) (node (lf 136904835915945) (lf 7010483406417541988374) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 118208171548823) (lf 3539325) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695672337) (lf 8855473077860397006892) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415255) (lf 9150621000632472748108) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856946281) (lf 7231979448788838760480) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286173) (lf 8486457120597125791768) (lf 1286173) (lf 1286173)) (node (lf 3691323417) (lf 102266795671606) (lf 3691323417) (lf 3691323417)) (node (lf 6241869901) (lf 8855491123045232099428) (lf 6241869901) (lf 6241869901)) (node (lf 893021) (lf 8560226103384309628990) (lf 893021) (lf 893021)))) (node (node (node (lf 92369178460297) (lf 3424565) (lf 92369178460297) (lf 92369178460297)) (node (lf 15369412771) (lf 8265123215508996046876) (lf 15369412771) (lf 15369412771)) (node (lf 12175256455500821782594) (lf 2031736) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 61029942616135) (lf 7969885229540465754124) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (node (lf 129204361732267) (lf 126455380754476) (lf 129204361732267) (lf 129204361732267)) (node (lf 1008921229322190992) (lf 125358687682646) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13355938164705535279146) (lf 7969786155846221561878) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1677910025) (lf 92369177608216) (lf 1677910025) (lf 1677910025)) (node (lf 1080961229026328744) (lf 116560312827956) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526426882133) (lf 8486511196778003169364) (lf 66526426882133) (lf 66526426882133)) (node (lf 132506789224625) (lf 8191291205416773091360) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 87971467575444) (lf 9150611964845915668504) (lf 87971467575444) (lf 87971467575444)) (node (lf 11584825526706189451290) (lf 117659958689846) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510338079) (lf 5534689829625983565832) (lf 6510338079) (lf 6510338079)) (node (lf 3318163) (lf 8781587036667273412678) (lf 3318163) (lf 3318163)))) (node (node (node (lf 918820095555379332) (lf 3350935) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1026919682631073924) (lf 100066832859176) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 44535388872717) (lf 131955623329876) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143526599) (lf 7969687075554907602964) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 99516339626131) (lf 3539307) (lf 99516339626131) (lf 99516339626131)) (node (lf 11068532865974057410602) (lf 8043699245025388494892) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 46734814781461) (lf 131956697071716) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584194661) (lf 8781541974282720559126) (lf 7584194661) (lf 7584194661))) (node (node (lf 88520954912905) (lf 100065759117336) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550824099) (lf 7822338320538517733428) (lf 12550824099) (lf 12550824099)) (node (lf 123709622493337) (lf 9150566962934502342742) (lf 123709622493337) (lf 123709622493337)) (node (lf 135255098540210) (lf 8781695105466144456742) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10805829783) (lf 8412526031313100505116) (lf 10805829783) (lf 10805829783)) (node (lf 4094009373) (lf 8486484158687564480566) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 7969786148149640167432) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 8781695132953935151192) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1089541) (lf 3211553) (lf 1089541) (lf 1089541)) (node (lf 88521357631641) (lf 126454307012636) (lf 88521357631641) (lf 88521357631641)) (node (lf 55531042021381) (lf 112162668904506) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101206689) (lf 8191020978444014092300) (lf 15101206689) (lf 15101206689))) (node (node (lf 2214731789) (lf 3375445) (lf 2214731789) (lf 2214731789)) (node (lf 3288670247) (lf 8486484150990983086120) (lf 3288670247) (lf 3288670247)) (node (lf 6375989319) (lf 126459138850916) (lf 6375989319) (lf 6375989319)) (node (lf 66528037642341) (lf 8781541973183208931348) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 30238650343447) (lf 3449251) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 8634058105779951190060) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470535) (lf 8855419052257054507084) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192090799) (lf 8781559990880253329434) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 120407194837147) (lf 117657945423896) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505322663) (lf 9150566944242804670516) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287405265141786) (lf 9150639022727563657306) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16577650871) (lf 7674737344151785357360) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1122313) (lf 3326251) (lf 1122313) (lf 1122313)) (node (lf 1466531) (lf 8265060165114212745244) (lf 1466531) (lf 1466531)) (node (lf 1468229559387742274) (lf 8855464078357723643962) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 57731139264581) (lf 7674566187574735667212) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 11879587985) (lf 3490139) (lf 11879587985) (lf 11879587985)) (node (lf 11879653513) (lf 8633895976193365557292) (lf 11879653513) (lf 11879653513)) (node (lf 62128917192783) (lf 128656551526476) (lf 62128917192783) (lf 62128917192783)) (node (lf 1117024664621465828) (lf 7969714098252183502870) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 118209782210711) (lf 3441023) (lf 118209782210711) (lf 118209782210711)) (node (lf 91882494582086001678942224) (lf 9150666019036560490540) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653068487) (lf 8043744303011894837332) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129454063665) (lf 8191210140623480274976) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143888187405) (lf 8043744270026546003992) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120606761) (lf 112162400469046) (lf 8120606761) (lf 8120606761)) (node (lf 6510321693) (lf 9150639029324633423974) (lf 6510321693) (lf 6510321693)) (node (lf 7449862207) (lf 8560289153779092930622) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 9887797112474236461060) (lf 3227961) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12148088965) (lf 8486511165991677591580) (lf 12148088965) (lf 12148088965)) (node (lf 129206509478091) (lf 123158993305676) (lf 129206509478091) (lf 129206509478091)) (node (lf 61029808136231) (lf 8191327223218675843084) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161240211) (lf 3539301) (lf 14161240211) (lf 14161240211)) (node (lf 102816082649251) (lf 112161729380396) (lf 102816082649251) (lf 102816082649251)) (node (lf 1728595) (lf 136353804124246) (lf 1728595) (lf 1728595)) (node (lf 131407411962027) (lf 7674701301061115166742) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1677893641) (lf 94568200896536) (lf 1677893641) (lf 1677893641)) (node (lf 1080961228892078224) (lf 125356405981236) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526426882073) (lf 8855464092651374805076) (lf 66526426882073) (lf 66526426882073)) (node (lf 974947) (lf 8781623044573571514400) (lf 974947) (lf 974947))) (node (node (lf 1302559) (lf 9150638986443679940632) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 126456051843126) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376054863) (lf 7010438362724686807048) (lf 6376054863) (lf 6376054863)) (node (lf 3227913) (lf 8560289158177139441734) (lf 3227913) (lf 3227913)))) (node (node (node (lf 253969) (lf 3211591) (lf 253969) (lf 253969)) (node (lf 10847144912192706764834) (lf 112161460944936) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 114912724082885) (lf 125358687682646) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805726941351) (lf 7305631310497920057364) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 99516339658901) (lf 3309935) (lf 99516339658901) (lf 99516339658901)) (node (lf 11611234445) (lf 8855355984270085161004) (lf 11611234445) (lf 11611234445)) (node (lf 102762974726248130400632852) (lf 136354877866086) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7315693613) (lf 8191327228716233981974) (lf 7315693613) (lf 7315693613))) (node (node (lf 720660063086346376) (lf 102264782405656) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4094074901) (lf 8043735278220454035508) (lf 4094074901) (lf 4094074901)) (node (lf 9150593986187843240088) (lf 9150593984532266614870) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 958517) (lf 7674638261661448142890) (lf 958517) (lf 958517))) (node (node (lf 12819095707) (lf 100066027552796) (lf 12819095707) (lf 12819095707)) (node (lf 11732412989545260630046) (lf 8412724203990356328502) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018337) (lf 8560262102494514708488) (lf 53332690018337) (lf 53332690018337)) (lf 3277077)))) (node (node (node (node (lf 1409392645) (lf 3326241) (lf 1409392645) (lf 1409392645)) (node (lf 123705863938193) (lf 112160655638556) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 123157785346106) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 6493929530858903093260) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288473609) (lf 3490133) (lf 3288473609) (lf 3288473609)) (node (lf 7046766631) (lf 8855473075661373751336) (lf 7046766631) (lf 7046766631)) (node (lf 14027448519) (lf 128658296356966) (lf 14027448519) (lf 14027448519)) (node (lf 13282196226605860044900) (lf 8191327227616722354196) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10256777031044749778962) (lf 3187075) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16040452267) (lf 8486511174787770613804) (lf 16040452267) (lf 16040452267)) (node (lf 122610110882003) (lf 8634085144969901506636) (lf 122610110882003) (lf 122610110882003)) (node (lf 131407411994799) (lf 8781650062872800903194) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120407194820755) (lf 126454038577176) (lf 120407194820755) (lf 120407194820755)) (node (lf 1107989974220161190) (lf 8634103146174271488052) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 120410684874907) (lf 9150612004428334268512) (lf 120410684874907) (lf 120410684874907)) (node (lf 8121032793) (lf 8781587024572645507120) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1188972293469052932) (lf 3178801) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15235080355) (lf 9150503880653881835548) (lf 15235080355) (lf 15235080355)) (node (lf 14362984647) (lf 1736788) (lf 14362984647) (lf 14362984647)) (node (lf 13134604257418583777378) (lf 6494019602851450667020) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 1204243) (lf 3342687) (lf 1204243) (lf 1204243)) (node (lf 1044931881915957384) (lf 9150422824656682041388) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12396716473473078771728) (lf 119860995244116) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1117024664621449384) (lf 7969741119849947774998) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 963870386419859607) (lf 6346382606463792283672) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 97318524526761) (lf 102266661453876) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798002144061571270) (lf 8855401042256591503444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175194345) (lf 7969876233336327274528) (lf 16175194345) (lf 16175194345))) (node (node (lf 85837127663781805736280084) (lf 9150548914451132366872) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11511308763640348606488) (lf 123157516910646) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 105180088500219139439820828) (lf 720652914045222924) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 210014103650366) (lf 8781587035567761784900) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 95118293082253) (lf 3391803) (lf 95118293082253) (lf 95118293082253)) (node (lf 15369412781) (lf 8855464061865049227292) (lf 15369412781) (lf 15369412781)) (node (lf 128656686547147) (lf 131955086458956) (lf 128656686547147) (lf 128656686547147)) (node (lf 131407277777123) (lf 8781650055176219508748) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 29139004497941) (lf 3178857) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053937981860438178) (lf 123156845821996) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14430150867) (lf 136354072559706) (lf 14430150867) (lf 14430150867)) (node (lf 130857656139946) (lf 7305793441184017317910) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5972959257) (lf 8043555118842196099096) (lf 5972959257) (lf 5972959257)) (node (lf 3959873587) (lf 136351522422836) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 9150621005030519259220) (lf 66526963769369) (lf 66526963769369)) (node (lf 679987) (lf 7010555472807673069606) (lf 679987) (lf 679987))) (node (node (lf 6375612447) (lf 94568469331996) (lf 6375612447) (lf 6375612447)) (node (lf 104466155389082) (lf 7822338321638029361206) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245099727) (lf 7010483398720960593928) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178765) (lf 8781650089261079969866) (lf 3178765) (lf 3178765)))) (node (node (node (lf 647199) (lf 3342663) (lf 647199) (lf 647199)) (node (lf 127004935774371) (lf 123156577386536) (lf 127004935774371) (lf 127004935774371)) (node (lf 114362968260804) (lf 136353804124246) (lf 114362968260804) (lf 114362968260804)) (node (lf 9076870068535266394278) (lf 7305676346494193844244) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117110136316053) (lf 3441009) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 8265096202707324796972) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 8043735291414593568844) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584211051) (lf 8781695096670051434518) (lf 7584211051) (lf 7584211051))) (node (node (lf 972865490711134344) (lf 112160387203096) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1499191) (lf 8634031088580233429044) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 9150639020528540401750) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 8781541985277836836906) (lf 8121147479) (lf 8121147479))) (node (node (lf 14966841503) (lf 102265050841116) (lf 14966841503) (lf 14966841503)) (node (lf 105015844192430) (lf 8855491097756464660534) (lf 105015844192430) (lf 105015844192430)) (node (lf 12986944728738600517664) (lf 5534689831825006821388) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277079))))))
set_option maxRecDepth 524288 in
private def p45424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46763648452a33717e481951998fd2020a8cbc0830fd2247c8a350dba1b609d28cac14f21d9241e49389070ec1464e3a78354a3230f1c1fb50d1a1a201028c7c149013a0a6418090eca31b007401d518b8bf212fa876d11f117a20a41398007000643b288fc7db1002447a888d11104f121ae47a886aa1f31d3c1a850f1810643c410947cb85ce0d32006c00d010643e43e54835917a20d28c4c1fd0a5204ea43fc86f10fd461e45e880aa21344240415185846a09923f5c7eb010540ce04184bf20661fa28c1d14d041946061198264a2ff031408e517d878e0b1a8bdc5ab09ba170c2c85179862e100a8bbc93510bf249c42f5175a22a20628b9c8f51065292641a88bd0fcd26c605682f906991f3e3e788949297252c06f80e31491252e4d880e5129545c618a828ca2df1ed44898927124945b618a90c8a2d724d4458c927116145a688a8830922b245c48a47f18fe2020a454c8a9119624ea44cc9271131459e142839ea2cb07ec1d151638f0a17243de516183ee101a8afc35f07e60f320e5c0ab039524c64998931217545760b4804ca2b7128c0485159895e17a2410c0a91041433e04290ce905f020c87c882e905b247c41651578d7e19fa837c02720dd45563028544a2a708c432b827aa2a3020c88890d8a29f243c412514d90321f5e48787d6a297052410651498106444c0925147907e0cea42ec93310b9451605c86130455446e417911b066d1f8649087e0a287434c19b50198ec21ed480c8904a28344ec3de513f8ee244f685d913b8f6a406449851399ffe233289bc63f21cf1d8487388cca26b08c489382c9104644ce490882ea223444441251098fd2247c3ef4821804601b23e8c87f0f9f020c3e887f28f93208441487c90f9e1f5443e9108a2631fb404147cd81061fa43f687c90f9a1f5443c9109a21200f2897c083086a1fb4896c90f10f144ae41488bd10f944a625385eca24f08c413a5125881a146421d5123829e441a890c09f0546053c04187e90fda1f243e687d50ffa447e01c8001023940d60139034a21b4434041511d8fc2446e4908840a23312740485117a226020a887d10f0105445648787fca2271ff4888c90f0fd9443e3f7905f023944363f8910b8672211e3e78846a213001421a41cb8396433a3fcc91f0ff1441e01c90d1810643443ea510591ea2022874d0e91041440e0f0811ca203247c41048079242201a87fc23505c943f648f8874a1f7020c40390f992421faa871d0e30fe143de14b8273041a208448f8814a1eb0834879c08321e3434440a50ef818e04e23ffc7ff11ea209a876c11d007243ae3fc90e9923e1f52873c9331209439605190d4a1c709cc870c7cf1051437e19083a2a1bb24d4473c92711cd436e41480830f9e1fc2137c31d05c1099e133801104dd43661188272a1af033c0d650d58666434e041883f21a3247c3f450cf805601b2866c087080d432e19090c984660a32863c321218b08cc147490192721cec3e9c7d31201430e3bd87bb200340043d050c18b8a17f285fc0292059212e259847e880312ac2f643ff8802022c1ff423f9096217211ec23d047e1dba85ec131074542ee3bd87bc909b249c42650b981ee42de1b0837ca14b07fc201808f0bd518063da8601214a249285ad055002942ce0168268a163137c2b290aaa15f1e1c3de50ad81ee42a2855c1050a0d42a61b1837ca14f17f444c90a5924e230a851c4df0ace428607c8506909724cc425509f86c6242607f837c915f24243b0489b922e226a407c8af1266203a84ec0d50edd426e45b88cb10c5426644b9097926622ba84ac8af12662442849c0b70699228e49988a2a1230f741ef836f05bd213e48b884ea11f004c318508d80c2087c0e8508b84860c7c16f50898f16155408d851ca10f0c7416e508586360b7a841c41b08fd420622c847ea0ff1ee439c8931126623ea462c5fd09ab245448b88c4899b133404484d4a0fb003c212507b846e41e611a83e0a0ef0f741f0823520eb0c7416f50738a7214c406c507181660adc023506f85760132836c4a508c941ae0638108a0d32084833c91f107d419604280890bd1219e48f8866a0c711043c9843ea0c321ec82fc8f50ffd4176220905b8cc219ac3b750598ee6191482bc7b511a2245c4945055846e08e43b745418f261504829c4a508814146252843ea09f129c232504d8f1e178a81fc0b9207d412e2578090a093033427550478ec61da42a1504583e61792821c78d0f514106058903f82ea0122116c0c70215089e1168085044d40f6306903b8942134a81cc08b045140de05982b7009540d615d804aa067247c446503181d6092c00a502f894a11722a3c5470eca15022f3c4a109a602142f445e38bce02342f1502d816a012a815c1f30c1a40a625085e8a04f127c2205025816a0122811c477093a1172810c49f087d407e131824f002940762c7901b8f6a22bc80cc9331245405e11d82dca02b1bac22586cea027244c467c927119d4046177900f8f6a20ec481892aa01b1db43b2900b850a0e8a804c76d0eca07d40fb83a0a00f16bc2258594a00b19e47fb50038b561642800c9111fff24cc4984ffd81ae069a69fcd3f1aa6153c6ba4d3f8aa6156469f4ffb87de2b4a7fcc4e300293fde11d831b05253fd62d585c309ba163a7f9cc410aa631123d0c7710f41) (q (ReplayFast.packedGroup 6 0x12ac0f685312546166c10f85e4a58307cc05c91d4a57f146448f906102494af600f809725761f7e0a287f90fbd4aee0db8054a5730c0c1fb52b7803a027c153803ca56b18ac36e52b386064ac63f8886d07ed4abe00e8435255b474c01d52ab804601ba954c5df254f13942d052a583ea033c0d252a38b363ff2950c62b0e4d4a7e398864f0e2143e615c90f8a53b0e1c08e420f80aa494c107529b81aa0d8c0d25299816600a43fb52978c92109a94ac4e50bb61682949c139028214a40c0529184ce09a41b2837c80b3026c010846f00b14a3e3cf86a4a51b06940d480d70b41438e18681e321c520c61838231078e0e2c418528b8c5e005233ac66f0cea1dba944c38b23f94a1e18b8352a50b21fc219482f86120f1c4175283a2660b2a8bfc38b22fe1ffc1395281853a472a93fc1f1080520c641882caa49f0764927527d895a11028c9c0bb232549ee2558446a4f31234465527783f6024293ad10124d549ce3ee8895097d49c60fe8138a4df189c325526d852a012a935c385239549a63e28354a4cf15fc0c852658c1a08a2931c40506d20f82902d20500a9498618b81ff23b11fd60ff87f4a4bf1ca4393862b0dc549762048432a4b71c540485259806a10928fbc1fb23ed495e3268440a4ab083c02b92538fc2205a928c0270095493e00c81b32305493613a924b801610d2924c4af2455491e1bf827887230e641c8876ea48b0c0432887330e211fd6192904a8fc7015407387f50fc5490e3ff8278a48312842f5523f8712440a91ec35d079548ee323876ea47311bc02b52378a7210fa91ac85d124548ce292843ea0cf232c3f987d510fe419a918d2250fb548be82a8268a0cf419c01e522d8a3204928d3c8cb234d48ae1928728a45303bc1238014a44f41ec1325225908e0cea911c6e30c4e18bc136522184624404416827305960dfc1e18406a43f41541364831a26a20c290ec7350675486e2048434a4330c9490bc4ad0121446e17f911b059148561928402a427453c4485211802603441be826ca41f0e24906d1cb0ffe440a905c7f922054826054804aa40f0764902c7e510360832901c7d70081480601387eea3ff0dfc20251d1807243ac88151b1864a10128d6c929119217f28cfc3c10d2224928ccc0b9099d463e0138048a3170a5c1395135a29e472a404c14922050e960618808873b0e743b383a4a24b09e487bd12b086940c63cf83c09ff7028c87b4933804a0122497c49123a124b618091ac8a8315042a1492b81f640c2404c3091011249e246918a924b0c0c19d4921861a46c248fc4932249245e7f98c4e828b076c0a2490f83b6467a481c1db231d23e6245843491ef0c1c89a46418ee61902321c7730c850de63bb837889f71dd427d44f98eea13e227bc77509ed13d63ba84f491eb3fec50d46458ee6191231ec7730c7918fe3b9863e915f245c45748a7922e229a468c91711a123c649389249073249c41c4857921e215a3fac90f0fe9232e48f91989103247c4784871923e2202432c87110c9214e4388852907b21c441e481390e2204a464c8cb119122de46588b6913f232c44f488b9196222a408c8cb102123ae48188ea91bb240c46e488992062222469c90311a522e649988b891cb24cc47248d992662362437c86f11f1238e43788e2917f21bc45f48ad90de22b244ac86f112922f645e88f691c322f4470485b917a216a455c8f51155216647a8858903723d440d45bf924216fa3dac92f0f6924a649687b4924b24943da492392461ed2486c92b0f69242e49487b48ec324343b0490592161d8245cc9050ec116fe45c85bea30702748c151fd878e078c18483f6a2070314881503d817240f28fdc0b5206947e601180a9009147de192915aa307460c01c50ef83de058c877514d8bf645328fac21d0f8d20ee481883aa3e707bc0b48138a3e30c0c8f7c0a3066546461c288249013078c1e38809031945fe0f1838b22fd1ff60f1830322fe1ff448788692321465630984d2844b07cc3048224a1b30a6486c480990120b2a8c3c5e90bd645ce27285a6901345cc404486d917a21b286cc09f2329209618681e32322209486c4829a30e20a28f6c38921d92096412890f10d147ae2e48b0a910f21bc4435071804e41c2402c91f100905160608145023947a60fc91d8a3cf032400a5037804e40da8f2c1ef0121478e09480d8a3c308cc134482f905e0b2a812c029204916362c685892031477e25586868fdf02c402440838fde020a8eec0bb23b7127c04851d9817647562508090a213442402c47f7857a012a3f6c8f50fed1fa604187e90fda247c48787d50ffa00e48ea811ca3af1cd425e51d5852a0dfc14651d3a1fa1f528e8c7d12355473e4038876a2eb45d410951cd881a4672888d1110105472e18390d8a39316f480c51c78176470a8e2c8771107248444151c3862602428e0c38504f546fe04187e9123e1f5401e800321b546f61a48090a227020c889811e90f3020c3f487ed123e243c3ea8879237700ec833c005086521d68338874a3730e5420351b78ac610928dac31501214536020914d042546c60f191b0a3670e2c87651b1818a46be1c59148a35b0a6419d906921b146ae24491a9881a10d28d1d1a30105469e44684bca1c7438c04151a5899202428d1c7ed23431f5c01e47f38fe6020a8cfc149023d) (ReplayFast.packedGroup 6 0x37420abc15b02ae053c731545f8f82134a7ebd45d1fae19447ec545d8ca6195c7f8545b857a013a8ddc7d910f646eaa2cc6d90db619f295cc1dd2571515e14b833aa8ab0c0486d51ed829e47b23e4c7c904e9514e172945186d20f72a27c30f04e946868d08890a89b00a4026544b8cda4f028dcc08d011205ac11550f5864246e23f2c089010e1caa2cdc1dd21e90b1e2cd81ac831b08f41464055878e0bac02a818d0002001c16340559016441441a87e522fa000c02a5449854a0ceaa23c58b03210b1e17f82c6a88b07840628124a88707a43f8544182c604eaa1fc59d205d50f6183827a91ef00cc213483781a614d40a0433183ce0492195c6570d9208c419590db04ea23dc415832f10de1c42195c32b059220dc899886f0fd60cc4388432b865a0cac9fad3f50e2150ee25486d508bd50e60c1943788921692a1ac90d11d61b2aa19c8eb116950c609d83a6a85f1df43d0542d89be50ae3cb876ea853187c31e542789ca16848298548a84b07c49c254218dce1714a10875b0eb21b2ca11d0dd0f7150862e286e726ca505aa0fc75b09de190a9a6c5b3269911d61f78474a83b116424148899116235223ac6f900a624344448474a8371e5c29f5419890a184428253378dde1bfc30f93370d95505e2d585c50b1d505637e86230d95504e03582faa82315bc995540f91a223faa06c8a30a3938862d987751c6111ae2358e2708d23882235c46b08da3b8aa05c4b92359502619482f2a80f4e1c2ff5405a65a4fb2a01c7612803227c27a4e3186be0fcc71853ff91e24ff648993fb8ef61e829fcc0db03a54fde2b19308a7eb22f43f853f38f6a204c0e053f18c3e18fa9f7c44b0b1d4fb62ad93eb89b613da9f4c4d90aa213da450c85311414f9e32f876ea7cb24343e9873890c323ac43053dd921a234c31e52c591d61b32780c491258939ce89d87ba9c630f9c9e54e2b9c564f7473981b51c6138ae7158f00a46b062491a83cca7c717142c853e1915e24da9efc7d312194bbe977890aa2df4cb427a4e6d8ee245ba715ce6d036e38aa9eec1b10366382a9edc1b51c714f6618d823b051d43ae8c690eb02394f5e18a823305560a3a9eac02f00e14f4e09884df27a3150c2a293cf895611029e6c6ed0e0e23c449a93aca7971bb4162892310ba0f2a9e4c24104861dba9e3c76f04860f829e2cff50aa6170c45888c30bfd4f0e17f87f0a78308cc157828ea38b1244206843b238a114a9dfc6090bd54ef624a840d0cae10ea9ddc65708714ee60629112a76f4d1c23253b58926232a9d9c30d03d644c20a8c15102454ec69d885f50bf63d029d8cfc10bf23cfa9d7c1f707ae06929d6c7830f754eae05b81f101214ea605b81f301214e9e25684449ec70c4c17a8df1846a0b726f5cdeb1be20a747b153a58162013a6f5c2a5052e0a8c6f553a38d2e33d29d0c6ef26b54e7e348868d19dd24c64988910a73b139497a50ab8ac6137c855539b8c3e190a9ccc03508514e5e23584691c194e563e98918a727226c47452ada55a10ca9c8ce1502a237fa9c7d16b0b214e3605c80ab1c250b1e17582c6949300c408742c780aa2924163538b8cf20a4a9c4c08704554e1e4648928a70b0c7404853838dbe41b29c0c0c1018a38029bfc0d503594df601a8014a6f71e543b753798112021c393537780c60bea9bac4990c9e10d29b9c08f01124dc6147801100954dbe0fa80cf02814db6292927aa22f076c88b8122a6d70f5c84353698d9a4d9e1f882c107b54d9645b893b116a23ac37f86cb0eae1ee21abc0ad00e10d3e1ab8087069d4d8e1b483da8ba7174c38487b8a6c301ac0ea535f8f664d642e4889726bb3ffc3dc4ebf870e3afa9adc61d0c7d4d6626c854d09ed4d5e32e88d911994d3626c934ca6ab24d49a9c61d119e18fa89bc61d226d4d463d9854d0b92458c2ff934f919224ea9a6c54d22c613dc44d8936a69703dc1be53498d361e829a3c4e50b45044e06481a4821b044c007810ca68b1bfc3dd534387e2458a9a0c7690c954cfe47592fea67b0c74202533b8bba117a99cc4e10a094cde31e933591a223a2999d32d09f54cc60578070a65f00bc23d8424a65b227c494532b89c2141a994c899119e18f43ad84f4a5ff1b9c97f532789c2142a971c06b25c54c96035819d03a54c8e27093218836142a98fc6ed263b248c47286cea63704c498cc7970a914c5e1b09302a62b1e5c1d0450989be1422989c90d262323ac368530f8ed24c3692c864aa617092400a530989be141a983c19d260b11642d353038f2e04c41d0530185aa0f8297fc6ff0d9d4bf631386dca5f711642d052f9902224a297bc0150c52192a97ac19d0b454bce2e28592a5e322cc977c89b09ed4bb618e8402a5d7040c28552e98c520052973c8e512454b962ac84f709ea036c20892e383aa121410184b30c054b8627085a0a37b0d048de51618b5a458296fc21f0432024296ec0e503814b6e16a86dea5b3248c1ae885d079d45be8b787a0a5af0b541ed52d586c60f6a969c35d079d4b4611a82dea59f245447452cd8942132c04852cb8c3e1b428b0c4db0b293c3618e83d722c13aae00782649d4f3a9c0f092ca9d4f3aac75381e91e193aae0f381e303d63aaa932c0b924c94b2e0f281e31db54b263f08876a58f0a9c962c40d258710d48e9803c9c830c141888e40a547))) (q (ReplayFast.packedGroup 6 0x55c648987a0a5cf1b9c973523ba792005406a923aaadf555c214556d84122622a9bcb3f07d227aaa97cc392a6e4b6259ec7b5121a2194475839d2a5e2cf2ab5c2d103461214ab4841f002955a69cc8484aacf2d3c1f68a0caacb2dec5bf95598ee654faaa0c0e52a81552e3bb8c6918da552c602553baaca54ecaac5565993a558e1d68bc0aa771ba4a9d55618a9a3102aafc54d16c555762a58541140d556ea9e8a1513fa552c50c5559a5b230541d68baeaaa708ec18d82e4aa9f3264aa98c1094bb553c3778a5caaaf004400782e501160692aaac087010a0b9400981a4aaa303240884a078ab2153466b494baaa2268c4d4954101ca252c3738a06935315344cb415982b226d42a989a8940f1ddc50392d91409554e37792d8aaa3156c0a3554f8dce1ba452f554d8dce1ba46ce554b8dd24b62aa4c2cd03420242615c6e71855551e6369545aa7e31a2500c3e507da2802615c77712464b6447292ff1855550e18e81f701212d0637386e91aad27b65bd89ed16822dfc3b986e90c3e0fa4989553f8dd254faaa0ce7b1d3617e474f4b458e0e2e9a59ecb4522be2cf2503d2d91246281c47292feaa7f187c989553d87ca0fb44fe53f38eea0fb407293f2aa77329ca9cc3ad178954de6dd86ef1b6154d618f8726aa672d6ca98c9eb167e2d741f492e6aa5f1b443ae861f079e2d0a4f7cb4307d227baa96cb5b0dd22d5aa95c69716b954a62ac8b6c93e32d141f489f093eb27d41f48b48a5cf4b9c97f4b9faa522e7c3738ba0aa531bbc3748baaaa4f07b4114432b85fe0caa02ac30300a911d62de8474a58f12449635297806a4a5a107c097041d4a4e0fe9292a453095c914482f83c620ba8a6c0a1229948460639210a6af1a2c9ab5255812e495232dc7830cb546ee05091baa8af0c0ca2b51ed853a47b2a24c3032891511e053921ca6bf1e149af53d38ace4f4a95fc1e9257d4a7e24c929ea2ff0c348bf50d986024362499c0b5126524be050892e925b027c4964dd38dd2374a9f6c5ad27d9508637f9420a7770794a2353658dce4d929d1c499277548e634693a28137026c91c53ab862e4eaa9dfc1f3277d43e605d90f8a577007c95d529d83ce4a72979c5ab25e545f6184917c924f0294493492581462492a92c4952339473624891cca2a70c2c8a95181855a4602a67c035299d530624494c0aa4705d49d254b783f252daa4fc1f9293d524e00f9492a88307bca20539b8dd24e6a87ac1fb21e950563739414a7431a2c9d0538b86464e2aa90c1ff23614d662d99358a4cb07cc93247f781661fda163c1f9058d52c633194b0a413008c904508b8dae422a80bc31b202d543ea87951d00e1547e016826caa3b0044a8dc2df2a33023c22f55178cae1f22a8ac19d0b49544e0ce95118b461db41f0550f8112117aa86c4af2a170c7c04855098ece0f6aa83c19d2995541684b8594aa070da41cf55018f0a1ee2347c68f0dee4d6aa7fc013001e09aaa7ec0c7001e4c2421454fb84660a42a35c6ef0c7909dea358276a9f31dac34154f782921a12a7ac09f0f9153ce3b683a2a303009c8c054f186c60f728b6c2ab22d953be2048436a9db12a418f86d90e491f26a3587c8a9d712bc0ff85e8a87b08c4a1e53db80620442783cc0507d22832716c3e9141d374e20a939a9b9f2c143798d60935738b49ed8f06828f055c6ec81471ba525164d585b1128905660ab815302b2373aa74c0bb016e1862a73c0ad05f20d4aa72c7010dfe33caa71c7950c4a19f2a70d4e10d221a7454754e1952a1a4c67b54df87c20bd483b54dd96960ee44be54db81ca4d32a6cccf10d3a2a32a6bc68b0d2e33da9cfccf1273e33aa200c531080153563778645281f503c39d42c781ae0b1aa69c7ff02454aae05492aaa9a3009406381650215533e15c82f50c92533611a8268a99713842d154c983f2044aa63c76f298b18b400a50018ef640043dc54c38b66156473654c1881611a422754bf87c2101aa5ec66724f9421611d9084a9770c341c29110a973056c04e8038a96f129c2ce85e8a4d302dc934822aa96b52d4633854f192952d62a6855318e152ce0fd84048e4708cc14947218e42023c39153578c3a4e843809356a9631d8c3b482b3047a0c5414754af8606029c39b9032a95b00bc03654ab8aa215542ab8d54a95300a4024545b8166516aa53c6f50c79513e32b944e80df071c03754a58b5a136c27a54998b5a136ca4c5255803e49529c3d3870c05528e0d793aea94318142bf85e4a93f16740d3549d83b6028c889549b836e481604b9204a933226427a4e2d836e06c4716549783d2525628c811ea92706dc04b8056a4ab06dc92a54918c961da4285548f8716240aa46c6250c95196e380865aa9171d9c2a45489813e0a6418088cb22261f540008038a90f08c486d5127860e449a9e9c79727a552160a681db042551460ce9450a7d716b49f5548391722442a40c61f0dd218faa3fc7690ec61512a3ec883104551ee30e863c8d0b0c348d946818d0a1d8c340547983b637faa3bc7f902394c8626f9320a8eb1dec3dc547388b21b72a38c06b090951be206844ea77307849dc546d8b6617faa35c00b00064b0aa34c6f70c89519e2d59140a8cb1bbca03546389b213d2957c409255d51861f883a6a5431a0c95086849bab054c6ea4e638296373a6e8cdd5028e) (q (ReplayFast.packedGroup 6 0x1c1c6ae4d378b8a172469b49a98ab626a25a2c6ff168954bea97946cab57154c65e55a99922329c6369095190d569e45b95a589b6505aad1cb53169e2d545af909589b6505c2ac909527f5563600a83712b17139c3b7552f8952130c17a952eab07152429f812b0af9552e26d954b22c155ce5c98b9b175a136c2ac94172a97426427a552faa5e551e17b8484aa8b031c1d15531943a54c450b554189ce04d498c55318e0e430aa97d573273151b611f8464a78b4f141668091284a07bca4583dca78b13242425311aace551a96ec77725ba54fc1f68a11143a4f1450752dd990632749e28c76986b029c8d34c3182ee15ec48b814713022504aa0898690c71d2c242480faace559230bcc8d142a31a464192f3101e4b72262c61f262222d211fc23f00d6218c0cd861708aa01ac61888630336131461a532594e20ec45d752d38ab213ea30bc235002a00c401a93610c2e51c2431c1d30b4613a411a8862986b08d41728015010e30d291dc3e525a530e63bb8c3907ca54ba61ac03509a651c2618c19d05a24c942d180cd10c700c400a44c588aa0b044f688630306066c2628235002a09845a78c0507ca552a431c9ed00d6074c0e885a3019a1f14acc80112a6203d41728603811608aa262c45513da0b042248183033608d400a803104c2094c01a9471098a1f045a5860310c60f9453883b71829218e3ba953f181a4b4c43188c9191a55ac9714603a8e212cc9b082030c0632441f292d32b0648ec9714603986a30c461c8a7324761dec9a484d50c0527b6035819d05a24c940e885a3019a1db4ac0942507b908fe11f85a309d227b4a3682c108923c1c5a78c6d2b3a1ddcaa2546d847e27b42d184e909ae4d1c224958d28da562cace95a28da7188c38386d2ab470b04a9e9584ab431bfc34b9000ab175674a9e8775058211243e287c12a7e54f43ba8c9d18ee28546468c0d0efe03942e4835d26b2225c44f8fff117224a4361c6c30f714c765cf953f2b164c72a36d53705821124a36959d84c2566611a8014a8db1dd4a9f8b56a69f458c9a7946cab1b08fc4f685a309d21db43b284d7268e2d6caa9959d2b1a1f0c11a9598ab3f227c48d93faab1b554cac6559d8f8a5632acbd4e519f1564621f8686ab1b30446488a1918f656342a685c901ca1e141f883f309ee2f1444b83a71146045428e49ed8b4613a43b693470582112416883dd07e227b43bb95910f8a1f0cace95672b2e31b2acec4492b320054130958507da285450e8a1b141e1a5c2a7959b8dfe430aaccc015129609843bb8c7b194a326465386ef0a9e1a5c9ff559185a20b04ac85597aafe54fc9738d56ab2b2874ac9c3ad13ed56461f895912ace0fb45098a0f06ee4d32ac8c77707e2112400a82612b1e54fc6348c8d142a03949a68c76ab1f31b4648958d943203949a68c7a971b0e8c20249ed8b461db41ee83f105a213a49a382c1089227b4ac687c316b62d7497f86ff11d624e43dd877b0f0a2e32ac6c3f108925634ab3957f2ac956363ba81b9089200541308b9f16aa248c7ff88e5171254fc367958b8dfe2e825c4d16317115626475933f92721eea4f6c5a30eda0f741f882d109d24d1c16087c50f822d6c4f6956703732d544f58b51269a06e49a849ed98561124a9f801504c22d5a11fc4550582112411f87c50f864cfc95295552a8627b43bb953d2b124b9c22a92a52aaa550caa98ca9075a0e745e35589aaa6329cac3c3ad073a2f12aa7c7772a9e3292a99c7b12a6527b622482c113da2d6a99fc2d103461154aa48015098e018c99f55858eee43faac0c0632a620052aa6c8af11d130ae3b88775170527b65a7877513d91e8e38093ac847f060c22a844905ee08fcaa692a52aaa554caa18b550f4632541d6839d177d1e8e3d187c118555536ac0954caabb107c242554d85a2068c22a82c108922d543bb9549002a54c464892d998664b62a98c4c9267f00d424252d9aa9a54fc486933f1b39280e5018c3387da284a615c7770582324461592d9192530ae9738c32940732343bb953e8f470f941f68a02847f0bdc22a87a318564a94aaa95572aa208fca9884d308ee1d2c3e095270c9609543b1862524a2509c2b9817902b2051c4ca43cf90ca0f3aa98c23f1856555caa884552aaa1e8ca9884d2a5b31b9c96c555b8a961ea2a98d2a508ee167c3a587c12a4e192caae82550ec6189492894270ae6051c0bc897c93db2d743739530847f30ac0c182c1089208fc4f68f072a9508fe2248775169654f4625953f2ab60394606835d079e08fc1bc558390ba2302502c3e507da28125a3c9f307d22d1a615cc2b2b030b440d1957f84c20052967d2cf285d30ae3d1845505821124615954909922d843bb8c6d2afb2d04ab3953f121a4cfc6ab557ba66a18fa615c44918562d2aabcca310d2e28baabbc55919e155d61db89daaadf2a041db8c9caad71564627555f994e2a161db8a84a477156467d4c2b8eea0b046158c4aa1ff54fc9738c9a9857311ca9f8a0187da28224a5c3ed14311e8e1608449090a55ac3d1956f21fe2d84500818318de30ac63647a3aad6555caa89555254a12142cf8183089255bc91d952721fe557ca9e87c705821e8c3c7817b04aa013c4a5555faabe1f1a87fd0ff1ec655ce3248752a1ff0c7c87f555f8f461e3c0bd955f04aa013c4b5c14712d5) (ReplayFast.packedGroup 6 0x304e1f28c12974b004caee4b99811a11925cac1f708052e0e5cf8b94898b1e6c3e3423f847e1314aef4b7b876e29f25a0d5bf16a529465bb8b7b190d1316528823f0582112416884c51706312c5d292cb16823fd497283b913012d065a08c6f173231a2af3c3ad17714b2e5d28c4b098a0b44160844925963fd497295e72bde4bfc1dc898eabcf0ee44c252cb8892579caf792ff08921ddc96555e78eee579c64487b11732320aaf9c3ad177957c6ab58c82974b312c2248ba518de31c463287c32842319a5d2cc4b05821124af88ba5191657bc97f8ca8abe3312c26287770582112462195ef25fe4b2e87f8c9b0f624b2aaf6c3b913194b9610e936101ea43be07480149feb1f1c5d2c2d100d61f0c9724ba189f6507c27a4b83847e294426282d1059a41b416084492bd62e0c5d08ba52bda31a403582c10dd2187c36888ed11d622dc49c8ff50f8a319a7fac5c5282e4bcc7fa94752176135c0c18c630e0e0fc40e981d118d6514c3c990ef0a9157b603584492bde55ccab587c519192e963e08c71089257bc5d2956b8dd24b2a5d2c7c108922e943e28d9e974b136c2e295a5116622c444d88c32ad61b4a5d0c2d12bd62e44632906d0f8a0b042248ba10f62320464185590c3e1b444748da709ae13641d683b918e62ef498d898497431ddc16084492a7e320a5c8c7c119152e0e11f8a51190e31b43e2806b08922ddc5bdd57319212dde3e08ca68da717fc27b820301b64d82262c2d105821314af58b5b16a62d3c22495ef25fe2d72262c6d30f620b0422484c516b62ddc5c88b9511ce57bc47e8b7b17022e0c34b95ec972b1b4430f92ff17412e465c88b97172a2e6634b92ff2bda239447d4b7788921f0c5bb8b532bde1b4430f8b99174a2e82af7c4db00d6112447488ed113622dc8b0818303a6036c27c84112bd157b637f93370e72104425994709857085c04844c58da61ec41608c2b169e1f143e0806b08922d4c26295bfaae62d52262cba3098a2e72971c2850d0130ae5c992e316fd2e6e10d810e8da70b44166906d058211245cd95eb25e22da436987c3185656faaecc18303a51b4e5bb87752bb21b4c52e87c68da71dd497386d3174d57ae03587c525cb4b94af4d4712acb127423252e5883e119400a8089011a06640e981d101d208aa48dc9131236226446492e4aa6f02e40e84b9b80d60b0422495650eea54dc5cd953f263a1f045d195730f8a2e62ab9c4db2b4a22cc458889b11864b9296fc8b712761ee25cdc44905821dd4a9b84db059a01ac9718b9f1216248c44d909722c256940c18b9b03a6074406d92df09f212742089470a5c711243e087c5175a2e6cab985592b4a352420888b101b6230c9715537972654fc5c84a05aa7a54da4f8ca0513e1579ea9f92e71b1557963c7853eabc7227c46a55e189521192528c23f14a2577e11a95dd85ca576e0478464abb34b9c5ca55c78f2a0e7a528ca0114a12dde5bb95c716fd28065008b4aabaf136c2ac95a51b4e22caa97d2f916bd294652887772a5e0b042248c4d25ce312aaeac0e5145957462ac8ce4ab9f1a44a1755c98ab2339a99fc4f70ebe0de2369c7830e0e1b4cae488eb07e24cfaae4c4db0c461e0c36988e911da22bc45b835914ca4582528c449058254bc5288c2b16b656fe9738b5cab771c0434890c2aafb07d406781a6a8db0eb45e353938eba0de297cc3ed14394bc625487269b4f226c1bb84f69b4335746cb4d49ab4a136c2ac92f0974b50845c844c5898a56925b2c7772a7e2852530d39309ed2946a97823f20da0b04224946d011a127425487c314a229745308b650eee2e94ab38d48974b1ddc52e8ba518664b9c6734ba58eee56ec64495a5116a23ac3698ca096cb2d94ae44a61a0da29743e18449174a331c8368a5d0f860b4422482f7090a104420f801506e2298452c8d851b4e368407284db0e0213e444b8fff212e4eb48b08d7387e229960c183dc94c3299464385c52b4a136c45988b7113624ec27c95cb01ca298252ec6a90c4a56fa528c7c305a20b3483682c108922974242805100d200546b995c30eee4b64abe95bb14a2326a6b9cb5b18da252c3bb8371194a4be46cd8a591b0a1bbc26d892327e6425c0c1858f07ba174420295411ae54be64a58777190e569445b89290dde32620e1d2f9038529763e1844908222974ae1877725b255f4add8a5114be362c07295d094bb2d6c636894b0eee104452e8d9b14b23614ae78da694bb10444a58a5caba7187434586ef27b929765328c870eee569426d88b3116e226c49484f901ca2972532cd9514ca5746ad284db213213e26a4d2e71a92354aa46c6a929194b663bb92d8ab9f1bbc07284db28474cb427c4d5da03656926a4c7771a92508497383ed14813526ad68d5d1a921e0c36985c5284557361ac83dcab8323f439c55a78c464c4a5b2cb652b822e54ad38ba6974b2e6c5d58b7f17262e942e295a522d6572e3c187010f7157265bb95c7970250845bc55a7ab4a50cc3694a518eee1ba430f953f0da20fb447695a714a156e6adc8d60ab8b0fec1d055c396aa2d74ae0d42116a556fe3c6867cab7b0fb45089421143556eea1092e707da2842adcc7011ab5299653280e51ac156de54383a9178d56cead98e7cab6b1bfc3838cf4ab673a8c2fc8e9cab630c348f655af8dfe1c1c6d155ad8dfe)))) (q (q (ReplayFast.packedGroup 6 0x1d9c3c794b307ba060c3e2932d082a1bd43da89291026222c238955514ce156452c555581ca06fc2fd8c90a65b34cc2ac8d1e9b37556462e84150dea57543bb933296cb203c27281bd058221445cc891d08922d942a5853f0f1e1e4c3e29555265a36c42ac8d9aa65b1ddc9968c96aaab34a42ac8d1a96cb316464c87770dd64c4c494875b113e13dc0728b64901f06f43bb82c110a224742249311037a0b04428891d0892203ca11c94b07da2854505956b11d223446e9480f8f82203a996c6eb2b4d203e0de87770582214448e8449101e5564996953114ce34cc6bf80e5082a1bd426c9422aa63153c669532daab21ddc63d8a1918ba136407286f525dd203e0de8851123a11243e28c990eee0b045b280e518ee323462c93590dd64cb20dec7c10f8a1124428891d05822d7c4078775169a2d5c5aa89eb16b654b420a956b0ab254fc47488ed1136222c27d81bd08e54fce3c9867c98730f4c3b74c318b92501a5ccc4a508bd2d0e2d1876d07b924760ce85a32a2213a4168845f0f8a0224046801500ca074c0e880f50455214611f95130c2f4fcc5cc958f2b0e185c3e2823f2a9e1f049f9891d227a21449318c7107f2579a48ec7c52a9e1f045a1836906e2098420281410222021c1a08229123a0bea5a1c7c52a9e1f041f08b43034e30e4aa880cf2a620bec81b8c30aa631f1448ec255241230c2428c4492aaa0fc4836913d24c6069c1a0832507c21d4c3b683590ece1a24353853f2b52152ca9880e506f22144429889f123a13dc3ac84db0f42322a89ed06d2a8244f2ac7cb4f2b0e1f1411f954f0f824fcc224958f07c20da48d8840506821d4c34495a2ab1f561c1f887c527e641b42248183034e119404784052a822d4c5a88b5522c245ac8b15587847e4fcc1ed83df06de0dc45a18014a4c7069c93146178f8a4fcc5cc8616a917561c0fb81fb29160f82ac3c3db07be1d9c0fa8548ab0b458c6395555aaaa30caab7c36907f60f6a30bc23f27e6185c1ef83e106d244f6aed84048c2f1f0411f93f320da060c5a181a706e211941ed808f07e21014aa086172ace2d3c636913d1a8635346aa8d390dd2174489f513d8eee44f2ab6c785228144f66328c6918e21714374913c8c2f1dd4ab68617186632446408c75191a17443c2956e8c2f112411f8465098612a4ab680132b1e185caaac3ed143a575c50846178eea555417d875300a21a24aa38616aadb55b45aa556f8dd24502ab6c77516a62d44a9685c50f0a06e48a0555783ee069a9f9c23f08aa54440d181a127e654ce1269434a7e708fca8881a1034611543e2953327e6559c6368777237a4b74a1a82fb046e11e41ed83250ea61a24aa38c68aaab0d1c135554f88f21d4417d53f3847e1154a8881a10f8a54cc0d181830f8246f496e943505f6091411b805107b60fe4aaf93f32b29551e30f86e92a87415c31f53f3a7e61ba4ab75533969e08fc22a951116b606840d1859f0f8246f496e943505f608dc23c83db07e20c943a9905516aa1a245af855927f6430c48887071ffe2d648b1879316a150d68de801500d301a417d53778c3e1ba4a1a52dda37a4ddc0484ba588ee127428284e108c90f3e1e794fd174a4b74acc54fd879e4b74168810900d64f1496c95e8a78b3fe4283931d81e200525a3c06b05a24b747fc82cd20da2d1c96c9471093a13240488195278a074296cc503002a06640e947ad968a430a084c3cf0212106c232849d2a8d04261608449189604243e287c30f5943fe2e8858e82130b441e792dd1ff2042462582c10892570c3bb92d92b7a43fa975c7850ba2450296ec41d00d2359e232849d09092d1e2828547083a53f400a4109879e0b341688b47173e0b043e08c4b1ace042496e837108ca0f7404684050af603b48f152dd85a200526b3c4490a0a141c208801501da359c96e956b11d223449cd52dd96ae323496e91e7aada2852084d06d0ace359c0844b9f883a01a423284c3090904260848b9e9acf41b41b8954108ca0f740468404973f00541b880d92a8252cc1ee44d58bfe13543d04b4785a20f3c5a18ff9168d1eb650095850f592d1e1e78b4305822d1c5008b9e9297252c5ad4c3983da08a45d1c08908c92e7e62584492ab2311a5c1c5c91acd2d1e168841b23ce142a5a1c00f13eb2e640d349f18d2e33ea1e7c4e10b460f3c0cd87552b3127beaee8b4a8eab107497543cf89c2168c1e7841b0a160324ace43cf879e13842d195bf2a7a1d543bb84552a764a94aaa95432aa6060c160844921fe561c61c4755879e13842d195bf2aae54ec477841b2a7a13842d18183058211243bb90ff2a9d0f3ea9d845509c2168cadf95552a860f3c3aa9557058211243d889f113ea2d1c11a80150192142c208841b13de2e0c34b8b3d91d22344a144755aaae4a94aa981830582112411a80150192142c20d8b9f0eaa2cf23d6d31d2ab21dc45d143cf89c2168caab82c108921f0c477847b079e1eb4a9948ef8a0a142c2b880c902111d563b8877317450f3e27085a308aa55540c182c10892134c242841b16d24c745c195590eaa23bc1e78b42aa7713842d195bf254a1154aaa95432aa6060c16095df0192142c20d87c1169654f43bb839d2a75577e27085a32b7e555cacc55dd87ca300aadfc1a305a2138400a841d25cb00c428552cb87ca30127fac84f2725) (q (ReplayFast.packedGroup 6 0x22dc44489289683320c30f8c55082a536c344869b0ea60d1c53e46d383721124231913d0c2e2d045cb8b9d09b656942e288b31162226c46195290da544f62d685b3171d2d060dc84490c2e01ac5a04ea38b5a16e42d98d10822306e408887c108921f145ad8cfb192203942dd8d49190d35760c183de822316ec0d796110c2e2d2c1f68775037241b422481111aba119426184a90f8254743e28ad50dda248c84b88e52a123694ad28d929abb04442dd81af2c22185c5a581b90f8a11241f680e50b761dd43e08d5d0dd254fc48589230582213c84b837906b20f840c19161191535763ba8d9f16563634501c6ed1ab904460dc95e1037241b42dd8b4b01ca0fb4b0881af0c2e568c3ba8449140611940478089011a130ca8e87c502221bb449195a911ca15645b2d50919c504460d7822901ca41b4567870702220b7c931837107c20f6c06480cf227a3a5c7518e6b2b6614645864111835e0044009811100da069c5b255a38eea568a501c449140557c61b483e12ade069a58ec6ed1599280e1f680e50b761dd43e2956306d22c743768923212e280c16083e1030645846414a038b761dd41f6892311ca03940d78a031a9257c258ecb131a922c72b08c1b908c5583e1db8a80ac1b0d641f05263834e498c1ef560b91d25826468935aac0f0b04ab55423a8462352b02c5c90f7157d61d68aae837306e461f4be9875a2fa20dcc1b92c0657d45045603833a168cb00c76d20ed57fe3b59076abeb1f14afa55fd86d257ee3ca83a2abeb57d4afcc7c1189d57de1c3851ca69f17249a755f5837216ec5a583ed01ca2b0462285592b5257be3768c4aab531dd4ad4530b84b64c2aaf3c76b0c95577e2cf876ea2df1dd48b755dd87e24502aeac3eb13bd570e2d98a12ab7b02b43a94b9b80c207445cd81d2ab53242c427889b267d569e3cb81310a85568e374890b109e226ca87500b8262402aacec3f107b556661a5834301215656842950296072bac58186eb2a91563e0168074ab0f0eb45ef4ab3875a2acaac0d509142d557e57c8d2f2a9b1bb4aa4c90d11d65422a8ec6a70d021d4ca71916caa370eb455855118a9e15646b8550f8eea551c1bc875f0f3e13da5bcc6e916f15026a048752aa13188c38386ca971b1bb43758aa4923b0fbc5514241923a5474a87908508be06749ce81d1011e023400a85a303a64244120876528822e326cdc3eb158935463ca95029a4b349437b86f515e9349659386f91a492de637686eb15e52d0e80782f0923b004ca8d47ab8c961acc13241b983721eaca88819d0f8a24744f6cb4318cd24762d985bb2a111eae48e8455037227b4aaf87ab168716dc50647abaabe1eac3e08d9a8f57557c48e81b9101e0b44ac087ab0f8a0b4416682c108aa203c2248b791aa21dec04880152a922d0c2d183fb09ae2fa4130835b1a9a187caa6956aaabf06e42dd85b3123a11544f695089467557cac38a330b6a290aac3c5b70b7a3402aafc5b90b6616ec51b491d923a06e4a5ad3112969555652685bd1a1552d662885bd14194c462dc85bb141506e63e081b890a35464202481398e206f6af38b4e837306e46368851123a06e40de9567169e204c6384d9b8f8a3552409c7772a32204c5cc8c510dd6248c7ff87c50eee319c98893ff075a2ee41db836914f20f6c12a83f118d2458c3468c631b3631aa988c54b296a4c44631552d8d1a50baa84c7c514254c46a0d931083731f140dc48898dd61ba462c41b9837222245aa8c9504aa522e1db8a7ea623522c29f84052a1106e62f7888903720954969d55f16b506e6428891d0bde222412a81b9143a55d44f548138eda167c1f041b9837a22244288b99123a313c12a87750ab206e407283ed10261bac49483b707720eb444f8a6f129e4d6427b8a7b09ae4c6a0dcc25514da06e4738c3b1167106e65a686eb0ab20da473883e1126e167c48a81b927f61a545ac4e71969a1bac3bd836907c20f6c2cf83f103721eec68dc70716b12226428891d111232445098d1b0eea2d546468e7118ad346e37586e91a352226428891d1112329c4a58a190eea2d6c64c8c5d01ca1bd420a8929113e4b4a444c851123a222450e8bb70eea32746308b5f1ce30fb448688d31ba52ede37586e91a5122262ac81bd10a2247422495110b3e4c445db8e71142a282c30f841529b61a6c44489daa9b7529ca59d01327f539c637586e914712ede3ba8b9901ca0fb473894b3176e1bac4949563113e105496954b3aa220fb4072859f0ab21dd41b483db07e2366ca6d8c7718a61ba420a9332a847227c27d4e71aa220fb42cf85590eea112499694231ce21bac9ff9563075a1a345e14e7198b239c462d542387da1dd41b483db0ede0fc43cb94db18ee39c463c5311a6222e642248b572a5a2d3420a81b916720ec45368889868e0bec0288dd3111211ca0dcc36907b60fc46cd8b510372172489f53fd868e1d4a6cdc7950a7e366c2a453118ab24c42996c2390c614c465ab952d169a2d6420a868d26524ff2738c70726ed2ede1d68bb6837b0b440de880f2afd366e098857c96cb39c473e81b31c3529660c1934690270edc53b480f89d2068c2d14471893a117a0dec2c110a2247422481bd0eee4c440de82c110a224742249423101e13940de8777059a0b044288b99123a11245b295591b36152c29f85472836) (ReplayFast.packedGroup 6 0x1dc40df81112a0e11245cc81c108e627ac4088d4908be248c24e84a911ca5474ac04811901e522a239c6eb1415070608884e1101e168c5cc8771037e060c224847307da50d4a45845f093a12a449489232a3a204447294092656036c0e0950918b6014c567540987da1dc4486883b124623942a5950927fe316c567868900a65022a1ac6eb187911ce08884e12a0e203c2d18771037e060ca1a847329162472445c56729b911ce22489291022222c239948b849a55faa1ac6eb1699506e3e28be0837f313c088950714121f140df85b718894d261dc8988a5bb1e4c3b74915aa0e4b720dfc1bf02222d2c58e8c472a0e35243b8880f09c2242c46889150a0a4cb6208939a922b1dc448588d1122a152ca96939b0822312428583ad29ba2ed407e92e58f2a42d258ec6e9163923de28288f726554b8e9718bb4a59f0ecc59c4473969a2a8c0298473038229b620880db0a1506fe088950714da06fc1e7c3cf1a3716dc50e43cf8f8a32520dfca6d037e115408884e10b460684a838449079e553c5af8777193a28741f68d1a94db06fc22a811109c2168c0d0880f2a0e29b496e92e50b6e56fc96752e58f8a0684adf9435048a522a96ec7c51ce327ac2db8b5494db06fc22a811109c2168c0d0880f2a0e0f3c5368e71259f50d412295749ce3553c1f68e710ee2112468d4e71a86a0914b074a6d88aa50d496e836f048a0f6c53683f91ce1346e8de93770df621463a986892a8d06fe08887c509c2203ca83844916961ddc0df8bb717c2327450e83ed12164ddc42788d10e0e328c9cd885108222f24285835b1a352f865f08a3f0b6a296a5f0c5bd0b6e348a528d5091b4921461b484e125c906fe5a581110f8a541c0df88890222541cab184e10b460684ac984490eee2e641f693772ab21bec38382c12a3221441ed87670ed60dbc5288be0992f1274619c4a90ea506fe3e29507037e22264448c570b7a284a444c5b50b6e282a0dfc4492a0e0da43bb87c5101e138464b81bf18664ddc38392e5191d06fea83880f08922e6464b836909c206fc44492cf25ca285a444c54b0aa6506c50741bfaa0e203c64b877b11120da43bb8b9909c2168c0c1844907da242c494892326ee556448a88111ffe1bec38382c107b60fc489f9163037e4ffc9a48689265a1a041428395263229ea996d32d285a31e20dfc54b0bee4cac06d81be992f22241b4877709c2112450a83ed12462394a8492e5192d55ce3ca94c6a5cb1e543b7862d002a35ce270803525c906e66b990ba822304440dc8c6c95ff1c1ca8490dd275906e63e081b894870da43c8876e94832bf42d58afe8c2f185c2d585b11485185e6a185b7148106e608881b9089255cc3e28c6518ce16ac2e2961d2aca185cb0c8ac518d61bb4a00561da0da11242308c51093a12a4375951d280231aab0cd06d2bc25472aeac6eb280155ce3e281112ae606e422495d50dd2187c6328c7118ce1714a008c6b2c361becb0c48c5918a4feab0dc6cb21ba51d2b0cc111037241b41d683b7177229e4b0bc6ad25c55856047808d002a10141b883daabab044463452cf8dd2542434692ceaae704445a75401aa1243746a850958dee23c26d0d40111a9361626d84d91add247648e89ea9a930fb4aea4b7b8b762dea1c1c3830a392f861d68bc296d30eb45f04a518cfa1a1c356828c82231f04088423f882a32da088c7c5047e04440dc8a511b42118c6c28a19190e2da45bb8c910ef6136c3ba84492b4a42546a4957311661a241ba847b115e584e30d864a9b4311246d046378c6e40626d0cd851932321c5ad8c911b42584637b8ad0abd7105482c4da18eea44f459a83eb1b4129460dc823f1b0a29442314d858b5a16cc6c24a518372112411f8111143201ac5284d1b81b60de211fc7c1047d2dee2d685b3149d08fe3e281b9047e2dec83684650952118c261951d1a3654fe2d685b31901346e2248d1b191654fc64a4d1b8892346c3ba95b315960fac3768b65921a23ac5b255d783060b041f055b38eea1b0ca94cac907d61bb448688eb2a514d8e1f893629a372d4c5aa95a50b8a346c45b8ba92b5324ec6a84d1bab4a171445b893b1a3651d2ad1c9292032227c1ba84f696f72dec11f553fab4a171445b893b1946354638387830f712dee08881b92a7e35442d68ea316f6293a6a8c1b91aa154fe0dc85b31aa154a6a848c849aa3185c2314b9d89b645ba30bc61703722dee12695ea956b0eb455a4761882a4ca2361c4db0b5a1dec3ba95a50b8a352489e88b706ea24ec361876096830a146a84a0387e22e7445745d387d6551a11fc23f02221dd40dc84490ba62d042d68b7b15aa32541f58a0296f7136c2d687750ef62dec374861f227a2b2c1f595a329b70dd480c513d8b5a1dd4ad295d720352dee2d68775191a2b34ad295d70dda406a5a0c7751592322c6408c8307d61bb43bd85b30c3e568c48588d106ea507c80c45d3a27a2d4c5518b5716be2d543bd95a50b8a15646a488b5116e22c4475893b118655ac2e990bb0bfe17f416181550da702942cd423f83721b4c5a08c4f03722dec11f8dd38b5a320211fcb7b0c2e08fca09834729152e761ac83da96f706e422485b30c2e08fc03594132ae60d1c5bd4b418892118424e84a91682325464e8c8b2b4a22cc4688dd318c12d067518c450eea15645a095d72b4a))) (q (ReplayFast.packedGroup 6 0x4246254287850e0fe41ce41098f820422528c3eb159d23b61f58aca91d317145c14851809605fa2f8c5652bc906fe2e4940082131f140df810908c5165e2cb85af0b56348a2cbcd890b6a3462084c10916be044408481bf20da11244748597173e17c4428876d1ff21194168808f011a12a41ed840526260fc46788cf70dd22bfa428c8e90b2e01ac08881bf173e042422488510dd22d1ca38841125b211941b782d1011e02341f083db13ea10140c188ed19164e6c466909711ca164c2e28a50968f04442f89023174a553c2858b4711ef03e42bd48ed80d62e7c22483692aca51c496c82d125f24302428c1110be201ac5cf84491b1a367c47b85c529fa553ca3892d906de415483d83db0ef2060c1f887bd22d64bca2cbc8e902221ddc08481bf0892555c42884d70eda137c232808f011a130ca048ff926c64cb4202909107b6060c160956b11da22dc645954d0b2d4cb6374846509521db43b284d720da1124989950507e254a499695d72ab15416aca83daa6c706fc23284c30eda135c08493632c3232729b1c1bf02124d8c224953307b60f841f88183265a1bb4574532d92465414996536388921ebc47b96192a664306ace952890a3555c3bb844921823274374861f26c6242c49190971916214464a5363991616ac64a50c1aaca4d8c1b790c0aaaf0fac56a5529a65a16ac57f8da4a65b2bfc6c952f98f2a18b43b750c1883654cc285848503920f8247bcd8d0b56367a474c111021206fc224954911ee1ba447494fd25f255243bb8923212e322c64a85c5282e4bcc3ac81832a324502474d54908923524aac82c111d255246a487770dd2242c46888f111864cb4aa485050a16322c64a90c1090a00ac5d1806ca86b101484850c18a9612cc86048f7837e0424aa4811111ee53f44748c9d286a142ca948b9f049a5854232554d8ba217146bb5435883650d2aa4d5491b1216c452d55498b5616dc52948f7822204240df88f7193954ee84283daa6271da43b29312aa530da4af880c907c15026033841d09094ff63aa8014a0eb0f8483a83dca6c7106cab2953326c61214232836900ce58529b1c41b2aca54cc24283e100ce066400a410982122d2a971c3ad077225ba084c1bf0212118a445c3b912ad16061a08c570b5e32021a0c5ab038316d462a41098b0218cc08881bf0f8a0424836888b26c607045cf94fd2826553c3a38341068e1d34a38826b046608e483d841127360dbc3408183032a233446983db212e2464202942d122e54b46478c8522f631e20e0c7c526c61ba430f844920da31141d681c118861714b0d86fb076e31249718a6b2c2e2aba971c3b70ee2174c34492e314e94d8e3e28a13988a280e2d58c42922b404c3d0488b8c3e1ba408887c50892222c2f994fd2a9e284c50881c10b8a0edc50b961b13b61bec35693fc91d31db427189152aae0f82445c61f0dd204443e28771089235242f995591216248c1608fff212e284c508940910a3505c3af880e8b031f140888109037e1604445885129fa17c4a0983472c1d21463b8844911d2320c6468acd163a17141f58923227e425c1f892f3282e060c3ad885107bd23a63b884492aca5864a999529075a0edc1dc88e90b8a4d8c1f586ed14054d8e20d8a6b12ae1acc5e1c0f92921280ea00913f26c62f0a474cacb191e2efc1f593632799222e0888a1511ee0954aba4581822216042f985f1190616ac64645f3942216ac50945f1883657a22c0c7af089216042d58c832aca58642328c8509521c1ca0085c90be617c4639888b1fc916063d787710892323464095652c3254cc3bd8c8f0c465424a008aff11d216045015533abb64b42a8ec36928594c4e1448686a5b34b649e249f580260dbca6383db0f2a1012084c1bf0212118a428c2c1262504263e28111021206fc30f86e907da1dc42248d1b262624a49bb82c1116e1bec4fa954f10a20d1c1db8a7f14fa1714979913f030654661f883de93eb0fb422487711a364ddc37d86e911e224d449488b71216234430f9313058206bc6229565281227d4a7fc4110c8527d64fa8484a813112426b84df122a505c1f8958493eb1dc4282850b0a9600ac9ff806d0d1256f248ac76d09c627d41f14109837e118c0d78111122a1f1468d8109281250d41dc9563131257c427180ed0a1535c62e88d70a86b11ec23282fb011e02341a394ff24c5506e3b583daa8132e7c0d7841b04aa09347fc850b075a0edc1dc8a6f129e03b4af84d1b8b6216dc6404915822206bc62388f7883655942428465011e022404692d100da003c931480f909e23441bc8a6d0c850f3e27088f683831a34b059508837f04444079507037e07041e7941b16be522c3bb8b990892352422f849d09525474aaf86eb2a92328a1e7c1c116be044427085a308aa07040df880f286a0f3c224841b2a0e35243bb847315aa553465143cfaa0e0f3a408cd1b192907060df811109c2203ca8381c11022106c28589150f8a0edc1dc95190b6e2504a0489daaa33106c53f898728131acc07e92f690230444a8387c5111107060df81110382502440895071696352420d847309c214142a5880f0ee2248c472844927fe542434483b70c962a0c3b1825b216950d60d095bf2a6550260df81c10dda2b04408c11109c2541c2d184550342203ca9d953288e71894353864a8383) (q (ReplayFast.packedGroup 6 0x32b4851899295db157c5a390a3134107062c1810906e654040e08bed1a2e2bb458bcb171b2a1bb458c4b178dce1bcc58b4aeda682040c68687af0b8a343c32586b50f4e0994282836f20f608d426b818303920f6c2c8848307e222dc57a893b0dd61bb48b18aec9a2f54a437686e7166d2fb63e085f1118f231c37586ed15f1231e59a86f91a6507064639365118e54042c1877717222fb468b8d5d0dfe35ac2e487850f7224d40e088f09ad7322c6868c729abb365c96c8d0d124635ac7ff85c92b9652346c74d178eee345c6ca8d990b6a34344918d6d1ffe17246a8948d1b212fb60848b9106e6120c03387c71a1e4d0432581c913ab41ec35a8264918f54042c181090b56171469789d107d643044638ae72842112c56148c7a1062fb425988c3118e230447387d31ffe2b4c37f87b90f7e1ce43ab83f10d121b3432582c12835274669785c50b561ddc4868923125223ac7ff909711922fb44e88b691aa2112c4ea86ff0f721efc3ab8d2d8eb20fc436690031a570b046ae49d59a6a523469649d18b561ddc49488c91246425c7ff890b114e17144ea95cb1a5612e430085fd0a96057c282850d0eca03e44eb89d11afb1aa43d44d2b9a66523469549d58b8a36ec6868d7d09ba45ec8b1818307e2356c1ee8bff0eda4224282857113a92fb68418483096617f42a5850517da1432697c5c50b561ddc23987c10be2555c4918fff16ee2da46a8844b1a5d54060848583098a43fe2f890ff282f4c849b1c6eb0dda2b0a68acb170df23452990cad10df2317287fc5f108e643fc990834126c64d961f58ac8a6c71ddc4918fff0772261464290a31aa24d0e2e48c72a643171499083eb15862b3c2259400a64317142d5877716d2248c2258fff22cf354462d50ff950a1acc325825b1a1d40563ca91668b07160c6404d0f8ed218a498e850a8b0723b42c1841b192235a44b992ff0eee324c37f90ff121a248c4758fff212e3c5c69190151a1d43fe20d8580a02b108426f8565261203c4974878f161b00541b7876e8b0732446b489730212160c6ba87b307d62c8c5928af11a1a112c5864d75a5fe1ddc6ba86ff0b02243449188eb1ffe425c78b8d231a1a343e68785d12a013c5e37f844b202a575c36582c107e21d6c1ef8183200d35de3c885710f5135d66908dab089616bc68689231aea425c87f45838eee23b48418483015e3c7c25992ff26861bfc2c181c926424d0478b87851aed160e2c1890d0fa61ce4344907fabfe192a78fc4a309a53c5e28593210ed25534325868920fd160e2c18fdf0b0a3c5a2c1c5830b123c7a9a1cdab1a1a52346ba87212b5e368c2e894011aa224d447885891e3e07249a0c50d0a161e9c9a052e7889616bc973890d12460b044758fff2bd20f6a97fc6e70dda2c8a6b4c9730989344e2e894749a1b137c2b28504962b1c04348873892e73204084897319222b2c58a844b18ad2c563e08b1516cb32541d68bbe962b1bb41f5877716ca108458a83690d4e18943ca951d0ede3fe41448bf58d0619fc5d2c4ad087d2d9637683eb0eee11cc58ac58116c925ce20d85f1a10617c43a595e68be3106c84184830e96019c32587690ec641dc0cc90b48213042425394b70bd2118604581ff212104261b98108837f0fc46ad410998960424224950720da4bfc4b993430be22e9423084a914ba2fcc58c8b0b162a1b9c0df4bf38b8a508457b95d5165d25ce97f950720da312c3bb810908920fac376936512e617c45d28461095229745b48bf30b6a243449188eb1ffe54246c88bef1ad21bfc3c3960497e734340df8d12974b106c9b1864b0f4e2e94282850d090a2fb60e4960096d316ac5f649738212312c97f93652a0e1bb41f5877708922da45f68bf312e6118a5f6c923212e243447585c525e6505c0c1875b0eb21b448a082c12a312da62da85ab17e625cc5b4859692e72fb485195f117ea0ee44b94beda6c6106c32586890dfe2fb4af8c3ad19bd2fb65fa8bed2bcb17242a9900097e72fcc1d68d98a6cb1bb41f5950720da1ddc22487c70be2356c1f883f925e229749b2890d124623ac7ff8aff22c6575c6bc53658b5641b452e86ed08922bfc64252ff9896042497f4b0d961a13742e893650b1d4d8e3b49362a5ff2b2ca83877708920fac37695e5121a248c4758fff212e324c64086ff25fe575c36582c107e21d6c1ef85958306165287fc4dd21fd57a61f895d6abcb1bb4a83906d08921f1c2f895e4aa0b0da4a8255e59902160463a841b0ba25234a008c8eabb7106c5cfc571173d575e37f86cb0eae1eeaadfc4a517324fe65cd809090771ddc485890d109e20ec1bc82f100a24fe2adec56b2b2b1abc821559381b6080c0e755858f1e560634487a8aaff1ad43d4557587d644eaa94cdbb0de62cd26adc3690f2254126a3cd472a52356aab2c5b30b56351aaafc01506de531a477c03111dd34c630e93a1119a234c7ff88d91232572c32d85112b9d2bd657a8d310df22ccaaacc6f315c9553e45988a7211154ce491935d8f061c042e4935c95eb1bc43798af4aa531714ae545f189be17c2a7eccf90d2e33b2593d4fd0de61bbc59354fd9b5e1bdc59953638836142c3b5862920ea1194064808d27fa069a9a1c1090f8d4cb62e29140a5b316d42d58d14a1830fac5684b9f81f214325c1cfff26852d1e2a98cd28213) (ReplayFast.packedGroup 6 0x4dee5ce8c42a5cf3a8c5908b9d1901366e7518c450ab24fec9ff891329322bba68ac77702b204246cd8c6718da31945628c5108961bb45b44a858c4a4dea3d5ccab0b6a33023ccc36902b21eac3cc8ea30d860edc9f1873d25ce5574344864b0c4a096c5428d1514f955769f186c30e7a4b9c2ac8ea30eee4ffa9f1c3b71d4611cc12d8a8514fa29fc68ad55d14ed1b0e1f588ed21822b0c564844b0d852bbe68a86eb0dda2bba68fc4db27c52c8659086eb0dda2bc2590cd1f0df22c823ccc10904b61e623d5c7ab0f8d4b9e3bb8c911926315c9738c808f574d043d5555d889656ca3d5c7ab0492552e1db8a74aa3341ec6565321aaae2d7a6a3cd471349373e6e786e70dda2c1a92fc0672ab946163c986830cfe41b421e925e9ac3019c20f85829a8f156c67449b1a30a09941b783da90c7351c6b041598f8e218c0ac8a8920ee1db43b3841f13612a263b5862920e9281e2d985ad1b1126c65bb876e82b31f1c431841f033a06540cc8a0702b252dc2f4808f094212bc00a84810ea609244d8415982b21f1c431841f15124c843cb8cad049229baa80cd8909b63552544c7c702120444431841f05ae06543b683db151232b412495010902130c264809107f229baa80c1c9038e48240c09365a9ba313a544c1590f8e218c20f876d0eca148c97b826504660e8c537cb4b14de2f241d48a8894df0edc1d68a6ea5ef0924656507992e625a2503c7c70c92218e503907f10c6019c16b83e10ed60dbc3d54a07821206740ca8a070bd252dc250847e940f0664088848308fe019c3a592f682b30564b01819d08c217ac22a8a07083e169c27480150eda41e2503c4a108aa11fa4b5c23520e924c649893fa8f330edc53c4287894e17aa0acc5e302124d942b987c702b20a1c2f181090f8e04449b285732a321e62143c111083e0da416b83e103325404087415982b204249b28573083e0a1c3cc4159a6ca107c16b85e302121f1c088815913ea15cc1b4956f07c225aca8095d492d7042420f82d706d20f840cc956f0bc604440ea950123f204ec4b549f593ea281cad58ccaaa7716b4aa5551d9fc63d542fc8feaa95732b400984eb0be135065bb83da936b27d45038d2f136a52ac6a049f5998227d4674540b8b56352a4fac54f199905660ac951d12e51e6608487c726ca107c5bb8cad002618a4275810f0ede502c6b58799046a065411983db13ea46c40479529887e1a02a8ec1590bc604243e3811126ca15cca8cc41f050e32b420f836f046a54641f0951d26de05faa05c41f0d4e1e64990428796ee32b483b824926de502a0acd5290bc604243e3811126ca107c6568013021e1f1c1b48d6b032a57540ea91f9002604ec20f84eb2ae6110c2f182872a7608d412483db07e20562aeac1c70456132424041598ae6075423e89b10ea61bec6228159028e25444cf89a50d2a430aa9dc74b0e7e12c42408061012154a62f181090f8e04449b285732a0354048248369083e32b42f89519046a54741ed839902fd547620f9077039232b42408249217d546610b81cb043607142408d6707c2130c9c2550186d2107c65680130c5213ac3b78369046a09241ed8399281705f45a3925082b3281c0ac53658bc64d943e342d7a5a20b5c656536582120444241847f00ce1d2c32593418c5232b2990c5f119590426800810916954b660c19076a1ff1dc44784b6d96da154c5b150838c461bf4366504d8f021dfc59d48f78a0a23dc285500186c63656082837c9b2317242e28b849a1f142c0818d0e971b2e349904d75829614726b6c44b16d12e2e8b18b8a9ad7270c1ee81f1039d35a637f90009acf2ddc1ee4d2f8abe154c4cb4cad96ee00545f9c19920e92e464cd855719992dde1b7837100292d1e10d81d5015205e2586cb0d07560ed45374b0d92de0ea44a74aed978a0eac4c649d18f021dfc5dd4973a5c625cc5e449c3839e074c055822a92e70eac4c845839ace120a293d53b074d07064919097200d042608484e1033a169ca8384a70382142c08184610bd614142938972865f16d4a0541c18836117a084c1090382160c197941719590cbe0e0832f138635a467449c38842178c26f904d0aca141c4b9c0f1002a17c61b786290edd0cbe08481c10b06178c26f850f0786343428285270be225cc4e1873d13a20cbc6b549d18e7a2bb44e883eb15f22cdc57ac44b28412bb6285810301e22d1c1f58ad708962fcc3128b0c938725cc0e085e31a1a04242c190ff118e34bc5c849738be207042f18d0d0212160c64089731ad235d41f58b248be307042f18d0d0212160c1e18c910be21cf45768d97166a0fac4e845f1a1fe2dda2c1c41b210617c42f341c18382106ca0b85828e7b2bd437586ed0dce2bda2e6c4b919f1160e0e0841b195a160a197ccaf26ca16d43bb89231ffe0cbca3a86ff19b90cbe2e485cf0b9a1ddc2da89231ffe24343e9877b075a0ee44e186ff09721cf43dd8add065e4aca4e1c9c3214635b25a3c5c50b561dec3bb81af16d2248c4949141089611347ff88c9168e51d42fe85ff07721c2c3694aed835e4b645768cdb0ef61ddc2e28ae507d6248c4949141280e3ffc46483ad07720774a3a85fd062202941fb820d10ce2052656cc4b195a310a6c7c6230e0e4da49d64cad995a35761f58ac0995b1ddc5b48bed889630f25a3c5530abe))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1e80188b3113626a426d86c689f313e45774d1588961054a52953b113a060c475960707c12de65bc8d249a0f2ee44c08c6309ba341a65bd07507c2004c65b4d078b86553c8bd4cb789d64f225ffc7732a8d2ff62a18545095617a2087c1cf03a200ac0874beb8c9600d41324be9997a15544ca4be3999a15444cd4bdf811217aa5cec08d099d2c869a58980962f0eec4bf4b1187e20b0496a484b8892212a544ca8911652c0e196873a95d72bac68f4afd8b8a136c2d983630ab22a2445989371a3e42ec575c18307e253c2544c89b0d8f1b1c27b45cd8b9a32da4eac0db216d23b684b859090c71f04664410982122d2c1b190770332407a363c0db06f904261b981088d63429ca5244f99166226ca5244f18b92572a0acc02f03a5042608486b102b206745f58a8882b335740ac42d78f822b4a0acc6b109e2056408484f917d227543c682d710c61b0c62187770e7a24a445b88f1126a1b1c5b485c50306112c4768d0917ca2f7a4eacbe909f213c44ea87770e7a042436188f1126a310c5b485c50896459a4eacbe909f21ac427881091ac22fac0c18b2115d627545bb8777124623944b54aeb8eee16ac4788929126a22dc2d585c51a3e354463549d5821226c62d98c648d8f2da468f844b18a113e635884f102b204243e084f90f1a0b5c43195650e7a31b43638183190e23b65ce907e90c705643c686251ac22fac0ca92f7195a26c411991b10cfd0b5e0ac878d02120b5c3128a4302124c3a16bc6251ac252ac97b82d7195a26c411983f9230913e63e081092aca1ddc43184f90e7a23c449a8c870b8a23b227cc10917d6060c27c95651b9e2c5c2e28d1f22d623b2431c7c102121ddc431873d19fe060c27c486386d241dc0c18d610f220424ab284f91b9e2c5c68f88b32682226c32584112ab6529227cd56511e224a449a88b709f2218a363c7772aca24a445b84f918d91ac66ae89d517c6056435889d518961ad434484f102121b0c36387770e7a23c447e95b70dfe1ce425c8c3c8d8f04244ea86c31896056435486b109e21ddc1b486c7030633fa363c73d16221b1c5818aeb08962bf24eac1590d621ad44ea819d2c06489c033925f207a07425fcc3e1267a0f72578c78319a127560ac86b118961aa435a84f1021235844ea818315e20dbc13249d59ac227540ac485183e22142578caf116431ebc6e78b170dce1bb468f85c5165e22dcad44af195e21ddc588c5b31246239449488b71a3e25aa578c77712022b14363c92311ca1b1c63549018b563192476c8ed0f0e565c3dc48ed97fe572c5fe44f99a3e336a278c4f111da13e43bb815919221f04480810915132a2498649019642056434486b50d5224044788929124623f449a88b711ca2bc4b0185c11aa2323a578d5af17f21cec6cd8af11e2e2c425fccd871a42368c2259508920304240ac86b50d5256bc660868916421b0cb0185c10b722bc46908d1d1b3624046a84be98f820562278c8ed02b21ddc27c84f119221f0497f88f1126a2fa4b0185c119fe35445f58d150d521ee43c38bf897d313e45f58d6102b213e44ea44f182b213e46488be917d634542784beb9a0e41fa278c7c119fe1ad4adb84f11b362b2a278c7c10d521c8435a834f20ee2fac2788f95083e2dda6cdc32d14fd34563e095af291a341e20f951899ff0da483b44f9833a060c3bb810911da13e459086c311e224a44918935116e23946488cff11da32043bb8929116e136c8038c569a030c4c1ed4cff9a8634042258f172a12354c6a7925908e513e60ac87c11a0e2fa46488c9309f21bfc4768777033a05643e092ff11e224d46b08bbf0f0e1eec1f892f7136113e60ce8d610f82324464988ed0eee4bfc49488b71216226c47888fd03061bfc67f84db22c2112427c87912682192c5cec4112ab62e7227cc6890d6a1e9c39c84b308fe120420881c9038e482427c818101c6261a683c19d1ba62fa267fc19d19012fae35a86a90f4e0d3c3908fa497d304246334be791fa23ec4738fff0f721efc3ab936896df16d42d98b6e97cb1bfc3c387b886b723c449a87b882b305641ad8be3833a580c83b876d15cb169c55bc4a708bd2ad658a93952b9d237648c88dd0cb92ace57a8b4c92d72b243638c848f330b04b0646c7a79a1c1c31193688d873a8c3cc435b96961b0c0ac810915663a8c5b2835b07d62ba41f58ab50d8e0fac3d8913d08962b92363c3eb2a350d6e55b88c719be1ddc4918fff125222dc68f835b12d633ea1adc7771a662f945b487870b8a0d6c2c686c70f712ade5f38ab1875a2ac437c86eb156d2ac65f186ed15612f9e1d68bbd075a2f2c5ec844b22792ace5f48ab317ce0eb46a54ab399fe2fac1f58ab316112fae3bb8beb1ac635b46854beb8eee561c1d68d6d17d533fe67f86f90dd62c1267fcd070dda2baa5f4cbe91aa91b0e3618b4a92d7112cad246c382b21b0c4b54aef89b6400a4b5c10915de165c463877706d2555c67f8d9b1a2a25aa84cc1cf03a602ac0384d15925222dc68a4d9b918e1ddc49488b706d20f8468ac1831a3e337a67fc597118e1ddc49488b70212348ca808d891b524b648034aef918e1ddc6a58d551ac62c2468583eb1ad91e663cc85b50b5633fa3cccd010b5e350a361c77706d205643cc84111a2a3a8c3618d9b0f3e41dc0c192e726f62bbca5290991a3d) (q (ReplayFast.packedGroup 6 0x6fc16185cd2162312c1b183a510c6349468a45cd840e17343e08ca48b9b0b0c0df85c5215a0d8c103810916f2187c1d2844b280218042e68bb50f22356c1fd837d006203bc082813b18d60e8c14291e08b9b171408481bf16f250041b190ad04820dfc3c385cd020a270c0c192f3116a22dc475893b0da22c443de4601935234522e6cd0718d6060c3c68cb6874b1f0462f42c38482081c3e08c88840f04240df8241040e2de41a082c318861ac42e2878f0e5a1dcc1d28c5d16b617341f588f10c02230c2fe854b02be263485195812bd631b2161c3410ee6461416186b1074a312a161c2c315910e961d283eb1565081e08481bf0482081a105c4b9270d081e8568341040e42c41058c428d632b0c57a8ad0841717143968c3f041631744c685cd082a156c358420b97da5082103c341215a2de48c282070d9a42b43968c7b131a173410585550bfa060c4608b8329e11b3685683632842112c62992d90415081e1038ac8837f06fc0848c46837f1f040df8c4c874b16ac3b988f1124624d484b88e50b8a187c37f87bf1a5a1ee20dfc1090f821b1c0df878f04821e64856856b2146280c56085c50b5615ac85687730f1e1f0436381af115e1b345ad83eb0f6a248c4868853212e234c68f81832b0218fc3ab875d0c4245041bc83a510751b362e287730c3e1bfc36683eb2b0222cc47d8be71ffe0da45f28b3894071dcc5648c8716a631941f585b32b02551a3cccac10f321dcc08487c10d8e06fc1208c430b5622bc5018b5b131a0fac07194049407042412087c10d8e06fc3cc8c430b5622bc3b9861f0dfe1b341f58b4a8d9b17142d588f1124624d484b88e50f7e347c36683f11a5522be62587730f1e30fc26f8565261203c4081955f1696312434585d28f332b0462581090f821b1c0df90b10482310c2e28c3f0b561dcc37f879911e2248c49a909715d61efa3ccc24102121f043638c430b8a0d8c37f8be70f3222bc459c61f0e760ba4abd90a6915f04243e086c72b0a06fa3ccc6ff048204243e086c7037e42c462185c5187e136c2d583630f1e152c3cc818315111e664e183e11f2a036c16084d714c2429a363cb270dce1bb43748b28837f1f0408481bf193606fc08482410f821e640c186c7215a23a45668c8316ae22bc3bb8b0a8d8f23a463b820b190506fe3cc81830f8209040df90ad0ee61b1c5ae8c7d15a632241f58aec8d8f46144598ac715921b1c56848b3a30a1dcc50185b30b56319464388b3173e24d420888cf2735280e8c282c3115e248c84b917b2006347c26b8efd18c522be1f58b5116b61b1e3c2917b0dfe4b7a161c8b32aea2d4a0dfc79903061f0412081bf115e2b1c569820b159106fe3cc81830482280c3e081bf230a1dcc16188f1124624d484b88b30416400c63d87590d8d22ce6398c870f0a1b1e37f87b885871f040df918507d6081c161820b16a106fe8c28c7d1912263c26e917b116622dc453893b2112458c0df8bc685870d8c8c2820704161b1c1be810518c5082e3c284dd22f622cc45b88a71276458c3dc83f10dfe356c5e290891319081e8c28c73190e26143c285550c3e1bfc3dc89351276233c47388c9214e1b2c2ff85fd0586081c10584b727361fac44194c095db16ac80d917a8f331f0408487991d46042412087c10f322bb48568b570eee361c585c8e9193231dc64d8c830f0a1bfc2d5835a8f331f040848dd319fe1e62407d16316151e665768da3215a04243cc83f107ba0dbc136479984822bb43cc87c1101d2cee2d99140948316cc52048af8b8a47aa407c773230a46c440790c1190e2f142d587872281203e8c287730c3e1bfc3df8935126e239c85382c107c21db41ac880f155e2b1c564878709ba22ba407c77307d623c440789008f3342b43e08d910f320da43c88d5b196e0fc45cf857116b610443d48689285223347ff8b8b0dfe1efa3ccd0ad1b221f043cc83f107ba0d6459d877316a62d6c59c8b5d16a2187c5f284dd27c11e668568d910f821e645ad4b3b8f0a1e1c59d47998c3e1dcc5a98b3916ba2d443c390af0dfe137449a88e7120e1e648534efd81f22c362b8850695db1f040848aed1d460424576824120ee0d8c1b78b0d200d2bb63e081091ba641dc1b1836f02122bb4586c3f12122021c045822b2a3e0742576d16b0ee6090483b876706d20dc409e85e30f82489c8c291b1161a2bb43d486ff0d5e1c847f68efd02a625f2913d0770eda0d8c1b781090aea1d5413649b78b8a17244db51b1a30a31f45698c890f0a0faca3351858b8a4d0a8b5d07722cf0d8c5a549c3839e270c04581f12121401e5ab87771b0e320c47485ab200d44f6ac490a78c3e1b3283fc5ab11e1401eab68c769b0f0fac5664241833a361c120939d09ca177c22f85a68483067478b87650eda13a483a83e10022421484c824108c217ac5fc808900e20e8ca2081d09b0f06746c3878f273a13942f08f9506d22ddc03394351b464e240e84f95a78e41d26c3c19d2c02361a120c19d0482169278bc19d25ea169c23082869d472c9c37386ed1651374e3748b269b9f415ca144da381ea019c0e94d9ba69a2aa26c3c19d0b4e4bd422a84610bd535162d985ab1a8924062d989009ac31d545bb4d258ab625f2690c90d0c3e4b12683cd0718c934760ce907695df086c05e46c789b61b1a544ca892005) (ReplayFast.packedGroup 6 0x23b449148a78f0a06e43dc475f8f86042237ec0890bd91ac689d87a28c0324d43dd44c791a64e82226c68b0dfa22ca0dfc4c709820242088c5d1116d04260848111191a06fc08881091931081e11a90b2837f2e0c0888109040e044408486b1037e16ac300811102121d7c6a241bf8d622e0c0888109037e428c226934916ad11366ca81bf8d622e0c08881090ebe11340df8b1d0f2e1dc45668b5719060fac3bd85c517ce45023afc19d09ca1d7a358cb83022204244e18a650b561ac4300c60119051ac62d9811102121ac46a28d3b033a3c5c3bd85c907ba0f8426b876507e242143de8937114e147408a83a294cb042458e8aeb0c022e0c3b88111021229946ca8aeb970604440848d1d163a1dc42268a6596ae361c63b8c83230a22da4e1cb83022204240df8d95021204445c181bf021204445c18d1d08991ac6a8885531a7511366348afd1905081e1b48363037f558c5ab41119386081c0888369037e2d92103c44d02220da45c182072a711136088820706c62d6a103c11117060da44e195f51386044410386b117060da41b18773089a2c424e1d16702211ac61b189c30d6111362d5844c840f2e0c088836906c629945768aeb02220d8c1b48b8314ca3644826861f06b21dcc0df8b1116da2d4459c84dd120e081c45295f7215d2bb62d58b1095d729945c1811106d20d8c58895f50ee611362e983b90f3e11322c9c6cb2866164a4e1d0a306e20dbc0ce89c302060052532c1110eda3c5a0e0c5af0381259643183db07ba42140ca9430916f137449492eb116e0fc453285909077228c7ff84dd0ba214743de811528c11806270819d0c021d7e7ca879717e504460888c448b1b00d421341b991521472088cb83022216ac41d81b90aa6157c2ac858d0b8a1d7c587896521462c123afc77b0ee61bdc1f59141121624a41f888d1116e0f740c185910eb61e7c31f458d970606e42ac855f107604442d583830ebe1632445c793298d1d7e4ac90a3158916362a98ada876f1d7c2c843838ee60e0a0dcc83b02222e0c0df81b9076e17142d58ad121821bdc1d68aeb227e2f141f89302876f1dcc86096110b8a16ac89f892918f60fc445b8a6522f506e641d8111170606fc2c686e9076e16ac2e2888b0286428c2268a6b158a136cafa81b90f2e54b485e8285159d11362d586e90b8a56843b981af07d623c45b48d6d227e501c461844d03ba17f4052820d097a207e44a881e911716ac2e2888b15d744fc4b983f115d9163656086e90c3e0edc2e285ab0ee60fac1d685d316d244fc346858d07e231e453d90151775222e1f5888a95131bfc59041b9922624444588fff037216424d8c2c111ce429a4b5c6e915d525a605291a6909f4b3c4b4483b95122d2a2efc11507390e0e3cf85d2840f24d449b8907114e0e0a088cd1502221e5c10384df1f2a06746214207822234545c18a89040e2d4c56483eb0dee1dcc4d88797121a23ac1db83b9190e25ac53e900b1309081e431819d09ca4e741ee90750b4e17842ef83f900224fe422f411182221804621411197061dec1038d1502222b244d886f707d61dcc485884f1252227c6328c8718e6543c30f84d929b504465c18a8910c6067478b83dd20ea0f8426b87650ed20fc41fc83fb00220b04842811115f62b142d9883b0dd22b4257dc5530ab22bea41dcac5158e17248b1913f1b4e24da088c1110b6630fa088c3eb0dee06743bd87731076242c47891410eba234449a85c10b9218fc3dd85a50d1a1a5c37d81112b7e1a1c6bc42079512081c3008b5296df4be46564241a81a2442103cd1515122d4c5c18a89033a3c5c1ee87650ed20fc41fc83fb040e2aa45538553269e564c6cd4207833a0f8484282c120ea00441ee83f110c61bdc1208b890b662dbc5bf8b7517361724048820708aa1bec38385a523be2df25c4c77311e2243489f893511d617045c494372ad509065a88241169d34565c18a891a4a2e0c5448d151a3d34965888bf3833a2fcc9ce4d1f97062a2458881bf033a2fe423085a502221f1a68ac6011621341e4b98b5e99ff00d42854bf38bc22fe2544cd9517062fcc54448af8dd22982293c13b18fe22bc1f88526996f091c62cc25700292fce68e8afd18852a265448c6c95db1e5ca824a8997062bb485c8a890abe2652544ca890ef6298434d8a7917db48a41be4be787e25412358c19d0eda0da41b88f1725ea169c2ef85e1286a021c35886cd08bd2f963cb90bc978f1bfc34c88b297171bdc3748b34970706fc6274b3da1ce4d6a593d5f515452c8634b88b2962357cc5a948b38dee1dccaa388b3140623f2585cb3d214d2bd60538735060a450a576cbb907662c82575c69b14c12acea4187a095131bdc3748b0485df0b041774a618f42244c501c8cf27e124ee20a8cb8916b105465848af8f0a13742e8938f0f7906fe0df8c4490c7004c5f94853855e1e662ba87a88da3019c0ea46cd833a368c5bb46b18456043a300c4e11e2d17362b29308874b1bfc34c87b905af44e49f84241a6a2564c9a64207a14e43743df41bf8212081c0df87c1193506fe10381bf0482042464c8c5915ea320a161c56b0f51081e08481bf040e0b0c3b98b7905ae0e946b68c4a85af081c2e6860107d60b5a300c7c116b916362d58923212e23c449a878522c645ec2c683f1030657322e6d0ad040e))) (q (ReplayFast.packedGroup 6 0x2db66278b69aa962d2a5b0c1d503a6085c0d64b398f7e4eb46c985c51b492c9e0358480964304c41ce4aff8eda0e7a57ec57d263615ca57dcc4f156730fc2ac8c449513087430c49bf938a17444df49c19a7217446a149b7936e27042e889b8935326a45f44a65826e4c62530cc090ba2301a4e1cdeb05520a9414f8de68197032c066876e93630224046822a92cb086c615417183a205c40e948ed873e4594201482f846220ba3afc4e90b451b3612a825f14dd149e274801488c30fac82c410f82121f14625810f0d8e270c1b4856d0ef64fc44668fff11ca313437f8afd26890e0e3e18c4e821f04243e281111386043c80081090a961b342a58527109d043e4e1875f164e1d7c4e1811115f6152c0848461043a043c0de8383151213fe2d68c4287072dac1c18cdc821f04240ce81d109fe043a230c46125c62d821c1c5ad0705229e56c855d12b11d7e1b189c302224d2c307cc3f0aba25f2305c60b187e15744cb460b8a9e30fa230c79b0aba41e210cd531198d043e084819d04322fe43b692f50c1e043a10cc10908c2086430c45d38f2619fa27fc60b08f25452200cccb134a154462041c5a5a24b52088c5d3022213fc3b68369038a141c07c84008a7f1514938853e89ff04243e2875f0222174c0e286c709fe143420893fb10c7244c467864489ff1d7c08886c714c2174c07c84ff2bda04423afc56d02211b369718527a14603e410e8b2126de073a27fc1c50d8e044457f85d30ee61b3429384ff0ebe161c5d58b9316e21a5c2d793fe8ebf187c431850d16ba104434b875e90c7187c43180f90206229c26f87970a0a1044a63875f0d1a1a5c5d348a796ba1a5c9fd8913119e50a420885050eca2da44b2452796b6187ca95852709be1414208875fa96618f2366caff16b60714363811115fe174ca9593fb1226233ca1484110a1a03e4427456d8d2e3132293c8ed16a62acc2e88b5088032bfc971884e838b04443cd85d3021215bc57f9364822304243e28110838306742d341118ba60424366836910c604449fb84df0f2e040c85a41118d9a0da457f875f26421b1c2e98773080213fc08885d3080213fc3af8aff26421b1c0e08773038a1434208939b11a6243464585af18c107163af86c708021b341b485d309fe218c0e0810901f2040c0e288a7030606542b685270a0a1e54208939b119a3ffc4728d8f1945229e1b483dd03a20fec99880710dfa18620e2c369038a41da27fc10909c2067427f44018ebe329c2e986cd06d223b43af86c70382042464589b101f20874283850d039e075426b87650822107423e819500c232b430c85c10bda10042579313114e012c13e839f07e229949cd48a782f2045466b95b5114d26c657f875f26c923b6084819d2a0e0f741f0908d11da17749c246cd8ba62bfc0e0875f0d9a428c68346cd8d9a26c49b78d07164303e40bd49b196da073a366c109043a341a2c3d0c116b5070608487c5038115b61b48b828ac71e0c6bd44ff8d9a541a0e0c5d3021215bc2b18aff038213fc2c3861503aa15b41b489650eca2ce4285456d821215bc2b68d068b0f174c59081090382174c2b7856310c60f741ed8195210a04ec1ce8b7c89ff174c084856d15fe15bc27f83691a0d13fe08485d30ada07041ee856301e215bc0ca813b07b6421457f839d1a0d0b5e04380850809070657f81c10ba604242b6836916e907061f885d3021215b457f93211716158c3b986110c0e1854a838b7d07f62dfc0c182d703aa13fc0888b890a161044017939b16de234c64581c11362161c4864b898212075427f95070ac6218c1fd8b7f030615b42b78b838eca149a0e0c7731916070465d44ff82120fe41fd85632812018404884ff16de142c390847b088612c227fd40907f204242b6950707e22e2c27e8ff908fe112483692f1262626c467d42d7830604242e9856d0c0e541c57f93211716158c3b9810309fe2e0c5b782d70223365c6bf81111a650b5e43185d3021215b45c5856f0ac6149c3bc8ca929ae0b5c9a241118b5e04425bfc3f1021215b45c5907507c2073c12182c109fe1dbc97c877916fe33ea5c1c4ff0a060724a0c4b7fa27a1bfc3838db896fb174c084856d15fe2dd62b78d0694cb2994466883b1b012db607c8d06967300bc21346cb8c3e1b2a590c76d1ac12c3e8c782be95ff40042e9483b8f0a20ea293cc61191616bc2934aeb8d361a5c5494a65a9ae1bfc9f891390f7d26c657f8cf68ba7270c4d8836306d22bec08487c5161e26c41b4836306b21db44e1879b0ba64bd42e08ab314ca2baa559d5a116b9174e5938773162216b426d8ab30ba61a5ca364ab38c3e1dcc5ae8b390d2e1e045594b0f938626c41b1836903792beea9c8b5a936326c43e281089363270c3638b0f1a3a2bec3b98b5d18de26c46528ad307d616b426d877b0c3e568a57dcd1d13862c3c57d4afda6ce429a57dc6970d8e1dcc4d88afd0b5a2bec5904afd8d8e2bf25b4c3f12b352c865ad90c127fd2c3e3638b0f138526c66438c890dfe1a5c86193fb07e2244c4d883da961f2c3c652877b12d62fb45434b0f95f6312a582c4db09b231ca57ecc6d18de2bee34b8a618ef62982576c41519752bae084876d033a4bd4366d33b0b4d043e1b18371033a1b340874a6586d21b344b949c38ebe313a49bc8cf2b8123b60ca8460916f) (q (ReplayFast.packedGroup 6 0x213c27c8c42909f171442749b19a2a2902427cbbd075a2d4a38ac4e90336169c99781d28c071d943b380d8864f05f40bd82ad056e071c19345e181d21acc9978c3303a60adc067817c864f12040ea84c30e8a0c9c4b2445b80aa35ac359862708b6106c325445b9ad6015409986b30492189c325841f17da4cbc23b845708b600545b8809112ca0d2c8cc445b86861c5c3a94133a6ca042402a8d6b0d66189c3258249083e359c5bb801501d206641f081d3039e018423d94250e2a4bf2078cb77002a03a40cc84e717e101566b582550f8a35ac12d8249026617846b586b300aa04cc124825b08b618940848015278a03c42a59099019e0354301884f0af629245d693148c07042485189b10406180c558c795050a2fd2301cc4f16ca46144f787710c061604a0349b183aa05dc258c0a900e1116e6b586b300aa04cc124825b25fe3fe400a93c501e2152c25890a3088612c4084845b25a2075410189b126422ac24d8c9ef0b02505c3b888f11186459462244b193620d2c524445b86960d0c25841339ad6015412d86b30492189c3258b6109c22e2c6958bed278a005422d901b157e140c3af819b0bd604cc06c4b8b80aa35ac5b0825b0492213c9e28d2b002a03e48518bed0ebe066c22d93bf0bd60734042807096c3096c1248d2b1a4501566b58055244e11ca02ac7c500a92ac68588ad492e742cc62a85b918c923b6162923c8c072ac45c640559ad61acc971930f04924b3c92f810911da4b4430192f30bc2341c4fa92f31ad61acc92f88ed25c64b440848603192e092417192cf261e341c5c580550c961dac3b190ee80ab042483e8b611ba63a9c4b980549d4f2d840458281035a0afc0b781d09ba7021410d907892e70ab40b78165073a2e540e8405582122d840d78973011a100c0d681d102c63a9c5cd8e571f063e8478c8fb101320152683c7972b4e04c46e98bfd042e07425b2cb6516a925ce0488965025a05fa427cd0712e6213a967d2e31ad61acc98782490afa497c08492f70c961dac3b192f321df43bc96748eda4be04246b586b306864bdc47692f2a5ff178423152f7a5c61092979cc4f25cf2d2c1d68bb4a4bf35ac359925ea5c7096c6b552df98921c1c62549b1a5a207544d88087149123b632582ab11d94b66155839c8ea31dac3b183a089631d443a384b0949301c484c81d503da08aa301c6031492021c4d852d180e24cc484452cfa13242d4094819307460e841408402a58b04b420145638ef6158a902c01f03ba4812938c6770edd180e52486031361497e313930ca44f096c21251eb83fe100a8efd27f02ed46c63d585b3196316e465851a58f2a1a0a8ccc045017945ee3ca8ff91a3d23b63b5876311d92f160f681ac949307540e880c9149126c64d891991789362626191a496ff55345bf8d888bc3178400a4d67802a06646b34bf1825603625f7cbef1aa22fc28b5c36917c9459e07491e2a2cb46142ff513d8b9246b289dc265227308cc5f250e78d2a312286ecc3f0a9e3102860c5db268d42ce2d685af18a142c66538b5f194630546308c8b058a1ddc383844b0b5e4c7a848c0f9282130ae0828c2b211b142c6d3c4e3203d30ae2108c2a9b471c4c36f4d2397da368c22e82351b4d2c6e3c9958a94832c2458d84db1481342e6918d550b6a342a691c5b30b72348a844c7e50ea541e60d681d0a09b07fc1ee4c9798662adc98785a1192e117a69bc6291a6d30ce2318465098630ca80dcabf2005402e5a794a516a5401e56285b31595347668e8c448ebf066c3af500389ca50aa2e9c5d32a512fae0478beaa0030c4c18c86de973b02145ce4fd783ea04ea78bcbb5076625f25f5c0890699026e010809a846f1dac11b8bea9d5707d406781389d4707dc0d64deb80263aaa6f3cc1f0ab230626e9c5e3058e07e43cb81ad019e2ff26d3c08f05b9368e31386df0dc61c5422e42c98d920b226cdc0d300293656082850b1b0f1db41be4d799ff2142a6b7c3a3073e35b60fd813a9ad72db46b0c2631855356e5f9901e8dfb021437e45638f0a158a6a3c13117ca4c546a2c321051d350e14385a69a770c943954d398a324ee269bc7630ed2560c00a4bed8c4e2fb497e4d2f9a2a2b525dfc73f0dbd2ef65de85c5177d34b6813927d0ea51786274819b15ca168c0cd8014832f17840cb85a29a572ddc7fc8015278a03c40cc80d9039e05ac6b54201979a2f4c2ac8bdc832b06541fd8217025a0802692c7951a3f2afc3b74c09964a302400a4d159a2a31c268ed18518923f5c7b449c3938629d268acbc9192a30547108ca6972334bc5c84cad8746320e069876e975b021c042840296932d241628bac98572c9480f8c0981de0df25f9c7972b152fb637182350dc61c5c16e4be981de0052592c36506ce005255fc36b17d12ab604684408a5f14bc291876e94832cd45988abf155a2c9458486230f060d743bb8a412805229e4538b7497d30db400a4be78942133a5e2c72b0ea52eae191828e974f2e9c4ca855f19812e9e2ae855913352e6e8c28c449717178c2d381970bd612bc25087528393071c0e4818097131ee43c18ca2970730541f98bc896ff17246b749c19a6e27025bacd47199512c600a8b7d16ea12c25bec0150122085c0c981ce96eb178c0cd85a68803182c2004b71832603a410b81cc96df1e5c273836d0edd) (ReplayFast.packedGroup 6 0x10d2341c2850d061dac1cf51cf923e473c9dd44d789ae1d6ca7f850aa6af1bac2de88f0a66f169c9ab85a0922b24545be4a5b949a16cc52d4d1b8b6e16cc52245f3890a12042088449266d177668d85f288ab11542ee85a0a93342a40189498aa530fbc2db88f0aa371a1c82886dcaa330e248ba55178bf2077c10955118d0e1adaa87c59d2089541e23c80af093a1342a82c7d5007154068e9803e90e743f443953dd8c3a4f726e7c6e91b9d53d66618697199153866a7855f135d53262ac855d1391531e2ac855d1395434e1a18281057d164e05390d288971bac22585af0b2552ce3c383f307d239caa55c62b0dbd526616a82db04d1520e3439483071e1dbaa49c52520a1520e190818ca8db032c00a5465873e0e8c0fd8cad285a04eaa30c5a729921682a2fc011084d511e0158074a883106c2824127824e005210cc4af043150de22c9514a86b12bc25392b4a09b07e4826543389ca1172a18cacf193e0b14607542f83c207640f28eb8a857027c1538737267950a63cb81310a8906e63c281b90f79508626c878522c617242a681b8896315bc2864023804612c2a0cc0330a09505e1f9835f07954fbe26e93eea81b04c40be5409abbe0f82a02c34b051e368e3158da2a7f31d0ca7653f3819203342d153f18e264ad29f1c38527a14f8618f847c8aa335ec4e985511abd4f461868278a25709e489594ee95ff1d9457f52538ca64bfa892c653061a4492752c2ad04660e54190828c9cf71264a8b4e6f863e0b926d6c7750b7623c254fc6530cae3a9254ece151cde06cc73d4a9ba4a636b454f8a9d0d222a6a54fc68d0d2e2a7a6d6c6950d361a746d65253a9c233f210ac097036e524c9298214a79b0a9c02053c9864a1c9a6ecc14b02b6057c6ec53c785321c629d6d3c905b94e760fb83d725194e56334828ea71f4f2484353899036084a9bdc4490b414da60078426a6cf0d7c1e6535783f206929a8c1fd027d398e0aa820302ae398a9a7c48f093239329a4c6472559434e18290d317794d0e7058dff1c0238144188e06a2eb076c8ba534183b6052c8bad17502394cf617f833aa677009c325826aa05307f481451f3a3e6003c8ae533184760c6c146532f81664c7e18a83549faf033c7eb506b804a41aa98dc0b104554c4e2528446a61b0d84018837ca5ff1f4421a92f78016436a971c5c925a3260c1048a0e827b031c09e52cf826205fa95dcabf17c94ace24484bca55b00d413652818512099292fc283012148f6592801501d60df2916c4d90a9e567c27b5139a272351a913c69724431bbc8ebc7731cda1d5caa151bb820a42da572c76915ca168a49bc6ff126e52028ccc62b0cfd34c63488d30a2cb3fe428250f787e209c41cf4c97992e1e8a877c5b121b30fa447850d5814e123486a50b38c3e234c31f509ba1361642690c7731a4134ce18094f485b31bd469942cd85b20b3408450b183da02e488c50a7814e475a84ac7c328bd41f63368440a0f309948549086a0330ab4864501387124a02805c48b0a2a49727fdc0b503fe4752170c491081a10ca121c2e105ba090c36e4ea7819e527a6e9c1e1023d35ae0f4922c8fbf1f7ca494d498db254d269bc09f0079025631592da8033025400c91d09a5f16ec27d4d238df6430a68ec76b0ec60e8a45cc35d117134569ad9013285d341e44c9462992f24d462ac8cf274130ce96d82d528352ff618f93c928a52fc633c8baa97df42dc1354bc38f064d5a5dec305288d2e361c490d8971701ac24146cb8dd21b2a5bdc6e9214d185e5bd8616923b352448e4b7d8dd250a25b8c09725752d860639440968f1dcca324a4983ba4aca520c307244126c61808ffa91830c0c3f888472891213e32b90f7289d1c6641387d90072000c13a4715829246ec82f890f0012000495645e1804e42d227cc773212911f605c915a88b715bc283421986324ea20e3c2190bb6071a171c90b113613dc8b783750822584c80c41c7aba2331a0dec5c5215d01566b582591ad609543e28054832704d4a3f4133972a0e82095c13527a1049e55f8bf280ab4d9402a8d6b0d66049c20d8bc2824f35ac02a825b0d6609240de864b0ed21dac0958127002904ae6b586b3037a192c3b587690266092422d82e300aa096c00a80e908fa064c06c81290256178c2b983ff16ca46147c18f191f620f1c601419381d235ac359864b0b06096c0c980cf038e13e42b9817a89f31d8c3b4847309f211fc26190270bd234da093c0e90ebe066c06c85a70256049c22a85ea837b191c0de44f9a0da413c2a4447d81d21d8c3b587690a9627d40958bfd03260362193c129074506f66b5825b0492005407487151ad6015412d86b304920054074841108b604cc19381d3039e11f410184f90ae627d40de8abf0252180c0be82ad074506f60de8d2e89f3085c101801501d21044273812b0c0603645fe8abf0a9613e42f08965087a1c649f945e186861c6c3a941bd837a2d942d9884f0bfe230c44c900b294a57ca27cc9b1037a2d942d9884f0bfe230c46088991ffe529480583ad17dd0c9e6b5805504b61acc124801501d204cc22d82e3019e13e42b985e1168e05f40bd82ad038e1204261902116fa0c9c1ff83251562178c4fa85731a3913e66b5825b0492005406a813308b62fcc06b80d50306104457d876f0f2626c457d81bd16ca)))) (q (q (ReplayFast.packedGroup 6 0xdfc090469f91e6386c94f864f26ea1cc4704887d11c24a3c3cf8295053e1a7c702863322da412e1198bee91e702c424588ab086a10cc32985150a2238146ff8e17064607bc82548ab8162122c43d887d225a417c8708891115657c470488f32bd957c6058831904324eac04891e51c2e382c0f68dff27020e1c6b548aba25a224443d88ab091612bc70b85110bea57b4704879f0ac2050c83855ed814e1cdc25f48f38bea385c0f9809105fa0c7c1918e071c0a08c4329829b04e9172e24c88f9235610e4ad28e110b9623cc70b55eb855200faaf4c40d239a22148969374abcf414470755d78296440aae6c40b2a9a3832ae0c7f321b6221c0058452ab0b075c0ef81db1c2e56146ff55899196436c3ea8003297140fe8fd8e190e66009caea8657093256240518e03207e38543cf86a511be43f488095c0ab1347ec70c8733061e5754ae69588abab0a6c14c8e191b9a573cae8d1fb1c25573e14b95cd10862ef2ae6c657093244b48a795c1886a002ca2755bf814e0c3c14c8e7aab6f3834ad9c47708e1562e05181df1541491605a87f4a463122c7fd8e1297332e647039127105621bc38886c10d9238448a1c59d20d92e6625581ff063a4e141eb80b1058e380c0ed8dff0a724a949b78399174e4eb22ccc0770ca20a6c893882b10de2b9436086c91c2216648364af58e66194414d8301045e002c00182311c0e0c7416f82e505ce0f5c19b8e01108644b43eb9375007a383c6e68af51c2e126c0f285d295eb0c7425581ff1ff64e1470980b1091e2bd40ec8e0295cb1ccc14d8301248a123c24d8e131c2e2b9400182311c0e0c747fd92311b992b96399865105360c04ac5827495431ccc328829b0ba70c0486d87f1228608bc11888bd05ce381c388936b210e1b041e990748b330a6c0eb807f0b3212cc2e9938d1c0607640ef8ae48ba7129439986510df60a6c18093851c0e449c413882b2202417c43787d50e221b045cc84771c1a4adc6e69021231e174c831850f09ca050c6ff85e1071202fc09045998e66194403f81d70602384c94f8e0f094a2a8469f8e0b0b324e1470391271056225443790a72b571c4423386c108bd34fe0f581e315cb385c2ce8e0095431294399902f08ca119c36084bd248a22f444945999c264a7c70786fb06521a243a987330ca201fc0eb830104e256ac70081d903c207947018dff1c2e14e42cc9313154204ec09f800f06fe349413c862b10562b9444a8467214d2a86058816b04420afc8218e15265634fc55055ab8ca201fc2ce859f1c2e07a46ff80cf2b564ebc703912710562254ad7c5cf097d56ae97a8baca893384c3268301006e0ca48df848b091e12347078e1b1c2e40f470180bd0fea382ca478dff0a72414281ec64d03e612ac33c86671c0a3864180829b207a4b040488e1301623734ad494491c2156a624491bea89312ac0f9903d012202c46e686791c0a414429c8b8d971a37fa81ec6671c3219e4702829b0c9a0c9418f871b1c16381c893914f108640f47098737289146ce6ff939123654a0e10181db03b237fc753ce0103aa3a9a10fc4672506382c0f181e71c0237fc753821f296d4a0e253807700fa075c9248d3b08061cb436086d9078612f47039283111d23ce24595ab11e62204896888d086a429c20484672b523832ad5c3050e6a122c38886c103ae413c2ce8e0103c607847058dff06420e5420255a9a53e4a5e94b8e18ab4b1024706929f1c320c1439a80a70916469c2339296a53f4a7c1528bbcab4716d489f55a1855a478294fc64f060a1cd4053848b108620fc424912d110222549ba8439253e429c25f840d0b921b042338e11156e385aac9ce09060a1cd414a80a72b263864912959f90fa1f6c9ba80050079564e18280a7052a39ec1578e04a46348c401e558ba29e5626421833aab0f47ec70c55858a521284ac1c6050bd55606ab6843e8ba7386c81085391c2e174cabdc7b71c15174e8fd8e1b03f602d424f93851c0e0c2c81085391c2e126c813864d0a6a418c70c809106420c5c70285d31c1208c4315829b04ea20ac43787110d9238449db80cf0bc155d639887331c26382418b91dcaadf195c2048499087555b629c956b8f6e385a9f3c48f01420a8c39a92730081199633293e6974f017c0ea4b75974e2dd2ab2d0b70062042a1dcc97f169a0ee46304b398f761dec59c53cb8df2269a959c55d0abe35328b4c3e706be4f2a75bc46d07ce2cfa6f0cbc107e63032295c52b0a421dba6eacdd51bc2053c75b4dd582c237528a5c09d22953a668be916928892a9e29e876e93c32afc98a49dd825e05f24aac7970a8524fe49f895513c2038c4ee495581be0384553493f92b624fc072895488db0fac1f28ab888d311a474c846d1c2511a623784691c21468605091a12565558e0a48122aabf12b433c8446aabb076c28a8122aab7122c2fd84beaaaf0304887554f8936232a959c46925655536014804aa3331c4c8cc554ba2261f440048432aa8f0f840fb83da846f08dc1334e638ed61b5ca5f4dd181aa0692578c78515e12b5e37a8ad682af055c7318dd09a0b16ec2de8d04aa77137c96e420b8b6a082a171c4d905c554e626c854f09ed2a7626d80e109ed26ae4d58a9ca6ef1dcc9bb55358ece1dac33e5531850a0afaa96c787265954ae3c887a8a9f31d9ca7c54ffa25a) (q (ReplayFast.packedGroup 6 0x30d639a8c34838f386c043848f0932126c24a8e131c1e385c70885251c2a52ac292906d2612176c81d87c10e12071c67d41518c9a143c70282311c2a37fc0a88e0b064a1e4c0f48e172c6e1da42988686ac6f37fc0f08e010c9a143c1188e1502a2382c18b8e09064a386c3c9808f0a8a415400a80d520ba166470c415185fa021c0f3838b04f6209c82f812302a2050c0248dccac6b076c0ee96339bfe0e547054c83872a05040688c82ac6302ec709848b091a123c7078e171c3614e45d2562f82860524a57c1391bfd4576287851922b95016190801301aa50143b78bf30f260a4aa02c0bf002604540fb850f06421d8c338828f05260a541bf962f1c0e52bc0908801108e49f4aa087f524921f94049872d280a4cf470454af9bfe054c0a5814f1c2a380c6e694af0162485c2a4562f83ee0e3c190823b07ae0b9436b900317e606b2802d0fd0ff240141bf83951bfe053c0915005a00a3fdc707962d8c9a10e2b15c37f072a51146ff49539c2a1a243d481610f3e254ab14c5391c2d466e246919aac4f123c709562583fe1b64b0fc5a70bd948ce8f68e04a13b0f5c16384ab03fe4e149198e1120a216745d18537035a1b6c84e5233895607fc9c2961f24663852b11c6c105c9587e04984890106206c0a685fb0425561e28796212c3e1944ac35621904e417c1c48122ac3f0c3c1c48278ac3b001c13a561b852a586605a9250a6e74dcc220561784ee585632686530e521d0c70c560181660242aebc37f072a575c6ff504b9c2e58042888e1502d6380c0ef84450286024c8258e0b072a381414e80410fb2206c46581df0126022404291c71c2617e4109504b83be111409881430126514c4658e09061a0c4405d8e051c36384c45585f91c22084ca6088192096480ab01c3c3035e0692b00c1311881412e14a82a91c3200d482555df8126010401d829d002e57d47025583806e02dc0bb84450262050c05d8e1301260224a60843f1c1e10348d591d310fe38643ee804100760a5414e80171c0a412e324904aa98302ec70980b71c06024c04480851c1a4e5c8c687d50fba21c444a94c1097615fc2f785f90bca385aa29c1dd0606232a8e9c2a9086a474c02048ab872a382c191839307361114094812d02860dfc2548091012622ac70a816b1c06579c703823b0db2560caf094530ce2577aaf3c1dd0612020c2cd886b035e47f41fb8e0107860692ac1c6d90fc94f8618491309157024c01b83230286152c0c080b71c120a8cafb87d910b240c44558e18888b04b40a1837f090e57fc6e695832c06111470784992c02386c70290e986460242222c131090e111409895ff2b060604b098e131b9a01ec096814306fe43a470d84950936384470b95e725820a2c70250e98c9a4f8433c8e071c0a50f414e90e8ac2701ec03f848b091212342478e0f1c22385c70d9313043240f47045583890e04c4ac18e130916583e21f8e0eab07121c098812d087e383c24b95831c2d57fe0b695feabcf04c4b078e172bce00dc24384b3026204b40a1837f2c26560c0c05613a71a5802b07c4972bcd471e18083071c12471c703560b8946560aaffc13102d2582c70995ff1c16408470784992c1b23cc1928e1aac1704c4b0556038262580c0c080b51c26582e24584891c1e581e8288e10ac0701ec03f938d016e122c244848d091e38247078e111c2e386c81e9312abff57fc05a8180ac0301ec04084870932386c048831f0632381c7048231053209cc874d0e9008157fe7018131025204b40a1837f00fe121c8108e0f0922125c24c8e111c2e386c0488323063e0c647028e071c1208c414b89b1104a06bca4f8e00a9630a8c1548e0929623862afbc039002e57d61198014abe7050c0b091891c2952be0ba860903e64c6a918c1d703b607646ff8e0102da14a4067813a910b0294101840d091252a4704939524622214448913103ba077c0ed81d91c16385c6ff8e01019e52bcaad95f19c2a05b48c454af89121cb439a8e1b0fea4de436084530afe0754abe54a9816640d2918c489081a44b421a864d014a4e54a548e1703be17e4465888d124e48c43968735010e02243948e1aa9531224206912d086a0b84287914f295207740ed81d91c1637fc700936f06fe0e547028657052e472c70d8e070fea0f5c5d654a9a72a1224206912d086a1934170850f014a232c3f58815107e220c837903526a2021c04280890bde41c42f28e050afe0a5c22784b906754e5617e82ff06020c147038e051c3608ec15a9394a6a3050c1095231891612ec17093970a321444a548dff02da38522e5c5cb097d45760a08dfea0e308cc156828e91e7125c9188e16915b001c13948ab8cd24f0234fc0a1007915862178e1502ea41c2217c42f1c1a1024013869e885f02c424580290d3e002c2068e1111e622ac254915d0ca610bc702832323ca02446ff81d703e607c470b8e0b0bea52bc70495f110061e7c0a988ad0ac14576058848b0872143c28a85111bfe385c0f7816922ba3f5c04882190fea0a5470083231c12382c0f18e05014e5152479c0290a961a24245842d1c364a7c3278e090f3e23cc21c850f0a2a14446ff8e1703de05a49a8915d027654ac15880d30a0e1a042a848f3a53e3824398864f0d3e0024058887b10fa417c470928f052a0a7c023915d1c0a050c6ff916d0a2a) (ReplayFast.packedGroup 6 0x7fc70b849b03ee38040468dcd013a4cbc69c92c71c1d432604590c8ab5f0e1c705519f852a467a9a1c1d70622126488b85191c2e07e49c0910ea33f43ac70c8dcd013a022c11993a528964f04707864d0cd2386c24c92af1c1a00d43248beea1d737341548e0b070e43ac70d8dcd013a382c8cf8e0f2686010470b87d503f21fe4a91c8091c01545e0fc8e16a1d7373404e90eb1c0207e4a82d56b1c15467e9d2837f1b9a02741018233022a382c0eb867917e24f5c14a8e0902ee447c4c5884710b6467a9a1c09d03ae02140458519092e21e438a831106060c247098e1b1c12381c3a482ab06a30bd41a850eb9c164cbc8758e0f09324d0a875c233018a382c9979343091e43ac70955018e660cea875c1d7011a37349d2837f21d6383401a902728af005455f8673288b2fcc21f53a5840604547058177070e25ba9a1c0c503ae0e1c887532f86160c441828e071c1638248b683fb1ec54b1e9dc92998a1e10fa90cc30f0ca2436c46580032a091666048938506420c5c7038e051c1208c490c809f0b325152934c30f0542121c255849f094a385c7098e11014256bcad4520f8c9e540421c51e58096373261cc2fd187244ae3268722987330e46cdd16d1c1130e62068081086a21fc3ee807905fe4b1c9e68e07002e08ec7fb86770ce2053c6ff90f51b3630e284ad0951c16020403c82fd017646d48ee84a3093a383c70d8e110c9e10345728dcd22da44961ca8dff029e474a84ac3030622382470d80bb094646d257ac2a10ca609da572c0b30562494246fc0b723c92206050815b2a2d1fbe1c9876f01a63fe4275460d85620ad4704929f1c310d3694c8e0d08120dfc19088f3016605a4701814b03b62214708843510f6417c091811d0a324e04997834d1c2e07e425391bc8ac30e1c6ff442f8162494219ac60d0bd50a7e3db8e1a82d349a40a8c0b102a2511470a41519102158414a8e052c86386405881511c1a0a7c70984a302d2383c20483351c0e509418f8e0b2582479470b8dff092e0e2c89243359c0a590c70c81691c1e194c440829f1c2605447068561052a02c419a808b064a0c647058e09225610bc8938dff105621fca77850f027e3f5c1bf88251c0110be1c591cb105621fc28a94ee866b381411883070582128c23e92c123ca1fba14fc8810ac20a5470296431c3202c42178e0f095a0cd4703830704620a7c04891e503e61fbe0f881ed1bfe385c7058e012686144c1c596390d821934395429f9102158414a8e052c86386419283191c1638240538737070a515c83491ca82d302c414f8dff02d2463a14fc0b1231e381444083351c0e12b42b08295028644ac704920f063238040f6960082a3152c44085611c0a590c70c87ef02d237fc1c4879f02a2384c2178e0f066a381c93e8ba5225656547048bdd053e2c820a8d6431c321fbc3cf8e0502d237fc1c488810162128c84a81511c1e194c28a8cf717ba335ca7c8be482a322043f781691bfe15840a180290a960a547028335204e4084703864d0a1e44ac89396211c12075c0a891dc8fdf00a43f74881ac8638647028e1b0ca20c3c2b08295274a591470a82b71c121e7c35288df220222049f182752c82382c57a86c115c94e96b218e190ac21ccc74cc2b71c11158670285611c363a648f9d0371c113a66b218e190ca20c3c14d87332a4638549d281691bfe1e7c1c482791056238c35245619c0a02c42b08e092a46385474c8e0f066a381c027912b84620c04b218e190536050c0b48dff071209cc413885920613a66b218e190536548c70a8301085e194c70990bf1c1a4e940b48dff0a2a0e248954561816215840ba804e8ac338148f9837f1c2a590c70c82191c2e0c64058835521261d241738e130ac2383c2568335275658048f28e071c1607b46ff82311c02144c74c51f39c2a590c70c82191c2e0c6405891f31bfe144c1aa90930e920b9c70985611c1e12b419a93ab2c02381c70581ed04620e2c74c8e00ac9319a49eb52698162009c156804a853f0c5c0f880b3056e49a40a181691bfe590c70c829f24324eac25584ad1c2e386c0f48513061e490e9218122ac8f414c7085645816251160ba918e866b12b40589425063e382c04891e5061a075c0f68dff1c020e2ca22880110da211c87082352c8a382414b827907ee19341e1872905ba1cb41738334ac8b0adc17a9092a88b51142878ba4ac8702c481a52198ca6194470792191c3559060518e03052e029c70980790126449c13c8e07070a0e247058dff284a47dc24f8e1b207e383ab1fc08f01161edc70b85eb0bde18343028e031c2a053410955818636381c18a8e090646386c17e808f0116029c24787350fe61fac43788070e221b243db8e111c2e17b42bf859d1c024e049c1c3c703212ade70d8735091e029c32682fd011e143cac08dff03ce58ec702831b0ce6381c9e188bd0e221b243db8e111c2e4e0c2928ab6ac77079c1c591312292453c003827aa7eb0c845f3d5cf1c092ade16081c71c36143c32682fd010e14e42ed859d1bfe38040f0963d1c1258ec5f38ab71c261b0439a80a727e958ee326859d1c0258f470481e127024cac2bf8e1505fa021c233963b1c2640ec3e08b750286527408f8e030ff6201c0c781af24c958f617e8315062e38147058231071658e2b1dc1e1186958e613d87ff2889))) (q (q (ReplayFast.packedGroup 6 0x40d470c45d7800e384c24581371c0a05440f681f303e237347008e171c16028428c89208a4340dc6e64007800e37348f980071b9a05a470180a30a42386409b8e050536075c04680850cde134c2f786850286175c4568d391c16084c40c8857070a4f8c34883c09a73050c2f781691c06028c09b8e0503f607dc6ff93812a3122b60a181691c06028c0eb9389104d1a160428007231e3732337c72d0baf04dc70280071b9a148470c829b02d2380c05181371c0a0c040eb8085231e050c19d8843108a44548a7881b0426175c70b85f71c2a05b46ff8389115a04722ebc1ff2cc6382a290c00723f63732003c1371c0a175c70581fb03ee14846ff8e01000e417c91f4007800e38642eb8e0b03fe385c0f88e03013a1a147078d3903ae19bc0414d3989361d26a5e8e1a8cdf04dc702808b060e0c0433746858bae382c0fb8e0103e2380c04e81ff1c2e07ec6ff8521000e386409b8e0503ae022c24b8519291234e470483070a26381a2ebc0071c3204dc70281d7011a021418686851bfe07f40f78e171c0602743a485d71c121d3c87c8815042617bc26950f983ae232c864c49b092e386c6e9d4bd1c1d175e3a486851bfe07bc701809d03fa385c0038e19026e38140eb808d010a0a642eb82130bde134c09b8e05061a075c3968741124a386c402d54f107d175e3a486851bfe07bc701809d03fa385c09b8e05061a075c40a881b11961c6424b864d0bae383a3a4d6450d0b593409b8e0507160c340eb86852cca380c04e91ec8d0b04dc702880121c20a7409b8e050716001c70c81d701161a148e5809f0cdf381c704851385ea43e2003c1371c0a0a84003809d1c0607bc0f681f11bfe3804705838b2c9a59948bf905f00061f6401f4007800e04dc70282a103ae144c707865325fe0c3470585212cbe5252289d64d0a2514860f881fb1c0605246ff4513826e381415088051c2e001c0eb808d2432386c2898e150e9200e400b8003087e409c3c985210c9a19bc3b790db28aa2ddc1838b9d9c1222067b18e068e9304dc70287d50fae1fe49d98e0b03f607dc6ff923f1c01144e09b8e050542201470b80410faa1f5c3fc93b31c1607ec0fb8dff1c02144c9c08dd2800f04dc70282a10e92386c03d88051c2e125c70780070faa124c7088041007a593c00b801d1c1a414423b91b71739201609b8e0503ae07f40ff81f31bfe2204705474980f6020409b8e0503ae126cb218e1703fa07fc8d98e0a800f440440287f9010204dc70287490c9a449c13a82791c0e08bc00390c91bfe0e2c70581f103fe380c70b890f0926143cb0350c983ae023404581f503fa380470b84931c221b6417284650786499a3a4c7f900f604dc70281d70e92382c2eb8e1703fa07cc6ff8881a9ee380a3a4c1f103f607dc0ff8e031bfe4e0470b890f0926143c9898e108baf124cb234137826e175c701816903de592c6e645d7a6e254040ad8137a6e2075cb3387f92192382415982b11c32373409b96550bae382c70b87d90fae206cb358e03013a084c44085ef1c2659b43a48e1b265e126c898566d811a0214269566b83de1584b3250c9a192548e051809f258f380c0b48dcc826f599c3fc813726e207eca4a8dff1c1e4b1c70d8233271543269b890c910861f5ca9156698e5a134ab31c1fd03f237fc9c0929ca19304dc9b890c92cc6383c11982af271638648758e1aacc7598c6e685d70fae599c3fc937103ae52547058303055e3864b2a8e17092e44c214fc29f1c2d52560eb81fb03ee07fc6ff9381292a385ab33d3710faa548e2eb9501855a3732875c3052a01175e9b8962126e2175c1558e088baf027c9e64137a6e2598c6e682ab055e382470c809f026e1f549e64137acc64dc41578e192caa385c6e682ab1c12027c1bf87f92a4659947058e0321d637fc09b812d1306175ca29566583de07b46ff91031c01548e0f881fb03ee380ca918dfeacc70ab49b856618cda0a3ab2fd05f0fb20102b2ec14f1b99594e0a58e02a6e3432453a5343811a10fa864c295268637fc9b8965321914dc614a808502864dc40278dcca6e359149a1c29526e24d0c6e6814f21915966401887f08714dc614a808501160a3400893710286011cb268dcca6e30a54045828d0022021402590c8a6874dc43268295010a5964334866d1c36383c9a18143009d4d0e042954d1c1a0dfc0b48e032ba2126420480a5268610d4705887b03ee07fc82f93811ad6385ab2cce1915ca54161528e08a6e30a54042808b26e1467e24c8e1aa193022cb2c8e192782596470c86691c3643246ff81fb03fa5412864d6591c3219a470d866d1c1e1264864965d1c2e07fc0f9919f1c05597670785190c9a075c1bf81232cb7200c43f9516acb30aa46e65657a0c2048ab2ac1fd03fe07cc6ff90eb1c05594e0459653025a4062b29c085009d59460f7815f1c05593e70a939102ba07bc701564d82b6380c0f7964b829e37fab22cdff03de056c70156438932126c24a8e0f2c83385ca498e10aa2f146421c52c7852a545c0f881ff1c06385c9638149244a3732a8bc2951c160c44b208169056a0ac47018e191c12052c39980a3070e0cec4219115220638043db9516ac8337340a78e0b2c82380c0f9956aac8343acb10c2af1c314b1e0ff8e17258e489624d82b50562386470483050e66028c9129442a58f) (ReplayFast.packedGroup 6 0x382c20390f506fe4afc6ff48bf901a020403c82fd001e004c0038091117e0b9470382ff061238247059601016e373470187250c9a19a433886791c32383c8b6837f1a4a0e54892815b0552035c6ff800523a23802392c72506960a3a45fc2fd101a003c5bb88bf0e5646f63389270917f0f0c40682fd017e001c06984e901ae139c6ff84651c023844395864d0cf2383c8e785ed1c2d203617e8013000e38141878301060e386c7048e07297a203416f91bd0e4d203670283071c0e0c3470594d307ae003c5bb94bd061e386c00980070dae203470b88bf09ce563429d80d8917f589427485ec901b38141838e07061e386c36c8e110d820c3470594d307ae38041e183011c1252f49d58e03238e384c040807d017e17e42c593bb101a221c45f84530bb210342878ba51c1d534e7028007061a382c18392ed1c0d52f670291c71c260c1c703830d1c160c3c70d807905fa02fc0098007095e385ca5e840724fe0b941bf836d1c061b5c2fc8cad07324d046ff54bd861e386c2548e11095a383c20684af1c2e0c1c70383011c120c347058081017e003c1e18b7707ae38042c593bb101a221c22986c129bd471e1878e1b000e128c8e353b789521b549db45d58bea123c672929529ca336c25f85d50f9d52560ef919aa4d3194418782a104ea20ac44a9268a4331b2470347f78df608bc0098011000e1934316921906fe0dac97c8795051214d433f8e0502761fdc187827b0286373488087d52042384c050918d1c1a1924a2f9051090148660098007106e0504709853923ba486470b48378026001ca4a8dff028220dc3c99054a92b123c050864d292a52f4702823b0cda381c70c830b0e621fc446588bd111a1c4436086c91c22129422f8467097952f6a4a830f091e02841179131229e0e2413d549583d2076c0f38e171c06382c25593aaa9270c3c28c86572c71522624784991c26477470753d18612381a9c4ce0303b64a7408e8e0b06fe0b5a004c1e701421f5487e800911960c341818e051c124f5c326867911f2383a9b8c1e70142052499793430faa1f5c87e87f92ac60474287800924be386caaf8e0f091623e49f0864d27b2381a9a1c0a100754cbe0f380a1000a000408e8803222a4f5c43f864d11f2383c33c92679c36497e24783112261438e11880a1053a0e1487191cb1c02453c9d993e11c2e079c6ff80cf2be60102289c3130a2534de14c8d36a48b12b4003923f8632580290cc3172af546de18c915aa2ff4f847035145813a057401d50f982d23734702829d0df610b43408e050c9a05a46e6849902c243349f191271c16381c18b8512a19b20ac880887f0faa10d4002803ea13b05ac8a242bd857a0ac43405033858e520a164c30b059134e681a808727820a5c70248ad816a128409b8e0f02d2380c00391fb1c3202444568e09014634e49228323063e382c7028e0703ba07cc3299127104e453c40d884304264cf42f796689a7302d492882ad1c1e386c7048a9fa07e3812456c4a1016a001c0488e0f236a0c647028a9f0d0231222ebc7d1086504de25581691c06001c9e7843f0a4a14e470a8dff026e381433c866d1c36386433085d71c2602d492f96188baf123c2eb4661800e0bf41828d388baf076c05085fb0e6240ca09bc4ab087e14e46ff85310a1e4f3c32681691c06001c09b8e13115a028484e8e190cc2199c82e8e1b061e4ee4b1d85d71c02382c14a802707aa012c69290cca13b22b409b8e13095605a4701800703e6175c17e83011a73580470445d7a79e1934255843f0a1e14e46ff81db0bae382c05094872772381c84e8e00915b04dc70981691c0612ac21f85391bfe076c28793cf0c9a02042478e1b297a38640f983892485175e1c594d327a107ce14d91f2826f05a470184ab087e14e46ff81db0a1e4f3c3268007016a04dc70d92451c160e2c0488123063e20047038151a1c250f209bc1691c0637fc0ed961b2b0d04bea5e8e18800f001c7098151091238442468e17025e383c09b94931c2904de09b8e05000e384c0a8848d1c2e07fc70581fd1bfe0e2c0f98e0303f24e0405085fb029a45d20a8c0071c2602840a88e030bae382c0fd8dff029607fc70b85f903ee4e0409b95191c09175e0038e130142175c0a88e03025e383c09b8e0503ae02341868083103622b46ff81fd1c2e17e41098d390a5a10fa69cd6511c2922b609b8e05000e384c050830d025e383cb1d850f268519be02087d50ff248fa0f7c52d1bfd05460038e13014204dc70281d702a207bc0f88dcd1bfe56c470540a18142029496345d78c9a04bc5568e0e825f04dc70285d71bfe07ec705830d000e384c0f78e03014a04bc6e6848b0d0a195c3378e1a8d0b0a743e4466f800e384c2eb8dff03de380c05281d7026e38140fd8e0b061a07f470b919b0e5a0234045864d0e5104be2eb8dff025e05b4342412f800e384c2eb8dff03de380c0fe8e170bf2385430c866f0a22266c0978ccc8cdf38542eb96511bfd175e0038e13091604dc70281d70bae380c052866f0a32385c0ff81f91c164e04186838b221e050c0a48dcd0d0b02148c7466f800e384c2eb8e03014a122c3378e0b03ee3804342814b27711a1609b8e05060238240038e130bae380c24580a50e2a1482337c0071c26175c701848b014a1c546e681371c0a0214186963b0ca6)) (q (ReplayFast.packedGroup 6 0x4eec1e38e0708621b5c360876f08a61034707853d274d40667008bb31cdf168c2324bb38d821b64417c82f1c0d132e2658e17092e124c7078e11154f4e9c9db8aa68997001c5ce8e0f0916384c26584911c21132e39484c9099650ec3b7853b0bd52e7629c93a6908b0d3453980cf1c02078c06980d10562020c5d98e17108a122c2448e0f1c2214e433a9312908b0344069834d019e38040f182b1056a38145398083000e121c0488bb31c2e211441383f10026384c8ec80b51c12373414c833b0e5a2e7470784911c221ca432691271c0e1b642184bb3892e383c5cec67524f929ce0038093014202442518e12869b001c70d834d012602845ce80908e131b042188e06869b386c0678e0103c60ad470282b1069a1c243f8913121c244b4539850f2ada383c32b843b00164702539d56b056a38140678e0103c61c2493d8e0f0cae52ec290d5d5053a1484704470981a2033c24d8499092a385c7078e1120e64c4a1a6ce1b019e001c32687090f261e5409f834d14e6123c24c8e132042383a539ce1b1c02078c158808310361edc70b94350286078c00380910bd617bc11082131c050d360678e0107e20ad470280d10562004c2188e07070a0d32384ce1b019e38040f183f1056a381406980d1056202fc009876f0c5610c47038231078e1c2416586c91c2220cc0419105032215fc827956a90670344067849b091e126470b8e131c1e41cc8104709856202fc4199133220a1fac0c88499092a15fc707906d1c2110c61ee82e4869b078c1f882c1078e50f41f18bb3229e1c2489842b5819e380406980d105620ad41bf839b02520e543b78e0b03c60d347078431050a46f43158e1b239e554c24c8e07078e29cc5f9c7f110da47f2539d5531c0e003c0038093014202440238e13093a373470894b10d9229ca218c2b5072a382c0038431012602840488e130946128414f443180260a3c1a68e0f019e380415a83951c16078c06880d307361dbc1bf82b117e6386c2188e1309161fc443681e30562004c8fe83f71c0e0f0c36b8e6e8863033c70082b506fe0e54705834d1c1e004c1478bf31c360a540f18129026a0ac4003847d0946380c04880b51b9a056c4c58983086243425f9c29503c60ac4009800709321fc44368847117e384c5ce8091271a02ec7018e0923de4ae417391fd07860b747034b9d9c261284ab548bf89320a543068dcd2b260acc3e6864f1c310d3615a83951c160344069839b0ede04d433993a7088e386c255956a856b034c068801305260ad470782bd8ce619ec3b742b581a603440098293237a386c326828d019e3804158834d056a373445f82bd03ca385c2508e1322da564a45fc499017e004c050809f1c26382424e84a10566384470b8e19081a162c21a95e910ee381c40388832776203622983c32c450af68de82b51b9a386c24c82950c9a1f3215ace1b093210b414a8169057a0ad47018e091c32076405187f10e27211c875434d81a603440098293237a386c146800701220d346e6860d016a384a1a6c0070122024c06980d100260a4c8de8e1b09320a3414a864d019e380415887cd000e02440f281d91c2e380c9c693a92b250ac600982fd101a0d3470d8bf305260ac46ff80d101a646f2158c2fd000e22fc1a68e1b002620345f982930e3a02443348e190e260a345ce8e0f00fa02fc80c82b11b9a053c9c4c007292e047c70b850f0a2a17ac70a860927110ac60b482b1016a01147018e091c26052c39b89a2a3a7001c6b5811d024a385c28785150bd638543049652a0330bf4009880d17e60a4c14682950c9a2e74707808100f2200c82f887f0fb210d4002803d2032373287ace13271a02ec05a8e031c1237340a493cc97e70d3470d8b9d1c1e22fc4068081017e001c1bf836d21ea1934338871d237a2fcc06984e91bfe17b470b965b1ad543d61bf880d00fa01e417e80bf00260a3c14a93d71c120c0c70583951bfe54040a7965f02390d365ce8e0f117e2034040807905fa004c37d8311060a382c704834d1c2210348b683951bfe4ad414782b10566373470c814f0c9e474a1a6c3111c160bf40038405117e0c2c70386db060a38241888e0b0df62e74707880d010201e41ca83971bfe4f5c32682850cfa43d46e691fb069a384a87ac14f255e533c7064b9d917e20345ce8e1124e2386c18890f51c1549c6009938b0cf21b541b694d2a1eb0bf40038b9d1c22129404882d7173a384425288bf0616381c36d836d28892e7640690f506da537c705839524e253dc70d830b060a2e72a7bcdff0cf24e9c273940501b1537e1b688bf101a0c441848e1b1c0e19e436b94d397e64e9aa5ec3d71c014f4605a91daa4e32034854844924e2386c33c927ca4e322fc00780130df60c2c97e8e0705aa09b287ac449117e203417e801305264e2c95a48bf901a22fc70d830b060a381c70482f52109418670b93bb1c212ff68308124917f203417e80bf002622fc25684af0952383c70b8e1121ea0a4c1bf8bfd1bfe14646b59061a0c20b825fec013101a0bf487a8293019e034c1cd83951c162ff49e851cf86da033c1ca83dca1eb22fc2568e0f0952384420684af1c2e203404080bf001e193421a8877100e43d41e18b77277646f406b8e00a1eb22fc32684a91c2212bc70b84ad1c1e203417e80bf0026001c1728e070612) (ReplayFast.packedGroup 6 0x382c18d8e07078e03441f18087001e49b41568a70827f028c043800f027e0a5414c91e4827f548c13c80a3011e0ac40c78e17093604fc6e6834d1c1e495ca9194871c0e0c74a5d8e0a869b573c81f8e12827f09e41589131225a1fc48708007069a383c32b944f2222002c001837f0876441c2878143027d0d3613c82b10146023c15ad257237d063e0c7848f0932384c22f8e0e831f548c13c80a301a6034415887f121c2063c70582790146023c91b8e0f0cae52ea0c7d523011e021c18e8aa11c0e38641189035289e37340c78e0e84f3028c0478087019e380406980d1056201dc03f81e503b2078c70b8e031c161fd40b493ab0642386c6e68e091c0a0a640c78e7b1c1d063e00385990a72386482d84468147033c70080a30792383c0c781e5246e385a0c7c0070146024413c8e03271a063c70d88df1c121cd424783c501260d3470582b51c0a102c2e94279831e386c419827888bf14e4810440b8792383c051925684f3033c70081d901460f247079257056a38140678e010562001c051809101261fc445e8083220a0f2470782791c22063c70d83c5069a382c06980d1017e4444a43837f1c0e101c1e181910afe119436086db0e221dbcaba853d1c3219ac22343c9831e386c1e280070146024404982b51c0a033c70082b10cae12641e48e0303b24bfa1e4c093073305a473d8dcc84f3063c70d8495000e028c0488093069a382c0678e0101a20ac405f82791c1e0e6409a9073080e385c1e181e521f64eea1ccc2791c1e063c70d849508920f1400380a30122024c1a68e0b056a38140678e0101a60ac405f84470c9a102cb0f8e1684f3063c70d82b51c0a195c28b418f878a001c051809101260d3470582b51c0a033c70080d301a20ac413c86c1031e384422f839909961dbc36b8e631c0e0dfc09a82312396208c8a79133110644c4165818b07910e66003834d1c160e64202445f800e033c06880d3069a382c13c818f1c22193433a85171c1d063e36a86d9031e1dba13cc3c5000e028c0488093069a382c15a8e0501a6034406782b11a761c9c32686750e5a383c28b8e111cde117c23384c92a42384c1bf848b097a484c13c4517878a001c051809101260ad470280cf1c020ac424892ff03b2380c0b487c91b99102e0f2911101060dfc882840707864eea1e4c6c10c56114c9d3840d1c1d0f1605182b51c0a034c06890191c320f1482e8e0e878b001c05182b51c0a0f1470d95d51c1258042d443c581a2034c05182b51c0a406470c86650e521d0c14b8e08831f0e64a5f40a3856a38140678e01056202fc6de848701461c24703840b0d8a383c2908e1b095e12a470b8e1103ca162c206808322621fcc882912d110e4eec0c7882f05c2114c22783c50792195432c85168d8b102c14a82b51c0a028c3848e07090e02240678e01056212ac25284ad1c2e384470d81e50b161fcc44395252b9a16a614e8dcc88170ad470280a30e12381c1188487019e380406982b10d8a383c25584a5095a385c2d48e111c3607942c586c90fe21fcc86d880d21c2221c3288a992396102c70c82590d6a2e4c1d68d968d8b0ad470280a30e12381c1188487019e380415880bf1b7a211470d84af0952385c70881e50b16103404191310fe6436c882912d110e195432c93bb031e0b84229844f078a0f2428bc5170d8a4722422c231090e033c70082b1289e195c415948710fe07944178e17081a129c70840a3856a38140678e0101a6001c0508a731c26386c24f84a1093a383c70b85a91c22195c2c585210146373404f809d1c12380c84e8e1521f23362051ce010142384c24e8e110942385c2c5849f1c36028c8fd8680814705a470180a31c1238140508e13093e383c32b82b7152d1c2624382b51c0a033c70082b10e1207940ec8e171c0612bc25581691c36383c6e686570d091c262438089056a38140678e010562020c3f891310fe6441487088bd225a221c2188e1b0e1212947078657105e002ca2782952baa382442286c10e221cb41aa484580260bd416f482f890e10d2384c0cf1c020ac424382b51c0a020c88287f3110e10c470d9131225a02fc0098e11101a0b941e193bb0e1120367088e1b090e0ac43f98887226244b436092fd0816162c384ce170956383c32b91a88817121c007845308a2102c23384271c1910c624380bf002612b425784a91c1e385c708858b27761034406434d819e380406882b1017e004c1f881e3069a29cc42291050862121c25684af09521fcc7078e171c22221c2c593bb081a0f1c384845288632114882834d14e6033c70081e307e20ad470280d301a20ac40098007105e193433a86651c1e386480c904f1c0e10c45d986c10db2385c70884970b165702827c1e3056202fc11883c7290e449c0c88491104615fc708913308ca1b041655019800e0a6c1508e092c0237325d9c4310dae1b643b785a7238120be0038091108a44141a68a73019e38040f183f1056a381406980d1017e004c2659019105e38445d98431209e381c2bf9382905f0d3480c8b9d1c1e29cc0678e010562078c15a8e0501a2034c003809109961fcc443840d0e56001c36084530afe47043b786d7105d470629d85eca0330d3453980cf1c020ac40f182b51c0a034406980070122132c3f98887108a44141f880bf0026385c80c8e110b16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c068847d055e09e223ec67d1c26060c20383210816028c6ff81e101a2383c05f80070cd2128c23e8e190122380c87a80b50faa37343fc8149271119f614a822b1c12060c20383210816028c6ff81e101a2383c158848b117e1fc470d88470cd2386439b833a845745b40518dff03c20ac40c184070642102c0688e0f0cfa384c245808320be02fc003837f2c56575c8878d6b0a2a380c0a18e171c2a02dc304822a8cfb060c203832101a2028c00380bb236e09e41599192881719340688e0f014637fc05f8013000e024c050952314e602447098e0904f2128424e82b322e2385c708837f257d101e05181830c06004c2038e190816548c33e440b880e386405181830c06004c205867d9c120acc8b8836d0741102e0518dff0c9a382c2038e190cd2386c0c780d11c1e12640f082b11196205405f91490a1e102c28a8e150a32385c009866b1c0e19ec1e182dd2aa60b9ca1a80d11c1e12640518dff03c20ac4003910d0e6a17ac3028e128cf7028c6ff81e105624ac2335c0a31bfe07841588bf288170784ac0963f1c25101e705818301a2383c0518dff000e1a2413c832314e6101c243848b0122384c9c690f5016a380c3ea8dcd0ff220240a4837f2749101e05180d103061a2413c832314e637fc0f08e0f056202fc041905f031e0cc66b58e17095e474a13cc6032a6a19f43b480d881a309e4068818f1c1503460518dff0cd6102c36a8e050ffe38040f082b110161fc445e87eb100e19b470c86791c360cc4141867b0ce6193413c837f017e003c00980072aea101c1e18b772b1a0af427481910e220344360906d0bda4182405c33108161b547028283000e024c0508091093e384a3ffc0d501ae0af233ac0a3071237fa198c279014637fc33a83308e4b0c5c18e8e091c0e548c14c94868ceb19d46e6866b081609e41bf80a31bfe004c33c866d22e24cc41468e1b1c32382470383210e66548c1538e0b03ce4f0c423933c8ceb19d436a8709855a381236ac0a31bfe0e2413c467584f20dfc0518dff001e004c0258087051a0cc2335c279014637fc33a95af0cd63734243840b000e1b540489385064a071c70d90212c4d1b5605a81371c26123470b46758cd637340b48e030146052c6ff466b814637fc33a814f0cd519d6243840b04f20dfc00980070cea021c36a8e19054e0a8470486d7a36a381236ac66d0d8b0a747024675852a001c1468e0505420a6470c8e090cce522470d466b8cd601ec020466b890e02fc03f80a31bfe1f543fc9299023d19960518dff000e1992205c40b0881199693080bb1c1646d41c58e048ba71cb439a92491c35162e00e80a1234212f47088467287d15861eb8e06881709e41bf80a31bfe004c047829306630e24702427984f212ac70b80a31bfe121c0f4849f1c26028405f82b1221e050c044800f0092597213cc0a31bfe0ac40078007087e1104287864d04f2384c1988dcd02d24f4405a8e03009601240ed82950506050c9218e0486630cc4704843f09ce143c22080a31bfe02fc20585251c2e07a4092905f029e548c32680a31bfe0ac49e38e05057a19e406a8e1b1c02126c9dc440b86623824a9184410c9a10fc273906301460ac42a193910816417c3ec93c71c0a19b49e68e18866309e47098441087e001c19880bb23ba46dc8e181c684f31104326843f014637fc15880a10ac2385c2928e150b3237342c5840b27223824400905f04f243843ec8e050076000c13d459982d204dc0a68e028b1710fc2b08e170a4a028c158840b1002417c9c890e10fb214842658e048ac3028421f850f014637fc15880bf03d212348a44521aa464f3428bd07d1c3109e6009800706620c548da91dd291209e4709445f88be00f2265c2991a6e117e00182728817028c6ff80bf0a1e14949c8812087930a848884331814637fc05f83c9062a0c5c1898e051c16381c21f84410a1e193419883e38ffe50f21e4c0a31bfe0ac405f80070122580404980b71b9a380c0a481db221d09e62448e1b1c2219e49388724831f028c2b0413f857a1102068c4ab094a385c2c58e10819f202c436928881470ac405f80cf01a2034c70080a304f204fc70d8319064a0c7c7048e0b1c0e548c1e383c9031e383c5ce8e17154e38449dd849321f5063e051813f1c360c6470483231c0a0a5c1928e0b063e381c93580a3027e386c1918e05019e38041928e0b063e381c1e3823106323824a918279011e0ac405f8823229e44cc40391310596064424886c1031d0f26051813f1c360c8c702831f1c0e08c418c8e092a460c94705808f019e380406980d10562193433a86651c1e386414d904f105209d209fc0a3027e382418b8313062a382c7038e050792208c1f1864d070a50f21f1c3c91046028c09f8e09062a381418b8e0b0626381c1f18e0f070a454a1f1c0a3011e11021e4c0cf1c02028c09f8e09062e382c1898e07078e0c54702823104f2023c15880bf2266201c16581910d821b240c7c57f08ca384209fc0a3011e034c0688013027e38140c78e0f07920af4223813505210f260c78e0f027e3814051808f050611020c7c13f1c0a063c6e682a32a4609e415884990fe2211c1e4952321d658821e4c0cf1c02028c09f8e050642382c18d8e07078e063c6e680d105460f8c53843c5a056385a0c7c0cf1c02028c09f8e050642) (q (ReplayFast.packedGroup 6 0x28c6ff83211c16079c3f98887023244c488a808f017e003c00381212226243c112c143009a373206ac18f1c2e020c18d8e070646386c15883151c12548c0518dff0642382c0f387f3110e046404780bf000e0354701834d0243143c2f64119819e38040688e0f0afe16748e68e1081ab020c18d8e0705620c547049523014637fc1908e0b03ce1fcc44383231c36023c0c78e17019e38040688e0f01aa143c28a8e150c120f8c8228e110afe473206ac1691b9a020c18a8e092a46028c6ff83211c16079c1918e1b010e063c70b80cf1c02034470782b1017e004c8a4911306fe050c9c88291044a564c0cd902b1c25020e0c78e17019e380406b80d5014637fc15880bf0026001c11180830232386c8de84af052602441bf914903ce382ca02840b0df904660418279031e385c11180d11c1e028c6ff80bf002610c46e681190c9a10e443d887f20be1f7421d828d06fe053c090443b814637fc14a82e5829e010208cc4311b9a03447078013051e4f5cac9408384f2063c70b8223019e38040688e0f014637fc15880130a1e145470a82e50232020c70d84311b9a0524701860907c6384449788bf0c9a0a3a041c0a31bfe0b9408c811b031e385c11180d11c1e0ac405f84af0106417c8e942e584f2063c70b8223019e380406b80d5014637fc15880bf00260b946e681691c06076c2188e1b237a0a4c1bf910e8863033c70080d701a2383c00780130c1a0a341478d250cc63864572929f1c110b960688e0f014637fc28a8e150a1e09e40c78e170446033c70082b1017e004c00382e503b6079c7018e0b0c12178c205c1a30805101e25793be87c7129ca8742e5a21e1fcc3f4837f10fe0014149864d11f109e60c78e170446033c70080d11c1e028c6ff82b1017e004c0038e1325821284701809103b602d46e6814904f2143c28a8e150c0a17942bf859d1c2210343f588cb0fd2220c3ea801d089e43d47068467252d09e60518dff056202fc8894223800e024c05080910942384a0c7c2231c0a09e41bf818f2a46366a0c7c0cf1c02063c13c837f0026088c70283210526035c06a91bd1c36193414680a31bfe07a40688e0f0a320ac405f91130fe622fc43f8e13123e38440a590b11c0509e61118e05031e0c840518dff03d203447078519056202fc8a480d11c1e004ca918a7304f238241f18e1a831f088c70280d11c1e004c0038e0b031e0b9404980a12a46384c70491b7062a386c13c83e38c9e193470c82b3051d0b9670580d11c1e02fc0518dff031e07a428c82b12291088e33a82e51c12034470782231c36195c1f180a31bfe07a428c82b1017e09e48a443e381a2383c0518dff017e0c4c18b8e071c160e2c1f18d6a84470b9470480a31bfe07a40688e0f0a32033c70082b1017e001c18c8a7322264524203814306fe0e2c7018e0b016e0ff40cc8222880f0b94704831914e6028c6ff81e901a2383c28c82b1017e0d32172c0a31bfe07a40688e0f0a320ac405f952305ca37340b48e03069b052c88943318cae575411542e5aa46028c6ff82b103d247b2115c7d125ee10ea067c0cf0662386c1158e05014637fc0f082b1000e0c6453982e52c0247b46e642e58662386c0518dff03c2034470782b1090e12a425787f31c22385c43f840d0a3210ca067c0a31bfe08ac70283891c12033c1158e0501a2383c0518dff000e0b94705834d090e122c4798091271a37344818e02869b3824a9183311c36028c6ff81e101a2383c15880bf000e452428785190a2a385c70a84af0c0e17aa172c0cf2a460cc470d822b1c0a028c6ff81e101a2383c1588013000e0d343f589210cd619ec40388830a1e146470383c31c2e10c417280910d821b64708840d08a615fc37e434d81a2383c0518dff000e121c24580911c2602d49c68dcd291e380a067d5230662386c1158e050146060c3018dff03c2034470780bf000e023c192831f1c16381c1c583c7019e19ac0c88497091615fc70b8e130bda45642739154866308ac70280a31bfe07840688e0f0562195c24c840708163824a91834d066237341c587251c15102e203808f01a2383c1158e050cae028c6ff81e1017e001c18983171c0e382c118963d078e0e2ca49850f0a2a454c1988e171c2a208c05088071c2652840c8440781a2383c1158e050cae028c6ff8407071209e2203c0a31bfe08ac7028389066303447078499014637fc0f082b10fe621fc3f890e10456381432b827ba49609ea13cc0d11c1e028c6ff80bf000e024c05080911c26128424e8e17257e3842115c0d11c1e028c6ff80bf0026001c115827901260284a918e131c120c548da91b723b20a4c147849d1c36385c1bf82b31c22386432792be84f3060c1158279014637fc198831b0642381c70583870cd50cc61988e1b014637fc0f082b1030608ac13c808320be034470780bf0026001c149828f06fe0db445f91491ad60364709850f0a2a385c2748e15094218142f24331814637fc0f082b1030608ac13c808320be034470780bf00260c8c149837f066109e60688e0f0146004c00384870932125c70d8e1706460a4c048836d01b213a427386fc8457060c0688e0f0146004c00384070642102c1158e0904f20a341bf836d01b213a4273847d090e125c04886fd1c2d11f60518dff03c20ac405f910f2242052c96342798306) (ReplayFast.packedGroup 6 0x4e8c866840d0812143c0a18e111c1a04ec23b93910c26133a01fcdcd2a46382418a8e0505420c6470d86510626381c89391010faa20ac471882710b20c5c705809d1c060284709819103c6050c0b58e15070a04943cf83bf0d4600fc1b98633002e063c13541e380ee001cab6813a832337fca918e09062a381415083191c3619441898e07224e44043ea882720be0c5c705814f253a000401f41259b9a027470181251c0a0e14a918e090142384c03d8093052a001c8db8e1b0ca24f8c413882b2202216443f88e30faa054419f909d1c2a05843cf803f077e1a8c866801706e618cc707826d031f1fdc8134151800e024c0508e132a4638248db8e1b23ba0244707849d26ea10347084125aa4638240508e130126001c18a91b723b20a7a090c315051a0e546ff814f0242383c147864d000e102400e81251c3652249578435014221fc70987dd007e464c1548e18824b193400386691c32049405f8e12824b0284245912482430c5414683951bfe0e3c147837f0c9a01dc0038bf12cc20af470d8e1915ca5224aba8dcd23ba00540a782a91c26005c050934323a21f6c3ee8e0111c2225494786a1097a385431984670242383423484a50b3e1172090c4fd0845046624a8321278243f4326866d2352383a06ac64d08690346206849521fa10d432b8e050c9a0b842878871105a01dc00380d11c0e4734364857f01aa382418a82b3051e08bc16583c3078e045e0d68e0081ab01dc00395231196514c0f381eb03c6380c9e08dff1c2e3804047813b2afa08742f240d1881a125487e84350cae3814326831b2781033e00387db108e02448da83231c12386ca9182a721d502fe05d91b68147001c051831923b1028e7018dcd1c12052403d807f0146381405f8e0b01a20dfc06785ef0c0a45d41098e15000220643eb9144819f0dfc7018dcd0106045403f8487000e17ac2f480cf0a1e1e5c2bf84e527023804ab187fb1002201c4368847032247f41e18e07275a0b9c15191f081a337340a493a4819f121c00385eb0bd252dc70884911c1e19e429280d10e5102fe7018dcd0146381424380070106045405f85eb29d6033ca5b8e110922383c33c85252456034670a817926561f045ba40cf800e121c2f5850f029201ec03b9381121e417c3ec82a32bed02fe7018dcd0292045424380070c0a06fc9668e1502f2492433c86771c1e124428a89971c2250cc2a240a380f601fc04091ec81070c8c1928e05291e382a03bc007014637fc0688e0f019e380403b84870932125c248848b1c36385c7088e130b3a117481594b71c0618140df8e1506460c64192814d1c0a382470588ad291e373203bc0cf1c02028c6ff82b1017e001c0c78e1701aa01dc08c8e1b095e02440418e13271a47a405a8e031c1237340a4949c810701dc0c78e17044603540518dff056202fc0418e0303b60d32041c12100ee046470d818f1c2e088c06a80831c0a034470780a31bfe0ac40b482191b9a3824833812510fa21fc87087dd0996045c020412581a2383c0418e050232386c0c78e170432382409081691b9a34cc32682b101aa01dc1119067000e12bc04880cf1c020b842198e110016167410f845c8243046470d80831c0a063c70b82950242380c0b482191b9a0a64704412180ee063c70b822301aa034470780a31bfe0ac405f800f03b61c5411291128233063c70b8077044603540678e0101a2383c0518dff056202fc00781191c1247a47098121052a049470181db0e2a373405980470286444a092c121052a01dc0c78e170232382406a80831c0a0ac40688e0f0cae4ea405b84a717d60d549d18e110e5a21f445e82f524321c42090c077031e385c0688e0f0106381432b822301aa028c6ff82b10456076c1cc8e028233034470780831c0a195c0c78e1700ee088c06a80a31bfe0ac4aea822b03b6380c0b492c11b9a56fc709407781aa020c70280d11c1e028c6ff82b1023201dc0908e1b0cae58ec7058317063a382470395d527ea449c709882b10fe4ef4ab78e112046383203bc08f01aa020c702818f1c2e034470780a31bfe02fc03b80a12a46384c704866506320c4c0928e1b1c0e200432b8150824303540418e05014637fc15880bf04f1046606a80831c0a028c6ff82b1017e04640908e1b04f30c9470581e7235d048608c80cf1c02063c70b859d1c2215fc06a80831c0a034470780a31bfe0ac432b963b238a382c364831d1c0d046604780d5031e385c0518dff017e01dc05095231c26382433283190626049470d8e070ff6220c08c40d5810638140c78e1701a2383c0518dff000e143c28a8e1501aa0284a9182231c26382404786050cca0c6418985e51c36381c32b943d28fa046206ac0d11c1e028c6ff85151c2a143c0418e05031e385c15880d503b6380c0b484071b9a386c14e8e7a81ab028c6ff80831c0a0e240688e0f014637fc28a8e150a1e063c70b82b1017e035470d84072ca6443a06ac0831c0a034470782b10cae44c4896914f04f5020e0c78e1701a2383c0518dff0562001c041808f06360c8418a83231c0e382c7048e1b03ce548c3f988870232048470180d50a1e14542f286091c29035606a864d014637fc04183151c12548c15883211c16079c898912d01a210e4707412181060354141818f1c2e0c6c70383231c360ac418a8e092a46))) (q (ReplayFast.packedGroup 6 0x383c44292831c21167e254923e8a2f01dc003813b23f6384c0b485171c1e380c4428e110a26380c0ef81d91d4e385a28bc14302d2380c09b8e1703be144c8108e128a27144ca548e088a2714849ca81690142144c7078517028604dc70b848d02d2380c0a18213102a4e5446545179c06028403b8007027614b429c8e151c2e057c24690f08a2705a470188851c22145c7068029091614849ca80a100ee001c28995a51196386c40a888d0952084c25d814308ce04ec09c943b20361172290c1691c0601dc2fc85fb2be2385a289c0770a2e38340148015045e122c9ca80070a4244b48a784330a1e05041bf851323163812290c0a12261145e2459395014201dc00384090a2e05b409d850f0bad145e0b48e0309164e540508e150bf6057c878451380ee08cc267c0270029035621680d5225a40dc70484cf1c1a11a43268d3908bd133e03b847d805257d2234c48b2435035606a91f302d2380c0b68dff03b6122c05083052261035630681691c062214708848b28b6013c02680d51c12021c044801110fa44b41828735051e22f444890a70c9a56aa22fce0f17ce05a47018305091602843068bbd1086211c89680d502da37fc0ed87f081ab122c027944d009a021c706801108120354147445382d2380c24584a9095e384470b88850bf257b470c418f9c1e381418080a1090e022403b80072b9e386c25484af1c22385c206818f25fe1fc446591310ca643843ea912d1c3210cc8ae837f08be40d46e6418f80ee001c0ef81e91c0637fc0b4818f1b9a0b8443e887f21c21f74020845f02860a82227ce09046612ac70b84ad1c36121c149828f052a164c218c1e903d658ca1e3c305090e468c00b8014877b4f5c9b68e150956001c70484470a7237fc9c885210fae0ef4048833f0a2d0ef605083210646382c70d81e724bd02760ad9635013a0dfc03b8007077a382418a95e729120f1c70d8e1307c645342458489091a38547078e111c2e19e4292931287c70aa4b248e18878f02ec003848723690ef6160815b065200dc14a83bc87330f0c95c40379c0e38242278e0b086238242278e0b02b658d4101837f2a4600dc03b8007077a579c1428281073225dc4c583c71c0206940d7820d1032207442b884707c60f02227c2ff02b658d41bf952300ee0e546ff91212bee121c1bf80070faa1f643fc881b0246084c28785ef0b8e17ac70b440b850a38240ad8203006e102c2278e0b072a05dc4c5444f850a3824205827d05020a8c0ad9635040600dc181843105ba262c1738177088a4392205c27d05020a8c0ad95230816382c181843105ba0b9c8f7843ba406210a218c15b06fe548c03b83c3257221a43eb95f688170a8c0ad963506fe548c03b83951bfe447c423885b07820f8c70395f70faa1f643fc881b2206452ca518e0087c71934a91933d077f1a449e08e18877b3824151820306fe548c01b8077000e579c4a78399888a05da1a6d2931c2d0cfe70482a7067e1f6442c808702c21c8c1bf9030867f024c9eb8e0902c24f32176d63504250ba603b80070a1e14546ff839502810ac614c83012a4601dc00387d7229e0104265814327220a861bf8138853f548c148d5ed097e386439a874884f712cc14c83012a461934ad494491c2109e670c86671c35087e6ff81e7236501ee03d8e091c321d0425184b3000e087c9c680b51c06373413d8e0504f20a7c6ff82911c0e0a8415881df1c2e14a4b0542b186fe0c04151815b2a461bec6de82b11c1a0074a5c91830fb21f6c40d8859108e084c1de8333067616dc1f686f327c90ac611a807726f90a867048e031b9a381414f8dff0602056ca918077000e4a4c0a08e170a1e14b486481df10f2383a148c07b1c1212cc70c821f271a380c05a8dcd09461d0413d8e05053e37fc13c83010546056ca918077000e0a44150837f2526050470b856b2192077c8839589003a193470686490d6d0a8603d8e0906020a8c0ad95230df612cc6de91cb125a209c8a7881b10860ccc17682e927ca561410685b704250a7e1c48902852301dc00391890272385c1bf90c903be454213cc4a30e82087c259938d016a373413d8e051c120a8c03b80071c2a06041488e0704f2472c809837f295d0a4610f80b509461d046e6827b1c0a382415180870e5219343338e0f1a66124470886d926f109ee0438290843f38242518007043e385413d8090852319a43944279852e548c13c427baa460c9418f83231c16381c7028385052e472c13cd1010faa47ec6e6822582c2010210fc7410946134c7049523000e18143098e171c0643240ef821f1c0a0a5c0488325063e382c7038385226a4f82111cb8d1b99087e00390e88433542c70341918a26381a03dc007017d01e61ca957a8007027470180372a4638240508e1300f601e40498007007e46dc8ee91d902a2386c7078e1710fa193c87088e1031e064470a82a90f3e483c3518017000618cc13a8e0504660aac5f7916c8323027470180a11c26001c84e418f80ee001c2878511027605ac70a4125aa4638240508e13000e00dc01f812523b2385a092d64b1bfe548c70480a11c26001c01b803f23ba383c0a8887b10fe417c3ee9497000257aa01fcdcd013a380ca918e090142384c03d809300ee001c0478319062a0c4c70d8e051c0e19441509127105621fc01f8e0f26ea) (q (ReplayFast.packedGroup 6 0x24401f84411c1e12643e44003861e011c6e68007011e121c00187c91c1e477425584a51c26385c70887312b5249a40f281eb046238047058e0707ae3d8a001c0471b9a01dc003812502a2000c43e814321c2491c09c404f800e0c640278090817f4f5c702404f800e02fc70980471b9a12a470884ad1c1e46ac43f87dd10fa438489684af1c2e121c0508319009e38140b483e3007905a60238dcd00ee007409bce0d01ab08cc9be404f808e373400393b315ea47fc70540478732193409b804f008e3822027c211026e0e6432681f31c1e013c70d80d51c32001c245873705360c8c04884a908a63844448840d29fd04de06a8e19016638241528399009e386c2678e050cee19c406a8e190166382405a8e130e6e07cc707848b0c9a05a47018007026e37fc29095ed1122224c8968847087224942878c831c1504de2678e0501aa38640598e09016a384c0f98e0f09160e643268077026e57b4448912d08d211f470641378732013c70d84cf1c0a19c405a8e1301663824049808903e6383c09b80d51c3205a470180070bde17e470b851305fe0c0c7038e0b266253ac1c790030bd5144e0ed848b11961cdc8a344cf83e6383c06a8e19016a384c24580b31c12024c0448087073219340b48e0320320c042898598873307cc70780d51c3205a470183991c0a194c26780870112024c05980b52032382470985990602122c289c52128f24bfa14dce0503e6013c70d80d51c32001c14d85130122128c0c78e128a27035470c829b03e6383c329804f1c3605a4701831f064a381c705912720d22492267c1f31c1e035470c83991c0a194c09b80471c120a6c541404783e6383c0278e1b026e05a47018007017e0c642cf8e1301223844050848b095e103470b843503be17e443d912d1036224410984bb02864e5c01480468733013c70d832320e107ce0f9804f24fa386a1c3d6291bfd07ce06a8e19009e386c9228e0900ee193433c8e0506020a6c1c3804f1c36491470480d51c3219e4702829b060207cc05a8e130e6e175a027c13701aa3864027864d0ca2193c70293731c1d013e02782119c2604dcb0c404f809e383c06a8e19253e47ca027c04f011207ce09b9250809f035470c804f2a0a013c06a8e19000e02cc8da81f31c09013e00382111c0a013c70480b32369013e1088e05046605a470184cf1c2e144c70581dd009e384c2478398809f04dc05a804f028622b2289c13702d2380c1908ffb051a384cb1a848f0b25133e0b48e03000e126c0ef87b71c160c8404880b50733164c70942118422385cabd849b01aa38640b48e03000e562c70483172c01084606a8e190cc205a47018007042201fc0ee81d91c163804aba8b988423035470c86610422382439985d700ee0e1e421914f04ea08bc26742118cc2001c05991c32c02381c18b8e0b070a449c413886b1046220c059813700ee001c41283f71c020f0c0d6857f0b3a384424a95cd233904de74c829501aa386400395230a26384c05a8211093e024417e83871c36463c0a18517026e43ac4028e16870f05a470185131c2602d40038211093e02441928e0b03ba0c8c702831f1c0e08c417e829500ee463c0a18385232209cc4d88e01104e06bc4358399034908462898e13016a548c14a81691c0601dc0038e0f0bd20e1c3018e1b09460244191831f064a38147038e0b0462449c0ee9455104e124424b881b1c22385c10881af293e464470046039c1e144c70982ad153d0e1e2898e131c1e548c14a80d51c3217bc1c38143204a383420486031c3643ac43a93748c0717bc2f480b52a46001c251809105fa0c8c18f8e051c0e449c8a788432cd20cea2f4c0b501aa386400386530c9e381470d832322b50e1e70783871bfe144c70982950bd2125c4568e168bd305a470185e91c160c0c05a952301aa3864a29883f0bae43ac3968f1f1c3517a605a952301aa38640b48e03000e47dc70d8733060a12642eb8841107e220c46581df03b2385c7009029094252dc2bf93851c22473470343878bd20ab47058387022a0e745da45e982d2380c0ed85131c26548c14a80d51c3217a470291c70ca60e2481f960d222117a600380b5052a05a470183211ff6024470b84a3244a386a289c5130e1117962c98e1a8a27035470c8737052a05a47018077000e0c042898dff0a42166470785d710922254af689271c2e14e40a095ff0275175ea91833a8b330c0424586532bda2244896914f2499144e1809523052a035470c81691c06076c2898e0f0916494a289c1691c06076c18080d51c321cdca9182950a2638548cb8489091a5902289c1691c06076c18080d51c321cdca91919b0b32385a06ac0d51c36374c0b48e030a2637fc0a5906f206e38249ca85131bfe05a470181db23f6384c050848b119620542eb85191c2e143c06a8e1b110a3844254800726a217bc2f545d782d2380c2898dff23f6384c05090371c124e5424581db2a95117e24581db029a1454aa540d5a06e38249ca91fb1c2602840b48e030a2637fc0ed848f0e6a175c70780d51c2a1f3caad40d59c1e47ec70980d51c0a575422f45d7a3f6384c24790371c124e5405081691c06144c6ff81db029604dc70b85f921e6171a289c5132ba1171ea9182128a2f05a470181df1c2e48c4456815f1c29144e28b81691c06144c0ef8e170a72) (ReplayFast.packedGroup 6 0x384c0039119007e384c001803d1c0a0c040238dcd0532548c73d8e1b00f60c7c3298e07224e20ac880887f0faa10dc0028d36809f000c01e8e05008e088a01fc42d000600f470280471b9a0a6400395bf031e386c10c803d1c0a011c6e6800305320c0424595230f92194c70c864d2b7e386c216818f007e382c192804f00f249dc6ff407983d2385c39f9248809f00f470282310916011c6e6800306020a64a918077000e232c89890670faa453c287804104e6050c08d804e807f00f470282310916011c6e6800306020a64a918077000e00fc465913120ce1f548a7850f008209cc0a1838b009f04ec6ff403f8916011c6e68003007a381418082992a4601dc00381e71bfe00fc139882b22021f5469b8041000a050c09d850f250900fe01e83851c0900f600180471b9a013c17e83231c3600f470980a11c1e01e432682a3007d01e60238dcd0006013c1918e1b007a384c0508e0f253e3864194959301a2383400e82a3008e01e46e640a1809e023c83e80a080f31a7c3ed8847177900fe94f8e190652011c6e695930e6a00fc03c40cf877a385a01ec03d014338641198003008e3734027808f00ee033c95b937d1c1900f601e8e0f0cda409a01ec2af007a0284068c233006a19245f794fa807b013c1918e1b0642382c17e80032a46011c6e68e0d003a0abc08c8e1101a21f54151803c82330284a7d80471b9a383400e804f0646386c24c831b1c0e0c8470582fd0006027470182a32a46011c6e691a3086234fc1e240a1809e0c8c70d84990636023c0019523008e373432686630506046470881911c1a007420480a12585064614d8da32b65046670d8e0708921b243728a910143011c1518dcc809f000c0238dcd000e013c70991191c22046470782a3014104660278e13000e476a050c04f1c26001c05091d51c2d0286248804f1c26000ca9180471b9a028470c807b1c360c1408c87cd0c9a4f0208cc0471b9a01dc003843103d607a47058dff023204e43ea815182860102050c0032a46011c6e680070122128c70d87132b3d013e00195230652011c6e680070142386415387370122121c027844f1c1e4a7c70d8233095e12a41498e171c220dfc21881511bfe0e544608e0a82a314645fe82e100020842027c0471b9a38640018737054e12cca91832900ee001c0a88e0f0cf212ac21e8e1b0ea6385c549828504fe050402783c682a319340238dcd00061cdc1539523253e386c254871d1c2246ac43e884728560cf470382e7210902860018329008e3734a258e0f278219343348e1b2b260c1439a803f054601e6a9180471b9a1a7c00b8005003a23e4706887d0c9208cc423826905ce0cda01fc7350916548c3ea87dd21fa22542e540039c12000c70c8079007e381433693d6809f07a46ff403f808e373414e80a11c26382401f80471b9a001c0a88e07224e208c88091330faa013c0488319062e386c705848f21c5013e118804f1c1201e404784a5095a384470d87cb0591054602780a11c26382403c80031c32011c6e68007238607bca6784a50e5a3834708801d2341013e7048003009d028670480031c320ae400380031c3201e424f91b51c0a470c70382310e9e01ec70d803f06aa0d3c18b82e71c1602844119133059245f47088e0120a6386ca5591432ad5028602381e31b9901e60018e1901421d3c03c8e0505664c7a03cce0f0006386403c80a10e9e0644708829b1c1a102403d8e1b024a054214dc47709a106467078003014201ec70d84991c321d3c01f840d086a21dc0a89133052a0d541a7831305ce381c11882c882a31264427823103210286707803f0006386470980a10916054470891ab225a22441528e0705361cb425e94cf272d0a960a88e111c1e384c03c80070dae00fc0238dcd235621f487081e3853a449a0a8ce1302a2078a14dc31305ea0d4a0f1c079000e46d47028e0f007e078c70d829b1a92381a14dc48b008e373405083070d0907ce9f0914f287907be189835082a301e400391b51c0a384c70780031c32011c6e6874302a2386a0f1c0471b9a0546187829d008e37340508e7a824b011c2d440798006013c04781251c31013e15c8e18807f000c70c82b9007e381432680031c32013c70d86571c1e01e48138e1280f3000c70c8079062604963a68354817f17d4939869e80f302840018e19009e386c01f8e050cae383c32690531c2212541878e0704621b242208443279e2fac70b82e70dc20b242ea88351c2a510c0f7404f8e860c641aa403f8c9a4f5a001c0030c9a02fc00180070ca2194c70d8e0f0632485a001c0471b9a0aa40278e1b0d12011c6e6800702a201e47028681061e000c8e180911c0e00fc18b91271c1644043ea80410286078c6ff939103ce0e2cb2183c880f305440278e1b000e46d424381f31c1e0a6c70984a1212a385c8b680471b9a10c43e6807902490a6e0238dcd00ee08cc9be8e0d08d20074108c87f0fba1a7a0f9c487062a01dc00391dd0956129421e8e131c2e38440f98017002a0a2441b41f3808e373418a800723ba384c39880a10d3e46843ed87dd0fae383447088950d4a1a8449384bf097a1e6c3198e030bde17d423384231c2a13f42bd82bd02d637fc0f491a324be0c2c7058e07071e0f4c1fe415182a202fa0f2c23d051d05460278e1b008e3734003830f0006)))) (q (q (ReplayFast.packedGroup 6 0xfc7028299009e143c001809306fe01e470b8529031501e618080471b9a0a64001849700f2077c701938d0d3e132c0029285105501e60018093008e419c6e6403f9c12013c28780030126011c6e68077000e00fc09c83951c160c0c15180791c1e04643ea95f72be6385c24b843120cd046603c8e0f008e3734704800700ee00fc09c82a3072a382c18180030126046470c811b067e38548c48e17092e10c4465411b800e01dc09c804f0f2e143c0238dcd0c9a0a1404189532312385a08cc00700ee04e41c9804f0f2e143c08c864d0cc6020c3b785331c2d04660018087278101e60038077007e04e41c9804f0006022429a813e807f382402780030126021c0238dcd00ee04c403c8e0f0a5a14d429e85391c2a08f40c68e1705264e2c14a866d1c36005470c849b002e1ccc05f803e80f3013c09881430006024c04380471b9a01e43ea8233051a034614a804080f343f402781310a1e01e470b8003010e44ac041c49721fa10e203cc04f0a1e000c043804700ee14cc29d9293047a4e34149848b2c59013e0018093010e011c6e68077000e050409d837f028611140278e0f00f238240418e05072a382c18182a32bee1f643ed8859108e0f0419d823326fa3834957864d077d020e03c8e09009e383c03b8007028204ec0a18003012602240238dcd0532020c05080bd044201043ea85eb2095020e03c8e090602011c6e68299009e383c03b8007028204ec222800301261f2203cc04f1c1e01dc0038141027611140a1837f0006024c0238dcd00f2382c1ca8e05053a01043ea910104ee000c04480870cae585470d4079800602dc701804f1c1e01dc0038141027611140a1837f0126011c6e681dd00f23814041864d0cae194c70d8e190e860ae40688e0d2982463470887d729da45fa068c6490d71020e0018093008e373418680b71c06077495783c91c1a3864a6781f31c0d01e600180b71c0607740238dcd0176384c03b8007028204ec0a1809327ae1934ac18e112bbe22ac3eb9266809f000c044843e807f4e340c0401d8aa615646314003808e373403b8007000600fc70780791c26020c00e84ab095a385c70d81df03d2380c6ff8119009e034470a85f527cd013e041803f1c1e00742558e1703d2013c6ff4119810600fc707801d0956385c0f48dff008e373403b80070286058409d852d1c2900f63268446803b007401f960e803b00fc70780471b9a000c01e8e050532548c00381191c164e14703811b0c9a449c88087d5003a14b40c5c2251c2900760238dcd000600f4702829900f2384c003803f1c1e046470593851c0e046c326912722021f5400e8e0d010637fc0f48e170a62149404880352c6d046e01f84411c1d013e03c8e13009e00fc707803d1c0a000c0238dcd0a5a14e470a8e170bea0ac4448829e8233020c01f8e0f03ce07ac1c340838106381c03c8e13007e383c0018007023211049c28091087e382c18f8ab68233011c6e680032a4600f47028301007e383c2528e11053212ac70b93b5107e01e470984ad243a386a041c0791c26013c01f8e0f000600f47028301008e373414c9523290e193493e85e4803b007434f4079809e00fc7078003007a381418080471b9a0a64a918007093e01e4048831f1c0e020ca43864d204d020e03c803f1c1e127c0038091064a020a03cc03f1c1e127c92b8078822f076c701407980f2384470d803f1c1e127c003811901064e1470386c9007a3814118804f00060c040238dcd053201dc8938823105644cc441886f05961c441e1872d09a2119c228857f0316045a08cc003007a38141809523008e3734027803f1c1e127c14c82b48107382c24f800703ce07ac0ee8dff1c2e380c29c833480f300fc70790530c9a386c03c8e0b007e383c828804f0006548c01e8e050602143cb1d956d1bfd01e601f8e0f093e011c6e68003007a381414c8007270a381c829864d0322449c7069101003a1f5469b404f807e383c0278e130232046c70d84952c8d013e0418e17000600f470283012a46011c6e68299009e01e410f8e0b091e1fd470d411b800e00fc70781191c3612547089119090e000c01e8e050602548c0238dcd0532013c03c821f1c164e140e390508233020c70b8003007a38141809523008e373414c804f00f2087c3fa8e0a8107000c01e8e050602548c0238dcd0532013c03c821f1c16001c246849b0926384c70d8e11064a446203cc04f1bfe121c01f8e0f0006011c6e680072c86386c03c8e17091a124c7098e112232414c041871b232a380a03cd6431c36013c6ff807f007e383c0019523008e149403c8e13014640f49d34079808e373403f803f1c1e000c01e8e050912384413d9312809f00fc70780471b9a000c01e8e05053201dc003804f027204ec1bf85350a72385c246849b0926384c70d8e1122320c7c70391cb22021f5469b8017157e55cc813404f807e383c0238dcd000600f470282992a4601dc0038143088a050429c8e17091a126c2498e131c36384403d9119279a47dc18f87d51c1649d4703403f80ee001c01f807f009e01e4287813b088a050201fc03d1c0a00fc70980a100060c040238dcd0532548c3e440d182d604ea050c657014101e6068849100f23842068c03f1c26000c01e8e050602011c6e682992a4608ac19880a18ca601ec70d4079807e) (q (ReplayFast.packedGroup 6 0x38240238dcd0532001c70240018016011c0418003017a00f47088e030082383c0028dff1b9a00dc70280010faa1fe4880905120a6143c326961d121d00f60028dff008e1254249803c8003380c01b8e05000a37fc0238dcd0292020c00180bd1c12002c0208e0f012600e400090272042193428793c720be243a01bc0051bfe011c6e681490106382401b800b0082383c0018093010e08cca25938b1c32386c21d8078800f001c0054083801601fc0028dff0006024c0238dcd0176384c027c04f246500de00580411c1e01fc0028dff0006024c0448087008e37341bf80371c0a020c2478e1b013a02dc701814921da4064097409d80160dfc01b8e050106123470b84b30082383c03f80051bfe000c04980471b9a382405e82992c2643b42929390810700146ff8003008e3734709938d0176380c4818e08809f010470780471b9a12342478e171c3619e41de40378082383c00180471b9a001c02782ab050a00dc701938d091a033a01bc0471b9a102c01b40798006024c875404f8006021c0208e0f000e08cc00280471b9a0a3c33c8e1b091e590c9c6939102f22542020c0051bfe000c023848b0932125c709938d007b386c0518e16800f08cc0018087008e373414a828f000e38241538e19289619a48cf8e0e800f000c0438007017652247098e1b091619e4707403b84660a540238dcd00ee4df41518e0d02423822005c0471b9a01dc005803d1c0a00ec14a82a31c1208cc01fc0d50242383201dc0051bfe011c6e6814f000a37fc01d8117007601043ea90fd000a37fc0f48e17001600f4702803f009e0e3c03c8e0f00064e340028dff010e011c6e680770466035470684690812402c32684331c2a0a3c2879593080e386a03cc003271a00146ff81e91c2e078470080471b9a0ef495182bc809f000c9c6803b00821f6c42380051bfe0784700800b007a381401f8e09008e37347868e0721960abca158e18807b011c6e680051bfe053c0278e09024a002c0028dff0006021c0238dcd000e01e40f081e903b6380470b8e03271a01043ea87dd2202225401e8e0f2b7e386ca90837f0806472c2b0403d800600146ff81db1c064e340f48e1703c23804092800b0112011c6e68077254600f4706858b0e6e1cd413c85d2807b00d400a822f20aa09d429b803c8083000c04980470082373203cc125007700ec001404f800a37fc0018093008e373405b8e0303b647b201fc0051bfe000c05b8e0303b600ee049804721a23732005c0051bfe000c04980471b9a382c0f3803f1c1202dc7018149001638141c5803a801700fc704800b22d900fe00580471b9a013c14c803f04663812027c0030126011c6e680051bfe382c0f39131229e232c3ea804f1c0a0e2c265404f82d200146ff8e0b03ce011c6e680030126448a01fc003010e011c6e6829505320a34702400b9c16002c702837f000a37fc0f380030126232c8988815222a00fc0028dff03ce000c04980471b9a01dc0038e13271a02ec7018e09101229247009603229500fe0028dff03ce011c6e6837f007e4484704403f8006011c6e680051bfe0dfc05b93d71c060a149b8403b9196443c3ea80010075002e00282710739001600180471b9a001405b8e0302b6028400591010006001402780930112021c0238dcd007e0dfc3cb80791c0a020c14a834523960274703836901720c3c70d908b0ede585c29a8e0e817301e4702800b220200fc1bf8083052a472c7038003000a02740278797014202dc70180931196540c0ec94bc810701e470280471b9a0a7404140a1800658c4002409d80f238140059101007e0dfc8e58e071ec60012041c03f009e04c44a74079809e00fc098837f0016219c0018005016e380c0238dcd27ae0e54b1a82851c1601e41e183f70622386c1f1895080f3011c6e68003000a02dc701803f072a382c04e8880807f00fc03c8e04807f001c03b81390006001405b804f008e00fc00590fd0006001405b8e030176384c027850f0126011c6e6807709164e8c17084391c36384432686531c324fe4703830710f2077c1a64079a2da001201fc1810a5a383a005c003000a02dc701804f0126011c6e68077000e1f540058e0527ae1e4c01f8e150a4608f403c91712c5e034203cc003000a02ec70980b71c06013c01f8e150a52385c2fc800b1c0a205404980471b9a056c176403f8006011c6e68005001638143ea80b71c06024c03b815d231a04da005c7d5008e373414e8003000a02dc7018093008e37340ad8040800b013c0028e0f0a72385c2968e15008e3734704803f1c0a000c04982b1103222440058e13091a17d4148400b809e001470785391c2e14b470a8e09008e373400180b91c0605740ef85f70b8d0016704803f1c0a0c040238dcd0532013c28780790faa43f48808005014209d40058436800b020c70a804f0a1e01e43ea90fd05c2382401f8e050602011c6e6800301260a6473d8e1b2202021c03b80071b7a384c245925d1a6610cc70686590caa0014005840f04e60dfc9be82351c0e0e041c289051c1623aca908a411c2e505405f408380f21f5488090fd1c1200fc7028301008e373414c804f0a1e000c03b80070a52385c24b80830866028400580bd04e605ac1504079808e3734704803f1c0a0a64001809300ee001c03c8151027101e60238dcd1c12) (ReplayFast.packedGroup 6 0x26920a8c5b9082a508c0a8459f9722335a2ccc7670ed619fa2c9c481295a11fa2c5c06b0b0515862b08d290df22caa2b0c6f70dea2be22a2c6f715ad150622c92b48a7f0db48f1453d8df610ca29dc1ab035255f406b808d0a7311042a445378ee6373a250c4a1122502fe22280be8a672afc298c0150c5e50b2294c44114c914962e2827a8a430b04a5545178ed61da409a80d88a271a6c6234503a79e51fa268c71f2569133e2dd818909b6426c9b3427b831216c413d44a5957e1292265c2450957094c00a44a58f2e437c4f044a191324faa0c7c701031d127e3ba8777169d125e4f685bb2b85124e6d5855b1ac9121e3748cfa89072a1c5ae83b5131d11f66d28d511b5111e63738c9888bf139422f85a088e3457c2e08a58877b0ef4648445f89ca4d1c9528540859313ec45082c888a722841bc44518a524a949a3444f8dde52ca223c4dd0ba2146a222c0ed01fa005219ec6f5067910f62d68a9c8877125ca8b4437814a117a0a6c14d2ab910d6052955a88671e14b0244318b5e4fba207c48f214d043e319810e822318cc088440d892251ba103c2f7040d102e01395a0880f0b9c75b440582ca41aa1fec239269107d60fa90d687ef51d45c443e38eea500a1edc36d19590e9637483a487b31dc49ff432b89320caa1e9c00f24210f263748b0a878f0dac97c40aba0a24084240406f815601ba1e2c03121690f0e0ed814b04250f06017847b084d0efe3b294f2877b26341048a18876f03fc05f43af8d1a33ca1ccc5fd1096163a148c61d05221a2caf1815087170fccadd406987b201a45bb438790fe11a20c7c6f1031d0e063ba92ee86a308740e7434d81f20602120c2410f410d162b790a0867f16c40c488b6867b16e43b040e18eea038219dc3ef0de6242a19bc1f703510cd61af923486631e54341429385263fdc1ed432381ca34ba190c3211b721c1c6dd43218dfe1c046db431b8dd25842189d23d01f642da187c1df03ba24c2179c3ef00a616f480782f283230cb40c843078ee61dd466142fd8df254a217ac45928c213a4085803300565072176c6e30dba0c7c39442e993522f8c66042e58a0608ba170cdeb27b50b2e2a280c70a7d0b0e3c782c285930d741f28378857b067483a41e587420e8c19081e485270c8414942b583ee1012159c3611ab50ac6098813f157e44ea154c35f120d0a9e2fa95ca854b42dc07d91e085431bdc467884d272618fa14fc04f0ed24c1214dc03b0cfd0a66162923a852315340414287a5161b8a13fc93b199109ee85d893510be22c41db83cc84f3277c1f389fc84ef1dd49994275834a06ac0fc85a084e711ac770426992fa0ebc5da423d8022004c085423b820203bca62422f806610a2115c02f0851089637f8b7a844700c401681d281730b1405c421f819a005210cc4e3196d08461b0957283e703240d341ef8f260a1485e81310eda1dac09f8d2483c72a3c3458a8c839b193c28d41c78c5e013a0e1c17312650706009800f04d10136013804c83231a643798701281e1a3a0c7c4b90e7106363748d208317137c5584169a7e2368c817945882c304b41b495c482bb1c5c92d4151882a529a0a4c41d0a1505061b0931504ba04d400a413f8062009c0be413786c22f92070c5bb01c1038e2dd8a2481c3038497740df81be038407189f281bf292c06f8b80825f5324a704125811e1b7c232412182423ae40a78de28243056c0a58dda8237022c14741199b7e070a08bcdd91ba90346270877b2656142c2a584111229033e26f9440817f159c98440bd87de1be402985bd168502e6373908280ff0da403f40b783320f8417b81cc815f0b141af83f307ce0f2a051c765020a028628584110c8902762bd85068107136420a85b909e901fe97a81c1209a0a1a03dc1ff0bd501e616a86e280ef005431782db009f1164371404794b616ec2db8d548083281ca058d54807f11fc241803d815e01b201dc76b0ec60e7a01cc96f07e625da01bc47908e1002e052927880134e7c91c94d719f9001e390872909521b8a002c0671acd000e23d93d4800300146ff80092b5e00241bf803b1c0a45b4004837f0076381401b80051bfe011c6e6800b1c06052400080810006024c70480bd060a0bfc0038e1b1c0e383c03d8ff718721a2432686771c224abca2c95b6801300ec70280051bfe011c6e6800b1c0605240008003012601dc0048e09017a0c1417f83031c36381c705807b04764f3401e87d524163802004c03b1c0a011c6e680770012382c11982ab007d002600180bb1c2600ec7028037000a37fc0238dcd0016380c0a48001010201f40498311265e386c01c87d5001251da01ed3af174e4daa01dc00b000201dc18683071c16381c01d8e0103aa4eba01dc0051bfe000c01b80471b9a002c7018149012619ba01bc0471b9a1b1400080471b9a00ec7058303062238241f18e1a8017000400180b71c120c041818e051c1600ec0008003016e38241818e0b05fe381c1828e1b06023814040807d000a37fc0238dcd000e383c00587d5200a143c17485191c2a101c70b400b8006011c6e680051bfe024c172400780020c0c70582ff1c0e0c1470d83011c0a020403e80051bfe000c0498089008e373403b8679088e053c28795f7200a1f52000c0051bfe000c04980471b9a002c03f80070002013c9c640078106))) (q (q (ReplayFast.packedGroup 6 0x9c025808720e20134119828d0cca007c185817317de1924239830486170bfc15680270096021c838866304660a343ca842f0d42013217fc2ad004e012c04390710cc608cc1468795009a050c05a80930112021481b842f24123a940b2816d072604c45f786770c9211cc2f682ff0622102c1858e53060a396a205cea1060a3a6a188cf4d060a3d5a185c1b706163fb47da8fe5091a166a185c499060a166c7d643058e6a313217fcfa51e56391c7ce8f8f1d12123c32b41b5a06e0ab402681b51d9605b47cc41b5855a009c025808720e20134119828d0cca198c3ca814324120bfc173918100fa0dcc1b090b90cee0c140b2816d2afa3a547278f7d036a3c4a182ce2305d63b0a17fc01f055a009c02580b5012610bc026920905fe3bac7778eb31c463ba40b987351cce2dc488587e685ff0ab40268143085e4824752816502da3a547278fab1e8e06dc902401f855a009c025808720e20134119828d0cca198c1bf9037085e482400f872500fa0b9c185830505fe3a940b68fab06063e62182c311060a39447ea8f4b257a05cc74b43119f323ca472281730cd50c2e15680270096021c838804d04660a3433286630f2a02d40448085085e0c2c3548abf01010c2e119866085ff3bbc1828eca8103152c040420f8a9602240428369010319dc3b781270e85007e15680270096021c838804d04660a343328663003e083c03e8733010101f60138233055a0a34025808720e21e548c083610cee013485c8085202e01f43b78ffd07b9020681b82ad009a1d043a6816d0101083e0138233055a012c0439071009a0a3433286630f2a007c8c083610cee42e42058649028602d40498085206e10bc90481150d3e520c7fe807d0e66083c18583051e1238fc7bb8f231ee606cc903809a841f02040b990b681033e9417f8f8680fb0ab4013804b04660a3404390710f2a180c83c401f80fa009c156804b010e41c40268233051a1994326814306fe02d4217920905ce007c107808102460c447ab817317de39f432480c11e860e1c08e4311855a4824026842f004e012c05a8233051a0dfc1738123010e41c433187950c9a180c1bf8bef0c920c4495e81451c960e1e1c3880286230004748860d08d1048e7f28f511caa05cc95e8e9c8103020403e81430245083e00f8027055a012c0439071009a08cc146807d0c9a050c1bf820f0a2a1962107c305003e009c156804b010e41c40268233051a199417386630f2a0dfc81b842f2412083c18886030d890c461568027009608cc0439071009a0a3433286630f2a0e3c33b80b5011248240b98bef06fa1924354848508ba1b7438592d2841f0c141888e411e4a3e3c95e81731d01007e156804d05ce01f481b874f06220c143b0801f1d4a05b47c7401f855a009c025808720e20134119828d0cca198c3ca8143206e10bc9048ecf1d8e3ab470f817329062fbc73281271ff21aa400f81b70ae617bc10747618e9e009c156804b010e41c40268233051a199417386630f2a10bc2a586a1060a0c4403e82ad009a050c013804b016a40dc21792091d4a05947208f8d1e4a3a042fd801f036e083a3a7c027055a012c0439071009a08cc14686650cc61e5481b874f1da205940b6839302622fbc3e48fa48e9f009c156804b010e41c40268233051a1994173807d0cc61e54217920906061d843a787b702ca0e4c0988bef0f931dbc3548ff921ba313a3dbc2ad004e012c0439071009a08cc14686650cc61e5421786a08ec3050c0b681731d7a38a4735801f29351d3e77d8ea51f691d3681b87410e991cce15680270096021c8388233051a19340268143206e1ccc3a087490e9b3b1417f8ed08e93152c15680270096021c838866304660a343ca80b501120214217804d02ca0e4c0988bef0cee1dbc35487438bda3fe430c89f48e8340dc188830b060a3b047528f708e67020403e812386fe1454b2c81228e4b1c947cd830b1ee91c9617f83051efd196632c8122887707a428c965708751c8e0ed81e71e651c5e3898715086e3f142378e5a8e2b3ee42378e508e273d0c2378e3c8e23402433b81f283c3123c0f080c50bae443c0528f288e133f3ca778fbe8db351fc09346d79f961cd47cc46d58ee61dd46ac46c988121a8a362ce471e564af474446a5977631fc1d88a7a8d47126489746a18c0605ea34fc7950d0b0d841d0467d89ba319233dc1af293d19e67748eef1d663b5476580a503ba12fc109c81f042519de293876e8ceb2f0464e83b1150119be4ed89f707622872235c02704d6189499d427388d609cc712846f1de119ae95e8e848ccf07c411446658466538c330c31304d51226245848f09123f2225fc48f0e6a12fa32cc4992cb1195e0db859a8cab03349ed44d18c4e13441764653817e137c1e393d28ca32d341f68a0a85a718bc16986de8c9f0b5417d426fa02e09bc1cf461389d20362306d2c900b10f560fb83d51ba1133e2e884ce8c1317445c346058c5e1112281c503208d0a3602580870519180e012946c8bfb16f42dc8a208a8713942a145f9aaaa16ec2dc8a3e8beb2cac59b8c97166117a606f894d01ca25b22f2c4e109d2042a2ebc48f186917567f287331f39174e1ff8b7717f106d600f809905d6030c0da87e28b970d8485b876f0a0210a22e3c2ff226116a605d84d28aab143c5c88ce90aaa) (ReplayFast.packedGroup 6 0xdfc21b8515087610e4896889100fa12ec02b871280fb152c2f785eb1c7601649d84057897e12ec793846f1c5d00862a586d90f2a19340a1837f0126022404280211d6a3cf47a885150812126421d86a327723d3c3918f050bd6520c3e1820f058d00862a586d90f2a19340a1837f01260224042807d00ae17ac3e1820f010214540a6880310fe008438440818c9a3bd477186c903ba076476b90331d51015e2a5861900ae1444666407d86fe17bc2fb85eb00af3bcc7f385150043126488b400b804e08cc156828d009600042a5808720e2013433287490db202d40448085085e002c7a280210bde17dc2f58fcc80430ab4013804b016a002c7e7842f1e8a021c838804d04660a3433280010e923ba42a586d902860dfc0498089010a008424d84951f9a3f1c2f6859d22ea03147884021804e0ab4025808720e20134119828d0cca00043a480b500163ba42178f4503b6007c049807c8017009c156804b010e41c40268233051a19940008749241240dc00f80b5012610bc0058e231c6a394472281db0bf64d3c3e784be8017009c156804b010e41c40268233051a19940008749206e1e543318145003e10bc0058edf08de3acc77780210bf6175c0a18ecb1f22059423792551d0900860058027055a08cc146804d206e012c04390710f2a1994331814500422fbc35484730102077402b87351d963a947c5408180020ab4013804b010e41c40268233051a19943318795016a0224042842f1d660e4c04040578016009c156920904660a34026804b010e41c43ca86650cc6051405a81dd00ae3b7c7528fa880af11bc2428cb8804300042a58027055a08cc146804d206e012c04390710f2a19943318143016a0224042842f02ca1b6475985fb03be19e4776838f0cee17b2005c0010a96009c1568233051a013481b804b010e41c43ca86650cc6051400f814306fe024c217811500163d2c7948f3b091e1cd42378021097a469c0f0888f03ce3c0c3f08f3100ae0e3ca4181af0e2205ea005c0010a96009c156920904660a34026804b010e41c43ca86650cc6051400f814306fe024c21781db0bf606d404d87171f723a5c01080cb268252140628817102a3c543f088cb0016015c244867b1fb1026e15680270096024c00f80010bf6076c247807d91962054a424001803e0ab4013804b010e41c40268233051a199433180b5012640dc217920901360474091800102e6393c7cc8f471faa076c36b848f221a0b9c175807d1ef9000608e809b004e0ab49048233051a0134025801f02860dfc05a8093085e030471a8e510002076c9a795568183048c08e809b003e0ab4013804b010e41c40268233051a1994331879502860dfc049842f041a39dc7a580c1091e443c0f381e91e6206dc7a4420d8246047404d8027055a4824119828d009a40dc025808720e21e543328663028a007c0a1837f0126076c0da8e971d1a3a14247846f0042442417382eb00fa39fa0dac1db01821f7c887848f0e29048e08e809b055a009c025808720e20134119828d0cca198c1bf80b5206e10bc9048f971c9a3f2c7a281731d264af417382eb00fa3dea08ec2ad004e012c0439071009a08cc1468665241210bc04980b506fe1e54331801f028a026c08e86030286048c71b8e550002076c0da4123855a009c025808720e20134119828d0cca10bc04980b506fe1e54331801f028a026c08e860317de1aa40a181231cf23d440608499221e07a43918f4f036f0e3c33b81270df9048e156804d028608cc013828d06fe012c05a8093206e076c0918f9f1d0e06d624c955682470454156804d085e05ec0a18233004e0a341bf804b016a024c90481b50932048c17382eb00fa3e020dac1db222e232c2878815078617bc6bc8572828b08cc32485cb04d50476245809b003e009c156804b010e41c40268233051a1994326814306fe024c81b842f241206d410a81b708d210ec43d887d225a417c40d8847112204740b98e5b1c72370439a840f03b6083419c85c701790476344814306fe2fbc00086a908e603040a2811d1c7a079c39a893119f906de10a8233055a4824013828d009a10bc0258093003e026c0a1837f011202147248e3302e606da10ac233055a009c146804d085e012c049808720e2193400f809b09161994331879502860dfc044808500b208540b981b71cea030488781e703d23cbc7a0838f2906147c33b86fc836f122c0ed91171196443c2878519102a03040db8e8e842b122c08a814306fe1b6479f81db222e232c28c88151f8206de2f585ef07850166234827310ee18cc3f091e105ce01620dac027036a05cc7d28f2b1f26076c36441b582860dfc5f78633036a00047178e43070e05120dac48b04e63c9c74181db2aad026e00f8027055a012c0439071009a08cc14686650c9a02d481b842f241206d417f82151d5a387c7668ecf02e62fbc7328649036e3b2404d92c908d1085601382ad0096021c838804d04660a34332801f036a0bfc32680b524120c2c0b98bef0c66192410a8ef51c523b9c139c46f0042102423488730831085601382ad0096021c838804d04660a34332801f036a0c2c0b98bef0d52192417f86630f2a050c05a8093011210bc9048499060a3ad47138e69036e166c76b838f290619dc0938ff90ae617bc242821508ba09ca182c1b5055a)) (q (ReplayFast.packedGroup 6 0x309c21a828717621e1c2298c170cae07d204fc46b189e197c00d81df0602152c86e8afb0426027a180c3e727f6244c42f8335091a2f346648ad906be0fcc1c5959b218624c46628301198d12365da8c4d07e6430c37d877b08a60e2cacd83d1987a31242a08c4a866b4fec489885f19de2f54570835f07e60e2cacd90c3126233ac67683018df61704a5582d30ebe0b0400a83d100ca0404aec41df984230640ef82878a9615742a78de712f2306c109c21d01ee176c94a81d52a0e18620efcbb10f02309c3d987b127f6114c4898c17265210440ef41f5ab36430cadd8c250df6150461141df8cae0e1cacd806b283a3092061cbcd0aba25c200dc01b01c6195c2358307188e2ed46268c031886030c50440e381c61a6c51040c38dde0cd2010cbdb0b8e488200dc01b0042152c10685d702f22bea010c65707fe006c00f86bf03be3ecc01085d6808310245ea401b8cbe195c183801b0a96084c128869f041a175c073820101861e1c0208cdf265a33a2073c21d039e07d40bd40c3850e080204fcc3f12fa1574627401b83be195c1ff8307003612347d9401b852a06bc0ef865707fe0dcc35b864d097608342eb8e8b06fa050c15782bb05723d944ee8df31f1e0c049bf801b013e1c6478587ed0186039a25dc1df0cae0c1c246c2130bae09442b4869f091a01045ee8cdf2a5a33a2246cbb5050f1e0461f94c31889084e128838683bf195c33586bf003e18dc23581df015a43742678bdc83bf19ac35f801f0c6e11ac32b83ff060e19ec7d9869b0ae615e428a85ef02860a1c30386110c2a3edc7d78f3903be02942468213097518de32b83ff0c6e3ecc4fa840101ee05e231bc57901ee18da335c65f0cf21a8c335846b0cae0ffc3648fb28cf319ac23586570d1219e4364c2510d91133e6658c2919be133c66b46c9815a1a6c183869f21ba337c9758cd68d8b2f449758bce815b02b4510467988d6195c183867b188e1a6c28a86ef19fa337433c8cd48d4719ac128854b08d6195c32f83070cf6311c34d846f0a291a86128869f88de311a34dc5bb0b6232fa28ac8f112261454627467b9462289451186798ba224c2338c71d0e3e0242335c5d70ccb4d2c330c2571649197e1e18c468caf195c5da4179843a07540e7920903ea05e231bc573043a07540e792090c6d196612382572479195e1f98c028233014c08c463d969629d431dc3b512f918de0fa81768c6b00040bb460d8d2a33aa304c5571835180e46688e516f517ee20890588bef16c42de8cae8be316bc50f45eb81fe42da2ebcf17189d172e0a480148b8f27e42d88bd088d711ac60145c39412300c8778c4288f3122c23c459f810e40e22cdc6690cbe51922cac287091e32ca10ad32b0a0e138c019c21503a500be99585070a1a138c2138033005e08522aacdf7029e3be2019c033084d147e1d68b4a8a2b27443d0450f83f615221c3c387180513260828d86886b10d4614418b8ed2062a25fc7692b2112f634d868d151d02b6518854f144501ce0568072893310544c94495a5164b6a247c6f50dde32e2245c6e90dde33e2244ca0907de2b02237c6f70dde2b9a235c3e9141107663bf84d906be11ac0ec86350c760f8a235c77f09b239b43d0891311320aa431c946288d31a5c3d9841508a61d5c3ac8da128d5114e19e9570887755dc670443980d62e2c0e984490b29038e2d680e2886f23443ad863e886b308434b8c268833186c36f440f8dde42ca205c3f1164110265ed869717b90f0e6268697189d0e4e53a83bb12f90e3e3e18574870f0f9c56042878de21bd46774077883a01da02ed30503464bec22c83d7050e1b843fa84c900ba120219cc2d5283601e2191c30b07ae4c12188c4af230d0c2e22c804f0dc218ac9244305a5f650dc3b48459009e4e742d242ff99962bb46784077884e4c140d18076858f03ac65b428d882a30fa139c5550b3d0996a8992f505a2149a10acbc503a9083e0808be8841b313c5da83b3075a25f407b8b4a83d3031c09d41e79bba056c75d41e1829e052c6f241dd89b20e020edc6ef1b59076631b916e836f187446e41b58dd2280a0acc61d0d1618f2019c03302b105363b995d2828b0abca8841238836524208ec56b0f1e55fa062c5f12b1903060658501078902d61b69302813748a485b4093a66a1b2a040c7310e6e3e9203ed4fd1b6227c46dd40599b2218245c740578ad6410a00fc01f15d65364677401f99fa536434c8a948003009c11982ad00960a34043808920e2515c1198027055a0a3402683130001002e6448c930b8631f2000c01f206e0ab4013804b016a0224000808720e219c43348233051a1e54042842f009a4824132846b0822002c8bd80570f821f0c821872702e615ac5d382fb05aa51642f5928d25da12042d283a106b22d2c50487772a7a01646028c5118de318c63289c10de2137419f4059864603942294057855a2db2010c5690f8d007e0138233055a0a34025854b009a021c8388795000219c421786a100170e4c09886770fdd00061198027055a0a34025808720e21e54326804d028602d40498089010a40dc21792090cca198c00f81450002152c3a486d900160084245805700fa01647648eb10e6a10d4a4a888d1dca514c2f68ed3071e19da02cc46900b244b470f8e1d112217ec25f407d9c52016477340578916) (ReplayFast.packedGroup 6 0x1fe1e1807f053e537414f81b886cf1da429a91a4853f0a14344813117ca4aec59095fd0b32010c38d927f006205da0dcc2850f2a1a2414f407f87861f1414287950d1201fc14f94dc80ff01fc1b38b4a80ff0dcca6e83730f360e2c34483c30f2a0a148cc832707a20fc448b8c47188a31046258c3f03721724374818b18860f1c03f8a01141216dc89f407f988a31042e4807f27fa27bcad18c3c85531384154429f86c20a7c1cf83a3175a07ec8bc8b0e87170a143448c45071631021e8c2850f2a1a241cf8683073a1664256812d0e360244acc80452a610d9e1428795064e1a241b3434d843a0d321b3c257050d06e626e8795037217443b58366878715b4623438d8dee30c21c5c4d90b92154c3ca83670ed600ec1d183f1022a50821b3c77b0f2a469433f842d0df6146c454947486bf03cc00a43518f2a0a141938257042106e62e884dd073e0e8c1f8811503710a6e3ca831706320a6a193c36d064d0cd621694f88603066c30942a99ae6487a105c6f1041507363ce879f01ca13649ac88971ffe228c0e69474853f09441b48795050a0e8c1e98cb6850f5314558427b8252005210ac3db1add084e68d85bb14a9083649590b684032ed41d88a7483eb35745a541dfa73251c20edd0a906c6091c12b8251043e076c445823b0c5603cc07581d883b7087c96e41d986c6095c83b90a9037b032408541878bee17c451240c3a5e6030c5da8771013e0d8c6238a090786313437783b10bae06148548a75187e036c07d80eb048e09442dd922d0912243462088d3043e4d6c4458c48812b02546254185a13e175a061c09f25e60834854409f989e006e03e87710cae11ac9798c4700362ed41d88c031412311453a85b7013e310c061801f04a2248c08fc6f71581030e5048c03188a027c62185b708d61dc461f8afb03b2310406186f704a22b02061c7711246047c89f40ad91a6507a00dc7c50035028e3048978813f0fa429240838bb6150a03ec5d725e64d2c1b38bb5076232dc53a402f820a020a00fc3f31ffe217485785c1003e4d9a010c5c528cd006e00d8c4e803f060ca65401ba5e6197c00f801b0042027c2a585070a1a138c1d88a75048e4df2010c657003e1e0403e8c03005e006c3d0891310be4d9c0c18c4712621704a658021145e062466e40218ee21bbc2e1401f80fa300c017801b17aa2f6c37784090cae007c2a58021013f03fc2eb402193f21dc49958bd10b8e09ec2e286c527ee2f4a00fcbdb0dde1dec4fc80211cda16f400f407d988e0f0c5da801b005e300c62381050cae01f42a580838992141a03ec7810f42244c42f93670306313449886ef0b820f64a658585188500be23589ef00362ed43d88105188e01f41f380830a9614340178507042a00d410c806b2521020e62683f3020a1a5c1c593fb218624c4acd891312221bec4678fff0146020c04f8add19b202b466d4083837a17440418adf19c63394056d4ab0c5609449989156810742ac620407d80362ed462381050f6210d4041854b27f601f44898c1d119e027e27080a0810704142838219264901f632b93fb12223ffc49881bd0ba2307c8558c1a8037006c979401fab3656ec86186fb03e9006e183801b013e007c6658cf119fa2f7461486ef0f0e0fcc0418865282e0b0403e8a310b7652cc37d87010dfe33dca558cfa80fb332c377878707e6020c432915f030601f405690c1268e33a42e08b3a815b27d41a88400810724f43da87bb0f464d142dc86fb19ee33ec2a08cba80fb0fcc3c3915f282e060c160807d0b6616e46748cbb21820a7c66b8cfb09b24d1430f82a9126901f63779141124624a42e08fff113e4d1c2d1934519ae1da467d8083009e32ea00fc09f0036030c0568009086a53d43bd807d0d2e007cae4854b0a9e33543c990c10bb64a942a1401f815a53d4061801b013e10d43bd807d2af216ec34b8041003e0c1c0ec8cd50d420fcc4919141023f2174238407d80820fcc004830719de28a410985bb126a1eec9a286fb0e5e01f4491885d0a42505a056cc3f0036030c04f81db050e152c183854f0602080405695c903be3352056c3f30ef61bbc0568865127a1ed43dd87a3268a4c442dd86fb1456150451640ad87e60d7c2a7855d0ab21dec2bf915f282e060c05685bb1b5a52cc0c281872282215424d87010762176445d9115229e047c893838c815b02b48608a268403152c10081df179d0c062a5801b0876077c66742878a9630646f3854f1836077e2ed845e83b70c1c0ef877b27f6244c488885f1ffe084c0ed8bcd199228841f994170dde0e2c9a290d90582331466385fd0c56013c65541dba7f6244c42f877b08a6076c8af941703060b041438a2f197236b414f848a850f0fcc86186fb27f624447ff89130ef61bbc1c5934507b236b45158a2d0a824c42109c85f198633bc5ea8a2922be505c6d681830582165414f847883b72f6c0ed89f883bf308460c8c2713fe1bbc2dd83d88187197c61f82870a96006c2ae854f018657244d1821319a9030e00d82870a9e030c04f81df0cae311c3778301066a457c0c18afb0bae0d4607b8350866b1dec432893d0f464d143dd86fb07a10c0620a85b920b1030e2a582010186084c5e742878036195c6238c4d0ef6566c86195bb0df60f442298c3e83eb2f645eb85411795077e00d8c211832))))) (q (q (q (ReplayFast.packedGroup 6 0xab403f86890c4a10bc55844b598be1be456944a995fe168215ec36905790bce6a882f32a11012e0258c4c89230da46c7448d8dce1bcc5964477a98e354c2af89b288eb0734985442f855a01fc0258349072f31341b3c69118910d263128b6f26150cae7fc820485e717049bd42ad80960ab20b2c165077d0b8636f83f9000d04ae32581230ec61dac3b481e5018e04ec04581fb02550b266da86ed165d0ab653a869d18990a3e9bc8f1e80971f140254205888a116a0ebc15d0ea507363138b6e8397045c4db80188367314437c8ac48033395c6fa8ef700323c620d8ce571e3206cc7a9417fa7b22eac36f4147826a0792095c629051e00ea03dc12d07f60e7200ec01d18ea153c633404b80fe01ec12c804b29b903163cb812a809701fc03d82490f3601540bf825b1ff2111455f801502520364053854b0095029e0bd817d008a549a025c07f028e012c03d879b00aa0964124817f04b600540948255123a4f4c3bd888900fe1cb43b88689187a28246228c41018a1724325825508222b0437c847505e630c489f80a7096a0814460417f80fe01ec12c879b028e012c344930f0362072c4fa817e8397569c9e7942882ff01fc03d814700961e6c02a877b146601fc12c87710d1205fc5048c3f188a31245a58131039a31020d8c79b00fe051c025807b00aa1e6c2b981310a961dec03f868914661dc40bfca01187a282461f8b4b01ca0314325825508222b0437c8276818b189c3a892df18960fc49ab860080f7051c8738a74809701fc03d804b04b2537203dc04b028e01ec054c3bb14e901ee4a88695133d012e3cd807f00aa03140d8857306ce107c55f804b04920054094807b02fa05ec02282ad2a4e0efc06c407b8f3601fc06281b100960d9c20f8689049200540948259028e104402a80db0caa55440548045206e0ab41ce83f100f61d4c37d87f50b460b8203dc07f06ce107c0258249002a04a405482ad073a40dc0b780450f3601540d882592aa2195406d8255018a15cc0a38443082227d423b84c30b4e01ec21d8617210e2fb469d81cb0f3627d40bf41cb9e323f447ee8f691f423e0c7f6942f065505fe02c89c1230a0b2460540a98f3601fc02a8367083e06c43448abf00960964aa880c50ae609543238249002a04a40a389f502860dfc869817f0196072c0eb80a9057e1d4c1cb83dd09020b74254872b0a26178c5cd8f191dee3e847d887fd1f0502a605492d883af012c03f82550f3603140d8857306ce107c3448249002a04a40bf81cb028e110c869805504b2554432a872d24ca36240eb81f125b211dc2d3879b13ea15cc5cd8fd11cae3f747d08fb10922026446042fba30a323a170c6170f3627d459c8935113213ec61f40a98696199a025c07f06ce107c0a380c50f3606c44fa857300aa1a2432380a90252407c00a93db046a093411982e1217e012c2178821206e1d4c3f2804f2afa26ac50442e18f3615cc34481810b3e424c4e140a9957e129c054822981d6407a054c4a703621a241709551049a08a40bf848d009602a481b80010ea6021c042839d05f61f9416a840284531a242cf828f073a07c493f82291b124c041a49088894f05f4217817a86cf1e6c062807f036215cc344864b0ed61d8c1b3825504b64ba41938129050200040bf83a102fa072c0f88d8909090d9e0a3807f0d12192c3b1876b0ed20d9c974812903c90d9e0a380c500fe1a24937879b036215cc02a8261004e00c4344813f030204b42cf82292126362484441b18d12106c091864b019f18a422240c580fe03142b380ce818b01fc0a381310f36015434480c50a06192c20f81b10492150c36c41b1957e44e2062c07f028e1e5c3cd80550d1206c420f8abf06ce09245f2801505024c0c273854315fa47ac0ff8d89094e12bc69d86270189129e3448753069656641a384a70b25150e82990271a5a0d2c1a3859286cf01fc0d8841f157e051c89c41b182621e5c0a3807f0f361a24325926f0ed21dac0d88be507420a041558d2d15fa07fc6c48753095e34ea0d8c07f0d12192c3b582391a8e051e1b3807f08e6051c01a86250f2a1a242a19258828f0d9c3cd807f08e600d4312879500aa1a2420d857313ea2fd455f8289000219dc00a85e301962a143f780d70aa6089c0a38f531d3e3c640d88a088ab3022404682288aa701fc23980350f2a1a24312836717ea0a2400a8abf0f36106c2b98001019619dc3f7817c86cf01fc2398035157e18943ca868906cd150e5fa828922f50d9e5428b6f01aa0d9c1d14541a11e032a029c949134e014c4b145358a6a34f42ab89ae8a6b15742a789ba8a4b16e451d4521959a0f9c606451b87da03941c04515a11e2dba0e6c5c90399144e29392fb08b211e42c9407f80fe311a272c9c70ab226b203fc07f0d1a3122267c2d52b3909e613c83e907de2ae225ecfd7073912ee2de8d02895b35c46c1419789ca065a24dc4bd0c1a2a32121c2430dc112360bd817f004a40b223cc08517bd11c6270876e88d7341c49a445f82d60e8a0a3d049028e26da21dc3f907f602421d3c3a707f610d21d3c361074e3f5ca784435874610b61b0813b018e0df2204c7690a0e0fce083835e87a30e2c7fc8445083a14321e1c62d0ed20e2e2228506845711fc115848080ff01fc0dc43738ed219cc2a4429fa832141a0dcc51314e9) (q (ReplayFast.packedGroup 6 0x1f149b78177241209640614065843a075403293610ade109c28640d18f02006c3cd80d1003a0ec41d6842d0f42244c467831503720d94a6186ed0862096412f8a6a886310c455143659026096453c43158f0203441d8879b06ca1b3418a443184aa29ba216cf1700361e6c3b88c6718ea2d9453f84d901ee0df400f825104b20d646478611191a188c59e41b98f021e6c21694c30dd206e458e442da90231a218ac7b10036042418a82590b4d0d960688781003a10c219ecc53067a318a068cff30f360ec40688b6508da29fa068c3ad00363c5c3c085c30f361e8448980d1185629bc1b2841b06ce0ab21b2c79b0ee210b42a188f081a322c44678f1701f2006c06885e906ca1dc46ca858b1622184483f45e9a64e0d962088b7d03b60d941be40d19e2e03e400d80d0885b015421645c38f36170c6158a6f04aa0c522e1c7810863006c457879b037218da068cc41188e30f42e480d10862310a177c2ef25a9169e53f8a7914d629c41f394c28aaf1dc44ed8a7f076629aa2a8d0cb26624b522a0c541021514d637686e715a5037e2f480df1365132637694c2888f2b146378c6b01723012216c6e708131bac62f43b38dda54a21d7c5c314690e668f38c8c86cb1db41b243158c9a247214dc31505350dce3bb88b8869b15bc1a643718ec60dca1a1c785088d0a861f582a082b31bbc0ac42198ee21b520e2c5ab073102de2d9891a81430dc405b407d8a6a1542017c6ef126d007e00f879b005e094410c8279217201f2017c01f04a202840178109070d00be128802f003e1a0c1a140a1805e02840e290ab0c1d0286128802f003e1ecc00d821904f2028485583b304b21484a4088af11aa1d643c0889f09ee27541d743b3958a0f9c602421984a20d8c10c81c486870d0c1d983a792820fbc4ab434393ee0fbc55742b59c5a301a04ecc9118da4d6463d402f803e006c128802f04f202841a1809d05690d0e3ca8361050a42dc1cf83a301de35b215ac2b504b21482050cad107ce3042017c251003e02842a5860b005e1222050c36304a2028410cd077033232da050c25904a2007c00d80a10bb2086415ac9d1115d0a0e56283ef141908661b18795050a0e9a0e2c01f04a21222051ca0b07de2b0a050cad107de286204ec79b0a9602740178400813b028c1f48e2d0aae250200fc25104b2007c348842c803f0274309868d0f8a007c04e86110142199424b40a180362acc1ec401f813a184400d80ff076e1dec09e8ff300361dec3d08913119e1844236801f0b4e0864050401f80361dec3d08911038a177400f80d1182107166f085fc827b3fcc736409d813a1f14346409d813a04f42af8109056904f63cd809d16ea132204ec68d0d5a02740e2834305050276300868d08121ab400d879b07fe2e4404e82270bba13842bd8fb31eaa141c01c814b027a3be2300c46d0812137c3c985dd0cd611c43168600881310245c884c888131024264c6110cf510262a5855f06c61022082c5b318dd027608284c901391a36061868d0d231e541428327196d1a36061842d86c21e54142839f074607ec216868386c21e54142867d874604d465b40c38f36030a33dc01b07b119e607f8d8708b519ae444836586ca0fcc0a48b248ccf16ec50745d58cfa318a040c0810ba9197e5288b588c9b04241cb464798262d7231bc1090a4118a637f84328c2b48f40098cb686af0be41ab433f89ba174419f4613858e42a22f7c5ef0b6616ec52b45ef9a9e16dc52345c38b5628da292c5ef1a0a14922d2c5c30b4917de07295388b4f2fdc2db89fa87db2d641f68a168b4b34242de8a4a834306842d385a50eda41322d3c1a10b4d12ee64685b318d1084e10984bb148917be6828a468bb317dc50a455d8b2a276a272ca1707de2b3a24dd2b309c9044e089837c88db095c1238c08880f07fc0fd8546875f2ebc1f38aae872f11b42038aa2856b0ad41d989410b76260215ac9f70b762ee2109c5bb0b7228e2057c0af158907161b181c5056a41da057cc05015e31b20c2c3b114e1044668d82131a99006e00d8111072d006e00d879b009601f200dc55d0bde1574025879b00360d8c0888185075e18443b887c518921a345148ae119c20fbc2db9529124624d44728d8e875f094412f849a83a706646b381d307c2073c06c805f0c2a46e4a12418582220ebc67641118aba012c3cd81110bb2030a088c111030a11cc210855d049e1822204d53b0c5a10220c2c04b0f36006c088818525cd184618d8ae10dda33b2306cad307d62d72304cb250c030fcc1be45fd959a32646468c77181a458c8bb80ae8bef0fbc56645f18ef61eea088c55d022217be02585d984b208022e3c5c719f21bb457345c78dce556228dc5bb0a35170e2dd85b9147916561f78a6a8adb149c0cf85a68223012c3cd80c30f3e04420dcc59503b504462b68c4703720c6c025879b003604442ae90a901b612243e28771092e242c44d8c3f0b4354e4620456d8ada15722cac2510ce915b602582510401076e1d68b56837315740ed81b88507021c1418b0e83b7012c3cd81db0035157e3cd801a8abb012c9734553a98a19fa2a1cb550b6a2d32289c02303a9140e065810a898725940ea448d8c4a2fd2164c48d059110be27380c486cf138c98542ad868a23da14cc2c5053250e4367407f8c4a2ac2025c04b06ce) (ReplayFast.packedGroup 6 0x89c0208bf9010a463c06140418cca2dd4123825904ae10a403a8b2506fa08b409c810b019a032498286c1044e0b5c36480410d450b5e11380090d6e3d542c586a48273042c06680c9260a15d42be878f0bd20f4c0ff85490bce4194036848480eb175c3e085d70cca28cc12c8257048e089c03a959505ae04e4592801506fa03241c48bf9010a463c08b830706750e26174959504b2089c1ff8657060e3b6479a814b071104e612b86650bae01d416b9595048e1e3c592801506fa139c06483d303fe0b2a03ac2590ce6175c12b80750cca28cc12385750f1e04e4592801506fa17a427380c90196186c1e98279060e14e648688d3188e30f4146864287a72fe4046904d0a71090e3b9954283ff110493e9053011e090a09cc575044e3aac11683d30a5a0d8c1bd813903fe195c7158a088ba7101c1ee809e880f174c556840685af2c94116404184b2091c14a918f05760004043808505ae01045fc82dc8d932c942f44665848e095c304427383ce25ba061c11701850106139857b03ce010433246a387fe09cc2bd811700721a8a362c08b010a0d4a352c3ff044e00e479c898f0732325c4c546a38bc626dc7d846a19e4a1cdc799469d9dba052c79c469ba9024e846db46759b0a0e022d6cdbb17fe36ca256c4ad0015169616e800680fb01f433a42138426169464b85248a1f25142dd85ad128d07fe3b3876d03fe143a0f0c5e303c226dc72e8df91eb2493c78e46978cea1a5c9d089ce8d2f19d49d08d8d1b3e4fb46ac46959a86168a348c9d31abe156c6d2449389262762346cd5727d6362a33dca691b7236646d583ef0f0600821b8c3710bb519e64dd934d135d19d66c993eb1abd19ce33986f30de21bbc57946738ce62ca437c8d268ce71bd437b8af68cdf271c34589c8895b12b417d868b11d112b617d868b095919ae0058121137a26cc9a689ca8ccf1bcc37b8db28a333be47aa8fd32a3a3fac28c814b137119967b58f851df23c6c4188fb28ca32cdc6dd8c3b1b5630047108d648c9b092c12e8c088c6f22d46604623965236745fd8d571b5e388461b460b8ed21854945857d018910c61b08503045a10c2300c32524ed17f64cc85c5133517a631585db9636005222ec45d05d917564db8fea8b8737dc0ad855516c23d5225cccfd197612e467445a79346264c25c899a8b2b3d542c5c14b1df1157eada95968677267c4d18943133a0cec4ac4557a0a22e9437240c3818626921c4c9a3133e1c04227401997363bdc7b483890031113e4bc899d12e2268c2278942800f001c36f431f863e0b722a7d28b0dbd0fa61f48297053a37ba1f4cde905463d820f3c1e707120e1476c41e79d7e3d920f0c1e103cd0cfe1f4833e886b0d843ca84348127024ca40451f9b0217446cc408181023fbc7d187351fc513261628b08886f16ec2d68a52845b0df4018822c886319cc1d1433ba742234419d43b799a6331c2a68ce481c31bbc3ba83ef067610dc07041e38d32078a0a8c68b0c3a0542041c7970ad204c404143b38b6a16bc2de8a4e8763199c631406581f20192179ca5f0312362a0c2c5b10b5e28da0bcc77d0efe31e207bc7af05e5034647380b880372ed400d8c4a816f153c22940af98da00de26c80b68037034478b879b0ee24b9c1db83b3006e03dc00d83b1015e05e4535866f030a16ec718417981a24b9c78b83b7076600dc07b801b0a6a0ec4057801f02f20dbe2dd8a0882f31dc462694e5141252cc60140f788623c5c97382292151006e78b92e70862096401b83b301a20edc3c0801b0f361f141d8866f14fe29e45358595099100de21892e701a23c5c07b8259215a0dbc2b4821d03aa00dc0bc436f87661e6c78b92e70862096402a853501a242b41db878100360dba218c4310a3d02be53c801f015e2184223451f8a3e0ecc3088f1701a24b9c1db801b0aae1e0413c84970f362bec7364557a5ce147c1d986111e2e03441db878100361e6c1d886130cde29e453f85952985147e97380d11e2e03dc28f8569043a075401b90ad01cd147e9738f1700361e0406883b7076618443cd8afb0f4222bc25d89130c6e43fa1d9d2e704be0ecc218c7c50185044e94d811287673c5c06892e7076e1e0400d879b15660eca216c21b174d00de2b492950bb600dc544436f8762169a0edce6d0f561dc447894c3196106d602a87c6827b559c229865081a31e0400d879b01a204f40da836f25ce076c1d8842d150e1a943378a790dce16ec2a78e6d04be1652216c1b504b24b9a0edcf170ade03fc6d38506836b03443c0801b0f364b9c0ed81b518ee19d450a8c690a9e16ec1b78c9b0dce39b412885d8836b076c97380d10f02006c3cd836f085a30fc0da89130f42153c3528a0f158e31f400f85bb089a31e2216c01b0f3630fc0da89130f42153c12886a486df1f1409e4365960a17520edd2e7027a19e478b413d81a21e0400d81db07620d9409e8ff30f42244c12f82590aad04f624b801b04020944308848902790d960ed80d10f023c5c00d80ff213e10b412f836506de09e409e442d9e2e076c84f855e87670944457867486df1774991888886cb097c9b1841b2119076e068878100361e6c3b88ff3075a2d9453789eb0f42244c1d98aa306ca09540ed4365803622ba18ac36f05a206e61f0954703e5034678b80d1043a147c07b81d5039e))) (q (ReplayFast.packedGroup 6 0x44c05992011266463c3e284790a3102ce2118fc30aaa02ca089c46d0032126c11880230cb2095c05182bb0f3615e420090a901b61dec0258361037a08b41ee83f10f8a089c5198117074e044c09c8e6c84630d843cb867c8047028c12382570856126c32c86c10032012c396879b052a01d415b84010af20ae415f8b0f0046021c11842b98cb2028c00c849b048e01d49148361045a0e741d190870ec62efa15bc2b9056e1262118c2dd0461126e3328001055e006432c8257048e028c025879b093642a425781270f8a182a257c4230931126e12b8019048e126c093879b03fe4a2c062d0b7024e0314aa086070c15126e12b842b00020abc32c801900961e6c85b8499880215e47e185c30165124e1f890c288ef057436f444786c24c5c09b8131088e0a0407584e701b2184c5ca42319ed639647c28fa3013208c4175911a88e31d8c19341cb8bc6072a226c2810761111e12b813704fa4a2c09343b1972a47ac2d1437b81e6041c1b085308147091c00c80a305e70fcc85b40a381460bcc307435f992e43dc5e143198c62400a179c01904ae028c2a582f30f2e04dc109830b84fa0052179d0dd0145084e0758212818b0334062421382520c9c000817c8363091c12b815f86be42da051c6650145056e3188470814711b400c836102be028c142822d2bf5028e34f815f0032012c1b0815b2152559412380cd01920f7483a83f101464c1407181b10efa13941ec41b18f420dec73640a38146084c1ec415b8032012c13c815b01c60f620adc77b0032012c3d0891311ce06c40ad82f3088e16ec50b42f38032012c0d887a105e611da0adc019009606c43d084771226233c185852508b2091c31f861b02b50c2e00c804b0f420bce9a98912836309e40d841c38c3a19720afc61302bd062625782ec82bf00641b0815f0f2a0a14ae395fb003e2f945d681fb0c5619c42018687011e10fa0afc01904ae012c0c481c3089a1dec3d0815f1225070e0c480e304f206c400c418984f2006423481890362070c63785bb145d070e23b81c30b760ec46988c6a83870ec46988a168363012c1ec41898d8e19cc18584590eca1d8c18c815a82bf19cc44c88b102be06243798d571b160bcc0e1418996022c4c4f394a5031210440d8916082bf22c444c86ef0dee057c5838b19038745840e194a4861719cc363830b003111de50a85bb18d1111e2238c6c88d34c5c09b828123d62e549a3415f82be1bbc37b818916310c2e22c824702b6095c65b852702521d4497d938f0615113e3398a3311e1113622686ef0dee2af2226cabb0de630da21ecc8518d6262c21e8a16886f302c2d98c048853257c9f5895a80431dcc4b389c50dee008216ccbb705b1101e5bf8fc087ff125c27c89588197032c56a43ef99f61c1c67b43e7a0a64f3c97043d3a0ea0b7c0f9409f9322027c50e42df81160b7caa3438d9322327450e8ad5192a31fc04f83ef07190e266af85bb14c50df6653844d15a90dee48988f50bb23154272433b9946318420a95d2863f13cc27c40bb81764a1c68083528633004c99b42e98cce2cdc3778b2a85af0ba456a40b3932a12644ce40818432229c059808082bf1bbc37b89e880e301c401941538b2a054c0af8eba835b0b5c7ae407180e202140d642e987ce305216bc14b1dfd0066236801885971a2c62442939ac613246164277ab5a56e2056c90d04ee02b48b74273810e02243944175804605d40ea423f86320d4a05eccb515c602f4515422f8dde1bd469a41e7886e352c2d88a4c83b32ffc82c823f198d070e20881b1889200fa00cc6590031056e371831f0db9028e47a85d9014611a414141398dee4f2a097c8f5192e1392089c95b12c24d344ae40cb87de2872059c12f0936325c23b409f84123252040c667008e1a44358849280a718741214041844e0e640298e3a807305742a740259b4a17246bd401980321f0c2eb401984a2006200dc5b71a21006600c866503b2199400c804100ea0ffc00d8039231e0094a68893301660214085811304b20aec00080cd01021f045ba81e71791020604283ff0036089c9bc80812b2a1ea43c7869505d211e404f827281032dd4040865080730ffc00d80cb0f822dd409c8039036104e61ff8227170637cc0ad8f3481970ffc00d82270272045c01c81b104b2565439082570216423c065878f05d23cd47da83bd0dfe263a0d8cb75008e259c4bd897513ae37248b44041808201d6330837c8083199402080190afa096436385750f1e09e403a918f23f200940e180b30576140c117861b090a28cc0d887730a7106c61ff82270732188c6f086a11e7101d633282590082006409c83ff044e195c24b830700ea113c4d186ff134104e61bd822c8187091c1f9409f87fe195c34e84ad1db6052c79b401984a2006203ac07502b6052c6eb40759d5e053c6ef401980321f0433280190082095c03a8b2506fa042c06680c9260a08b412c822716ea030c2f1809f17f20214867918f022e26dc0d889408187010412b8b2504b2091c2f485d280831f042be401984ae01d4592837d0cca042c06680c9260a08b412c82470852089c14a8139008256540618bf907ba0a4c042904d219e101c8c782e9022e0062061d5950c2e095c08580cd03fe0e243c782ca8083091c12c82570cca10a403a8b2506fa08b409c810b0192) (q (ReplayFast.packedGroup 6 0xabc1f087a90db60b9401f406d8042006403a806d026e03ac0c3406d80320d8403a80c3003e00843c782b70502094412c82570216139c05e85148043007c010801906c246ec3c890b9216e03bc036402180ea0b1c00c807501360084040801e8137007c3c8836101e6041c07f830b1add02063c88575056e011e157952a80431f0c00fc0190136006412b82470042049c12c8631008e006412b824706c6008409390b7043e036c12c82510056007c1f9928b0462111c0de8135094a0aac15783e107ba4c1416086db21160fc41fd80811b121d4a040c1e70432032c17485f512521ed4486889f107a234c1788051016619ec0408696816706fc240402188da00640238251216e0d8c0a980470c260064059802b008e1f141288247216e0fcc4fa801f0196095c12c8363021608b41138577037a03341ee930507e2178c5bf8ef71ea60e640a5856300422732059c46d008e006485b825106c6054c0238019003e09641288257048e42dc01583f30c26032c17480db021606f4066930503ce100405940a385aa06e203ed3350449011e2368019008e01f412c811280fb0064023866504a2111c06240478cca01f4128801f048e096412b87c513ea48f410c8047071901f600c825104f20d8400f807d1a2e1c8419080a30f2e09bc3328293048e096418c81e71216234464e80090231028e00f807d0642094403a866504b2095c10c80a303ce18542b18d1704f231c408585e527e651842e0844906b60e242dd940114cd046634d85ac80fb00641b0825100fa111c3cb807506f60adc14082910ed2095c05ec7970216031c0ff407d8056094400f807501860964163821905d2036c13c82f503ce32a4485892311363ffc03e95cb036226fa059c2190cea24346af8d59098e3592043c9350f4501b63e188531add01065ca927f03a100f619283b0805711b4123825904ae006401581270c62021c1b1801904ae091c0158127008232dc0d183e10db645ca015c0870c2600f43e080870f8a096400f82510ac242a406d958f005500f63328019010e42a401e8cb701d60cda01ec03d0cca01b201ec665010e0964854801f0f86184c06d803c80db007c12c81ca8083021c85480db06c6094412b8259048e06e41e982c1008200641188127055e186c9458609026a4c541f8806d0f861f04a95854b060e02cc3398a33089e24a44868935113e234c05e87a30d1a09fc321406d810e00641b18041048e094485483d304ae049c3048259003e182c3e2806c816704bc2ec4041810e184c04380b32152091c12b836304a20f4c08c80190f86178c3c887c101b6563c12c8295045a06f415b82270742000415783f10cd6078425681210cde01041af8678823303cc7fc928b14860062059c25104b2007c332842305fe01b43e285e30ae627d4203406d8bf2032c0364087823200641b082f30f22021c332807508d20adc11e8281045a095c0599314810f0064179879104b204641b08087048e095c3188676830f09f462c4119830e006412c811902250ade00c8361045a0e8a08cc075023200640c3879706c2094422382570462042c1168281019a07fe98a91eb03fe1522149c7750526371a08cc18709be046412c8565053e109c6864119856e00642f58251003e231c85b80db288e096415c8118856f00640c3836100ea50b407981072515061e04382b70f821c84128825916f209e43e185e3030e2e6c2af8dcb06272bc41ad42b7803e021c12c8251118e09e42b183ef056d021e0438019048e0bcc18983378f220d8411683a3055e0e3ca9542f3803e313a16ec5a5011e1172043c25104b2007c03a80db288e03fc04387c10ac20ae63e2802a856f33c466b818719be1dcc2e8835a810f01d4083801901fe03cc945825104b20d841238ff90ede1e4435b82910b4a021c8008b0e852309f414085a4839732a464e8ca318c231fc64a829118e101b610c806d195106c663f93e918e1057e82b81518c864e6c30e8db6807b00f4654402b844e2f84065802a8233061c051cca9193a0df4651409f966a14dc595402b80562b52036cc9d067631c201ecc9d0802328c630815118e100ae50e8c61013e046200fc25104b2007a011c583005600f40368ba308fd007e05180230d5a007c00c8795050a46620a9d077019232da011c02300320d840a98247215241dc0648c5882a7054c01181130031054e00c81b101461e6c0a987c513e9054e05187c50046006485b80db0c22012c3bd87a11226054c29084bb21fd054e3bd87a11226226446794810139044e123851518b102ce29383b08047091c08990a907e6028c3e28257048e00643cd80230c16049a011c79b0146008c08987c52152196412b801900960d843bd8577136a1e84489815302be170c00080b307f607a498d859482bf42a4236889901b6089cab281bd074e3d5406693050732143c27c842882a71f148548361055e0aec05983fb03d211b41138117074e0ffc4ce41138cb2091c00c879b02260bcc062c46d04ae091c85b810b03fe0312089c257048e00640af80230cb2095c051801900960d843cd84010af21f1485b846d044e0bd40de822d0bc6044c113837f052a0abc15d839d03962eb40364139866e0e72089c1530ba902ce25e83dc8047199400c849b04621964025836101461e6c01190a9080215e4236822d0886) (ReplayFast.packedGroup 6 0x18cc129824503e103660258ff327f6244c46780d92902312a0cfc5dd11e103660258351098a0d1c03d80d909c24c1422c92fb00ba09d40cf84792482075a06cc04b1fe64fec48988b1119e09141298ff90996111455f812901b2142c0c184110c8a19043d7875b0c3a0bec2c88c84826704cc00a8281064d0aae3ca83612aca08b406695fb074219a433686632905077e3cb8361049608b40a0817fa18e0e8a03dc37b00f60e3412590b700620aac60481de813b1e6c4da804b27f6244c44c80db06c25594116838f12620fc41ce875102fe02721c7c0db0b824fcc30b837313810e3603d838ba16e00c400f437b841a01ea042c085025a21421b9d3eb2a7231ca15ac131027e278455f90c717c901ee03d8b68855718cc3cd807b0d75077e1b08795045a5594afd80cd0cc61dba0e4cf07245a0ad2083c1352bf503d62b481ee80f700643cd9365055e01ec5f2836b0f2e0c9c255407b80321e6c9b286330f36072403d8107043a4d8407480f5048a0052083c1070f8e1d2c0ef410780d6019407c9361042e041c1a382532826091415784cb1a5604a4976839c839301ec025863303921ab424782ab00ca0db686e93fb1226233c3228307851a30f2155c79b03921ab43e341db81f210b20e4c79b0c661adc3e282ab0096072486e817903b630f414681ec83931e6c155857302f2012c0ed82ab0c661e6c35b8347003205e403d804b05760c1c1b4864f03924c020edc7b30f5e076a183d0dd0f42244c3b98c3d07161bd42298307169d0aae03d86330f361adc12987c501f20aac1b2cff302f2012c4578c4a85571cfc16981f1884e35e203dc0190f364d941be879b0c661adc3e2807a83db1e8448a891318f62264a318c6c80f70abc03d417b82f2016417d861d06ca0dcc530407b803207b424b86330f361adc1a3838d21ba07c41b6876302f601ec32782d500c611da0bdc36d0ec61d9400c81ed21ba18cc3cd86b7071a125c0f8817900961e8448988990ae6132c094839d07e242945d692fb0556100c0bd80db06ca24c427b89c083e305e4025837a82f704b40bd81f107390e3600c817903da437402594b5187a0e2c22995668717437461e86f523ad07b61be81ec864b023c1929590840b0a1480a8aff06d608121c4c4e1078e11142e5437d850a1e541b6c32709950d8e24788891fe6475a0f6c79b0c661adc3e2836283533fe41c5813307360054222853f02ee15649df81ed25f606a2099cff9002a0db409480ed026614fa1bdc1d10dd2312a1b1cff302f2012c319879b0d6e22bc62582bb055e094c1b1873f092a11c496d4363848a132c222812902ee0e742cf927e86a33fcc44481790f42244c467835106af1bd461e4351a3ae4d6c1f64037992631bc01b8c7c867b05e400e87a11226233c16385b326b6323a163c913119e4d6c635429391b624d414941db803a076a05bc179009600743d08913067a0d4405b82c686a33454635433b9132213446787730c824cfc1ba84ef120d0ce650d8c7d0bee31ba19bd35b07da17bc8eb413da96a05e400e813d23ad0cbe009836b04fa35ba191c26d046a488a18cc23504d906260c486dc860f1ecc1838c04862331942d58c6683434c1c3b481a086171d7c00a42cd92163fd412140f581ea1b42048c6df0dba0b3404841a188b251cca1b819d03420c42183c3e511e10c161828d66852f0a5c5e1406985aa30cc96b83df0e8e01a2182c2db1a8105760ae86e080ef138403b908080bb116403c83390ed2017217ad45f255900be259802e85e72a041dd898885b309f45f240b78efe02da168cb1714ed0b1e6298c5b1a62317a072ca0b18a22d340728c52857312849fd42b7a6b63122156c62b1a490a9e49a88fd054e2c52155c08b063a11da072c0e524590a6633886de8527572c288865a852318cc16c427987660eba137c0190099096620d916484af003c2b64225a1460892128c0190aa106162d5818483a7004c0e9412b883604aa123c6ed053105160a286be84831bc419742318f2a166a065c0cb243d089677e82ac80bb017419183048447023c26842198dfa53a20f0cff303c205e45a58c030b020f94736420f8b0239b20ffd46309f652941bb8b8483b71e840ed891283cf1bcc3788ac2819f1dbc067850683a31e84489891111ce3ffc0e88e6c83c307842048ca483c31bc43738c5c83a31ec44a58a0509220fb20e5c91d07b106c63e286bc830f1da46874175801e040c019417385a245ea0a9c17302e900a6098817d005200520a5c1fd299504be16d8d2a8243048455586f916e5048637886f3154902c6aa680b102f5046622c947305da09cc2518592822703945544107a3ea0752038c24b041d017e02f9536805b0204019802d00e103ce1d18167216d03be3bf824081d714bc1d140cb803248ba062c5670a11030e315951a8123115c04840bd80325262059c0eb01f6005204dc60329010206111909880eb00b41ab406d80da294c2d78a3e80db16f42d88d188043097400fc24b0c11006600f802106c6006414295fb216e031c65b402180320084341801e8043007c00c83610f2a0a14afd839f03f6100c0478325004212fc1a8402186c257ec3ca8021073d00ae53385b71b5100860fd8434803f11b40368613003e01b4010878f06c6091c8548257043e1dbc061825104b200ac15b8541037a)))) (q (q (ReplayFast.packedGroup 6 0x24c42f883cd0796170437d81830b0a0b149a386df190d01c61b582d8805b137c2b381310f2e04fc065401d80e2007c31980c3003a00b43e2869e805b00b403880c30ef642e486e8019003e012c3d0891301de0334071836f00961e8448988cf0032007c3198ac50d1e25aca348c6b18da104431580ae81df29e42ae8dad13b502bea0e8207009d00763bd90b9003e012c00e87a11226244444c8fff114603bc3d786f7158a2b2c56393590b92136405780db09aa147410181150c6903be025801f092e033624491d6818717ac038cb6900e2007c02590dd018605e43d08913119e047c15b40c380e200b41428b4b003e012c86e93fb1226047c467864501862b040fa831f0541030e3bd804b21ba4fec4888fff0f2a318c4578c6d01861bec68994750be231942e083f108b212a205ac1a1021d02be02591630b920fc42ef80ee80e301c400f807a80e303343e2801f023e02bc0bc804b1fe61e84489801f00e224743b988630822067c7f980af02f200b400f804b0c664c9c07e826d115e08d40e38c4a815f033400f8071123a00b402587730f2a0a143568327233202bc05a83890a964fec489831b033d03365b4801f08de01c401680cd018231046268d31189103062b783d104fa0dac0098795016a08141e183892bf60c94096957d037e08d415d80c10302088414c80e9a0ee100a060c56f0182058c23f91290c3103367f9804b01d205e43d08913109a233c00f8071123a18fc066935b0eba036c1bc8b5881d33fcc00f8071123a00b402586330f2a0a1419383890d3e17748eb40e7878e1112038c01f0c66099c01680710f8a3fcc07c801f0096028c0bc87a11226233c08f80cda6b6191432f8c8f0822475c99385ab1909028e3ca82850d5a062c55883270c5a4ff2038c01f00e201ee319826680e3007c01684c5000703e42b7821d068a0d3484883d10a1a1da402280e703aa000c08782db0dc500b6016804b003e15141b6402d8c6600b42b7807101fe16342864071805a007c3cd80378c6600da02dcb4516b500de13380310ade0bd4282850d26721db42228233046a2bfc1df81b9025a10143e285050ed21d9401b86b722f20afa01bc325080500c610e80f90a260d32016c5eb003e1514016804b1fe600c40bc81f5006e22248eb403781f215143d0886308224c9c1074031803e012c319879504ce0aa4356828502d2062c193805b01fa33fa016c0310096007c01b80f91fe61e543cd863304ce0aa41428327010200b40848b412bfa18ac1f883d70722062c2ab8d23028900de48e83628063012c0bc8ff301461e8200fc01f006e03c40748071049642dc018836100321e5c6049565045a077cafd812708620dc4303819280e300dc074877b01e2007c85b807b00961e6c13787c50af210042e188af00e2268401b80e900964fec4898899020e03c485b803101b60d84ab281bd019a4c0498280e303920dcc9138c6e820f03a40788037049642dc018801900f6012c168877b0dea09bc08381270c3618fc46989190c1e4fea083c79b0af2100422985c3132902761468cb4803f00dc12590b70062302400f803701d21dec3cd824b216e00c41b0807b00960e2c085822d019a02740a083f116ea15f449885c112a90276113879b136a15dc45783bd1ea9007e01b824b216e00c460486c101d200dc12590b70062006400f810b019a0ab40ef809c81e30e2c01b40e9841a00da072c795157e0e7c1d0828904f502be3ca80ae81b3094c05bc285157e041c2654099894a026201bc03729b902c6058817c806f00dc5b440b58f2a15bc057c3c317ea0a241e8405b9fe64fec4898911119e3ffca408c7b192214f42a9403786fa00dc02d8569056a00dc02d8569014f10bc265405b806e1f145b4804b00b643749fd80a39226233c626805da742312202dc253006e091419540418a0a0594286403796d2016c01b84c5068e0174a09804105020c745904041848a094c078824500d6094c02080b50029017601b805b2146012c3bd8ab30f42244c4678c3d18921bd49ad405b96d200dc098879700f6012c02d805d098a0d1c051836922d605841d082811b120fc4691875281472814025803727a6125c098825317fe312c252803702624f4c025805d04a6029c05186fb015e05dc0008493164102be01b813101461bec93f8b2104e2012c624877b036e4fea053c65501322782051c2d313c200542738099880647ac046852880bb00dc9e98ab280b700dc9e9804b15661dec3d08913119e0d5c19b403796d205e403d804b01b2007402e8037014601ac02d93fb115e31ec0578c9080b70d1ca09806b08ce06bc00e829505ce1e6c32782cf008215cc7d18e591f6602641818333223a016a051c0d9003a01ec025879b0c6615cc21183071f8500de02e80d9003a05e402587a11226233c45880a300d600dc377833d058e4ca420893a10c7e1d6c05388af193d029e035941d099603a421c8c848147123c05b405d81b200740bc804b092e01749fd81d103da244c3d886e90c722d6c19d8c6c80bb0364025879b0c6603942b980a308b2017412282532732132c12b852708fe1a54920928c8147012c00e93fb122201ec2f18feb02f60da498080a32afa029a072c497027a1bd407240d986ca0364262834703b603e403d81f126c2504c10b82cf1b12075a0f8c0d901f2) (q (ReplayFast.packedGroup 6 0xdf420887c1004a006400e84872a5e1dcc01f402980a2006c040837d00520d1c0128633018a107455f8063005a091400a8ff901460a0400081a880c701a416a93010c9e07dc03183c102b900b6270802d0055014600d808106fa00a43e0802500320074a97877317c20144148890d124623ac7ff806f264e33dc08a83691b1e33ea037cbe10ee60a4448688d30135014600d808106fa00a43e08025003a0d1c05a932704a601bc028811480df0da416a83e10c9e55f403792ab02ed04563b98cd71462337c19f8c28816b18cc9b4945f0955020600d80b501021f1a062c11f0a1500b63b1802c816b006c012801d022a02d40628b0d023f138c26540c58e4218cc26680090d6e0c8425c8fe8816b18cc3e3857126562c343b4850d08ba109c2ac80430301006e00e95f90035028e09481390a7d026e2088150807f20440af402ba5f651cc027930508f207e4a86401b8036007401280a300322474319802b0136036c07e80b50ae21e441e88abf04fa0e7c1d1812d2afa032c83d8239046a14042019215024a00fa05ac6332a920ba4004810a81370074012801b0056028c00c891d0bba026c2b88d770a1a1a24208846f20b1026e48e87730c660ba4004890d11a64d6c651402b803218cc0158791055100ae05180c501b6006448e863305d20024015810a8127181408c402b8c66028c35b8009018a0f9c270857f08ce02d43b181330e420c840158fdb012609f42224093852a0dfc7b7809301361034a3e91ca818b4cac2b887c68147006405181150d5a062c062850b07fa2ac208ac7c701df15c4aca409f8a6e18cc077809e803718cc00e8039004a006448e877300c215c46bb95950d12045406d83cf00362434469935b003e2d9a00dc3b3003504562b88633021f006417a850c82171dcc48688d326b6007c5d4410780a633da062c0ed01fa028c3568286805301c42b380c5085e00a205ac0190c660aa2054c77302164f7459840a38ace07ba048c4e10d2902062b88067848a0f42012c025048a094c7fc8efd00c3007462740518dea3182012c633003a009401c86f70dde1ba400c8051173e3bf43e08b330146038a028c01d0dee2ba201cc6730f821582012c0250d1235dc00e803915d202043448d7700324c8407c90a300c22dfc033805081031a246bb8ce880cf03e43448d7721461dcc2d5890d09f2248c46988c3212e135c80e844900ce14342a581c480cf0064319841107fa4ab455882350dc60542030c01926421dcc319932709c20aa4054841107fa1e540278151119a234c7ff88e5027a2432028c6891aee337a01cc0250d1235dc00e8019264203e43b98633022a165c486892311a6135c3198019212e00743448d77022a165c8518b7f01f202040c18591191500ce6178b9711da365a012c1070032007431980250066043c0518b9f15a900ce01990a300320e5c05a87650eda138c0a28ad5173e1f0420880d520b2191457f88cd07e23ffc01c8b2306be2c7a01cc5ab101d00ce07c932b0ae22b52012c0f9020e428c00c8633004a178c019810f032a01443b484e301462e7c3e3809100ce0184097803881230754242821b0e8a0242051c0f9083a0c1419183f908ae11ec261405181f200642858efd02920ff43e3812f064611dc811847b0696028a019c01d020e009407c90a3003218cc1cb80b50eca1db42718145023e2e7c3e0841101aa038c019864515fe014446688d707e23ffc41e82f1026e1ef43c19430826f002c1af82fa823f00740838025016a138c3b68765003203e48518633026e143408f827d15fe117c75181ce828b1db43b48765050a403480a813f864a4b1209bcb7f0ed21d9420880d50c8a2bfc1df88cd07e204b47ff87bd08060c942b1411faa3e05d47fc40e389c61da420e92ad01aa0c8c11a8aff077e115c36f8bad0c0102d600c8397214603e4319850b1dfa052420883fd255a2dfc82c8645002608d44668fff01c64b9405a40e3855a1b7c37d83f6816b11f42d58c8a81470114577402d823e1dba012c0f9020e428c00c801d26564c9c27080b50ae2104420e82d7157e0094051810b026e005411a81c701c6191401688cd126a239409ecca701ee328a09bc1290601038e5ad8ba91692038a012c0f9265615c400e8107016a0b5c993841109c2119c85184ed00320a54319837f055202a41fe92ad0c8a1de43ca804f04fa233435b872106423dbc7ff88e51f12472c41187b9004a41642bf81af0b7e172407b8d7e82674bec22c8188823f18bc099410b8ee603349ee8ba8820f007485180190ee618cc0859321022a2dfc2cb824320b21d5c30e8411044a041c67b411581f20bd4993410b80320bd45cf41078eda577480a40f18ee644da077c0cd16b5006e13c81850035038e38383c8815335cc18c401f8ee60b3200ec01f003202a400e897c818f57ec0638d6e819b1bdc230402d919e0a845369468803f537400ec01d003e18cc01680af826e020e00c82a4805b2da4319801f003a00b40258773019a2474057808301ea038c3e2846f121a234c15b40af803e02ba066c01d0c66007c06680af823e02ba066c0710ad20874967804304d902be00e8633003e00b40258ab3015e07d41ec40c3aa7e0c42057c01f200e1ecc038813100964fec4898911119e217c7ff82b7050a2c848b58be51a3a0fc4843843706b2) (ReplayFast.packedGroup 6 0xac97d93050ed611e47eb903b074201dc852403f8d5e18ac558403b878e00a2019c6ef2a6500a69e2841d0206143200dc01926ca000e00187c300c1005e23584328007000c3e08060800f1ab4a9840038036000c2088007003207d44f78a0100d62e2ca38849d09a616a402f864f033a1192001c003002e00a461f802d808a1bbc3b9803a80530184014856b0c66005c016803f19ea339c30e85b3006611bc1214039989200e462040418e024f9201fc00318dd00a600b8061189a1bbc3c88029007e018c6718ccd09b21e241af835901e100fe37787730b6600ee48688d300b900e62d980368053000c00b8cc10052313201bc6ef0ee654ca014cc6b18c64e849ae88cc804b1364a6d81dc802f001c00186330f2a0a1419387c72b7a1abc265801717ea1da468e803b0bc204b48bc953080371f1c00d80250ad656f4a958029189205644668fff055e102c3d14029803200e4323402580361ecc00187c7000e00643198c4d004a00a4624861d0d16056446a88cf113e00dc63a829328c500de0ac88d5113e0064ab087b328c613ec1bb8b6280531e4401f803718d500963c88285064e132c00c8017072d006e00187c70052010401280330f8e00a4020801b188a1bbc3b985b3029a24a444f804709b23342023c5b309ea1534668401b99ce006400187c70052010402380250c660144016854b194218745b58cd50036014c245835906ba0dd461384cf269901463e380290082011c0288ca080a713643c483e280a3187466a854d00a5009602880450dde0092031c68b19c50146237805080a7518c44e88d30c81014600d80478b66339a020c791050a0c9c26586af2b2a152cade82850f221dcc31980410d8e02b4022c5b3188901063158bf4806715ac0534029800630fa00bc6af2b2a0a141b48b412bfa0fe40b6953129ce02ecab440098d0248541984007800e000c00c80090f22005c13f8029013a010401b89ee80531e4400c82852b2a1abc01480328083027434586ef0ee646c431b890d0fa601040c78caa806756f4aca854b0c6e00cc020c415187900ce3b98cab197a172412040178012001c00c848f002e00cc62689ef007231240ac88cd1ffe31142788c40807f4b2c5a740398ad6011c8b540338f22006414295950d5e00a650089ef06d257f422f816702da075417c9530802f00240018017236200963199059005a152c012401b8ee618cc486890b11a6226c67a947b005a152c00d4017ab2a152c8d88773015a30fa004c4cd0c66000c2118019003a0bfc25c8009050a00a400b916b13dd00a62b989f51f75005e3198003003a0bfc21184cd0972342c1178773001200a42a580ad1995002635b80091f79001e00e8003000e005a016c6892a56002200bc633005218cc01c8019002e09fc04e861d0d1646c40fa8242802f18cc01c801903ea005ca958d0b0059005e00c8689002d00a6266842303de565417f89f509723eea003c003000e0a141388633003a00e400c802904fe2f0c04e40298a9607d48d8802480372e8466440178ee646c49ee8ae3019a2d9a003c633003a00e40018007006615cc0148791007e01042b987911466006448e854b052a1dcc15f80172a060fc448688d30036009413f868b013900963b9890d11a602b4321861d1989006e0128644802f006c36280730ae61e441938a330c663d8c0d29179073a2bfc01d816b01961a5436f80170bc6110c23181d9095a157c7ec8e5f1fbe3db47ad8dfb28ba025c780403f807e0106021816d077e032a01fc2bf05360d4c044843f254100ce266842302860a541bf813100e22c845f2856b22d6421c1ea82ff09723b8c7b38f0f241a3de2014c0030ae61abc34480071466006448e8633003a00e482c80530139009604e827f0ee618cc2278086800f054c0018025057e1b1403a80070ae61e4401483690746117c0b381d4805345e41ce816702d60752012c633003a00e400180190d1200943d286af005209fc04e935b11a646c4019803786d20d7a019c773072e2432014c1f523624162012c63305fe342c9909058803709cc11f4007964245ac8bc400380361f1400d8003000e15bc0334007803a006c001837d0f8608bc00c863300ca0024a9780290ade5044286806d0bf5000e00d801d006e18cc001803f0f8615bc1e8827d004a03f455f80ed01b6006499082e900121adc11a823900a20afc022882102de1014020839d077e10441f886450bea233442e8063021600cc047808d000e07cc074403387e248ac21d86df03560c8423280331e4216247f040638f864c8422a809324560c8404f8f5d1cc206ec50e40518ade0f44001827d0c661f0c01f86b704720024038802506521b140288219250e0d4c11f8aff011e400428285ed064210447f894d50a3d01461948633001215bc049933906421044a6a8cfc807f15bc1e88071018100de00e801b006e1f0c0018019264218cc174856f001200fc0368106807f0bd499c40378f86006407a8036804b15bc286941127ee116c00187c3003218cc01283d10182002435b827d077e2bfc11a812d2afa0fc42fa803f057e20840288721064239847c482eb1f4d01463b482e101c500fe22d876d0ed20c5c8bc800720ed00963198024805b002405440258ade043a001c0030061006e00d8025005303b426540258036031404080290036))) (q (q (ReplayFast.packedGroup 6 0x16dc01e80250b5616d43198a7d09c20f1c02e8a76804b1e440018633004a00342d985b7000600f4028802914f101463c88633000600342b28a1300a2138401f81e506d601763aa826a807b00f453a400d808a01bc106800c803f007c0b380258d721ea200fc36102fe1a1200ec6ef00e900363e08c4d008a01bc0068b4b0c66000c3c8856b0f521ae43448131003e27bc1b4916b003a4c0c3368c4b07e2151c20786ff0b8224e43df401f8dde1e443d48689003e036c253401d8c5645ac33492da801b01a4022801d188a017c0368c3f189a558462086ef0f2213643c285c91696146c1d28a09189618ac006836905aa01e49808a4328120664275400d8ee61bbc5a585c90f0a27bc6019059186200948d681dd06b645041fa84170826029431084b701ba1c14006401d8006007462686ef00ea312200eca93003a1bbc02e406980de1e4400186330ae21ea43e080658d7201a403785710c661f0400187910f521ae41e18065008a004407c80fd04d61e441b58289078e0c541df813f073d00462b887c10f221ea435c83c300ca2c34286876d09c602c4096807300220a24a2f839f064a100c0b9926303b60d54a09407389c64df2037c7c1008a01bc85b825d049601cc02f8077043e0d843c8807b0bd2049c108861b0476050409a80c908624c6425291eb07c20b0462686ef0d3218fc03e8c4a80f7000c022864d03bd01de0018045216e092c1b087910aea00243d4864d055501d634c87012c1223fc14b873a80e701bc010c021008901be014805e80bb29ec53f8a8715064d5427840458c66017402280af0bd642e424b805d008a18cc037805d008a017c03a87c100060d3c31980730d1217ac85c83610f22084c04190b7078a0e7c1d180fb20921da404294d1299a0c941f4840328121b8c1db848917fd01d6319807300061f0435c406f86c21e44037407386c21e443d4806f810603ca036c699189901a626f83c7017d01962b884e101ce4caa031c361038235bc86390c50742022c09d405d8f82011402e805f188a000c1a78c4d06c21e4400186330d3230fc4be8ac10ab616cc0c88bc701c231246258a090c5642dc3b7804d0202478410a83a30a460fa202fc00314e901760228c45000629d48dd8227069e46ec1b087730c661a7c4be8489189a28245608699065a16dc104819120223cb45e3824318920b04118841918950116001807a808329fc5aa83b5130d00f64a083b513d500a631d8b4a803b18cc0f14013847a00260048d452a8a35ba004c3a1073e046c0f440078026003c5b7917b0ae9000e01487c5003a0064001800900521f04a9793210082305401e8ca706d20d1c1298c95000e328c022805c800f00643e08041182a0da499083472a5e094c3ca82852bfa2d0400380b703f64c6c0f480a11add017630f87071aa224d44738b7b05820f84a098183033a0ee42258c8a808b17042e28265191500f61b4803d260100a6001801900524d92020c3e516bd00a66268009005201040048003008a03645a082852bfa07ecaca8369003204ec02e81e9001e074c500404586d21e441af8c48808300644f7403d8332132a016c7b10d164d6c3808c9717862334467830d1ffe23f4ae587390e76173c86a4029801200640fa401b8112115c26085928013006c0168029001200f43e082950ee6122c62682cb0abe312462588f10f0601040c6835b1ce622cc47e830903d6435439d403d8f861f0400187732b2a152c2b2897d0916313461f8c4b0dfe4ddc2248c451252232401e835b0bfe1d640aa8380807b17042e292a71885002600d802d005200243e1803d008a30fa01ec7910aca137c2e6842f078900263e187c10c660a14aca86af0aca017c0618497007a065c296800880bf0a145a095fd07f214b4340828f27924bc4954822b0d8500e602f89808053006c3e1802d003600a401c87c10ee6018c509848b1736157c18940638f821e44001832f0ee618cc14295950d5e152c0c5806300ca122c4788923114a01a46408c7510760cd41a140698ee6122c478893500ce31043148c4a80cf23c44528c7d001632243c284dd1aea30c2032c0190b0217743aa826d00d602ac340828f2bc22c9a014c01b005200e202ec7910ed21db410a40398f82000c2ba9595007230fa014c01b000600fc03280630f8200b40148c4500ba0b2c5ff8c4a80bb1dcc63e8ca10f0a17242458ca50e0e0d6a014c02900b90196357803c80bb13843c88003065e18ccaca829f157e056a014c63300061f043c8832f005200fc27087a7007a1c8402882cb18961bfc0d68eff044e053c3aa90411bf900fe7eb814b012100ce37f8433126a233c7388b7d082200ca014c4e1192616d42db8c5f143600a43aa803305ca005455f819b0ebe0c040fe8090807b0a14afe95fb073a0efc01e859880674c9c2708755263900b600d87c100661f0c01f805d187e00b4626403f80361f040198791007d018e001897c80bf16cc4c3405d8aca137c217829f0a6500fe00182852b2a1abc31591a50cfe2dbc295852d0e3e0da41ce8bad161e132c1a9403380361f0c019801b0f8200fc01ccc4d00723112019c01b0f86006c01f87c10ee630fc02e8c4914263134622803318810176001801b007e1f043c887730c66011c0288c49187a1bd46268c4500a754cc6204051987a16d4622404789c2) (ReplayFast.packedGroup 6 0x49bc12d82bb04f605da002c035001600a4019800f0036437402593fb004630fc00284ff0072005c5ad891311ce012c3d683f128a2313459f8b5901722a8a00bc0350066008c014800f0016006c61f90dd000a13fc01c804b27f624447ff8c4d002e0114ae5401780962b3c64f959b00560fc4a288c0e800b012c9fd89111ffe244c4738179000a00e47368587072e124432f400580964fec489889902f239b41cb860d002e07fc32f84b3082256ec242824907e2001200dc0430061003e0198029006a012c005800f04b6092419594b521ba4fec4898899003604840f38338803752d40e5400f806600a401a804b0016008c0078c3f21ba011c62687af27f6244c45886f30b8e189c00d802505da2b2422484db0572163c01f85d10225011e86e93fb122624746d68a08801f15bc00740458b821d7c985404381f2106c25840418f862db201fc9e50ba2278a01ec071017e15a401e940d259e08749ed403d8086005201cc62708b2013c0c482232a2a37c201ac383001500a600587c326c900963138118801700940058b6c804b311401e8033004a00a41a480390096002c02a936515823124329877d1566125caf781d0805300f40058033004a1dec396804b0ee201547f98035158231046248a0927f61724af285b712261354462870d0e1e0bf401f4025804a00cc02085b3001600a49b293d3187d01060128033007a012c0148c4d03ea2b0462486f300810096019803d00961dc40058c4d1fe64d940fa8ac127f61bcc48988f10b66009461f40418ee20f6447882a6807f0c3c4b4403d8016313a014c00b00524d9201cc6b3007100d63ca86a7007a1e5423986a7091a00d4940403d850a123201dc003193900ae9fd891311ce217c01540258096002c01288890492096c07c8ff90a1634ac9858abf0c920ff4094830115620b740f0402b9ad21bfc2e0824680530a1412d92ba804b003c20d857b0492096c2228d7880471aac03f4017956a197a007c3672881002e622800b0f823132005c00b0f2200cc00785b3004630fa007c00b002e00cc01281f5001e127c53a8ac118921bcc34987010051003e0198017001600949e98c4103ea2b045a58c490de6003a012c6a900ae0092014d3df1605008e2b880230bba576c1a040258f221aa4a468deb01aa1232011c4e1053e2afc0674017988a002c01986b51aee008c08e87c1002e16cc08284972362240465e8ad9198a00942788cc7021224d40688c18802f1f04626800b00661ad46bb849f03ea1e443d4854b004604743e08c490e02014c2e386f324de2b6c56c8411002d0096313802b09d24c2a007c7772a65002e31e87c1001600cc0118025007a0424985800f026a139c04c89e0804b1f040058033004a1e4435a8798804b00a41fe818680171e44019800b0d5218943d4948d004637ac11b80d501d60852011c7910c4a0a141ed930a8017311431e8033044e1ad4a95824900161594020810d0c4e008c01d805900a1008e01980230f220da435a82490016010431387691f2a0b7ca958565092e04342a5891d044e009424f83bd007e011a012c6270ed2011401f81a72afa003c9c39407096617042a4844120da022402485930049002e01180330d6a54ac005857506d21ad43c880290ed2189c7ca873d083623bc091400b80661ad4a95857500460da401986b52a56152c48e879100521da43138f95001600fe0d1930a804700cc35a952b044e008c2b2810d007e00ec028803d00b314d41de405188ea1c841648e7d0e0e565a01fc0330d6a54ac0118565092e24743c8803f093e23c449a805108a2509c2e0803d077a354450b82091315014635a952b0aca152c01e83bd008f24a4478889f126a10f46a885c50bfa0824508403f80661ad4a9580230aca125c2a5891d044e1e4401f8451284e17042ff88c91252011623a8044807f00cc35a952b004615942a58249123a089c3c8803d008a00fc02040458e421dd413b8dc4807f125ca0385c10a7600fa020c64b006a049a01fc10d0a2e4c2a01ec6b5007309240e6937d24dd008e01986b52a56247401c80230ae900ee49f86f301bd008e35a80290c4e00ec39e841b0046048a01cc6b52a5615d435a952b0a9600a4313803b001717742f1872100160ef497180390eee016c6e54039a5a21e14971835b0dfe019c4c7400b8bc6089c005877700b2370a005d4070072002a01dc769007e1d442268d1c80531ad4a9580290c9500e6a0385c1041630f45cd841b0246138447794ca8067000c623402f883e2afa014c791084213f468f402582ae169a010c28b072a477a008c795018d000e03087c3000500361b08063216e092c00440038022000c022800d0c9a125a008c02100071f04008800d008a00bc00180c318ce16e424b8c5700d6324c31980250d3200a4648400380062a2a017c02f0f22000c319857100ca1ea2017c01100060102014c02f0be500463e0800d0b66004461f402580d64e64a0e40118006011400680250b6e18cc50490a301f20042012c00d0b6616dc2d585b500060094014803d0076011c0198039187d011e5a983b5130900ee53e8a7714f200e6270803a8067150c1da897e805300342d98003005229e45a783b5007100a60018483004a00342d585b50f221594014806d0c762d445a984e1078e2d34319804700662d6a014c003001a)) (q (ReplayFast.packedGroup 5 0x45bc1288386801b00640068a748017000400c8201189e29d43c3800b189200363808693000d002e3c68d7c800f006453a832d0de60b9c0008269000e23f447d88391ffe1eec1f88657215a12241774009800200641008382800f1bcc5814005846a09b400c94cc800715c477e87650f5100060028003000200cc31282b2800b0004019800300324c3412780170565000e0008003003608a4019400380020d84001801b002200cc14480050032002a002c6250f2a35f43e1800726fa5232001c001000642e46b0800480070004001825f0012006c06d800d001e012c3bd94b521ba004c3d0891311321682009d4b5050606cc1ec400d8002000c00d824f07e500260018001049e006c12f800904c6003400780b30096036c1b08019045a10042bc804d27f6244c44c80130f8a0d3c35e80150aaa253a009c227022e125c4c095391305003e0048c4e801b006407f8259025606c42bd400b8726313a004c0030002006c00c879100120d84114801280131e441b080190bd642dc12780088007002c006801b01b6003c3e28003022232740258c77245a31a200dd0b70001003e000800b000a00640018a9b216e036c07f803b142a31dc0078c68802b3e8c1518df6801f16ec916400d80020d84484800480171f0400080050f22006400f90b6800b0064001800505e63272002c0190f220032000c00b0082002c5b68033001e1e540128005000252346be82610ae21094312806b02e2522c06b8d24801f00cc000801b0369000600580010f822db2000c005006609340198015000a008c0058033002a1e540008d7d16d900060078033002a00940028573291a098421285730f2a5234354848d00020a2c1308625005e3494a4580e50cee412406b80d300424c041f0817705ee1564055872714b9003e0028033001e009200ac0150f8d006e002800b006600943c8826100350056002800b006600943c88261157e0052007c00f0f8e11145864025801618f200bc769002d008e3128261157e176a00dcabf049a005600a8129064e35141d040178f2e2afc0a38014801f09847fc400b800a09540194005801600a400285690562002c002802901ea15a4217803c800b00d45b4800b0f8a001400781e70969003e0198035000a092412d800b0052003c00d90dd00964fec489891111ce3ffc00b8527004605e461f8025057a0e5c73685b918b603dc62e40258492096c2938627061606242ce930b157e459a00bd0dd27f6244c3b8897303ea23c2002c0330046003c00280170072171a00bc005006a002c0148033001e006c86e804b27f6244c44c8c3f0f5e08742e38b0509ea13dc20880db0492) (ReplayFast.packedGroup 4 0x18001189e4b9c0028c4e80071f040014005803200041004003800231340028b4b0012001c5da83ab075225f43e18c450016311c1618c41001a28044f781f507d60ddc001802d187e31249af86fb0dfe0252006c6ef001200045da83ab12fa1f0c62283a914ea1e1c3bb85c9001a30fc2d9854d09b20d6c8a08b47227a146c38187050da500363e18c45000603bc5048c490b6e00da005cb4b0012001c0008bb5075625f43e18c45075229d43c38777023a31042e4800b18921c042788935001a095456081f52a520d6c50485b3000630fa006c6f304aa2b02005cb4b001200045da83a914ea0eac4be811d1882001c3e18c450f0e1ddc077959504aa30fc2a58ac103ea16cc37982e2801300045da83ad189d001e3448b4b00022ed41d48a750d6a1abc6238c49000e23349d040078e021e1c7ff88d90f460e140e1400580022ed400c8c4d0012002c1a7801914ea0004623801d18921a643c38ac1000e1bfc625862b0df60cb436f9331046a02f400290870cae009c7af829d1bd9002e000801914ea09a4125825d24790026626800904be2b02004c009188a000400c8201189e29d413482e70de6002c2a585710ad630fc62085b309b21e2c0068c490f1a1aa4a468411091a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45424 : (runProg 6 (evenMask 217) (s45424,get4 s45424 0) p45424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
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
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h82 h94 h96 h97 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u3 := (R (R (R (R Z4421 u32 32) u36 36) u96 96) u100 100)
  have u67 := (R (R (R (R Z4422 u32 32) u36 36) u96 96) u100 100)
  have u5 := (R (R (R (R Z4423 u32 32) u36 36) u96 96) u100 100)
  have u69 := (R (R (R (R Z4424 u32 32) u36 36) u96 96) u100 100)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s45424 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3428,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z754,Z4969,Z754,Z754⟩,⟨(R (R Z1602 u96 96) u127 127),Z5506,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2478 u64 64),Z6885,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z3661,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z948,(R (R Z5121 u32 32) u96 96),Z948,Z948⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5625 u32 32) u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2662,Z7119,Z2662,Z2662⟩⟩,⟨⟨Z483,Z3829,Z483,Z483⟩,⟨(R u7 Z1135 7),Z5271,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,Z5710,Z2171,Z2171⟩,⟨(R u63 Z2830 63),Z7298,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4828 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1343 28),Z5379,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2296,Z5814,Z2296,Z2296⟩,⟨(R u57 Z3022 57),Z7681,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z802,(R (R Z4992 u36 36) u100 100),Z802,Z802⟩,⟨Z1758,(R (R Z5526 u36 36) u100 100),Z1758,Z1758⟩,⟨(R u57 Z2516 57),Z6909,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3715,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z980,Z5190,Z980,Z980⟩,⟨(R u71 Z2012 71),(R (R Z5644 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2689 u36 36),Z7169,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R Z517 u3 3),Z3868,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u71 Z1172 71),Z5294,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2217,Z5735,Z2217,Z2217⟩,⟨(R Z2872 u127 127),Z7397,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z641,(R (R Z4845 u36 36) u100 100),Z641,Z641⟩,⟨(R Z1390 u92 92),Z5405,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5843,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R Z3092 u64 64),Z7727,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z3546,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨(R u65 Z854 65),Z5013,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R (R Z5589 u32 32) u36 36) u96 96) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,⟨(R Z2584 u18 18),Z6983,(R Z2584 u18 18),(R Z2584 u18 18)⟩⟩,⟨⟨(R u1 Z389 1),Z3758,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1023,(R (R (R (R Z5235 u32 32) u36 36) u96 96) u100 100),Z1023,Z1023⟩,⟨Z2058,(R (R Z5665 u36 36) u100 100),Z2058,Z2058⟩,⟨Z2719,Z7227,Z2719,Z2719⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4738 u32 32) u96 96),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1212,Z5330,Z1212,Z1212⟩,⟨Z2237,Z5759,Z2237,Z2237⟩,⟨Z2910,Z7465,Z2910,Z2910⟩⟩,⟨⟨Z677,Z4876,Z677,Z677⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5437 u32 32) u96 96),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2401,Z6085,Z2401,Z2401⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7812,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩⟩,⟨⟨⟨Z288,Z3594,Z288,Z288⟩,⟨(R u82 Z909 82),Z5047,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1921 u69 69),(R (R Z5606 u32 32) u96 96),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2642,Z7036,Z2642,Z2642⟩⟩,⟨⟨Z453,Z3799,Z453,Z453⟩,⟨(R Z1073 u69 69),(R (R Z5252 u36 36) u100 100),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u121 Z2115 121),(R (R Z5687 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7266,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u28 Z566 28),Z4777,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 Z1265 121),(R (R Z5353 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2267 u36 36),Z5783,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7584,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z716 7),Z4927,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5456,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2440,Z6789,Z2440,Z2440⟩,⟨Z3373,Z7842,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z771,(R (R (R (R Z4979 u32 32) u36 36) u96 96) u100 100),Z771,Z771⟩,⟨(R u1 Z1663 1),(R (R Z5513 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,Z6890,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z322 71),Z3675,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z958,(R (R Z5125 u32 32) u96 96),Z958,Z958⟩,⟨(R u7 Z1981 7),(R (R Z5629 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2666,Z7124,Z2666,Z2666⟩⟩,⟨⟨Z487,Z3837,Z487,Z487⟩,⟨(R u7 Z1143 7),Z5275,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2186 u122 122),Z5714,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u63 Z2839 63),Z7332,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z609,(R (R Z4832 u32 32) u96 96),Z609,Z609⟩,⟨(R u28 Z1349 28),Z5386,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2304,Z5821,Z2304,Z2304⟩,⟨(R u57 Z3032 57),Z7687,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z808 u96 96),(R (R Z4996 u36 36) u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z5530 u36 36) u100 100),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u121 Z2542 121),Z6916,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3722,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z990 28),Z5199,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2019 71),(R (R Z5650 u32 32) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2694,Z7183,Z2694,Z2694⟩⟩,⟨⟨Z522,Z3876,Z522,Z522⟩,⟨Z1182,Z5300,Z1182,Z1182⟩,⟨Z2222,Z5741,Z2222,Z2222⟩,⟨(R Z2876 u127 127),Z7437,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z649 u69 69),Z4859,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u28 Z1396 28),Z5410,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2347 u125 125),Z5848,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7769,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3551,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u82 Z894 82),Z5017,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨Z1871,(R (R (R (R Z5593 u32 32) u36 36) u96 96) u100 100),Z1871,Z1871⟩,⟨(R u82 Z2602 82),Z7012,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨(R u65 Z418 65),Z3762,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1046 u5 5),(R (R Z5239 u32 32) u96 96),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2072,(R (R Z5669 u36 36) u100 100),Z2072,Z2072⟩,⟨Z2735,Z7240,Z2735,Z2735⟩⟩,⟨⟨Z551,Z4745,Z551,Z551⟩,⟨Z1224,Z5338,Z1224,Z1224⟩,⟨Z2241,Z5765,Z2241,Z2241⟩,⟨Z2914,Z7471,Z2914,Z2914⟩⟩,⟨⟨Z683,Z4884,Z683,Z683⟩,⟨Z1464,(R (R Z5441 u32 32) u96 96),Z1464,Z1464⟩,⟨(R u63 Z2407 63),Z6585,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3318,Z7822,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z292,Z3609,Z292,Z292⟩,⟨(R u82 Z913 82),Z5054,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1925,(R (R Z5611 u32 32) u96 96),Z1925,Z1925⟩,⟨Z2646,Z7048,Z2646,Z2646⟩⟩,⟨⟨Z467,Z3805,Z467,Z467⟩,⟨Z1078,(R (R Z5256 u36 36) u100 100),Z1078,Z1078⟩,⟨(R u121 Z2128 121),(R (R Z5691 u36 36) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z2777 62),Z7273,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z577,(R (R Z4786 u32 32) u96 96),Z577,Z577⟩,⟨(R u121 Z1274 121),(R (R Z5359 u36 36) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2275,Z5791,Z2275,Z2275⟩,⟨(R u121 Z2961 121),Z7627,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4934,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1510 62),Z5466,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2451 u127 127),Z6814,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3382,Z7848,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z782 u32 32),(R (R Z4983 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1712,(R (R Z5517 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u128 Z2497 128),Z6895,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3691,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z967 u67 67),(R (R Z5134 u36 36) u100 100),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u7 Z1990 7),(R (R Z5634 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2671,Z7151,Z2671,Z2671⟩⟩,⟨⟨Z491,Z3858,Z491,Z491⟩,⟨(R u7 Z1149 7),Z5285,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z5725,Z2194,Z2194⟩,⟨Z2848,Z7378,Z2848,Z2848⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z4836 u32 32) u96 96),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1379,Z5391,Z1379,Z1379⟩,⟨(R Z2318 u61 61),Z5829,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u121 Z3048 121),Z7705,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3521,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u1 Z823 1),(R (R Z5000 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,Z5568,Z1782,Z1782⟩,⟨(R Z2556 u97 97),Z6937,(R Z2556 u97 97),(R Z2556 u97 97)⟩⟩,⟨⟨(R u71 Z365 71),Z3735,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1002,Z5211,Z1002,Z1002⟩,⟨Z2024,(R (R Z5656 u36 36) u100 100),Z2024,Z2024⟩,⟨Z2703,Z7194,Z2703,Z2703⟩⟩,⟨⟨Z529,Z3880,Z529,Z529⟩,⟨Z1201,Z5305,Z1201,Z1201⟩,⟨Z2226,Z5747,Z2226,Z2226⟩,⟨Z2884,Z7454,Z2884,Z2884⟩⟩,⟨⟨Z653,Z4864,Z653,Z653⟩,⟨(R u28 Z1403 28),(R (R Z5419 u36 36) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 Z2358 62),Z5858,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 Z3192 62),Z7791,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨Z247,Z3569,Z247,Z247⟩,⟨(R u82 Z901 82),Z5033,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R Z1895 u5 5),(R (R Z5598 u32 32) u96 96),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2620,Z7021,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z427 65),Z3778,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1054,(R (R Z5243 u32 32) u96 96),Z1054,Z1054⟩,⟨(R Z2079 u100 100),(R (R Z5675 u36 36) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z2744 u61 61),Z7247,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z555,(R (R Z4756 u36 36) u100 100),Z555,Z555⟩,⟨Z1231,(R (R Z5343 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2246,Z5770,Z2246,Z2246⟩,⟨(R u128 Z2924 128),Z7482,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4894,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1473 u61 61),(R (R Z5446 u36 36) u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u63 Z2413 63),Z6733,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3328,Z7827,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3620,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z917,(R (R Z5102 u32 32) u96 96),Z917,Z917⟩,⟨Z1945,(R (R Z5615 u32 32) u96 96),Z1945,Z1945⟩,⟨Z2652,Z7067,Z2652,Z2652⟩⟩,⟨⟨Z473,Z3818,Z473,Z473⟩,⟨(R Z1101 u18 18),Z5261,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2147,(R (R Z5696 u36 36) u100 100),Z2147,Z2147⟩,⟨(R u62 Z2786 62),Z7278,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z585,(R (R Z4801 u36 36) u100 100),Z585,Z585⟩,⟨(R u121 Z1280 121),Z5369,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2284,Z5796,Z2284,Z2284⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7634,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),Z4948,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1553,Z5484,Z1553,Z1553⟩,⟨Z2455,Z6837,Z2455,Z2455⟩,⟨Z3388,Z7852,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3471,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z788,(R (R Z4987 u32 32) u96 96),Z788,Z788⟩,⟨(R Z1735 u36 36),(R (R Z5522 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2502 u110 110),Z6899,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u7 Z337 7),Z3708,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z976,Z5168,Z976,Z976⟩,⟨(R u7 Z1996 7),(R (R Z5639 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2679,Z7158,Z2679,Z2679⟩⟩,⟨⟨Z500,Z3862,Z500,Z500⟩,⟨(R u71 Z1165 71),Z5289,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z5730,Z2207,Z2207⟩,⟨Z2857,Z7392,Z2857,Z2857⟩⟩,⟨⟨Z631,(R (R Z4841 u36 36) u100 100),Z631,Z631⟩,⟨Z1386,Z5397,Z1386,Z1386⟩,⟨Z2332,Z5835,Z2332,Z2332⟩,⟨(R Z3069 u127 127),Z7714,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3528,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u82 (R u65 Z847 65) 82),Z5006,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R (R Z1790 u3 3) u36 36),Z5582,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2566,Z6942,Z2566,Z2566⟩⟩,⟨⟨(R u71 Z369 71),Z3743,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u82 Z1009 82),(R (R Z5222 u32 32) u96 96),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z2044,(R (R Z5660 u36 36) u100 100),Z2044,Z2044⟩,⟨(R Z2715 u100 100),Z7199,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R Z540 u67 67),Z3884,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R Z1206 u32 32),(R (R Z5314 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2233,Z5754,Z2233,Z2233⟩,⟨(R Z2899 u64 64),Z7459,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z664,Z4869,Z664,Z664⟩,⟨(R u28 Z1410 28),(R (R Z5433 u32 32) u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 Z2365 62),Z5866,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7802,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3585,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u82 Z905 82),Z5038,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1905,(R (R Z5602 u32 32) u96 96),Z1905,Z1905⟩,⟨Z2633,Z7032,Z2633,Z2633⟩⟩,⟨⟨Z436,Z3784,Z436,Z436⟩,⟨Z1064,(R (R Z5248 u36 36) u100 100),Z1064,Z1064⟩,⟨(R u57 Z2086 57),(R (R Z5682 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2761,Z7261,Z2761,Z2761⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4772 u36 36) u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1235,(R (R Z5347 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2254,Z5777,Z2254,Z2254⟩,⟨(R u57 Z2940 57),Z7486,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4901,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1490,(R (R Z5450 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2423,Z6760,Z2423,Z2423⟩,⟨Z3355,Z7831,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3645,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z942 u3 3),(R (R Z5117 u32 32) u96 96),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1954,(R (R Z5620 u32 32) u96 96),Z1954,Z1954⟩,⟨Z2658,Z7077,Z2658,Z2658⟩⟩,⟨⟨Z479,Z3825,Z479,Z479⟩,⟨(R u82 Z1114 82),Z5266,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2161,(R (R Z5702 u36 36) u100 100),Z2161,Z2161⟩,⟨(R u62 Z2792 62),Z7288,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z594,(R (R Z4814 u36 36) u100 100),Z594,Z594⟩,⟨(R Z1313 u18 18),Z5375,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R Z2292 u100 100),Z5808,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3018,Z7662,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4954 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1590,Z5489,Z1590,Z1590⟩,⟨Z2463,Z6881,Z2463,Z2463⟩,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3430,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,Z4972,Z758,Z758⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R (R (R Z5509 u32 32) u36 36) u96 96) u100 100),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2480 u64 64),Z6886,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3663,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z950,(R (R Z5122 u32 32) u96 96),Z950,Z950⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5626 u32 32) u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2663,Z7120,Z2663,Z2663⟩⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,⟨(R u7 Z1137 7),Z5272,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,Z5711,Z2177,Z2177⟩,⟨(R u63 Z2833 63),Z7300,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z599,(R (R Z4829 u32 32) u96 96),Z599,Z599⟩,⟨(R u28 Z1344 28),Z5380,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2297,Z5817,Z2297,Z2297⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7682,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z805 u96 96),(R (R Z4993 u36 36) u100 100),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1759 u97 97) u100 100),(R (R Z5527 u36 36) u100 100),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u57 Z2518 57),Z6910,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3716,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z987 28),(R (R Z5195 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2013 71),(R (R Z5645 u32 32) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2690 u36 36),Z7171,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R Z518 u3 3),Z3873,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u71 Z1174 71),Z5295,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2219,Z5736,Z2219,Z2219⟩,⟨(R Z2873 u127 127),Z7423,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z644,(R (R Z4846 u36 36) u100 100),Z644,Z644⟩,⟨(R Z1391 u92 92),Z5406,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5844,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R u128 Z3103 128),Z7728,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩⟩,⟨⟨⟨Z181,Z3547,Z181,Z181⟩,⟨(R u65 Z856 65),Z5014,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R (R Z5590 u32 32) u36 36) u96 96) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨(R Z2585 u18 18),Z6984,(R Z2585 u18 18),(R Z2585 u18 18)⟩⟩,⟨⟨(R u1 Z392 1),Z3759,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1027,(R (R Z5236 u32 32) u96 96),Z1027,Z1027⟩,⟨Z2059,(R (R Z5666 u36 36) u100 100),Z2059,Z2059⟩,⟨Z2720,Z7231,Z2720,Z2720⟩⟩,⟨⟨Z546,(R (R Z4739 u36 36) u100 100),Z546,Z546⟩,⟨Z1215,Z5334,Z1215,Z1215⟩,⟨Z2238,Z5761,Z2238,Z2238⟩,⟨Z2911,Z7467,Z2911,Z2911⟩⟩,⟨⟨Z678,Z4880,Z678,Z678⟩,⟨Z1447,(R (R Z5438 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2402,Z6337,Z2402,Z2402⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7813,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩⟩,⟨⟨⟨Z289,Z3595,Z289,Z289⟩,⟨(R u82 Z910 82),Z5049,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z5608 u32 32) u96 96),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2643,Z7038,Z2643,Z2643⟩⟩,⟨⟨Z456,Z3800,Z456,Z456⟩,⟨(R Z1074 u69 69),(R (R Z5253 u36 36) u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2119 121),(R (R Z5688 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7267,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z573,Z4778,Z573,Z573⟩,⟨(R u121 Z1268 121),(R (R Z5354 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2269,Z5784,Z2269,Z2269⟩,⟨(R u121 Z2955 121),Z7586,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4928,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),Z5460,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2448 u127 127),Z6790,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3375,Z7844,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3447,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z776,(R (R Z4980 u32 32) u96 96),Z776,Z776⟩,⟨(R u1 Z1666 1),(R (R Z5514 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u128 Z2488 128),Z6892,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u71 Z330 71),Z3677,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z961,(R (R Z5131 u36 36) u100 100),Z961,Z961⟩,⟨(R u7 Z1984 7),(R (R Z5630 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2667,Z7141,Z2667,Z2667⟩⟩,⟨⟨Z488,Z3839,Z488,Z488⟩,⟨(R u7 Z1145 7),Z5277,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5715,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u63 Z2840 63),Z7366,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z615,(R (R Z4833 u32 32) u96 96),Z615,Z615⟩,⟨Z1358,Z5387,Z1358,Z1358⟩,⟨Z2310,Z5825,Z2310,Z2310⟩,⟨(R u57 Z3034 57),Z7698,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z809 u96 96),(R (R Z4997 u36 36) u100 100),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1763 u97 97),Z5548,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u121 Z2544 121),Z6923,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3729,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u82 Z997 82),Z5205,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u71 Z2021 71),(R (R Z5653 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2696,Z7185,Z2696,Z2696⟩⟩,⟨⟨Z523,Z3877,Z523,Z523⟩,⟨Z1194,Z5301,Z1194,Z1194⟩,⟨Z2223,Z5743,Z2223,Z2223⟩,⟨(R Z2877 u127 127),Z7440,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z650 u69 69),Z4860,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u28 Z1397 28),Z5412,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 Z2351 62),Z5850,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3189 62),Z7778,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3563,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u82 Z895 82),Z5018,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1879,(R (R (R (R Z5594 u32 32) u36 36) u96 96) u100 100),Z1879,Z1879⟩,⟨(R (R Z2607 u118 118) u122 122),Z7015,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z3763,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1049 u5 5),(R (R Z5240 u32 32) u96 96),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2076,(R (R Z5670 u36 36) u100 100),Z2076,Z2076⟩,⟨(R Z2740 u61 61),Z7241,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u28 Z552 28),Z4747,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1227,(R (R (R (R Z5340 u32 32) u36 36) u96 96) u100 100),Z1227,Z1227⟩,⟨Z2242,Z5766,Z2242,Z2242⟩,⟨(R u128 Z2921 128),Z7473,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z689,Z4886,Z689,Z689⟩,⟨(R Z1469 u61 61),(R (R Z5443 u36 36) u100 100),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2408,Z6705,Z2408,Z2408⟩,⟨Z3319,Z7823,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z293,Z3610,Z293,Z293⟩,⟨(R u82 Z914 82),(R (R Z5060 u32 32) u96 96),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1928,(R (R Z5612 u32 32) u96 96),Z1928,Z1928⟩,⟨Z2647,Z7052,Z2647,Z2647⟩⟩,⟨⟨Z469,Z3806,Z469,Z469⟩,⟨Z1079,Z5258,Z1079,Z1079⟩,⟨(R Z2131 u97 97),(R (R Z5693 u36 36) u100 100),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u62 Z2780 62),Z7274,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z579,(R (R Z4787 u36 36) u100 100),Z579,Z579⟩,⟨(R u121 Z1276 121),(R (R Z5360 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2278,Z5792,Z2278,Z2278⟩,⟨(R u121 Z2962 121),Z7628,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4939 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1518 62),Z5469,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2452 u127 127),Z6816,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3384,Z7849,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3458,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z783 u32 32),(R (R Z4984 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1720,(R (R Z5518 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2498,Z6896,Z2498,Z2498⟩⟩,⟨⟨Z334,Z3694,Z334,Z334⟩,⟨(R Z969 u67 67),(R (R Z5135 u36 36) u100 100),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1992 7),(R (R Z5635 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2673,Z7153,Z2673,Z2673⟩⟩,⟨⟨Z492,Z3859,Z492,Z492⟩,⟨(R u71 Z1158 71),Z5286,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z5727,Z2196,Z2196⟩,⟨Z2852,Z7379,Z2852,Z2852⟩⟩,⟨⟨Z626,(R (R Z4838 u36 36) u100 100),Z626,Z626⟩,⟨Z1381,Z5393,Z1381,Z1381⟩,⟨(R Z2319 u61 61),Z5830,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u121 Z3058 121),Z7708,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3522,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 (R u65 Z840 65) 82),Z5002,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R (R Z1787 u3 3) u36 36),Z5569,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2560,Z6938,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z366 71),Z3737,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1003,Z5212,Z1003,Z1003⟩,⟨Z2030,(R (R Z5657 u36 36) u100 100),Z2030,Z2030⟩,⟨Z2705,Z7195,Z2705,Z2705⟩⟩,⟨⟨Z531,Z3881,Z531,Z531⟩,⟨(R Z1203 u32 32),Z5307,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2228,Z5748,Z2228,Z2228⟩,⟨Z2885,Z7456,Z2885,Z2885⟩⟩,⟨⟨Z654,Z4865,Z654,Z654⟩,⟨(R u28 Z1404 28),Z5427,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u62 Z2360 62),Z5860,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 Z3193 62),Z7792,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨Z267,Z3570,Z267,Z267⟩,⟨(R u82 Z902 82),Z5034,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z1897 u5 5),(R (R Z5599 u32 32) u96 96),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2623,Z7027,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z428 65),Z3780,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1056,(R (R Z5244 u32 32) u96 96),Z1056,Z1056⟩,⟨(R Z2081 u100 100),(R (R Z5676 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2745 u61 61),Z7257,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u28 Z556 28),Z4766,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1232 u96 96),(R (R Z5344 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2248,Z5771,Z2248,Z2248⟩,⟨(R Z2927 u118 118),Z7483,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4896,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1484,(R (R Z5447 u36 36) u100 100),Z1484,Z1484⟩,⟨(R u63 Z2415 63),Z6744,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3335,Z7828,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3632,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z938 u3 3),Z5111,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1949,(R (R Z5617 u32 32) u96 96),Z1949,Z1949⟩,⟨Z2655,Z7073,Z2655,Z2655⟩⟩,⟨⟨Z476,Z3821,Z476,Z476⟩,⟨(R Z1102 u18 18),Z5262,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2154,(R (R Z5698 u36 36) u100 100),Z2154,Z2154⟩,⟨(R u62 Z2787 62),Z7284,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z587,Z4805,Z587,Z587⟩,⟨Z1288,Z5370,Z1288,Z1288⟩,⟨(R Z2289 u100 100),Z5798,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7635,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),Z4949,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 Z1566 63),Z5485,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2456,Z6852,Z2456,Z2456⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3472,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z795,(R (R Z4988 u32 32) u96 96),Z795,Z795⟩,⟨Z1755,(R (R Z5523 u36 36) u100 100),Z1755,Z1755⟩,⟨Z2507,Z6900,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z338 7),Z3710,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z977,Z5178,Z977,Z977⟩,⟨(R u7 Z1997 7),(R (R Z5640 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2681,Z7163,Z2681,Z2681⟩⟩,⟨⟨Z503,Z3863,Z503,Z503⟩,⟨(R u71 Z1167 71),Z5290,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,Z5732,Z2210,Z2210⟩,⟨Z2858,Z7393,Z2858,Z2858⟩⟩,⟨⟨Z632,(R (R Z4842 u36 36) u100 100),Z632,Z632⟩,⟨Z1387,Z5399,Z1387,Z1387⟩,⟨Z2334,Z5839,Z2334,Z2334⟩,⟨Z3071,Z7717,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3531,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u65 Z849 65),Z5007,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u3 3),Z5584,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2572,Z6943,Z2572,Z2572⟩⟩,⟨⟨(R u71 Z370 71),Z3753,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u82 Z1012 82),Z5229,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z2052 u36 36),(R (R Z5661 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2716 u100 100),Z7200,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R Z541 u67 67),Z3885,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R Z1207 u32 32),Z5318,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2234,Z5755,Z2234,Z2234⟩,⟨(R Z2900 u64 64),Z7461,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z667,Z4871,Z667,Z667⟩,⟨(R u28 Z1414 28),(R (R Z5434 u32 32) u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u62 Z2367 62),Z5869,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7808,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3586,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u82 Z906 82),Z5040,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1911,(R (R Z5603 u32 32) u96 96),Z1911,Z1911⟩,⟨Z2634,Z7033,Z2634,Z2634⟩⟩,⟨⟨Z440,Z3786,Z440,Z440⟩,⟨Z1067,(R (R Z5249 u36 36) u100 100),Z1067,Z1067⟩,⟨(R u57 Z2089 57),(R (R Z5683 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2764,Z7262,Z2764,Z2764⟩⟩,⟨⟨(R u28 Z563 28),Z4774,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u57 Z1239 57),(R (R Z5348 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2255,Z5779,Z2255,Z2255⟩,⟨(R u57 Z2945 57),Z7487,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4908 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5451 u36 36) u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2428,Z6761,Z2428,Z2428⟩,⟨Z3357,Z7832,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3647,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z943 u3 3),(R (R Z5118 u32 32) u96 96),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1957,(R (R Z5621 u32 32) u96 96),Z1957,Z1957⟩,⟨Z2659,Z7078,Z2659,Z2659⟩⟩,⟨⟨Z480,Z3826,Z480,Z480⟩,⟨(R (R Z1126 u94 94) u118 118),Z5268,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2162,(R (R Z5703 u36 36) u100 100),Z2162,Z2162⟩,⟨Z2825,Z7289,Z2825,Z2825⟩⟩,⟨⟨(R Z595 u92 92),Z4824,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u82 Z1322 82),Z5376,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R Z2293 u100 100),Z5809,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7668,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z748 71),Z4960,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1591,Z5496,Z1591,Z1591⟩,⟨Z2472,Z6882,Z2472,Z2472⟩,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3441,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z762,Z4975,Z762,Z762⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5511 u32 32) u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2485,Z6888,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z320 71),Z3665,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z952,(R (R Z5123 u32 32) u96 96),Z952,Z952⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5627 u32 32) u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2664,Z7121,Z2664,Z2664⟩⟩,⟨⟨Z485,Z3833,Z485,Z485⟩,⟨(R u7 Z1139 7),Z5273,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5712,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u63 Z2834 63),Z7302,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z602,(R (R Z4830 u32 32) u96 96),Z602,Z602⟩,⟨(R u28 Z1346 28),Z5382,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2299,Z5819,Z2299,Z2299⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7683,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z806,(R (R Z4994 u36 36) u100 100),Z806,Z806⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R Z5528 u36 36) u100 100),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R u121 Z2535 121),Z6911,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3718,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z988 28),Z5197,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2016 71),(R (R Z5647 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2691 u36 36),Z7172,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R Z519 u3 3),Z3874,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u71 Z1175 71),Z5296,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2220,Z5739,Z2220,Z2220⟩,⟨Z2874,Z7435,Z2874,Z2874⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4847 u36 36) u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1392 u92 92),Z5408,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5845,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3105,Z7729,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z184,Z3548,Z184,Z184⟩,⟨(R u82 Z891 82),Z5015,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R (R (R Z5591 u32 32) u36 36) u96 96) u100 100),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R Z2586 u18 18),Z6985,(R Z2586 u18 18),(R Z2586 u18 18)⟩⟩,⟨⟨(R u1 Z398 1),Z3760,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1032,(R (R Z5237 u32 32) u96 96),Z1032,Z1032⟩,⟨Z2070,(R (R Z5667 u36 36) u100 100),Z2070,Z2070⟩,⟨Z2729,Z7237,Z2729,Z2729⟩⟩,⟨⟨Z547,Z4741,Z547,Z547⟩,⟨Z1220,Z5336,Z1220,Z1220⟩,⟨Z2239,Z5762,Z2239,Z2239⟩,⟨(R u128 Z2912 128),Z7469,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z679,Z4881,Z679,Z679⟩,⟨Z1455,(R (R Z5439 u32 32) u96 96),Z1455,Z1455⟩,⟨(R u63 Z2404 63),Z6345,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7814,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩⟩,⟨⟨⟨Z290,Z3596,Z290,Z290⟩,⟨(R u82 Z911 82),Z5051,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z5609 u32 32) u96 96),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2644,Z7042,Z2644,Z2644⟩⟩,⟨⟨Z459,Z3801,Z459,Z459⟩,⟨(R Z1075 u69 69),(R (R Z5254 u36 36) u100 100),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u121 Z2121 121),(R (R Z5689 u36 36) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2771 u125 125),Z7269,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z574,Z4780,Z574,Z574⟩,⟨(R u121 Z1270 121),(R (R Z5356 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2271,Z5786,Z2271,Z2271⟩,⟨(R u121 Z2956 121),Z7601,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4929,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1507 62),Z5462,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2449,Z6791,Z2449,Z2449⟩,⟨Z3376,Z7845,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3449,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z779 u32 32),(R (R Z4981 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1672 1),(R (R Z5515 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z6893,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z331 71),Z3689,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z964 u67 67),(R (R Z5132 u36 36) u100 100),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u7 Z1986 7),(R (R Z5632 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2668,Z7145,Z2668,Z2668⟩⟩,⟨⟨Z489,Z3840,Z489,Z489⟩,⟨(R u7 Z1146 7),Z5278,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5717,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u63 Z2842 63),Z7367,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z4834 u32 32) u96 96),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1367,Z5388,Z1367,Z1367⟩,⟨Z2313,Z5826,Z2313,Z2313⟩,⟨(R u121 Z3046 121),Z7700,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3517,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z810 u96 96),(R (R Z4998 u36 36) u100 100),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1765,Z5549,Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z6928,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3732,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u82 Z999 82),Z5206,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u71 Z2022 71),(R (R Z5654 u36 36) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2699,Z7191,Z2699,Z2699⟩⟩,⟨⟨Z525,Z3878,Z525,Z525⟩,⟨Z1195,Z5303,Z1195,Z1195⟩,⟨Z2224,Z5744,Z2224,Z2224⟩,⟨Z2878,Z7442,Z2878,Z2878⟩⟩,⟨⟨(R Z651 u69 69),Z4862,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u28 Z1398 28),Z5413,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2354 62),Z5854,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 Z3190 62),Z7787,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3564,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R u82 Z897 82),Z5019,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1885,(R (R (R (R Z5595 u32 32) u36 36) u96 96) u100 100),Z1885,Z1885⟩,⟨Z2613,Z7017,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z422 65),Z3775,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1051,(R (R Z5241 u32 32) u96 96),Z1051,Z1051⟩,⟨(R Z2077 u100 100),(R (R Z5673 u36 36) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z2741 u61 61),Z7243,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z553,Z4748,Z553,Z553⟩,⟨(R Z1229 u96 96),(R (R Z5341 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2243,Z5768,Z2243,Z2243⟩,⟨(R u128 Z2922 128),Z7479,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4887,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1470 u61 61),(R (R Z5444 u36 36) u100 100),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2409 63),Z6713,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3322,Z7824,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3611,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u82 Z915 82),(R (R Z5075 u32 32) u96 96),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1931,(R (R Z5613 u32 32) u96 96),Z1931,Z1931⟩,⟨Z2649,Z7059,Z2649,Z2649⟩⟩,⟨⟨Z470,Z3808,Z470,Z470⟩,⟨Z1080,Z5259,Z1080,Z1080⟩,⟨Z2136,(R (R Z5694 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u62 Z2781 62),Z7275,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z581,Z4796,Z581,Z581⟩,⟨(R u121 Z1277 121),(R (R Z5361 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,Z5793,Z2280,Z2280⟩,⟨(R u121 Z2963 121),Z7631,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4942,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1519 62),Z5473,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2453 u127 127),Z6830,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3385,Z7850,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3469,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z784 u32 32),(R (R Z4985 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1729,(R (R Z5519 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u128 Z2499 128),Z6897,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u7 Z335 7),Z3696,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z970,(R (R Z5136 u36 36) u100 100),Z970,Z970⟩,⟨(R u7 Z1993 7),(R (R Z5636 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2675,Z7154,Z2675,Z2675⟩⟩,⟨⟨Z493,Z3860,Z493,Z493⟩,⟨(R u71 Z1161 71),Z5287,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,Z5728,Z2198,Z2198⟩,⟨Z2854,Z7382,Z2854,Z2854⟩⟩,⟨⟨Z628,(R (R Z4839 u36 36) u100 100),Z628,Z628⟩,⟨Z1384,Z5394,Z1384,Z1384⟩,⟨(R Z2320 u61 61),Z5832,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u121 Z3059 121),Z7711,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3524,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5004,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R Z1788 u3 3) u36 36),Z5573,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2561,Z6939,Z2561,Z2561⟩⟩,⟨⟨(R u71 Z367 71),Z3738,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1006,Z5214,Z1006,Z1006⟩,⟨Z2032,(R (R Z5658 u36 36) u100 100),Z2032,Z2032⟩,⟨Z2707,Z7197,Z2707,Z2707⟩⟩,⟨⟨Z535,Z3882,Z535,Z535⟩,⟨(R Z1204 u32 32),Z5308,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2230,Z5750,Z2230,Z2230⟩,⟨Z2888,Z7457,Z2888,Z2888⟩⟩,⟨⟨Z657,Z4866,Z657,Z657⟩,⟨(R u28 Z1408 28),(R (R (R (R Z5431 u32 32) u36 36) u96 96) u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u62 Z2362 62),Z5863,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7793,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3574,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u82 Z903 82),Z5036,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1899,(R (R Z5600 u32 32) u96 96),Z1899,Z1899⟩,⟨Z2629,Z7030,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z430 65),Z3782,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1058,(R (R Z5245 u32 32) u96 96),Z1058,Z1058⟩,⟨(R Z2082 u100 100),(R (R Z5677 u36 36) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2757,Z7258,Z2757,Z2757⟩⟩,⟨⟨(R u28 Z558 28),Z4768,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1233 u96 96),(R (R Z5345 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2249,Z5772,Z2249,Z2249⟩,⟨(R u57 Z2937 57),Z7484,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4898,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1485,(R (R Z5448 u36 36) u100 100),Z1485,Z1485⟩,⟨(R u63 Z2417 63),Z6749,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3351,Z7829,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3642,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z940 u3 3),(R (R (R (R Z5115 u32 32) u36 36) u96 96) u100 100),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1950,(R (R Z5618 u32 32) u96 96),Z1950,Z1950⟩,⟨Z2656,Z7074,Z2656,Z2656⟩⟩,⟨⟨Z477,Z3823,Z477,Z477⟩,⟨(R u82 Z1103 82),Z5264,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2157,(R (R Z5699 u36 36) u100 100),Z2157,Z2157⟩,⟨(R u62 Z2789 62),Z7286,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z590,Z4811,Z590,Z590⟩,⟨(R u28 Z1291 28),Z5373,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2290 u100 100),Z5799,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7636,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4950,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1569 63),Z5486,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2459,Z6878,Z2459,Z2459⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3473,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z797,(R (R Z4989 u32 32) u96 96),Z797,Z797⟩,⟨Z1756,(R (R Z5524 u36 36) u100 100),Z1756,Z1756⟩,⟨(R u57 Z2509 57),Z6902,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3712,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z978 28),Z5180,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2007 71),(R (R Z5641 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2684,Z7166,Z2684,Z2684⟩⟩,⟨⟨(R Z514 u3 3),Z3864,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u71 Z1169 71),Z5292,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,Z5733,Z2212,Z2212⟩,⟨Z2863,Z7395,Z2863,Z2863⟩⟩,⟨⟨Z635,(R (R Z4843 u36 36) u100 100),Z635,Z635⟩,⟨(R Z1388 u92 92),Z5401,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2336,Z5840,Z2336,Z2336⟩,⟨(R u28 Z3080 28),Z7723,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3534,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R u65 Z851 65),Z5009,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,(R (R (R (R Z5587 u32 32) u36 36) u96 96) u100 100),Z1808,Z1808⟩,⟨Z2581,Z6945,Z2581,Z2581⟩⟩,⟨⟨Z386,Z3756,Z386,Z386⟩,⟨Z1015,Z5232,Z1015,Z1015⟩,⟨(R Z2053 u36 36),(R (R Z5663 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2717 u100 100),Z7201,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R Z543 u67 67),Z3886,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1208 u32 32),Z5323,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2235,Z5756,Z2235,Z2235⟩,⟨(R Z2902 u64 64),Z7463,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z669,Z4873,Z669,Z669⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5435 u32 32) u96 96),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u62 Z2368 62),Z6029,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7810,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z286,Z3589,Z286,Z286⟩,⟨(R u82 Z907 82),Z5043,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z5604 u32 32) u96 96),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2635,Z7034,Z2635,Z2635⟩⟩,⟨⟨Z450,Z3789,Z450,Z450⟩,⟨(R Z1070 u69 69),(R (R Z5250 u36 36) u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u57 Z2095 57),(R (R Z5684 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7263,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z564,Z4775,Z564,Z564⟩,⟨(R u57 Z1242 57),(R (R Z5349 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2258,Z5780,Z2258,Z2258⟩,⟨(R u57 Z2946 57),Z7488,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4921,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5452 u36 36) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2429,Z6762,Z2429,Z2429⟩,⟨Z3359,Z7837,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3649,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z945,(R (R Z5119 u32 32) u96 96),Z945,Z945⟩,⟨Z1963,(R (R Z5622 u32 32) u96 96),Z1963,Z1963⟩,⟨Z2660,Z7081,Z2660,Z2660⟩⟩,⟨⟨Z481,Z3827,Z481,Z481⟩,⟨Z1129,Z5269,Z1129,Z1129⟩,⟨Z2164,(R (R Z5705 u36 36) u100 100),Z2164,Z2164⟩,⟨Z2826,Z7291,Z2826,Z2826⟩⟩,⟨⟨(R Z596 u92 92),(R (R (R (R Z4826 u32 32) u36 36) u96 96) u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5377,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2294 u100 100),Z5811,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u57 Z3020 57),Z7669,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4966 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1600 u96 96),Z5499,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2475 u64 64),Z6883,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z765,Z4976,Z765,Z765⟩,⟨(R Z1605 u127 127),(R (R Z5512 u32 32) u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u128 Z2486 128),Z6889,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u71 Z321 71),Z3670,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z954,(R (R Z5124 u32 32) u96 96),Z954,Z954⟩,⟨Z1977,(R (R Z5628 u32 32) u96 96),Z1977,Z1977⟩,⟨Z2665,Z7123,Z2665,Z2665⟩⟩,⟨⟨Z486,Z3835,Z486,Z486⟩,⟨(R u7 Z1141 7),Z5274,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5713,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u63 Z2836 63),Z7303,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z605,(R (R Z4831 u32 32) u96 96),Z605,Z605⟩,⟨(R u28 Z1347 28),Z5383,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2300,Z5820,Z2300,Z2300⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7684,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3503,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z807 u96 96),(R (R Z4995 u36 36) u100 100),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1761 u97 97) u100 100),(R (R Z5529 u36 36) u100 100),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R u121 Z2538 121),Z6912,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3719,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z989,Z5198,Z989,Z989⟩,⟨(R u71 Z2018 71),(R (R Z5648 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2693,Z7179,Z2693,Z2693⟩⟩,⟨⟨Z520,Z3875,Z520,Z520⟩,⟨Z1177,Z5299,Z1177,Z1177⟩,⟨Z2221,Z5740,Z2221,Z2221⟩,⟨(R Z2875 u127 127),Z7436,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R Z647 u69 69),Z4853,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1393,Z5409,Z1393,Z1393⟩,⟨(R (R Z2346 u110 110) u125 125),Z5847,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u128 Z3114 128),Z7732,(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3550,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u82 Z892 82),Z5016,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R (R (R Z5592 u32 32) u36 36) u96 96) u100 100),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u82 Z2596 82),Z6988,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R u65 Z415 65),Z3761,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1044 u5 5),(R (R Z5238 u32 32) u96 96),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2071,(R (R Z5668 u36 36) u100 100),Z2071,Z2071⟩,⟨Z2731,Z7239,Z2731,Z2731⟩⟩,⟨⟨(R u28 Z549 28),Z4743,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1221,Z5337,Z1221,Z1221⟩,⟨Z2240,Z5764,Z2240,Z2240⟩,⟨(R u128 Z2913 128),Z7470,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z680,Z4883,Z680,Z680⟩,⟨Z1461,(R (R Z5440 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2406,Z6489,Z2406,Z2406⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),Z7818,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩⟩,⟨⟨⟨Z291,Z3606,Z291,Z291⟩,⟨(R u82 Z912 82),Z5052,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1924,(R (R Z5610 u32 32) u96 96),Z1924,Z1924⟩,⟨Z2645,Z7046,Z2645,Z2645⟩⟩,⟨⟨Z461,Z3803,Z461,Z461⟩,⟨Z1076,(R (R Z5255 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u121 Z2125 121),(R (R Z5690 u36 36) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z2774 62),Z7271,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z576,Z4782,Z576,Z576⟩,⟨(R u121 Z1271 121),(R (R Z5358 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2272,Z5790,Z2272,Z2272⟩,⟨(R u121 Z2957 121),Z7607,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4931,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1509 62),Z5465,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2450 u127 127),Z6807,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3378,Z7847,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,(R (R Z4982 u32 32) u96 96),Z780,Z780⟩,⟨(R u1 Z1674 1),(R (R Z5516 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u128 Z2490 128),Z6894,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u71 Z332 71),Z3690,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z966 u67 67),(R (R Z5133 u36 36) u100 100),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u7 Z1987 7),(R (R Z5633 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2670,Z7149,Z2670,Z2670⟩⟩,⟨⟨Z490,Z3854,Z490,Z490⟩,⟨(R u7 Z1148 7),Z5281,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z5718,Z2189,Z2189⟩,⟨(R u63 Z2843 63),Z7372,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z4835 u32 32) u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1378,Z5390,Z1378,Z1378⟩,⟨(R Z2316 u61 61),Z5828,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u121 Z3047 121),Z7701,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z811,(R (R Z4999 u36 36) u100 100),Z811,Z811⟩,⟨Z1779,Z5564,Z1779,Z1779⟩,⟨(R u121 Z2551 121),Z6935,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3733,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u82 Z1000 82),(R (R Z5209 u32 32) u96 96),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u71 Z2023 71),(R (R Z5655 u36 36) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2701,Z7193,Z2701,Z2701⟩⟩,⟨⟨Z526,Z3879,Z526,Z526⟩,⟨Z1198,Z5304,Z1198,Z1198⟩,⟨Z2225,Z5745,Z2225,Z2225⟩,⟨Z2879,Z7453,Z2879,Z2879⟩⟩,⟨⟨Z652,Z4863,Z652,Z652⟩,⟨(R u28 Z1402 28),(R (R Z5418 u32 32) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u62 Z2356 62),Z5857,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 Z3191 62),Z7789,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3566,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u82 Z899 82),Z5029,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R Z1893 u5 5),(R (R (R (R Z5596 u32 32) u36 36) u96 96) u100 100),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2619,Z7018,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z424 65),Z3776,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1053,(R (R Z5242 u32 32) u96 96),Z1053,Z1053⟩,⟨(R Z2078 u100 100),(R (R Z5674 u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z2743 u61 61),Z7244,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4755 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1230 u96 96),(R (R Z5342 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2245,Z5769,Z2245,Z2245⟩,⟨Z2923,Z7480,Z2923,Z2923⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4892,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1472 u61 61),(R (R Z5445 u36 36) u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2411 63),Z6731,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3326,Z7826,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3613,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u82 Z916 82),(R (R Z5089 u32 32) u96 96),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1937,(R (R Z5614 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2651,Z7064,Z2651,Z2651⟩⟩,⟨⟨Z472,Z3809,Z472,Z472⟩,⟨(R Z1098 u18 18),Z5260,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2145,(R (R Z5695 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u62 Z2783 62),Z7277,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z583,(R (R Z4800 u32 32) u96 96),Z583,Z583⟩,⟨(R u121 Z1279 121),Z5363,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2281,Z5794,Z2281,Z2281⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7632,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z736 71),Z4946,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 Z1520 62),Z5483,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2454,Z6835,Z2454,Z2454⟩,⟨Z3386,Z7851,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3470,Z35,Z35⟩,⟨Z785,(R (R Z4986 u32 32) u96 96),Z785,Z785⟩,⟨Z1732,(R (R Z5521 u36 36) u100 100),Z1732,Z1732⟩,⟨(R u128 Z2500 128),Z6898,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u7 Z336 7),Z3707,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z975 28),Z5167,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1995 7),(R (R Z5638 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2677,Z7157,Z2677,Z2677⟩⟩,⟨⟨Z499,Z3861,Z499,Z499⟩,⟨(R u71 Z1163 71),Z5288,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2200,Z5729,Z2200,Z2200⟩,⟨Z2855,Z7387,Z2855,Z2855⟩⟩,⟨⟨Z629,(R (R Z4840 u36 36) u100 100),Z629,Z629⟩,⟨Z1385,Z5395,Z1385,Z1385⟩,⟨(R Z2321 u61 61),Z5833,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u121 Z3060 121),Z7713,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨Z141,Z3525,Z141,Z141⟩,⟨(R u82 (R u65 Z845 65) 82),Z5005,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R (R Z1789 u3 3) u36 36),Z5574,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2563,Z6941,Z2563,Z2563⟩⟩,⟨⟨(R u71 Z368 71),Z3739,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u82 Z1008 82),Z5218,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z2038,(R (R Z5659 u36 36) u100 100),Z2038,Z2038⟩,⟨(R Z2713 u100 100),Z7198,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z538,Z3883,Z538,Z538⟩,⟨Z1205,Z5310,Z1205,Z1205⟩,⟨Z2232,Z5753,Z2232,Z2232⟩,⟨Z2897,Z7458,Z2897,Z2897⟩⟩,⟨⟨Z663,Z4868,Z663,Z663⟩,⟨(R u28 Z1409 28),(R (R Z5432 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 Z2364 62),Z5864,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u63 Z3231 63),Z7794,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3583,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u82 Z904 82),Z5037,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1900,(R (R Z5601 u32 32) u96 96),Z1900,Z1900⟩,⟨Z2632,Z7031,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z431 65),Z3783,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1060,(R (R Z5247 u36 36) u100 100),Z1060,Z1060⟩,⟨Z2083,(R (R Z5678 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2758,Z7260,Z2758,Z2758⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4771 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1234 u96 96),(R (R Z5346 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2252,Z5776,Z2252,Z2252⟩,⟨(R u57 Z2939 57),Z7485,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z705,Z4899,Z705,Z705⟩,⟨Z1487,(R (R Z5449 u36 36) u100 100),Z1487,Z1487⟩,⟨(R u63 Z2418 63),Z6755,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3353,Z7830,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3644,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z941 u3 3),(R (R Z5116 u32 32) u96 96),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1951,(R (R Z5619 u32 32) u96 96),Z1951,Z1951⟩,⟨Z2657,Z7075,Z2657,Z2657⟩⟩,⟨⟨Z478,Z3824,Z478,Z478⟩,⟨(R u82 Z1108 82),Z5265,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2159,(R (R Z5700 u36 36) u100 100),Z2159,Z2159⟩,⟨(R u62 Z2790 62),Z7287,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4813 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1300 28),Z5374,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2291,Z5800,Z2291,Z2291⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7638,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4953 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1574 u32 32),Z5488,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2461,Z6879,Z2461,Z2461⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3475,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z799,(R (R Z4991 u36 36) u100 100),Z799,Z799⟩,⟨Z1757,(R (R Z5525 u36 36) u100 100),Z1757,Z1757⟩,⟨(R u57 Z2512 57),Z6906,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3713,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z979 28),Z5184,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2010 71),(R (R Z5643 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2687 u36 36),Z7167,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R Z515 u3 3),Z3866,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u71 Z1171 71),Z5293,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2216,Z5734,Z2216,Z2216⟩,⟨Z2864,Z7396,Z2864,Z2864⟩⟩,⟨⟨Z638,(R (R Z4844 u36 36) u100 100),Z638,Z638⟩,⟨(R Z1389 u92 92),Z5404,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2339,Z5841,Z2339,Z2339⟩,⟨(R u28 Z3091 28),Z7726,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z3545,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨(R u65 Z853 65),Z5010,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R (R Z5588 u32 32) u36 36) u96 96) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,⟨(R Z2582 u18 18),Z6971,(R Z2582 u18 18),(R Z2582 u18 18)⟩⟩,⟨⟨Z387,Z3757,Z387,Z387⟩,⟨(R Z1021 u92 92),Z5233,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z2055 u36 36),(R (R Z5664 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2718 u100 100),Z7223,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R Z544 u67 67),Z4734,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1209,(R (R Z5327 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2236,Z5758,Z2236,Z2236⟩,⟨(R u128 Z2909 128),Z7464,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z675,Z4874,Z675,Z675⟩,⟨(R u28 Z1418 28),(R (R Z5436 u32 32) u96 96),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2370,Z6041,Z2370,Z2370⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7811,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z287,Z3591,Z287,Z287⟩,⟨(R u82 Z908 82),Z5044,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z5605 u32 32) u96 96),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2640,Z7035,Z2640,Z2640⟩⟩,⟨⟨Z452,Z3793,Z452,Z452⟩,⟨(R Z1072 u69 69),(R (R Z5251 u36 36) u100 100),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2112 121),(R (R Z5685 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7265,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u28 Z565 28),Z4776,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u57 Z1248 57),(R (R Z5350 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,Z5781,Z2261,Z2261⟩,⟨(R u57 Z2947 57),Z7579,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4924 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5454,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2438,Z6784,Z2438,Z2438⟩,⟨Z3372,Z7841,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3651,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z947,(R (R Z5120 u32 32) u96 96),Z947,Z947⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5623 u32 32) u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2661,Z7111,Z2661,Z2661⟩⟩,⟨⟨Z482,Z3828,Z482,Z482⟩,⟨(R u7 Z1132 7),Z5270,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,Z5709,Z2166,Z2166⟩,⟨(R u63 Z2827 63),Z7292,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4827 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1341,Z5378,Z1341,Z1341⟩,⟨Z2295,Z5812,Z2295,Z2295⟩,⟨(R u57 Z3021 57),Z7672,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4967 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5503,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2477 u64 64),Z6884,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3427⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45424 ok45424)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32711 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94568469331996) (lf 155653) (lf 155653)) (node (lf 1035927981531652258) (lf 105565330604086) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490495625) (lf 1130488178931875862) (lf 13490495625) (lf 13490495625)) (node (lf 131407411765419) (lf 7969786154746709934100) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433745) (lf 128656283091016) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 9150503900445091135552) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1130504672948715562) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 738678305187987488) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782210711) (lf 6863008536317934354460) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 117661971955796) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 6789095448238279049224) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293455) (lf 1071947978161766438) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 8265105209906579554348) (lf 10671579287) (lf 10671579287)) (node (lf 106115221553312) (lf 136355146301546) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181475939) (lf 666609716033650700) (lf 7181475939) (lf 7181475939)) (lf 3195211))) (node (node (node (lf 1409359877) (lf 117659287601196) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 119858981978166) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328519692063703115) (lf 1130504671874973722) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 69826438291535) (lf 738672806421889046) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 126458065109076) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 9150639008433912496192) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 138001057824824) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130745) (lf 972865486348484640) (lf 16712130745) (lf 16712130745))) (node (node (lf 102815008792731) (lf 7896161312436369653788) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 119861129461846) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 738665111987978248) (lf 1794139) (lf 1794139)) (node (lf 3326235) (lf 8781478938181588418608) (lf 3326235) (lf 3326235))) (node (node (lf 864779649745649808) (lf 7896026217641687826484) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 46734412161093) (lf 1103478674856214536) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848542276) (lf 7231844329804901122060) (lf 195719848542276) (lf 195719848542276)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 139650057355316) (lf 13221798021) (lf 13221798021)) (node (lf 1053944579064422562) (lf 8265006138411358617658) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 42336231399437) (lf 1130534359092019232) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 82469680824342) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 128657491050586) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 9371909869724328706120) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834406084) (lf 1130534361910591562) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523604031) (lf 7453313358275015016484) (lf 8523604031) (lf 8523604031))) (node (node (lf 1279039888305635348) (lf 139648446742556) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814629402) (lf 8634085152666482901082) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305037) (lf 7231916385199915925512) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 8781532985775163473976) (lf 3244331) (lf 3244331))) (node (node (lf 15235113123) (lf 8043744285419708792884) (lf 15235113123) (lf 15235113123)) (node (lf 125908377215173) (lf 1130484879725854732) (lf 125908377215173) (lf 125908377215173)) (node (lf 1612353544697692198) (lf 7969903243938975268876) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3514795))) (node (node (node (lf 9887797121270329483268) (lf 117660227125306) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130304007577741) (lf 119859250413626) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 1130496976098770982) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 738675006653104154) (lf 2056403) (lf 2056403))) (node (node (lf 117110136348821) (lf 1884262) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 8486457149184428113996) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068054) (lf 5682263782215928414216) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3350935) (lf 765703201487142950) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489084556) (lf 8412553061706957799468) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 96114251527134608856825886) (lf 9150612004428334268512) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658228184424395685918) (lf 909801896888844296) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391803) (lf 972888576495386698) (lf 3391803) (lf 3391803))) (node (node (lf 810742502000967812) (lf 139650057355316) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503909065) (lf 1130485979774369812) (lf 15503909065) (lf 15503909065)) (node (lf 16711999689) (lf 6493992585651732906004) (lf 16711999689) (lf 16711999689)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 117658213859356) (lf 548883) (lf 548883)) (node (lf 3825606695) (lf 9150503894947532996662) (lf 3825606695) (lf 3825606695)) (node (lf 14564270277) (lf 1130496975025029142) (lf 14564270277) (lf 14564270277)) (node (lf 9224435015574619766954) (lf 7969822183543728963604) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1695919) (lf 116561923440716) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 9150548936441364922432) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 138000118448170) (lf 5839151123) (lf 5839151123)) (node (lf 16712130791) (lf 6789149504627947126816) (lf 16712130791) (lf 16712130791))) (node (node (lf 117659959279767) (lf 7896026204447548293148) (lf 117659959279767) (lf 117659959279767)) (node (lf 1107986675685277862) (lf 123159530176596) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 136904298930391) (lf 6493974564656153624584) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227925) (lf 909818390502785062) (lf 3227925) (lf 3227925))) (node (node (lf 10625612834976808796176) (lf 9150566939844758159404) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624713411) (lf 1130480481410842632) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 5682272791614206427148) (lf 6913024035) (lf 6913024035)) (lf 3457357))) (node (node (node (lf 2483134469) (lf 136350985551916) (lf 2483134469) (lf 2483134469)) (node (lf 10994736881380318601250) (lf 9150593966940080570422) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 129206375243971) (lf 1130522264061280282) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994799) (lf 6789149499130388987926) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805715081) (lf 139652204838996) (lf 10805715081) (lf 10805715081)) (node (lf 97318457409680) (lf 9372062987713613070400) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531272257522516036) (lf 1103500668310323256) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056427) (lf 747687702258040868) (lf 2056427) (lf 2056427))) (node (node (lf 120409073885339) (lf 8043744272225569259548) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288719541) (lf 123159664394326) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558295504352788506) (lf 6789149491433807593480) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178785) (lf 909823888060923952) (lf 3178785) (lf 3178785))) (node (node (lf 1008911880453062800) (lf 9150404814656219037748) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 55531042021381) (lf 137997836599304) (lf 55531042021381) (lf 55531042021381)) (node (lf 195719848296484) (lf 7453223273088327909388) (lf 195719848296484) (lf 195719848296484)) (lf 3227993))) (node (node (node (lf 4899086345) (lf 112162400469046) (lf 4899086345) (lf 4899086345)) (node (lf 24741897609229) (lf 8043681238323460374586) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1103478676735262756) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 7969876227838769135638) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 125359358771296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 9371927884122838220872) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834291348) (lf 1130534362850115672) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114808566) (lf 972867685371592740) (lf 17114808566) (lf 17114808566))) (node (node (lf 88521223397525) (lf 7527082324569524437036) (lf 88521223397525) (lf 88521223397525)) (node (lf 137451504287898) (lf 125358956118106) (lf 137451504287898) (lf 137451504287898)) (node (lf 14832738461) (lf 8781442887394336833544) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 101161378644024) (lf 3457325) (lf 3457325))) (node (node (lf 3557138469) (lf 9371909858729212428340) (lf 3557138469) (lf 3557138469)) (node (lf 117111747289221) (lf 1130493675819008012) (lf 117111747289221) (lf 117111747289221)) (node (lf 1958119) (lf 6124994653782087483412) (lf 1958119) (lf 1958119)) (lf 3457381))) (node (node (node (lf 112711552868493) (lf 136351925076026) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 125356808634426) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 1130504672680280102) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 7231871359099246788634) (lf 1728691) (lf 1728691))) (node (node (lf 954862087519248530) (lf 136355146301546) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1098977826827436180) (lf 8486484170782192386124) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882133) (lf 6272559592575707807752) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 8781442903887011250214) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 9150449846254446313516) (lf 2214846491) (lf 2214846491)) (node (lf 35738356228145) (lf 128657893703776) (lf 35738356228145) (lf 35738356228145)) (node (lf 53332690018337) (lf 972852292611670024) (lf 53332690018337) (lf 53332690018337)) (lf 3211583)) (node (node (lf 8412526040113556504708) (lf 7896044233139708969014) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457663258818) (lf 1103472078591655956) (lf 126457663258818) (lf 126457663258818)) (node (lf 15436906696) (lf 7969732111551181389844) (lf 15436906696) (lf 15436906696)) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 126454307012636) (lf 1335429) (lf 1335429)) (node (lf 3288637449) (lf 9371900852629469298742) (lf 3288637449) (lf 3288637449)) (node (lf 1663051) (lf 1130514567211335702) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 909808493958610964) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214731789) (lf 126457528238156) (lf 2214731789) (lf 2214731789)) (node (lf 1071953480082866342) (lf 9371927879724791709760) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14698586323) (lf 138000520953904) (lf 14698586323) (lf 14698586323)) (node (lf 17114783959) (lf 7453313356075991760928) (lf 17114783959) (lf 17114783959))) (node (node (lf 50029725442067) (lf 9371765730346996776988) (lf 50029725442067) (lf 50029725442067)) (node (lf 1107986125593821334) (lf 128657088397396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136903762026697) (lf 6125057697579801018376) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227927) (lf 972868785286086694) (lf 3227927) (lf 3227927))) (node (node (lf 10625756967207516209168) (lf 125355869110316) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1728707) (lf 1130488177992351752) (lf 1728707) (lf 1728707)) (node (lf 15369789603) (lf 675616915288408076) (lf 15369789603) (lf 15369789603)) (lf 3260753))) (node (node (node (lf 10000343173) (lf 117659824472116) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 9150620988537844842550) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982156300482) (lf 1130493677161185312) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 140203773452463) (lf 747680007824130070) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 9371864833728054919240) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 138001863180350) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056413) (lf 747687704405524516) (lf 2056413) (lf 2056413))) (node (node (lf 981886983952629915) (lf 8486511165991677591580) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105565532897460) (lf 9150621006130030886998) (lf 105565532897460) (lf 105565532897460)) (node (lf 1126020867820175514) (lf 747672310303211528) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3326241) (lf 909828284765159480) (lf 3326241) (lf 3326241))) (node (node (lf 11208532131) (lf 105565196386356) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853827) (lf 134699301863432) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906676933) (lf 6789149493632830849036) (lf 15906676933) (lf 15906676933)) (lf 3391835))) (node (node (node (lf 109960827576452) (lf 123157516910646) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390292645) (lf 8486421110491804434490) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 134701180764196) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007267) (lf 6051252716781923729434) (lf 2007267) (lf 2007267))) (node (node (lf 10182981046450943836164) (lf 136354475212896) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387139475112869924) (lf 9371954905720602493000) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 103367511432038939215151126) (lf 5903588682303826657288) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040449) (lf 7969903257133114802212) (lf 1040449) (lf 1040449))) (node (node (lf 121506572230805) (lf 8043600165833586163756) (lf 121506572230805) (lf 121506572230805)) (node (lf 69823350956091) (lf 9371981937213971415130) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690001999) (lf 7969822176946659196936) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391797) (lf 972885277557686334) (lf 3391797) (lf 3391797))) (node (node (lf 55528357404677) (lf 9371927873127721943092) (lf 55528357404677) (lf 55528357404677)) (node (lf 7822338331541218279556) (lf 1103478675124649996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892519) (lf 693635710636474388) (lf 1892519) (lf 1892519)) (lf 3408231))) (node (node (node (lf 918820095555379332) (lf 128655746220096) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288719403) (lf 9150639005135377612858) (lf 3288719403) (lf 3288719403)) (node (lf 1958095) (lf 134701315129382) (lf 1958095) (lf 1958095)) (node (lf 2007253) (lf 828746999200677914) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 139654620758136) (lf 1237015) (lf 1237015)) (node (lf 34638441930775) (lf 8486529206778466173004) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287332425) (lf 666607517010395144) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 828753596270444582) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 8043699245025388494892) (lf 2080595991) (lf 2080595991)) (node (lf 4362592289) (lf 136354743648356) (lf 4362592289) (lf 4362592289)) (node (lf 123709890961569) (lf 6051198665889813790732) (lf 123709890961569) (lf 123709890961569)) (lf 3350935)) (node (node (lf 3691372583) (lf 8633913996089433210934) (lf 3691372583) (lf 3691372583)) (node (lf 1646665) (lf 1130504671472320532) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 6789149498030877360148) (lf 1925227) (lf 1925227)) (lf 3424633)))) (node (node (node (node (lf 1597603) (lf 139648446742556) (lf 1597603) (lf 1597603)) (node (lf 1333096278577676296) (lf 117659958689846) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 58829979639883) (lf 1130493676758532122) (lf 58829979639883) (lf 58829979639883)) (node (lf 1067481769849749676) (lf 693636810148102166) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3288473609) (lf 117661971955796) (lf 3288473609) (lf 3288473609)) (node (lf 4362477615) (lf 125357211287616) (lf 4362477615) (lf 4362477615)) (node (lf 14430134467) (lf 138000521101360) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 87967238963232) (lf 16577650871) (lf 16577650871))) (node (node (lf 10404368998033204142098) (lf 9371810766343270563868) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279136309) (lf 139652204838996) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117015867454570708) (lf 7231862342004387381256) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195163) (lf 7231952435987167510576) (lf 3195163) (lf 3195163))) (node (node (lf 106113677893777) (lf 136350985551916) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 1103473177297993736) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 693631313797922828) (lf 15772442819) (lf 15772442819)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 126455917625396) (lf 11074117765) (lf 11074117765)) (node (lf 837765199746654370) (lf 136351656640566) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1053962173398212802) (lf 137999447212064) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1144045712696787118) (lf 7969822184643240591382) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10403094675) (lf 139652339056726) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 8043744296414825070664) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237829) (lf 138004682096702) (lf 121510599237829) (lf 121510599237829)) (node (lf 137455329968348) (lf 6789194542823244169252) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 18143888236565) (lf 9150620974244193681436) (lf 18143888236565) (lf 18143888236565)) (node (lf 136352328261812) (lf 136353804124246) (lf 136352328261812) (lf 136352328261812)) (node (lf 14832853205) (lf 6494019600652427411464) (lf 14832853205) (lf 14832853205)) (node (lf 3408169) (lf 7453367412465659838520) (lf 3408169) (lf 3408169))) (node (node (lf 11476983971) (lf 8486421107193269551156) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 137997836861448) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 7231952416195958210572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162463))) (node (node (node (lf 1155085) (lf 1490998) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 117660227125306) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464460) (lf 1103500666968145956) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023651) (lf 6125057707475405668378) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670547) (lf 1867876) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387139475112755220) (lf 9371999941716876279880) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14564384919) (lf 7453115184498247565320) (lf 14564384919) (lf 14564384919)) (node (lf 3162371) (lf 972867685774458916) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682637) (lf 9371765739143089799212) (lf 121506840682637) (lf 121506840682637)) (node (lf 34638576148511) (lf 136354072559706) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364451407) (lf 74773099429896) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522869) (lf 972885277557784644) (lf 3522869) (lf 3522869))) (node (node (lf 99517413499013) (lf 9150611980239078457396) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167501956) (lf 137998105182220) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911015) (lf 720657308400746516) (lf 16040911015) (lf 16040911015)) (lf 3285391))) (node (node (node (lf 385055) (lf 116561655005256) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 8043681241621995257920) (lf 3154468903) (lf 3154468903)) (node (lf 12396576851988690042896) (lf 1103512761730449446) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 6789140497428692369440) (lf 8121147495) (lf 8121147495))) (node (node (lf 1252047977422446610) (lf 7379508363183486566428) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 93696104703966975552176150) (lf 9150639015030982262860) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691792317210438565960) (lf 6051207670890045292552) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162383) (lf 909818389160509478) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 8412670155297269645356) (lf 6375596055) (lf 6375596055)) (node (lf 12953518256) (lf 9150639029324633423974) (lf 12953518256) (lf 12953518256)) (node (lf 15101264032) (lf 6789068428839538032652) (lf 15101264032) (lf 15101264032)) (lf 3227973)) (node (node (lf 100067236438178) (lf 7822284278442500816950) (lf 100067236438178) (lf 100067236438178)) (node (lf 48933703852041) (lf 1130514567077117972) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630361895557480490) (lf 7969741118750436147220) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 100066027552796) (lf 286725) (lf 286725)) (node (lf 3288653861) (lf 9150449851752004452406) (lf 3288653861) (lf 3288653861)) (node (lf 1777865) (lf 1130491477466808342) (lf 1777865) (lf 1777865)) (node (lf 129207851638955) (lf 792714904586289172) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695889) (lf 1638472) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 7896161332227578953792) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 138000118300714) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 7969732118148251156512) (lf 7986798647) (lf 7986798647))) (node (node (lf 100066162565266) (lf 7084369465202851627036) (lf 100066162565266) (lf 100066162565266)) (node (lf 100617327796375) (lf 9150548947436481200212) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441764553) (lf 7231817306008113594376) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326223) (lf 882796791798988838) (lf 3326223) (lf 3326223))) (node (node (lf 87971601793174) (lf 117659287601196) (lf 87971601793174) (lf 87971601793174)) (node (lf 1597507) (lf 139653681234026) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 7969660049559096819724) (lf 6778806339) (lf 6778806339)) (lf 3244363))) (node (node (node (lf 2483101701) (lf 125355869110316) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702001000833058) (lf 9150566945342316298294) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 12175328519692063694914) (lf 137999044558874) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13503584176538181550126) (lf 7969732112650693017622) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9731940489) (lf 128657088397396) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 9371999937318829768768) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 1130514569493037112) (lf 1744981) (lf 1744981)) (node (lf 16711884985) (lf 6272640672762163413028) (lf 16711884985) (lf 16711884985))) (node (node (lf 120407194837147) (lf 8043735265026314502172) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023605) (lf 9150566962934502342742) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232909840411) (lf 8781388844198808289288) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 882802289357127728) (lf 3375389) (lf 3375389))) (node (node (lf 1008894837821505680) (lf 8043600170231632674868) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55530505183301) (lf 1130500272620437512) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848542244) (lf 7453205258689818394636) (lf 195719848542244) (lf 195719848542244)) (lf 3424599))) (node (node (node (lf 7231862348606289805445) (lf 102266795671606) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 8633941019886220738618) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1103473179177041956) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 1071939182068744214) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 1785946) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 8265123239698251857992) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406036) (lf 16845094992) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826438225983) (lf 828752496758816804) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279039888305635340) (lf 6715425585324827770924) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414162721943142426) (lf 123159932829786) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101304989) (lf 7453277314084833198088) (lf 15101304989) (lf 15101304989)) (node (lf 3260715) (lf 909828285167910968) (lf 3260715) (lf 3260715))) (node (node (lf 8338730055520019054755) (lf 8265105214304626065460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853765) (lf 1130485979237498892) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911075) (lf 972854491232206860) (lf 16040911075) (lf 16040911075)) (lf 3375461))) (node (node (node (lf 9887797121271134814221) (lf 123157785346106) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 130303739076749) (lf 9371927876426256826426) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 1103478676869480486) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 7969732114849716273178) (lf 2056371) (lf 2056371))) (node (node (lf 117110136283269) (lf 136354877866086) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296319140) (lf 116561923440716) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 5903624711100845686792) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 6789194543922755797030) (lf 3178761) (lf 3178761))) (node (node (lf 990878240020267148) (lf 9371783753541599313964) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96114251527134608588390430) (lf 9371972933313251541088) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658223678075989245982) (lf 972852292208951304) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440955) (lf 118753564754000) (lf 3440955) (lf 3440955))) (node (node (lf 1026919682631049378) (lf 7084387493895012302902) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503909059) (lf 1130488178797658132) (lf 15503909059) (lf 15503909059)) (node (lf 16711983305) (lf 6789140490831622602772) (lf 16711983305) (lf 16711983305)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 119857237147676) (lf 548899) (lf 548899)) (node (lf 3288653833) (lf 9371864823832450269238) (lf 3288653833) (lf 3288653833)) (node (lf 119310502109321) (lf 1130500273559961622) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444022773874507946) (lf 7453367392674450538516) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 113261375897744) (lf 117661435084876) (lf 113261375897744) (lf 113261375897744)) (node (lf 11745452199) (lf 8265123235300205346880) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 138000118562858) (lf 6107586627) (lf 6107586627)) (node (lf 16712130775) (lf 7231871362397781671968) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870386419851410) (lf 8264961085922410414108) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1107986675685277846) (lf 9150593983432754987092) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 136903762043081) (lf 6789122469836043321352) (lf 136903762043081) (lf 136903762043081)) (node (lf 3277077) (lf 972868784883367974) (lf 3277077) (lf 3277077))) (node (node (lf 10625756950164884652048) (lf 8412724198492798189612) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161584323) (lf 1103463281693196296) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 6051207673089068548108) (lf 15504023779) (lf 15504023779)) (lf 3178833))) (node (node (node (lf 4630618117) (lf 100067638165556) (lf 4630618117) (lf 4630618117)) (node (lf 96218878664867) (lf 9371954895824997842998) (lf 96218878664867) (lf 96218878664867)) (node (lf 129207314784459) (lf 137999044821018) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203773485263) (lf 7453232285785140805654) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11879456905) (lf 119861129461846) (lf 11879456905) (lf 11879456905)) (node (lf 105564995960976) (lf 7822338331533634011208) (lf 105564995960976) (lf 105564995960976)) (node (lf 1531272257522515988) (lf 1130522266074546232) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056411) (lf 7453232293481722200100) (lf 2056411) (lf 2056411))) (node (node (lf 120409073868947) (lf 8265105201110486532124) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297269) (lf 9150593984532266614870) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510733373595) (lf 747672309095251976) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211553) (lf 972874282441506864) (lf 3211553) (lf 3211553))) (node (node (lf 1335331) (lf 102266661453876) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 1103489669972656136) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676963) (lf 738667310071709708) (lf 15906676963) (lf 15906676963)) (lf 3277145))) (node (node (node (lf 1188989885118226436) (lf 116560447045686) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 26941055082509) (lf 8265042167208377647162) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 1130500274499485732) (lf 121509793849485) (lf 121509793849485)) (node (lf 1666396739890462770) (lf 909809593470238742) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1220629) (lf 126458870415456) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 8634085142770878251080) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 138004682096734) (lf 1761367) (lf 1761367)) (node (lf 17114808558) (lf 882795692287361060) (lf 17114808558) (lf 17114808558))) (node (node (lf 88521223397517) (lf 98967589650476) (lf 88521223397517) (lf 88521223397517)) (node (lf 137451504222362) (lf 9371972930014716657754) (lf 137451504222362) (lf 137451504222362)) (node (lf 8265136760400524181660) (lf 828737102388068360) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3522861) (lf 1071957873766563896) (lf 3522861) (lf 3522861))) (node (node (lf 6778363941) (lf 8265123228703135580212) (lf 6778363941) (lf 6778363941)) (node (lf 125907840311429) (lf 1103473177566429196) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 6051225691885624573972) (lf 16040911015) (lf 16040911015)) (lf 3506533))) (node (node (node (lf 112711552835717) (lf 139650460008506) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 9371972912422530613306) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 137999849865254) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 747682205907861530) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 954862087049461892) (lf 139653681234026) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098979476296204436) (lf 9150566957436944203852) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287348809) (lf 6493920521460625080328) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 828753595062485030) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 9371810775139363586092) (lf 2214846487) (lf 2214846487)) (node (lf 35738356228129) (lf 136354475212896) (lf 35738356228129) (lf 35738356228129)) (node (lf 6510338129) (lf 5534689831825006821388) (lf 6510338129) (lf 6510338129)) (lf 3244351)) (node (node (lf 1026919682631049348) (lf 8043618185729653817398) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126458200129730) (lf 1130494775867523092) (lf 126458200129730) (lf 126458200129730)) (node (lf 136354878750920) (lf 738671709057744916) (lf 136354878750920) (lf 136354878750920)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 128653330300956) (lf 1597573) (lf 1597573)) (node (lf 3825508361) (lf 8043744286519220420662) (lf 3825508361) (lf 3825508361)) (node (lf 50032947060803) (lf 137998776385558) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676941) (lf 972858889278717972) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 1671244) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 123158187999296) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1103489672657010736) (lf 14295916739) (lf 14295916739)) (node (lf 17114783927) (lf 828750297735561248) (lf 17114783927) (lf 17114783927))) (node (node (lf 50031738724379) (lf 7527109337371195686940) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 9150639019429028773972) (lf 1515577) (lf 1515577)) (node (lf 136904298930377) (lf 6272631650169745866760) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277079) (lf 6789194546121779052586) (lf 3277079) (lf 3277079))) (node (node (lf 106113677910173) (lf 128654404042796) (lf 106113677910173) (lf 106113677910173)) (node (lf 1859779) (lf 1130491476527284232) (lf 1859779) (lf 1859779)) (node (lf 15772475619) (lf 6051225687487578062860) (lf 15772475619) (lf 15772475619)) (lf 3342673))) (node (node (node (lf 11074084997) (lf 119858847760436) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 128655075131446) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053955576194228418) (lf 1130494776672829472) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1144045712696983758) (lf 8781397859094644441110) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1812111379) (lf 128657222615126) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 8265096218100487585864) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 138002265882686) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007277) (lf 8781397866791225835556) (lf 2007277) (lf 2007277))) (node (node (lf 981886983818403986) (lf 123155772080156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1116998273120780468) (lf 128657222615126) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9224362949183415074970) (lf 7969741112153366380552) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162407) (lf 101160438972472) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 8043681235024925491252) (lf 11476967587) (lf 11476967587)) (node (lf 125907571876035) (lf 137997836746760) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676901) (lf 7231871351402665394188) (lf 15906676901) (lf 15906676901)) (lf 3440987))) (node (node (node (lf 13422895236) (lf 125356540198966) (lf 13422895236) (lf 13422895236)) (node (lf 97318390292621) (lf 112162668904506) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097464516) (lf 137999715647524) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007251) (lf 6125039693076896153626) (lf 2007251) (lf 2007251))) (node (node (lf 10182981059645083369476) (lf 139653010145376) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1387139475112869908) (lf 125357748158536) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14564384979) (lf 6051162634893771505672) (lf 14564384979) (lf 14564384979)) (node (lf 991329) (lf 909817290991157284) (lf 991329) (lf 991329))) (node (node (lf 121506572230797) (lf 8412535047308448284716) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356211759) (lf 128657491050586) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701911) (lf 828737104535552008) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424565) (lf 118753162035262) (lf 3424565) (lf 3424565))) (node (node (lf 99517413499043) (lf 123157382692916) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412634141899923931268) (lf 1130500272888872972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911075) (lf 693635711844433940) (lf 16040911075) (lf 16040911075)) (lf 3391851))) (node (node (node (lf 918828891648401540) (lf 1572928) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719399) (lf 9371999934020294885434) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 137999850012710) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007221) (lf 84668704079898) (lf 2007221) (lf 2007221))) (node (node (lf 47832446984211) (lf 6862963500321660567580) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772698647) (lf 125358016593996) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769429) (lf 7969660047360073564168) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260685) (lf 7969822193439333613606) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 8486421102795223040044) (lf 4228112411) (lf 4228112411)) (node (lf 35737953509409) (lf 139653278580836) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101296856) (lf 6124985642184786214924) (lf 15101296856) (lf 15101296856)) (lf 3547567)) (node (node (lf 6912663591) (lf 102266795671606) (lf 6912663591) (lf 6912663591)) (node (lf 48933703852101) (lf 134700107022356) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 747678906165018644) (lf 61030076604459) (lf 61030076604459)) (lf 3449251)))) (node (node (node (node (lf 106663500726404) (lf 98967589650476) (lf 106663500726404) (lf 106663500726404)) (node (lf 1333096279248764936) (lf 9150548930943806783542) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 58829979607107) (lf 1130494776270176282) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 693636812295585814) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 119860995244116) (lf 5435957257) (lf 5435957257)) (node (lf 4362477613) (lf 126456722931776) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 138000521216048) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 7969876233336327274528) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426501156891) (lf 8412634117704157593628) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362543159) (lf 8265123247394833252438) (lf 4362543159) (lf 4362543159)) (node (lf 1117012018962530504) (lf 7453223270889304653832) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3244315) (lf 7453313364872084783152) (lf 3244315) (lf 3244315))) (node (node (lf 123705863938193) (lf 139649520484396) (lf 123705863938193) (lf 123705863938193)) (node (lf 42336097181763) (lf 1130494775062216712) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772442787) (lf 6051252709085342334988) (lf 15772442787) (lf 15772442787)) (lf 3473749))) (node (node (node (lf 13221601413) (lf 128654940913716) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981860438178) (lf 139650191573046) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1679437) (lf 1130514567882424352) (lf 1679437) (lf 1679437)) (node (lf 1144045712428351662) (lf 8781478923887937257494) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12013707411) (lf 123159932829786) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 8265105225299742343240) (lf 12550840499) (lf 12550840499)) (node (lf 121510599237781) (lf 1130534361507938372) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089087) (lf 7969786163542802956324) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236557) (lf 128653330300956) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 139652339056726) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 6789167505832317108232) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 882806687403638840) (lf 3457321) (lf 3457321))) (node (node (lf 12013854883) (lf 112162266251316) (lf 12013854883) (lf 12013854883)) (node (lf 117111747322053) (lf 1103512759717183496) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 7453313345080875483148) (lf 1892455) (lf 1892455)) (lf 3277151))) (node (node (node (lf 42334217805837) (lf 136351656640566) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 8265123232001670463546) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 137999715909668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 6493992588950267789338) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283283) (lf 136354743648356) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740197) (lf 136352864600136) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 630578719991365640) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195139) (lf 6494019617145101828134) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 7084387488397454164012) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823216705591) (lf 139652607492186) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451359) (lf 7453367386077380771848) (lf 69825364451359) (lf 69825364451359)) (node (lf 3359031) (lf 107758448410692) (lf 3359031) (lf 3359031))) (node (node (lf 125906229502117) (lf 128654940913716) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893181635) (lf 1103500665357533196) (lf 13893181635) (lf 13893181635)) (node (lf 16577781927) (lf 720657309608706068) (lf 16577781927) (lf 16577781927)) (lf 3309935))) (node (node (node (lf 647215) (lf 117661166649416) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 109964048269376) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 1130534359494672422) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147479) (lf 738678303980027936) (lf 8121147479) (lf 8121147479))) (node (node (lf 1252047979033116695) (lf 7527082315773431414812) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 101717107957927) (lf 136353133035596) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900403601495457864) (lf 7969669054559328321544) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3211535) (lf 91264834322470) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 116559775957036) (lf 6375858207) (lf 6375858207)) (node (lf 12953518240) (lf 136354877866086) (lf 12953518240) (lf 12953518240)) (node (lf 123709823844512) (lf 666609714825691148) (lf 123709823844512) (lf 123709823844512)) (lf 3342661)) (node (node (lf 126455515504802) (lf 8043645207327418089526) (lf 126455515504802) (lf 126455515504802)) (node (lf 1477229061658452036) (lf 1103500665894404116) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 131407546245291) (lf 747678908312502292) (lf 131407546245291) (lf 131407546245291)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 109961632350236) (lf 548869) (lf 548869)) (node (lf 3825524773) (lf 9371810780636921724982) (lf 3825524773) (lf 3825524773)) (node (lf 14564270217) (lf 1130493676490096662) (lf 14564270217) (lf 14564270217)) (node (lf 9224444023324234498250) (lf 7231952420594004721684) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1433759) (lf 136352864600136) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 116561118134336) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1130511270018580522) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 738678306127511584) (lf 7986667575) (lf 7986667575))) (node (node (lf 117658348609682) (lf 7527091322972686172188) (lf 117658348609682) (lf 117658348609682)) (node (lf 135801968320663) (lf 119860995244116) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762043093) (lf 6051252706886319079432) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178773) (lf 7969876236634862157862) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 9150548925446248644652) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 139654620758136) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 666609716973174796) (lf 7181492323) (lf 7181492323)) (lf 3260747))) (node (node (node (lf 4630585349) (lf 128654404042796) (lf 4630585349) (lf 4630585349)) (node (lf 10994736874783114616866) (lf 9371927874227233570870) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 129206509478091) (lf 1130514567479771162) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773485287) (lf 738672808569372694) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10805715085) (lf 1736788) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 136352327729216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972369477) (lf 134702523088952) (lf 48933972369477) (lf 48933972369477)) (node (lf 1121531563521802424) (lf 6494001601647080685604) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102814874558611) (lf 8265096193911231774748) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120639541) (lf 8412724221582542372950) (lf 8120639541) (lf 8120639541)) (node (lf 1558297154224275530) (lf 6272640657369000624136) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440925) (lf 7969876242132420296752) (lf 3440925) (lf 3440925))) (node (node (lf 1008911880453079196) (lf 8412535051706494795828) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55531042054213) (lf 1103483072902791176) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 720652911562194956) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178841))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 9371810782835944980538) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104516) (lf 1130494776941264932) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811091) (lf 7453367393773962166294) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 136354072559706) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 8634058121173113978952) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 138004682096720) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204511772910) (lf 7969822192339821985828) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1279038238836817932) (lf 6862999537914772619308) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 102816351084699) (lf 9150593986731289870426) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832804045) (lf 792708306576998408) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 909828286107435064) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 1130488178260787212) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892579) (lf 972854491634925580) (lf 1892579) (lf 1892579)) (lf 3391845))) (node (node (node (lf 95118293082253) (lf 128655343566906) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 123157785346106) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 1130500274633703462) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 6789149501329412243482) (lf 1859795) (lf 1859795))) (node (node (lf 810733704834072708) (lf 139653412798566) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098979476296319124) (lf 117661435084876) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348821) (lf 6051198663690790535176) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 7453277330577507614758) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489035404) (lf 7379562415175108132908) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 96114251522628260181950494) (lf 126458870415456) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843297) (lf 74773099577352) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 1026915284114751620) (lf 7527109351664846848054) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503909071) (lf 1103469879568367636) (lf 15503909071) (lf 15503909071)) (node (lf 136354878750920) (lf 738671706910261268) (lf 136354878750920) (lf 136354878750920)) (lf 3473779)))) (node (node (node (node (lf 1161964990027153412) (lf 123155772080156) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3825524745) (lf 116560447045686) (lf 3825524745) (lf 3825524745)) (node (lf 13490495625) (lf 1130504671606538262) (lf 13490495625) (lf 13490495625)) (node (lf 15906726117) (lf 882786896194338836) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187857) (lf 123158993305676) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 119859653066816) (lf 16040452267) (lf 16040452267)) (node (lf 6107586579) (lf 1130534359763107882) (lf 6107586579) (lf 6107586579)) (node (lf 16712130743) (lf 7453232291282698944544) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 8633895967397272535068) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 125358553464916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622493385) (lf 720650712538939400) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162391) (lf 91265773994022) (lf 3162391) (lf 3162391))) (node (node (lf 87046201075363972919820304) (lf 123156845821996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 1130484879457419272) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 7231799293808627335180) (lf 15772459235) (lf 15772459235)) (lf 3211601))) (node (node (node (lf 4630683653) (lf 105565196386356) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 125356540198966) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509461699) (lf 1130534358689366042) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203773485231) (lf 747680006884605974) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11879587985) (lf 123159664394326) (lf 11879587985) (lf 11879587985)) (node (lf 105564995944592) (lf 8265060189303468556360) (lf 105564995944592) (lf 105564995944592)) (node (lf 1531270608053633044) (lf 138001058086968) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056379) (lf 747687703466000420) (lf 2056379) (lf 2056379))) (node (node (lf 837756402579759250) (lf 8265123215508996046876) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136902151184567) (lf 9371972927815693402198) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126020867820241098) (lf 7231871349203642138632) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3244321) (lf 96763332132912) (lf 3244321) (lf 3244321))) (node (node (lf 2885984291) (lf 9371783757939645825076) (lf 2885984291) (lf 2885984291)) (node (lf 97926681079912863791333380) (lf 1130511267736879112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789637) (lf 7969732107153134878732) (lf 15369789637) (lf 15369789637)) (lf 3342681))) (node (node (node (lf 9664798852) (lf 117659958689846) (lf 9664798852) (lf 9664798852)) (node (lf 1351106279510458404) (lf 109963645616186) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886871693) (lf 1103483074781839396) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023669) (lf 7969903249436533407766) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 128657893703776) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 123158724870216) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 5460866824533992112136) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040505) (lf 7969876235535350530084) (lf 1040505) (lf 1040505))) (node (node (lf 121506840682651) (lf 6863008545114027376684) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126002723126591642) (lf 126458467762266) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690034775) (lf 7453313342881852227592) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 972878680890736696) (lf 3244337) (lf 3244337))) (node (node (lf 6778429477) (lf 119858847760436) (lf 6778429477) (lf 6778429477)) (node (lf 125908377182341) (lf 1130494775330652172) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023655) (lf 6125012668180596998164) (lf 2023655) (lf 2023655)) (lf 3539301))) (node (node (node (lf 112711552966797) (lf 119859653066816) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 126456320278586) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695947) (lf 1103489671985922086) (lf 1695947) (lf 1695947)) (node (lf 2040053) (lf 828746997992718362) (lf 2040053) (lf 2040053))) (node (node (lf 7822230220957683957892) (lf 2031736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 9371927886321861476428) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 6789068426640514777096) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 7231952430489609371686) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 8043681230626878980140) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 139653010145376) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 5682263784414951669772) (lf 53332689952801) (lf 53332689952801)) (lf 3277119)) (node (node (lf 1368103) (lf 8412553067204515938358) (lf 1368103) (lf 1368103)) (node (lf 126458200178888) (lf 1130496974890811412) (lf 126458200178888) (lf 126458200178888)) (node (lf 16644882632) (lf 6272640663966070390804) (lf 16644882632) (lf 16644882632)) (lf 3375481)))) (node (node (node (node (lf 1335443) (lf 1277980) (lf 1335443) (lf 1335443)) (node (lf 3825606665) (lf 8265105215404137693238) (lf 3825606665) (lf 3825606665)) (node (lf 58829040083011) (lf 1130534358420930582) (lf 58829040083011) (lf 58829040083011)) (node (lf 15906676909) (lf 972858889681436692) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 136353133035596) (lf 5435957261) (lf 5435957261)) (node (lf 3288719405) (lf 9150593972437638709312) (lf 3288719405) (lf 3288719405)) (node (lf 14295916691) (lf 1130514568956166192) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 87966299439136) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738707987) (lf 8043618171436002656284) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953558581) (lf 9371999948313946046548) (lf 35737953558581) (lf 35737953558581)) (node (lf 9150593986187843240136) (lf 6493992579054663139336) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3326231) (lf 828755795293700138) (lf 3326231) (lf 3326231))) (node (node (lf 123705863954589) (lf 9150638997438796218412) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161633475) (lf 1103472077786349576) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 6125012663782550487052) (lf 15504007363) (lf 15504007363)) (lf 3375445))) (node (node (node (lf 13221568645) (lf 123157382692916) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 9150639002936354357302) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053962173398221003) (lf 1130496975696117792) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1144045712696983726) (lf 7453313350578433622038) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1812127763) (lf 1753174) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 116561655005256) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785989) (lf 16844980286) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007261) (lf 6789167521225479897124) (lf 2007261) (lf 2007261))) (node (node (lf 981886983952621714) (lf 9371954881531346681884) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136351858475188) (lf 9150639020528540401750) (lf 136351858475188) (lf 136351858475188)) (node (lf 1126020317460381850) (lf 747672311242735624) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227943) (lf 972878680487870520) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 109963242962996) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 1103500665089097736) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369543845) (lf 747674510265991180) (lf 15369543845) (lf 15369543845)) (lf 3473755))) (node (node (node (lf 13422952585) (lf 126456051843126) (lf 13422952585) (lf 13422952585)) (node (lf 130304007577771) (lf 9150503897146556252218) (lf 130304007577771) (lf 130304007577771)) (node (lf 990904631520952460) (lf 1130514568150859812) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007219) (lf 720660606935629850) (lf 2007219) (lf 2007219))) (node (node (lf 10182981059645553156100) (lf 126459138850916) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11363446580124630417428) (lf 9371972920119112007752) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 119311441748119) (lf 6124949611188743929864) (lf 119311441748119) (lf 119311441748119)) (node (lf 991297) (lf 972867685371740196) (lf 991297) (lf 991297))) (node (node (lf 88521223348365) (lf 100067101294636) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956087) (lf 9150639022727563657306) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701855) (lf 8781478916191355863048) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473717) (lf 6308888638) (lf 3473717) (lf 3473717))) (node (node (lf 125905692565667) (lf 9150593965840568942644) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670170696942895236) (lf 137998105034764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007335) (lf 6051252713483388846100) (lf 15504007335) (lf 15504007335)) (lf 3441003))) (node (node (node (lf 918828892453707908) (lf 136352327729216) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228259887) (lf 136351925076026) (lf 4228259887) (lf 4228259887)) (node (lf 53331750363153) (lf 1103500667102363686) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 6125057710773940551712) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 7527046286976412385308) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 126457528238156) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 666607517949919240) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 828753597209968678) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 112161729380396) (lf 6375596059) (lf 6375596059)) (node (lf 4362477601) (lf 9372063007504822370404) (lf 4362477601) (lf 4362477601)) (node (lf 123709823844512) (lf 6272559594774731063308) (lf 123709823844512) (lf 123709823844512)) (lf 3178821)) (node (node (lf 10847144912193109418018) (lf 9371783759039157452854) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120437257) (lf 137998641905684) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098538) (lf 7231871355800711905300) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3473785)))) (node (node (node (node (lf 1089541) (lf 105564659515436) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 8486484158687564480566) (lf 1400875) (lf 1400875)) (node (lf 12175256455500821782594) (lf 1130496975293464602) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 69826438324327) (lf 6125057705276382412822) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288604689) (lf 123159530176596) (lf 3288604689) (lf 3288604689)) (node (lf 3288702993) (lf 9150620994035402981440) (lf 3288702993) (lf 3288702993)) (node (lf 14698569923) (lf 1103512762401538096) (lf 14698569923) (lf 14698569923)) (node (lf 8120901689) (lf 7969903254934091546656) (lf 8120901689) (lf 8120901689))) (node (node (lf 10404369013426501148690) (lf 8486421093999130017820) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 66524816023607) (lf 8412697199984778100822) (lf 66524816023607) (lf 66524816023607)) (node (lf 1117015867454570696) (lf 738665111048454152) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3277083) (lf 828759093828583472) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454621) (lf 9372062976718496792620) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530236715075) (lf 1103475376321282056) (lf 55530236715075) (lf 55530236715075)) (node (lf 8634112179769926238370) (lf 6125039685380314759180) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490133))) (node (node (node (lf 11074183301) (lf 1474612) (lf 11074183301) (lf 11074183301)) (node (lf 1053944579064430763) (lf 7896071256936496496698) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 44535388921925) (lf 137999447359520) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372022478413690945710) (lf 909809593067487254) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161191059) (lf 125358956118106) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 117661166649416) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 138002265931850) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523735135) (lf 792723700679311396) (lf 8523735135) (lf 8523735135))) (node (node (lf 15944730714125) (lf 9150638988642703196188) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 9372062999808240975958) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853149) (lf 765686708812726280) (lf 14832853149) (lf 14832853149)) (node (lf 3162411) (lf 7969876246530466807864) (lf 3162411) (lf 3162411))) (node (node (lf 15235080355) (lf 9150503893848021368884) (lf 15235080355) (lf 15235080355)) (node (lf 125907840344261) (lf 1130534357481406472) (lf 125907840344261) (lf 125907840344261)) (node (lf 1612353545167495266) (lf 828739302619283468) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3318163))) (node (node (node (lf 9887652997286160605188) (lf 139650191573046) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 97318390243469) (lf 8486484160886587736122) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097415308) (lf 1130534359360454692) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023603) (lf 7231862351899992031258) (lf 2023603) (lf 2023603))) (node (node (lf 99516339626117) (lf 139653278580836) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 139651399532616) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134423) (lf 7969624018563054534664) (lf 14430134423) (lf 14430134423)) (node (lf 3227907) (lf 6789167522324991524902) (lf 3227907) (lf 3227907))) (node (node (lf 720662262378037388) (lf 7527109346167288709164) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823216705567) (lf 9372063002007264231514) (lf 69823216705567) (lf 69823216705567)) (node (lf 105784551419033653416149022) (lf 882780299124572168) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408183) (lf 972885277960503364) (lf 3408183) (lf 3408183))) (node (node (lf 125905692565637) (lf 9150639001836842729524) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430052547) (lf 137998105296908) (lf 14430052547) (lf 14430052547)) (node (lf 16711999717) (lf 6125057704176870785044) (lf 16711999717) (lf 16711999717)) (lf 3482023))) (node (node (node (lf 1216014783430770704) (lf 123158724870216) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 7449468971) (lf 8265060184905422045248) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502259728) (lf 1103478677137915946) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147447) (lf 7231862355198526914592) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044239291965458) (lf 98966515908636) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 101717107957911) (lf 139651667968076) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900407449987498056) (lf 5903651732698609958920) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244303) (lf 972868784883220518) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 9150539918246993887276) (lf 10805829787) (lf 10805829787)) (node (lf 12953452704) (lf 139653412798566) (lf 12953452704) (lf 12953452704)) (node (lf 1859683) (lf 7231790286609372577804) (lf 1859683) (lf 1859683)) (lf 3408201)) (node (node (lf 126456052375714) (lf 8265006136212335362102) (lf 126456052375714) (lf 126456052375714)) (node (lf 14564270277) (lf 137998642167828) (lf 14564270277) (lf 14564270277)) (node (lf 131407411962059) (lf 6494019607249497178132) (lf 131407411962059) (lf 131407411962059)) (lf 3416479))))) (node (node (node (node (node (lf 286739) (lf 116558702215196) (lf 286739) (lf 286739)) (node (lf 2617548809) (lf 112162400469046) (lf 2617548809) (lf 2617548809)) (node (lf 1646729) (lf 1130494776001740822) (lf 1646729) (lf 1646729)) (node (lf 9224444023324234498218) (lf 828743700665794580) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1695903) (lf 139651399532616) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 9150539929242110165056) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 1130514568553513002) (lf 5839151171) (lf 5839151171)) (node (lf 17114800375) (lf 6494001599448057430048) (lf 17114800375) (lf 17114800375))) (node (node (lf 117659959222418) (lf 7822239228152575868956) (lf 117659959222418) (lf 117659959222418)) (node (lf 828762948696850582) (lf 9150566961834990714964) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123709622509769) (lf 6125039683181291503624) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195157) (lf 882796792738512934) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293661) (lf 119858310889516) (lf 53330676293661) (lf 53330676293661)) (node (lf 1614019) (lf 1103458883646619656) (lf 1614019) (lf 1614019)) (node (lf 6913024067) (lf 8781316788803793485836) (lf 6913024067) (lf 6913024067)) (lf 3342667))) (node (node (node (lf 1409392645) (lf 1409068) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380318609451) (lf 123157516910646) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 120410282221763) (lf 137999044706330) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994831) (lf 6272640665065582018582) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879456909) (lf 136353669906516) (lf 11879456909) (lf 11879456909)) (node (lf 105564995961004) (lf 139650862661696) (lf 105564995961004) (lf 105564995961004)) (node (lf 48933972254741) (lf 138001057972280) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089211) (lf 6789149506826970382372) (lf 2089211) (lf 2089211))) (node (node (lf 120407060603027) (lf 116558702215196) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120705081) (lf 8634085150467459645526) (lf 8120705081) (lf 8120705081)) (node (lf 1558297154224275482) (lf 6494001586253917896712) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490077) (lf 882802290296651824) (lf 3490077) (lf 3490077))) (node (node (lf 1008911880453079184) (lf 100067638165556) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042086981) (lf 1130504670667014152) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 7231862344203410636812) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211609))) (node (node (node (lf 4899020805) (lf 109963377180726) (lf 4899020805) (lf 4899020805)) (node (lf 26941055131661) (lf 7822320309438543102010) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 1130496975964553252) (lf 130305886871749) (lf 130305886871749)) (node (lf 811059) (lf 882787995705966614) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 139652607492186) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 119860189937736) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 138003205570648) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204511772910) (lf 8781478931584518651940) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1279039888305586188) (lf 7379508371979579588652) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 137451504287914) (lf 9371954915616207143002) (lf 137451504287914) (lf 137451504287914)) (node (lf 14832803997) (lf 7969786148149640167432) (lf 14832803997) (lf 14832803997)) (node (lf 3440941) (lf 972878680488017976) (lf 3440941) (lf 3440941))) (node (node (lf 55528357404707) (lf 9150548929844295155764) (lf 55528357404707) (lf 55528357404707)) (node (lf 125908377247941) (lf 1130491476795719692) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007335) (lf 6051207677487115059220) (lf 15504007335) (lf 15504007335)) (lf 3424613))) (node (node (node (lf 112710479126669) (lf 1523770) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693907620) (lf 9371954898024021098554) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 1103483074916057126) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 747682204699901978) (lf 1859763) (lf 1859763))) (node (node (lf 954848892909928580) (lf 1917034) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002839869819446395028) (lf 9150548943038434689100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603593) (lf 6124985639985762959368) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227913) (lf 7969786164642314584102) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 8043645201829859950636) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 9150621011627589025888) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 1071931485487497224) (lf 53332690018385) (lf 53332690018385)) (lf 3162431)) (node (node (lf 1026919682161262724) (lf 7822257256844736544822) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117661570236610) (lf 1130491477332590612) (lf 117661570236610) (lf 117661570236610)) (node (lf 16644882660) (lf 738671708118220820) (lf 16644882660) (lf 16644882660)) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 125354795368476) (lf 1204357) (lf 1204357)) (node (lf 3825606693) (lf 9150539923744552026166) (lf 3825606693) (lf 3825606693)) (node (lf 14564270217) (lf 137998776123414) (lf 14564270217) (lf 14564270217)) (node (lf 15906726093) (lf 7969876226739257507860) (lf 15906726093) (lf 15906726093))) (node (node (lf 1140957193) (lf 125358016593996) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 9150566950839874437184) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 134701986070576) (lf 14430150867) (lf 14430150867)) (node (lf 17114783975) (lf 747685504442744864) (lf 17114783975) (lf 17114783975))) (node (node (lf 50029859676187) (lf 100066027552796) (lf 50029859676187) (lf 50029859676187)) (node (lf 1107986675685179542) (lf 126458065109076) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 136904298930389) (lf 7969714090555602108424) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211543) (lf 1071947978161913894) (lf 3211543) (lf 3211543))) (node (node (lf 10625756967207516225552) (lf 9150593961442522431532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1663171) (lf 1130485978969063432) (lf 1663171) (lf 1663171)) (node (lf 15369789635) (lf 7453160222693544607756) (lf 15369789635) (lf 15369789635)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 109963242962996) (lf 9463472261) (lf 9463472261)) (node (lf 129204361732267) (lf 126456051843126) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314768067) (lf 1103472079396962336) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773452495) (lf 7969741119849947774998) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1204243) (lf 125358687682646) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 112163608428616) (lf 1466419) (lf 1466419)) (node (lf 1531272257522401300) (lf 1130534360702631992) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056429) (lf 7969741127546529169444) (lf 2056429) (lf 2056429))) (node (node (lf 981871590655615122) (lf 9371927859933582409756) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136902151184565) (lf 126458199326806) (lf 136902151184565) (lf 136902151184565)) (node (lf 1126020867820241050) (lf 7453232278088559411208) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3277089) (lf 972874282844225584) (lf 3277089) (lf 3277089))) (node (node (lf 2886000675) (lf 8633941016587685855284) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115943860034904068) (lf 1130514566271811592) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789605) (lf 738667311011233804) (lf 15369789605) (lf 15369789605)) (lf 3359067))) (node (node (node (lf 109960827576452) (lf 119858981978166) (lf 109960827576452) (lf 109960827576452)) (node (lf 1351104630041640972) (lf 8043699252721969889338) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793800333) (lf 1130504672546062372) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056437) (lf 972859988790345750) (lf 2056437) (lf 2056437))) (node (node (lf 10182836931262867980292) (lf 1835104) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339638464533) (lf 9150593976835685220424) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856315822162) (lf 5682227753418909384712) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1040481) (lf 882795693226885156) (lf 1040481) (lf 1040481))) (node (node (lf 86322065875085) (lf 7084369473998944649260) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244535) (lf 9150621008329054142554) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 828737103596027912) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375413) (lf 1071957873766678584) (lf 3375413) (lf 3375413))) (node (node (lf 55528894341157) (lf 9150566944242804670516) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 1130496974353940492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 6493947549655459119124) (lf 16577781927) (lf 16577781927)) (lf 3359079))) (node (node (node (lf 774704907479523460) (lf 125357211287616) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433647) (lf 128655343566906) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 1130514568285077542) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 7231952423892539605018) (lf 2007269) (lf 2007269))) (node (node (lf 954862087519248516) (lf 2080894) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34638441930791) (lf 123158993305676) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882121) (lf 666607515802435592) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 7453313359374526644262) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 109962706092076) (lf 6375612447) (lf 6375612447)) (node (lf 4362592305) (lf 9372063005305799114848) (lf 4362592305) (lf 4362592305)) (node (lf 53332287299617) (lf 5903624713299868942348) (lf 53332287299617) (lf 53332287299617)) (lf 3309887)) (node (node (lf 3691307043) (lf 8486340043499488362550) (lf 3691307043) (lf 3691307043)) (node (lf 126458200178882) (lf 1103483073708097556) (lf 126458200178882) (lf 126458200178882)) (node (lf 16644866248) (lf 6494001592850987663380) (lf 16644866248) (lf 16644866248)) (lf 3408249)))) (node (node (node (node (lf 1597587) (lf 136349911810076) (lf 1597587) (lf 1597587)) (node (lf 1333096279248781348) (lf 8486466144289054965814) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 58829979623499) (lf 1130491477735243802) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 6272586621870053474326) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731785) (lf 139651667968076) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622125) (lf 9371954901322555981888) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 134701986218032) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 972865486348337184) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404224882845128286226) (lf 8043645193033766928412) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825655861) (lf 136353669906516) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627905638600) (lf 6789140484234552836104) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3162395) (lf 828755796233224234) (lf 3162395) (lf 3162395))) (node (node (lf 123708011454623) (lf 9371999926323713490988) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 1130493675550572552) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 693631312589963276) (lf 15504007331) (lf 15504007331)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 125356405981236) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022243) (lf 9371999931821271629878) (lf 129205167022243) (lf 129205167022243)) (node (lf 1053962173263995074) (lf 1130500274231050272) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1076488969238724782) (lf 828744800177422358) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10134659219) (lf 136353804124246) (lf 10134659219) (lf 10134659219)) (node (lf 3691405347) (lf 9371900862525073948744) (lf 3691405347) (lf 3691405347)) (node (lf 117112149942421) (lf 16845094974) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941725) (lf 7969759141945038684196) (lf 1941725) (lf 1941725))) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (node (lf 136352328261814) (lf 9371999949413457674326) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305051) (lf 8781397851398063046664) (lf 15101305051) (lf 15101305051)) (node (lf 3260711) (lf 101161378496568) (lf 3260711) (lf 3260711))) (node (node (lf 15235063971) (lf 9371846808334429126708) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 1130522262853320712) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 792710506539778060) (lf 130307497435301) (lf 130307497435301)) (lf 3490139))) (node (node (node (lf 109960827576452) (lf 128655075131446) (lf 109960827576452) (lf 109960827576452)) (node (lf 95119232770189) (lf 116560715481146) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 137999715794980) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 720660608143589402) (lf 2056439) (lf 2056439))) (node (node (lf 99516339626131) (lf 128658162139236) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387137825643986964) (lf 128656283091016) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577667287) (lf 7231754255613330292744) (lf 16577667287) (lf 16577667287)) (node (lf 794689) (lf 90166262366244) (lf 794689) (lf 794689))) (node (node (lf 121506840682645) (lf 9150404810258172526636) (lf 121506840682645) (lf 121506840682645)) (node (lf 34638576148527) (lf 9371999951612480929882) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451415) (lf 972852292208803848) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506485) (lf 118753564753982) (lf 3506485) (lf 3506485))) (node (node (lf 125906229436579) (lf 9371954894725486215220) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 1130514566540247052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 6125039689778361270292) (lf 16577847527) (lf 16577847527)) (lf 3457387))) (node (node (node (lf 647185) (lf 139650862661696) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 139650460008506) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 137999850127398) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 6493992592248802672672) (lf 8523817079) (lf 8523817079))) (node (node (lf 1252030385236402194) (lf 94568469331996) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 93696104730989123407855654) (lf 128656551526476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769417) (lf 8781316786604770230280) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 8781478932684030279718) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 9150503889449974857772) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 128658296356966) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101296800) (lf 6493920523659648335884) (lf 15101296800) (lf 15101296800)) (lf 3195205)) (node (node (lf 127005875298467) (lf 7527136373262611120182) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166948361) (lf 1103489670777962516) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545428901930) (lf 747678907372978196) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539321)))) (node (node (node (node (lf 872488965) (lf 116559775957036) (lf 872488965) (lf 872488965)) (node (lf 58827026571307) (lf 8634058111277509328950) (lf 58827026571307) (lf 58827026571307)) (node (lf 12175328513094859710530) (lf 1130500273828397082) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 61030076833871) (lf 6789140491931134230550) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5436088337) (lf 125358553464916) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 128655746220096) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 1130534360165761072) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264353848) (lf 909815091967901728) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 87421711769747) (lf 9150503880653881835548) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639543) (lf 8634058128869695373398) (lf 8120639543) (lf 8120639543)) (node (lf 1117015867454554312) (lf 7969732104954111623176) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293467) (lf 7969822198936891752496) (lf 3293467) (lf 3293467))) (node (node (lf 123708011454609) (lf 6863008549512073887796) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021443) (lf 1130496974085505032) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 720652910354235404) (lf 1876069) (lf 1876069)) (lf 3539285))) (node (node (node (lf 13221666949) (lf 136351522422836) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578930204834) (lf 8043645209526441345082) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535388921869) (lf 137999447474208) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 972859988790198294) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 126458467762266) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 9150548940839411433544) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 138002266046538) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523735103) (lf 828752495550857252) (lf 8523735103) (lf 8523735103))) (node (node (lf 18143888187405) (lf 136349911810076) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629418) (lf 8412724223781565628506) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305045) (lf 6789194527430081380360) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 882806688343162936) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 116560312827956) (lf 12013887651) (lf 12013887651)) (node (lf 112713432342661) (lf 1103463281961631756) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400242012121219110) (lf 882782498147827724) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342687))) (node (node (node (lf 9887797112474236461060) (lf 116560715481146) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 130304007577765) (lf 8634058113476532584506) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1103475378334548006) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 7453223280784909303834) (lf 2056419) (lf 2056419))) (node (node (lf 117108525670533) (lf 128658296356966) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 8265096220299510841420) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650839) (lf 630578720930889736) (lf 16577650839) (lf 16577650839)) (node (lf 3260675) (lf 765703200279183398) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489084564) (lf 8043618180232095678508) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 96111964126363120197550110) (lf 125359358771296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658228184424664121374) (lf 882780300064096264) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359035) (lf 111056983294026) (lf 3359035) (lf 3359035))) (node (node (lf 125906229436549) (lf 136351522422836) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430101705) (lf 1130534357749841932) (lf 14430101705) (lf 14430101705)) (node (lf 15504023753) (lf 6272631656766815633428) (lf 15504023753) (lf 15504023753)) (lf 3359091))) (node (node (node (lf 1302673) (lf 125357748158536) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 112163071557696) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1130500274902138922) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 7453223284083444187168) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782145171) (lf 9371756723147742019612) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 8265105231896812109908) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987481672) (lf 6051225685288554807304) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3260687) (lf 91265773846566) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 8043744281021662281772) (lf 10805829783) (lf 10805829783)) (node (lf 106115221553312) (lf 9372063008604333998182) (lf 106115221553312) (lf 106115221553312)) (node (lf 6913040483) (lf 7453151215494289850380) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 126456052433063) (lf 8633941017687197483062) (lf 126456052433063) (lf 126456052433063)) (node (lf 1646789) (lf 1130534358286712852) (lf 1646789) (lf 1646789)) (node (lf 131407411962027) (lf 7969759133148945661972) (lf 131407411962027) (lf 131407411962027)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p32711 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c3b886f6a1d3308c432c6a70d521ab443246f58e8a1ef437a506b814e097483550c3a186439e35386a910e323ac3688870a1cb097415646e18dc21e4a432c8eb10ca0d4443850e383720a2c12050c3a17a430c866c32d2199438685988eaa1b720ec45180cd1025430e85e80cb21b61aa461090c3064a0b3c4748c191fd23f045c8820d042a306c60f828721bf06c486ec5d103f5436e327866306520b9286cc28703f11cee3ee873aa1af003c01790bf82ca04ca85ed0bf217a1a9c354885706b623aa86ac07f2095434e31c8c14a1a30a1c7ff50cf84223062862c6b1010a01fc0be90d1054942fe35686a910c942f63548857217e42f43548870a17b193c35586630d5a42f46118ca106f605f4862813501720b9285ed0cf1f0e0cd407890bd196d434612e8164a19f0cbc866d0c121971aa485950c98b9607fa863c5d103fd4316354831710751ec63fe87b0a1871aa44ed50c18d4e1aa447550bd8d56195c35386a90cc223ac460854f0aae233485e88b2a17f1a9c35486d111d542f628484e08fe31fcc3f850bb8e0201f27c3cc2303d6303a3cbc7fd0f2d2a8e15982d2946f02ac82549ff86ce1aa435689ff21763e1a4ffc6a70d5227fc1a7835b154527fe35386a9146e0d444ff50bb86aa27c285cc19d06f942de15982d0a16b41dc65950b18d521ab485850b38d9a23a2858c23f047a00540428ffaa15f05f481b50ada07e0e020f5c18103d542a635586ad215142ae35586ad003e00845ea8bf5215302e40a78132a14f0ad41ad8340a07f029481f47078e0e1fec37250a5983a17cc6124f7b9ef62e42851c6a70d52172c31a50a188ce41ea84fc211188942760519060a1371a9c3548638a133426484d8bc102722f1284dc13f02762f8a84ccbe7182e04f45e35097810618e284ac6a70d5218d2849c0870c71424617081e08c431bfc39b807d0c4207d2840c07d20521cfa39ec7f90e7941c68409071179d3f060198fc0a11f1aac3548fb9190d4236234846b211741dc65f50898fd61cd2843c0f71811421604c80931711420e101820b172d42061258247188d41fe39686e78fd61b9a83ec52318ed41ee7dc8c6ea0f301f482280fc8ebf1ffc3af50778d561aa47dc5075813a02645c950738a46322a838c245179141be3fd86eea0db13642b950138c96404c3e146bd8d7a2d5a835c03900dd41a63fd873ea0cf06741c0506580fa017c831c6f90ff21bb2830c02f00dd417e027905d8d6200bc01881628dc301f43708702a0b71bf403e505982aa068282bc0150481415681b8c36a0a71aac35484691f723252828c8e111de1874473504f81524052826c71101ed412e018804c9f5f00c47d75049a08a01f2821d04300f9411e3f5871095371aa43538aa7153e187454d50458e221fac37e50438dfe3eb407b504182e205d4609503f82aa401a386c7f90e191c763ec871ca07b0d9c0c4503b83f20bb407b503982e203da81bc14b20491cce3fc8732a06b1fec38c503384da40c60d98240a05f4014665502d80fa40ae38c90298ff61bea813c18900fa402e8058728a04b1ab43558130a04701fc15250218146013280fc0b70205407638687f90dc5406e0c480cf20331cac80bc7fb0e0d4056019804ca0271ffc3ef5011805e01323e9c7fd0fa507ae35686ab2019078e0f1801103d5403e2058052a01b02fc09a500b8ff21be2804c137027204ec5ff8bdf200f00dc03750058d561aa423390039f723302800cc5d1fff06c40fc4ffd802600640f04ffb8d5a1aac09a4ff98d9a266a7fbc671077615142604fe39fc61d7a7fac6710a0a1a927f9c1bb037a19aa033c06708b93fc608981409fdf1fbc3a8c7fd0ea13fae3398fea9fdb1a042674feb85720b927f4c68d0cda0cb43524fe79f4a006a7f2c66d091e141407084c28eb71ffc3ad4fe38ffe1d3a7f0c48309551f8e3f1864a8f331fcc3cc47af8f5e1ffc39146c78d4e1a1c3634fdf9a9634ec19e8d008f6f1a8c2bd47658f6e1f043b24fdd8f2a3f6e3ff87ae9fb306742bd4fd78a4e192c3d987f30fc51e863ff87a09fab1ab41a4834b058e08ea392c7250ea71fcc3a94fd3890a149a7e8c015002e16727e7c1c1051a08ea7e6c28b04753f2e2a28613078e114a246c483091a0eac00687750ff21b627e4c4e71f8f12042544fc5801e005c1e84fc3815601327dec53f1f793f0620780529f7f15047dec37903493eee16f80bb01c93df61c78f7c9f7311b41c784389f6f17143354fb581ca00540f3434d8d5a0d323b3c7f90ecd3ece35386b89f63020c04381a29f5f02a40274fad8fb21c4a7d5c3e91f5317142e6866a9f4f0aec1714fa5836a06dc3354fa38d2a11b41f44fa188da0f9a7cfc2e101c93e76054817f03413e6e05e84a09f33150422c4f978cb219942704f9581523e4e0bf81a29f2302a40264f8f85c203ba3dcc7f90f713e3605b80e68353150422e41a5835201fc0d24f8b8c2e1ae27c4c66d0d0e1a927c3c6a70d521ab45394f858bde17a434486a49f0710340284f8186ee0aaa7bfc2890c753df623684309ef72ebc2918bb89ef3126424d86690ca60b8c7bbc1df03ae006a7bac6610ca63dce2a486b89ee30a3411e4f6f837208e23e2c7fd0f893db620b8528818f031c0974f699ed22c247b5c4e916513da627684f316013d9e249849500353d960dc828b0401) (ReplayFast.packedGroup 6 0x21c04286a70d52087c8488be700fa09ec13e863919712f9e1a9902f02fa059c37c86fd0ff21fac394871101ee02c45f390e5219b1b5c0c54be7978e42a45f3509182fa1cde04b809b1879087e09b9095021a23040be81670d62016404781652272090c10f824900fa1be43fc872921d21cdc1bd81b1219a424289cc08f06a640bc0b3808700ba43f437886ef07e21fac3fd87110df603ec03e84cb04f609f465c85d907d92ff684a8353205e05f40b3807f010a1aac3568cb7187e322c04b827b227201f437c86fd0ff21fac37687290e22439407b836706da02bc00080b1193604cc5fe82a5026e42a4121805d17b944e635586a9222f445c89bcfb9197d445e04380850d4e1aa4234841519950d4e1a982ed03de31dc84a8c8b021a230404380850d561aa40fc8019180610e466590a18be632fa1a9c1ef02fa059c04286ab0d521ab488b90af18d630cc850912f226631848588241048600540d98133188a04dc1a987fb0dde01745e6910f226b084463243538df61cac03e8353031144ce0f7810d1182021c04286a70d5241dc63785f3226331ec2e4863ca25f007c0108bcd21522faa850c6ab0d524282896c46b18064012895c283191944a664182f11901449e65982f11945449684a8c471fff02147ff511785da445a800c2ed010a400288bc085218d40be0f7810d118207ac6039095181241dc60885f3180630527c7c56d08f9300e04380850c3f1a9c35484158b9618f20f7c10d118205f40f58167010e021435586630cae1a9c35486ad03da0c440f7861f1806303c609809704fe445c7c7902f00fa2f0c37c86fb0dfa007c3fc87fb0fd61bb436d8735040e301487f8c09035e10540fa81330b7604dc31e805d182a088436189f49f1f07ac30f820b1815187e0be80451f1e187c891c09720ea30da30fcf8f03de07ac331865703da0c4408688c102fa059c04380850416081c6488c9b186e312c30f87d90e261cbc889911d21c944862359004a23b1aac35386ad144a0d444f551138e5e1c4c0b386ab0d5a03dc07d80af0a9a04cc09b818a9f1f021403f82ab02fa081c87781ef02ce021c04286a70d521ab41b3911d04fe3e3c8908c4718b609040d58639222631743618362a24343fc64590ff02ce021c04286a70d5218e4646846b0d8601f41b186ff223f1f643b64c31986a43fc61850ef80fe021404b808f186243bc5e34f8f84fe07bc08688c102fa059c04380850d4e1aa430f87d90e261cbc3b683631f1e43960b386ab0d5a439288ec1ef021a23040be8167010e021435586ad1872314c04b90ff1906187c3ec87130e5e439607b8189015e43920f7c10d1182021c04286ab0d4e1aa40f782f50416081c6488c5321fe320c31c8cb9223717cc88ccfb91965402e03e900b031d40f603f8085055507be0f581ef041640f20f7c1eb205e2f0c00f8c13222e303c13f817d1806025c0b3808500fa1bec3fd86db0df21fe439486ed021a230403f86ab0d5a07bc20a8133026e062402e836704860a9220ac1eb02fa300c04386ab0d52005c05780b9087200345f08c11082a04fc02f502f83d6304c88b8c0f04fe05f4601809702ce01f437c87f90e5242a41038c05205e41aa88bc6ab0d52119c7dc8c10a1cb04dc09950c588ce01f281ecc9105ea302a817c13702fa07ac0b38c05180640f4862473782ce01fc04286af04d630c481e82a48c3f09e40d786a70d521bfc39b807d03ea16ec30f863d205d40c60468097011e305c5e2837721c9290e823871a93ff27fc5215029801a01f481486da8e8b1ef43a24c4b8d521ab4625903118fd445635386a9035e444c1af8363067a1b0c8868c2ca2271a9c354876b0ede1fac3de87350e0207d403e85bb08d64014144863ca223444461650ff836643fa888c33d19191de63f58778a21f1aa43568253047944361448638a2173fbc85b5109a0c601f2883c03904ae06cc0f051058df601f2815c33d00fa40ac08b47078042025c09c804b0e0e033a857c097011e30cc8578bcca20702cc0588c1b03d6301a880cc7f067a324287fc6a90d5a094411f50fd811e017402590fb8dce1bc287cc0b501ed43de19e8222a1eb12142a68526a1e715345b150f1842e1cec3fa50e98d621aac3568287054a01fc053813121cf3fec05c8164a19b1ac435586ad001e00f401c8133219704d40be8164a1871abc35486ad216709b413582850481425635486ad21c53e3e61f86c30c723102614c6cd11d5230685e90e7219a23023b0c7fd0ec12f8e04b816b031203dc823872c918321940f590bd0cc6195c1854865a1662304611837d10c923068618be311822e4459bc0311f2123068598c1f217a195c33082150416308460d82ff118213848598c1f042a308435386a90d46432c4754b358b960a3c84a48c1a166307c10a8c210d4e1aa461486a311822cd43668b3691831aac35386a911d623042ab8c2a985342cc60f82111832430c5f1803d0416306c0d8821518420b840f385b518461ac432786a90cc230a42608f8f11462194459819d09ca2332859d0c317c628dc5c890e9217a198c32b86a70d5242cc185832d21c142ce87490f1050e42ca878d0e9184642f435386a911d642cc17f8c21042630640d881fb0b9630b43618c2aa1671aa435388eb217a198c32b8309065a42ca877c25d055143b605682aaa1d7)) (q (ReplayFast.packedGroup 6 0x1b0c1b282ed03fe16ec3114a73867a1a9c35486ad14e541ee6098523182141ce66585232005414e829827b04fa187c65c5053a12a320c30f8c02a003300c800504d810e021435586a92136448488b50038d561aa480150318d561aa465b8fb90a4632ca817d073211d40162f98cb2a003320c13e8cb89fff090c1544cad897a147a62dc07f189f02141544c4b86a642540f78c459182429461644238be6108a618c6ab0d4e1b0c291892e980709ec8954b578dce1e3a3b5c76b19220d4c3b58b5720a6300c64f4a738be61afc539441b84f60cf4004800b023a106c1144b5786a642543b58c7f04f6059c03e86ff0fb21db40f7876b183e0d4c0b38087010a300c64f8c9b212a31fc13d833d0d561a9c35486ad0d86298c1b2852305da325421c801903f11dae1a98c0303de0d4c84a86ab0d4e1aa45ab8c231972320c65b876b21692d5e5ab8353212a27f4618908d06a642544fe8b57186207bc0b3807d0dfe1f643b68c450d8630ac645833d06be0bb47ff821118b531161a9909513fa059c03e86ff0fb21db45ab836305da0d846228211224931160f78353067a3ffc8674c3183de0d4c84a81672222332c802807d0dfe1f643b6835f042240025abc1ef06a60dbc5ab4c05848a258a5abd0950d561a9c3548c231972320c65b90b50be6148c3688b5698031be403e4be786da0cf44ad4be398060d4a4fed0e904ea320a1a9c087010a1a9c354863906a51cde19e8a5a86a70d4c310c62105020a0c635462198f609fc65c43538e6e18840bf80850d521ab41a98c7b188232e466589fd191a09040d9820718b927f60f78c2d02ce401403e86fb0ff61cfc38c807f0d561aa419e81af0446090c804811b0a46400a1a9c73703de1aac354835318ee32dc61589fd19160cf45f18469226d2f8e4fe8c8b035e059c35586a900fa1bec3fd873f045217cc89b49fd810a1aa435682410ffb06cc1038c5a86a718840bf86ab0d4e0d4c1be87fd17c627f46008c3318d631bc63286c317cd3006042820b040e312a5f3c36d0a462a425f1c1ef17911ff61a981ef0ffa2f2660d820b183d0d4e0f786ab0d520d4c4608c1b17923ee48524bc983de281687f820718310d4e310817f0ffa0d4c619820718610d4e235873702ce01f43fe89fd0dfe1f643dd86f90ff21bb4310817f03de021435486ad140a2f8c3618bc90a46321c11e910f04860d4c5eb4be3810a1aa43568c83047a443c121835317a92f26310817f02ce157c2b68c8903de021435886ab0d4e443c87f8161125e04ec1038bc8940b1ac435586a718d631bc63086c30a46443c0b08bcd027624ba4fec087010a1aac35486ad082210e400c8241211d1ff6235873702ce01f437f87d90eda18840bf86ab0d523ee40b386ab0d4e1aa43fe83710ed632ca1b8c6c3067a0dc41b047fd8d561aa435687fd1871240e2f98a5e8e6f18840bf87368ffb30ec19e85f30a46297a310c621010a1aa43568c070ffa302412081b3040e3012435c40309c1210e35386388ffb188404380850d4e1aa48698621182607bc60086ab0d4e1aa483b8c110ed7148c35ec5f30d791886331865701e22f9c4358c450ffa0c4417a827f03de059c043820d0416081c3108c2b1842307c60c90ff2062445460e4621840e082c17a827f02ce021c04286a70d521ab44218c3721de30c40d7833d13ea0d7c3b5876d0fd61f6439a862103ea2f8c6204843840e082c10682f5108640bc65683771935210e04286a710860cf46258c4f06ee27ec50281130a9e240c0ca89fc989f320487f8c4e8ffb21ac5f38c39041a082c6508c9106ee1ff2622cc4506ce21ac10587fd80fe02141558c908fc31ff43f0864a988b21ac07886630cae0c44622502f80fe021410582ab1935311617a86a710860d4442e48438d5a210a435c0f103de1aac33186570d52306c1888c6b18ee21ac1aa852320f50d5635586a70d5a44741a7835514c521ae04280870d4e1aa4435913093f71aac35386ad13f62a441ad8a3e90d731dc63581ef18361a9c35686c3188a318419e886a988b2f9c6198c77010a03c463586c30cc6195c18881ef1836021c35586a70d521ab41208019036610e46228c6f0a462a4451282f118d20ddc89a4f9f807a3e7a5fec33d06bd2fae043808521352f9e0c280f103de060a1a9c01f06a52f8e2dd863c86a704ec02e421f991a43fc62e41ef82ce021435586630cae1aa435681eb02fa07bc8178353043e0c448578c6b18ee30cc897913318c242c41208243002a04cc09b8be306da44746329113221e1f645e686f300b92f8e89790af03122f8c39791030fb22fac37990a900ba2f3210fcbfd225a42541a9902f02fa059c10f8c83186a025c848807d0dfa2f9c3f580012099424684a8087010a1a9c35482830c7232325f3d02f02fa425461a809719060d4c0b3807f010a1aac35686f90dfa1fe43f586ed0e521c4407b90e5015e0d9c1b6813318fe04dc1528be70486017210fd09106a640bc0b3821f000242ac07b827b2091087e8488353205e059c04286ab0d5a087c0998015015e03dc38987d90dfe01f413d827d03f6176465c421f82fa011410f9123043e43a409b8bfd06a640bc08688c102fa059c03e86f90dfa1bfc5f387f90fd61f6489c87290e221db4123822101f630dc648818b0aa60d92874c27b04e2324210fc13702ce) (ReplayFast.packedGroup 6 0x298c19e8c8921fe081c62b4781867a1b0453143538d4e1aa41a944238ff61e021b0c2850115002e08886ab0d520d8410f800b196e31ac0ba8fb91966187c3108cb900fa1bec3fd87190f021ff4801421f8d561aa42318461226d002e0b98361022207bc35586a70d5a187c310807d0dfe1f643dd800b18ee31ec3618a630abe0cf42b68c6118660a1408dc0ad0115002e35486ab1f7205cc03e86fb0ff61e0408886a70d5a046c1fc800b043e0cf4531842302e6044437d87fb0e320cf408e80af03de42d46648aed89b2041210fc6ff0fb21eec37d87fb0f0205cc0888aed043d002e1f8817300fa1bf43f587350df61fec38c81110d561a9c1c1800900160fa408e85bb03ea0d6c463411b8d521aac7dc86fb0ff61e0438c817302221a9c35690af19760cf4531811b026e083488a84238846331a88ac1ef0e6e44546574cbb8d521aac7dc86fb0ff61e0408886a7043e424465d5115815a445a35ec0ad03450d8608886ab0d4e1aa4044845f06c232dc0ba8fb908e232cc3108cb900fa1be437d87f90ff61bb43c09003000a445435e8c82a22b1aa43568413047a2f54121843f00c1400e211841d190610fc2098bd48ffb1aa43558fb91966044435886af070600241c281191962081c09b8c5307fe16d4020906b08b20f4a1b0c45f02221aac35386a90d5a05cc238862100fa1bec37f87fb0fb21e043dd8fb90ffa106c1b08aed067a108c5318cc78d8632fa576c6b10d561a9c3578cbb0d86157c239841d15da423c2098458997732fc645841d082610fc5ee4361822211c422f81730c4201f420d81ef0df61fec38c86ff0fb21eec89187fd07f20fc438087bd0fb61bf43f5873507060024005811d067a0d8426583eb0b7607d41ad862286c305cc22f80890d521ab41b085631826322c663824109b2445220dc6fb0ff61cfc38c81732006087c20d8cbaa24705cc22f8c770ad631ea3fec6a90d563ee437f87d90f761bec3fd878102e6117c08890af19761ff42b5c6c30ad6157a3fec45f011204443fe4cbb8df61fec3c0871902e6117c04181112006087c20e833d087610f421f811b19762f7c09b911d807601c23fec7fd197e108c64545638d86158a857c6f90ff21b8c857511786ee068239bc6b10aee044435586ad1996310410f856d0e6d445600a8104a22701f482280f8a21f1aac3548438a21b0a1c045510397b2104c64450ef87ea11da30fc6a70c3d105635386a90829433e2e4863286c305cc1b0508d81060224154421f991a425463d8207043d10561478414a0ef09d413f8c648c3f1aa48864361816a0bd483c41118d521aac7dc83610222026c6614413850a443a088c361197e32dc30f83611996044484a8a731915044630f8361199611a40b9828300fa1bec3fd873f18ee044464585f3067a06bc114411186c231dc30f8ccb08d205cc141807d0222082c64d41118df61fec36d86f90ff21bb41b086a90d5a0a14887823d04822f7412181ab003e0dc402e841302220032533c389014e11721b0c6a90d563ee41b04371803e01821b2c08305550d8630f852306c20d946438cb30a46330435386ad067a1b0c53b4365a12a0a1462543618a4632f404d861f198244840ba83652012321c13e807d0dfe1f643b6836086df32f435886a70d5a15dc61d856d14cd0d860f78cb304fa05d419e86c306e20d8461d808b015a0dbc64a43658a4632f404d861f198244840ba81ef010641dc643827d00fa1bfc3ec876d2062148c660827d02ea0cf4361836505da431c19e817504fa1b0c1b282ed06c20d9c29186b118de0dc417a8c3b20f60424836d06d034d41de29190098d521ab484a824118de06cc1038c548c3f402430f8289051e326c1058c768ffb1aa4356909504821ff463b504d8132023c5e950098c3e0a3c14485230d561aa47dc8c4aa00b1e2c23c4c4b992a082c6374be797ae09a43b5c24717cd187e35386a908e218e21a9c5bb08e218f20f7c1ef0c3e026c6138087010a1aac35486ad20ee1dac84d8353189632dc65f8ccb067a240a625c3530ed641dc35586a70d521ab46258a5f14c640243619004a0130214043861f0136426c6624c4b8c3e026c1a9833d19690d4e1a9861f01362f8e84a8c888ed7187c04d9077197a02140438353213641cc84a902f14e640c230fc353010e021435586a90ed63ee430f8c4a8ed71dac1a9909502ce021c042908d17c605fc829904d00fa1bec37f87fb0fb21c6439f87810eda1eec30f86a90d563ee435390cf216a402405a811d067a439665b90d38d7a32ca85acc15216a32e2867c6ab0d4e320c6048c8b191a1b0c2af86d706c62a441bb9128a16b02d419e811ca15f00140255009981e304420d842297c70d4c043808520a62f8c1a9904d211a42540b3807d0df61fec3c0873f0e32059c35586a92012046c08c8009215e0cf465c8fb9084632ca857c6ff0fb21eec6418c3519163234361855f0ada3222804c16700fe1aac3548137215640248578c391f7204e409d8cb317ea2f542f98037084210ec03850af8d561a9c35486ad067a298c52f8fb921431b0c8505009988232e4804833d048604740038222a1571aac3538c8319163234848c6c3118d1c0e381807ca11b0d4c84a8167010e021435586a92062414c817904d00fa1bfc38087d90f7a1db43ed8be31f7241cc19e8a73197e))) (q (q (ReplayFast.packedGroup 6 0x2432531c40700a127d6331865706221a9c356833d14c631bc6088cc105ea331c4fa4a638cc6195c1888bff17b20bd45398c148e6f300c39b811b0f020ddc5314c038a4641ec17a8c7697ff0cf45f1c6ab0d521ab44f589f10a4617cc6654bd994e631ea5e4c61f188a198c32b836f0622320c4fecc611812323417a86ab0d4e322c81789038d86289220dcc0705de30321b7c6b10836187c62289fd01560dbc3fe890320d90dbe20d861f188a0dbc6598b41a06232e42f98a5f996e30e435886ab0d5215dc65a856d16810dbe622833d14be29cc84586c306dd297e8398ccb0d62297a460c8c11f39240e33186571205299e82e804c94bf15dc52f8cc494c731ec1778cae94bf1aac356833d0f02296c2b68c4093fb002c35586a90d5a2ea45d78bbd067a17cc7bd8a5e92070ddc18487138e26040a460d05d1f211ff60828713801e3e42385c00b1726027c5d946218d561a9c3618523118d106e643861f183a322c29190aa80af00d402b4415805e40820f7c289055504463ec870a80171aac35481112232002c0888f8718461aac35681ef026a02bc00a841b13fa23043108c6b212a320c2b585f319720a3c20a87130ffa01f220ac45f08291ff637e87eb0e2240ea389c179196d188620d811104163242088c6a90d563ee400588c114c6044484a87fd03d62f8c5318111212a1ff435586ad03de04d405c80af002e005420d89fd03d6300c3108c1117f20084389807d224232fa389c6f90dfa1fe43f586e30e22012c07c80f707e2132c17687128c43298c08890950ffa1aac35681ef026a02e40578017002a106c4fe81eb180618845ec807c8c43002c460909514ce1be437e87f90fd61b8c38886210be62fb4843802105da012c07c83f109961c4e0fc808907cd188637e87eb0e221be43fc86e317fe008402580f907e2132c2e883ea8223002c088841b1896298c310841b17921c4c4818bd988ce11a46654903a162090c35586ad03de04d40579025026e27f40f5807d0df21bf43fc87eb0dda1c44481820b225e01745e68257213d240e60589fb18c91c4e38989029793002c5e44a6797b23052502cc9518fe17cc64f49fd83de025c04c905520991f6e2e581fa8ad743a44fe8c7e8837002c46086ab0d52187c20d8cb92236106c2b582851905106e30f81ef0d621aac35786a90836281484a82870fb61ff421a843914ce4432502c6ab0d523ee430f8621083607bc3318657140a07ac3ed8311050a07ac00586a70222240c389908b18de304436182f514751c4e35586ad03de04d405781eb0016230423485f318c2302417a80f70e261f6437f807d012e023c61a9037179d240e00581110d561ab40f78135015e07ac665900122421c4c3ec86ff120601f2502c00b183628143fe4903812e023c48147db8d621aac35687da8ffb002c622441b8016230435586a918261ff484a841b191217cc7dc8cbc8ffb002c60981110112187c0f786ab0d521ab43108c2703d604d400a80af04823ee43fe8cc89827022430f800b03de1aac3568111200642546018c13026a005486e50038016044430f8621013602240f786ab0d521ab460981eb026a005405782411f72332622f800b1182332403e86fd0fd61c4480085f318de27ec6085001982a27ec63d4cc988be318460482f500fa41148434c138136117c044800b11821aac35486ad185a3ee48528c2521fe104c11e8c19178a090c03e8023087e418c0304be382ee30546088bd98be630224fdc2f501ed240e620903717bd1f6e812813501721f6c045461f88e2187a3fec00b03de025c047809b187a2f6481b8c268fb7029c05681648ad7002c0f786ab0d521ab46118c8320ae04d2088c17702f6304c0f58c2a8017002c04d808f0132326465a811122050d561b68a3e82370d544fd400b8ad632d4005811182220cf408d400b8ad62f8c005456b843e298c088800b212a40043ed81730ad51f6e35586a91972320c7dc89028ad701f437f87d90f7642545318111021a1cdc2b587da8017002c3fe820b18d51ff60888a63041631ec3808c768fb744443fe47018d561a9c848400b8016298c08886ab0d4e324464f90911935188e03e87010f7a1f6c361862294c711c435386a9219d29763f087d0920732cc2f98b528ffb044408dc6ab0d5a2982005c00b050e046c22f821f21361ff23c0c6ab0d4e1ab419e86c314c5106e2388cc48237106c08d8cc28837046c005909502221aac35386ad196a1e04644411ba006106c005811b082a32dc84a81110e6f1aac35486ad1916332c7dc833d120632fa08dc41b00160a1c829807d212a044435586a70d52297408d8c8319723ee4869411b8836002c14381ef02361bfc3ec87bb0016425408886ab0d4e1ab439b86c314c6157c19e856d1869297600582872136106e801800b212a332408886ab0d4e1aa420d8c8319723ee4872441b80164254664900100fa1bfc3ec87bb02221aac35386a90d5a106c2b58c8b067a297c531861d0ba22972801c17302ea32da664c00b19770a1c85147fda242330a005c00b196a002c3fe861f02221aac35386a90d5a3ee46628cbb067a297c8508a6299771aa43558fb9198632ec8478285201132ee0f78cbb01160a146444cbb821a1ac405380ad220630f40b08c57827630c23fec00b02221aac35386ad08e2330c6398cc50d86) (ReplayFast.packedGroup 6 0xdf435886ab196a15dc2b683751515158e353884306a2282a2acc6a90d5a0cf44fe41a78c4215640c1800b034e2ebc6608cbf0d861bfc0058baf209e1c020d3c5630c4215640c1800b0eda240c38c81a717721bfe05486a90d5a413c4f8804c834f11a483b81730cc6195c29186c302360c440bf88c100161bfc05281a1034e04dc0aa8565171a157c05987bf02321dc439046ff922a4214040807d034e1bfc2b287d90f76157a3c0c00b173e3dec3c08bb892072464489476d80162ef448b8c9e8ac718840c1800b0ac62ebc6378c95209e287a380cc55192a1a9c35786ad190e099c19e8c048ac7060c31085590e3227fc1b3856313d6002c7bd87011771158e234891920ee05cc35786a90d5a245404080850ac6413c1368a67047d158e0058f7b17724214361807d0dfe1f643b687bb06c6158c17684cb0212240a4ffc91900162ef448bd04f122d246600586a90d5a2e8c054904f123227c6008802f218608fa48cc00b009a2e8a489c00b12262e8a48bcc7b0406317235fc6a90d5a281488089fe8c43060c1be855920ee188464a8c3b06da027465f8c3b198205cc35586a70d5a4484361807d1522291437c81130ff21ca40c6856d197918860c1855913e228fc0c1837d0ab2188420a800b0d561a9c5de8b931ef62ee41b686c3152118861be86b102c2245404086210d6205845208c41187e30c482590988c431a9c1b689170c422f7409d86bf1231245e3558ccb17be148c09d89169483002c5de8b9318062ee251fcc9f0c42326a48ac6af0d521ab4819823c8e7f0cf439f8a730446091c5ef4559922a1aa42ac828d0d4e424a48ac6af03061aa42ac828d0d5a08f412081b304da24540528a3d88e2022a48ac5590d5a0a3435482410366060c48a8c6f192a287e1018c54922b060c2ac86af0d520a34356823d048206cc136801106fa2454810800b21062e6a48ac6b10d561a9c3568c371936148c2bb8c990ada2a2c52d8351168d18e604380850c7115660c1907702e6002c38c8baf18de321c0d7833d122a27ac2ac496386d2278a2accc87192a1aac35386af0d5a09a45eb82470126257c11189630e7e1fec37d807d0ab232fa48acc87067a002c5d78c9506fa30ec1b6876b009f028c01786ab0d5a28fc3538a4500162ebc3588cbf0aae153c51e8a41009e15d23b5cc87192a1abc3568be68e6f1bfc03e435586aa105435886af0d5a09a40b08737067a245450f8523187e1dac5ee4a1f8d561ab451f895f06da091c5e349158d561ab461b8bd3193604ec29189148e6f1aac63f8bcf186a322c09d836d0a46245a1aac00b0d561ab45cf8ba317263dec19e83548e33060c38c873718c20cf44f889eb18ca318463986b10d5e1ab41348459179a10fc123895c93e31cdc630833d0306319435586ad06fa30cc1b6907d147d1cde0c187190e6e244e48989eb805e3e42489c6b10d561abc356826908b227ac19e891313e2326466182470a46257a489c6af04d21aac3568bd317ba148c489895e93e31aac356843f12ba293c1238523193527ae35782690d5631fc5e78c8b1912148c21f89711227413c838473783061c6483b837d12261cda027c507009d244e0b98913067a06bc4f886fb0ff61cfc111824313d527c64f88c99187a330c04e90c493e3118403e80a1013e30da4f5c02f01461ac4357906100e6417c200845292271ac42bb86ab18fe30d46458c8906da148c2b68a8a8e6f060c1be86b10d5e11640b086af04d21ac435586ad0aee1cdc19e89130a4624545278a5b147e257c02d8187178d1cde358857718fe2f3c61a8c8b191210fc1b6856d14f91c6683b817300162e6c5d98b9f17460284230833d035e01f437d87fb0e321cfc1118243048e09145c48b9700720dbc81f80a5171a01bc0598137022d0dbe19e89ea83071aa4356836f010a059c0c18c23184a306c13f8beb188a30b487f8413047a11a460c8bc5048600a439b861f012a309a39bc43f184d060e1b7808500161aa435687371752060c5ec8c8283071cdc4f88cb906de31ac65986630cae17cc52f8311181e002c5d4807f0c9e1aac33186a9030640c450f82f319420ddc02690d5066200cc1744a5f82fe297a5e4c0331f851cde1b780850016198c32b86a90d5a1cdc5d78c6f17fe0c4460882f517922f646434bc98d5a0cf44f949fd8be627fa39bc6630cae2ffc18889f106de021435486ad03061cdc1208bc91207002c35586a717362e3c5de8f7b17720bd4481473793fa0cf439b8be29807315c5c44bff86de05fc4f88bff00fe27d25ffc6b10aee002c35586a7177a3dec5dc8bb317261b0c2b68b4693eb101c02a49f197d60dba489c6ad17ba30fc661813b087e244a4f5c6b10aee002c35586ad1ef62ee45d98b930ada296a421c6ab0d521ab44f889eb082e27921b7c36f00162ffc5c8436f86de002c5ff8ba886df210c356836f0d520a1411e8243082643fc0b98bff001627d45d74bff86de1ab4354828517b32f2412049f580162ef423489f4979302ac533484386de11c435482851085299e008804c93eb002c5cd8bb3172e2e2413f8029087e243604a861fa21201821b7c00b0cc6195c1b783110c3e31145e489f5175232cc6358cb9181e02ac2f9890d05e632845338a5fa062297a533c0ab06ee299c0d0490d80162ea435586a90d5a27c450f811314ce)) (q (ReplayFast.packedGroup 6 0x2c5db473580162eca38bc00b175d1c4e0058bac8e23002c5d3470b80162e8a380c00b173d1bf60058b9a8df7002c5cb46f980162e4a377c00b171d1b060058b8c8d7f002c5c4464f80162e422b5c00b1751158e0bf901e8ab3166400d441b8c1e1ae220cc7dd0e91104e0bf810286df185c133435d82fe1c4a1a9c7410fd61c4415243518c2e114a152c17305ea43e2122c01707d107ae3de876e834f08241068d428307060c71582f11ddd060e17a82ef1c69046e3b8878680fb1fe438b404f8016193c33186570d5e1ab4027810d03d6060c0d38379061642f403e8baf196632546518c11224e0da44f18245212a321c110811b04d2099c854802f014606c417281fd00a2177c0f34245834e060c03e8c9519460824637407d809e0434331865703d6069c18590bd00fa091484a8c830be62cd465c424580fa31ac0d3807d1942060c1048c9082371a9c356894f129a0d444ac407d809e07ac0c181a706f201f40be9037204a052408686630cae0c2c85e811b0832105c15290950ad60d4c35586ad026a00541b781f9048a0a3c17891290be632ba1a9c6af212a09a435386ad181a302c5f08bc318120da40138093048e25ac4ad835d0c3d0a96027810d0cc6195c0f581a7061642f40c1837900fa05f481b86b10d5e0a9422c824480fb013c0c181a706a601f21b7c6b10d5e116203ec37900162ea45d18ba704ea01f484a82091735069e0c1804f00161aac35681a702fa04d40078f91175e2ea40be9025029204dc81b81eb00162e8c5c7908517122e3413a8177004e0dbc02e86ef0ff61bec2ac436f8016090c12390b1173d069e027800b0826013c005836f0306069c84a856b06fa013c1a9807d83d6002c5d19075171e2e4c0bb836d08362e340588bb908ce01f437c86fd0ff21fac3948711031e03dc07c82ed0a9a046a2acc07d08ce2ee220dc00b173e2e8c35386af21522e24134824712d61b045dc41a7809e002c0d3841386a62ea20d3c04f0016069c1b7c353175d069e02781eb0cc6195c188818306fa069c1a9c41306de1ac4026902100fe0d4a209c0b921aa3fea0d3c11b021a42f420c907703d6002c5cd8ba320ea2e3c17a817700fa1bf484187eb0e22069c5c682e10661069e05880f68307060c143804f03d61aac33186570d5a069c0be80ad026a005486c8f810615069e027800b0826013c0d38183212a002c5d78b9f19762ef45dc86c30be643020c1c6ab0d5a013c0c1817d026a003c05681eb0cc6195c188800b083601345d4441b8d561ab40be8135001e02b481b810d217a07ac0268558848b091408d42a5854a106a2acc00b0d621aac3578b9b175e2e3c17a884f082e11644244183809e060c0058413834e2ea21b7c0310d621aac35690d686a705948124183809e07ac33186570622060a122c41704890a9617882f518d109162b189f68307060c0d3c0ab0d621aac356804d2022003c01890be8307043485e81eb00161aac3538b9b175e2e4c5c7827f02da0bd40c18bbd08d217cc5cf90b121fe104c1218b9717120244014861f082e28943618bb88307002c35486ad05122ecc385846100fa1bf43f58735030607d40d581af04822e7a0c1c28906a5013e0c19095009e2cd4622404f834e060c027836f1922002c5d480a9212a320c65986b10d5e413c0268c5304ce00c4017905d006a09145fa8bd5054a32c21b7c00b175202a484a86af06dd069e380833d034e013c0c190950cc6195c356876b0e7e1db4460830b10861afc43285590f023042432c6ad195e30541b482f113c5210e14786630cae0c2c86447819946449c4b1476d81521ac43278663209e0154026803120ba0ba40d283390ed3144c2b9473f809e1dac0548701067a060c84a81a70ad605cc32786630d5e1ab41b38379209e01540268267002200c4017905d05d21db43c082ed17fa1da43fd873f192a2fe45eb9071027a23ca39fca73193e31740d6873e8f030cd42f081fc8edb1dac0c1804f0152013400887208ed71c0419e81a7030642543b6876b03051db6005878117791dae84a800b17461aac35786ad0e4206c45cb8267048a3dec4af4721851e1f6a380c1a703064254027800b173e02a46438c7f0d621abc827804d04ce00c4017905d006a2fb45e79071190a0a9622d813d088223d20d3c04f0306425435780ad0e02069c152836fa09e0dbc38cc0ad059f0a1c15442a580162ebc5398bbc834f013c0568183212a002c5cf90110306013c0059095173e413c05682870d5e0a940c19095179e002c5cf8c87009e1ac432786630d5e0ddc640904f188e0b8c0d3803120ba00d45f68c8508b604f4167844111f51c0665d8182854b09ac152437582fe022a1aac01907ad069e056804c809f013c65981a706e9013e0d3837d030642540058355175e325461d8c870ed60db419e804e8dff06c40f243558306069c1be909506a9069e0c19095034e32cc6418b35168118f68408228834f060c84a81a7179202ac14390950d5e0aa41b7d01104d5069e005836f173d060e31e81a70306306c60f800b1722413c1018c188c7b060c0d38c2306fa307c60b836d1856305c0058b91184a219435886ab0d5e309c2bb856d1516105c53e841508b1069e0c181a70c7a31ac648800b1752413c1018c528c7b069c0c1837519651886146863c86eb30e46488cb70a46) (q (ReplayFast.packedGroup 6 0x375409d8d709b1336246ca82f51b2d3e1e29b81a29f03072c6e84f7b85520df27b0c4170a493cf62558f3185a63be63ac879e9c7b1f242d04dd98396315a6e8c5810b45367e6e88e3d1bb204f46cf4e558ec21d726e8cdd11ca93a7e33986b88db306bc36c4e9d803e012c87d83709ce71a2c3524d99827e04e46cc4dd19ba204fc6cb4e3d827204ec6bd4e35851606e40fd4e2f850e350a715c03b00e5386e0df81c10cd5350e0d881fa968f0e1c5a34ccb886610e429d8c46999309fc0bd905a998f159c2b04cc5998a3d842b68e9c998b159c2b78e9e9987029c129807299833cf41fa8f46997f11c41f64cbd850a0aa265dc28504a232e60d98238996f1b3456e4cb399662e143688aa4996b1b344544cb38d9a1b545534c17892e305a658c5810b4d32be21f843d1af9328e305860f086132862a18572993f11c43624c9b803e10fc02f4c998a46107237ac2470de932561fc83f51c91324601e80ea8deb017437a8222991b05c405a8116929f00b44a74c8b9f723df43078606991302c405a8d6c990f0e1c01d845100e618541eb4a4382e2045c52180f8990b010400d4c838b2a1a5c3354c818b72184c30a807498ff022404181fb0022014263dc4d90217060405f810a87b311b41ec4c7782d6412407d4c738d1a0cac3524c6f8a02141c1e84c6b84c20ab60538072854f0ab404082a682af0dec0ab86b898cb0b041a34c618a9201b40b24c5d9de60bc47174c578afe168a62ac48109ca12aa629c7bf0f85312e29f84c0988f125c29740ef817204b2074c0ef001e03a2622c4911fed310624884c087b30e3c1f443cf879e004c1ec4c3f8eb20b4261ec6670b7130ee29c8491098530e63cb87c50b4219142544c378922131a61ac1db05d130ce15d82e898631a641854c2d878230ae24784c4984f0f042644c25891e130a611c3c70b71307e2c68604983b06741bd4c1b8a7610ac2964c198a7a305e094852e982b120c3d987990955304e2c8858f00353046248852c833719642dc4195833606540454c0f81c20ba2606c0cd0289302e32d86c8981314042b947238ebe1c8a603c2350c0d301611a834698071e243da4c0185660d0a5e7c28d179b06cc11d47f18fe21f520c1cbcf03062f3477c4bff8b0217e25fec4830a512fe6052808a97eb003c0f04bed870e0ff41f34a5d94ba16fa5f5c1890e5601725f3c2e1007a079a5f1cbe702e22f8a5f3cbe71c3205e47394be782ee05cc0bd8e1a97c705d40b98e4097c31c343764bdf827e01725eec27506da0d7a5ecc6730cde079a5ebc5930c092f562a1816497a700bc0384bcf830638f25e6c2f505e63cc25e3c181017e04b222dc61708b52f1606282bb02592f0e0558bbd806a3e0a5dcc181020527ee0bb89fa976f125c29b852c976702e40be814902592ebe0f181e5057a0b925d6c0950056110c0304a258c1a28925d3c0ad174e41622acc59b0ab1175e00b80bb017a0fbc2e9c5d30bae19aa5d4c59d0cd52e9e1bb80ad207e055401b826104ba01c45228ba38a8a19c435c4b9f8a8e1ae25cdc6930d890e461c983910cd52e5e13d902a8c7b09ec19e863c97270e341e84b918f8e1ecc2924b8f85121b125c6c2b905c52e262028050968f0ffc1f44b4188c61dfa59ac01501c92a4634886c89517007c1fa8443009629f687d805e94e7183c3044a5f85120aa20d0c0850341296e13e905a949f0cf40b98116948b039c07780bb05c52906281848f1fed28fe308826a8e5741bc3954a258b1a182250fc05d019e1c243784a0b85660cfa502c44300bd27fe2a284c293fb00640f349f78ade062a4f8c3ff07cd278e16d81e692d70e1c1e8496380320f4a4afcfa503c9256e33686b892b31dfc802494f894e0342006c1110019253626585bb07dd246619d8116922f11c41c383e892271b7c3a74903870e0ffc1ea48f3870e0f52460c61104d105660ac86b8871b0e341c5866a8fff00e4131845100e51fee0ba877e8ff31a4436247f38eb61d3a3f5c2630d710c3e1878104891b02dc7cf430f8d320c22183c3070cba0c3a245c48b09191fa67d184e08fcf026c87747e388c63e3a383c0b30e0d1f762a48fbe8fb3151c7de47d7807a3ed23e3c7f30fc51e8e3f987a28f831fcc3e346dd8fd61b723d4c7eb0f511c263f587088eff1fe460046d98ff21b623b9c7f90efd1d663b987588e971dcc3a5479d8f821e72393c7c10e4d1f3e3ee87d68f131f743c447c98fba1f2236fc7ff0dbd1efe3ff87ce8ee31dc43df47ad8ee21eb23c9c7710f251dee3b8877a8f771f643dd47ab8fb21eaa397c7d90e5d1b6e3fd86da8eef1fec3bb464b8fd2192a3f2c7e70c951f7e3f2864a8dbf1f7c325400d8dbe003236ec6dd00191b6e36d800c8db31b640064865867a05cc13d835e908702d481c47bd8a8e3f923c3c68b1fe91e0601e8fba85cf19cc17342e98ce60ba2303c6a90c0d1b2e35386ca86931ab41a446c58d4e1b12364c6a70d91130e33884c28a5f1aac29746098d521822298c6ab0a6114ce35585328a5b1aac29645b98cde16e2264c6710991131633884c4898319c426044c78ce2131a305c6a90c151816354860485cb19cc17242eb8ce60baa171c67305c51a9633686a486971ab41a543478d5a0d1a29ac6ab0a691dbe208804e8edb19cc7d3476b871e3e823a4c00b17791d060058bb88e7f) (ReplayFast.packedGroup 6 0x46263a89188a3bb127c095852ea3b7073462b51d98cba0d228c3c0cd230d475e1d38fc6a3ab0e3c2368432a2af455c36451d380d609a28e8c6a70d2219aa8d3c0810106469a58ec55316391d963b28342a39f2c248e6c6d3162d472e58c86cd162d472658c86cf1611471e8df91c5a382470e3668b6aa3832db48dfc6cf0da62e128decb6923771b3c5c14aa993a61b3c4f04a9395261b5454bc6d716d52a4e55286d315252a5654a86d30daa1b3454b4a95952a1b4436b8b6e952b2aa43678a94935f277436a89aea373005c00980eaa36f004c0f351b59df212a28d9c499003546c62a0895aa35f12b48d6c79d0f9546ae237828d234d46a614686ca97fb044c5fe51a78482006421c51a589e613d456651a3861646860c080bf025d467e3f787510f2e0b4c32484aa982b13c4292cc150a49467630e8b64a33718745875199819a2062292c4830a49465e00d82c9232b126c3354fdd89062ff47ee84a892b302844ac4cc1998235428c9c17d06f94646151826c9fc730047f190b6a2fb2a143688b188fab1f1c3ea85f8954f2a9c36b917c954f2a9c3678a92a31f0e947e4518d93621b5c4e9518b8bc20f9a8c4c3191f39461e3ac8f9ca30b0f2c8c1c1dd0b7146064f086d1136145fe0be808aa2fb2db43688a92a2f71c9416c51398d961b243479138a2f30cd41bd517793c21b344ef4abf89e213cc2728abea2eb13c4272887aa2e71b34420517189e613944e347f18fe217e28b7c17d0345000e13a8002972f05cc5cb463d82e618f28b6c0a900a941b61c2906ca2d7025c0c54cc788c6331a2ebc4710bad18d60be8634a233184488c50d78052435a75cc20d1d71417e0ba905ea06319c48184a05812a2812521c0b514852f7e0138bde9517025454550f784f643da3f1c09f0fc543f600f90fc9f4714fc7d1514f8a72453a89fc1bb227d448e2309122a1ff009c87f4ce38a92338a8b4c17f02092bb605f8aec982f14f460b4bb9817e2ee21b8c08f06e1459e35586ad0266005c3548131010e10e4027516585760d1a60fc60d183d19462e386509f9f17fc7e74f6f85163dba8add15b22c201ca8b1c435086612441c484c6a2c30044009915f84760224219515d825214bc334834ca2b70204041823b003210ca8acc28d0115455e32e8346a2ab073c12751538a1a15ca8a8c19d2011453e094912aa29b0b04184514b839a168a8a4c50f0d49451e28184c0a28b0a1c0ff5143802a003c0f35141816e003c00b83d519fa0f4a89fc2fb03f944f60d881fc9947328c303513b85760d2289cc46f051a180431b5055835e415289bc53f098544d646c8893074e2292899c0ad0af144c634c869707d52f4e0518bd2a25f00c47c6512d83660792895c4910a5d44a604a84650c3d449e335838d224b165c00d5123870a10f420e51218b9241827e6c1b91f99446e05490809f0f183c2cc84290c0918d60a68f87025d18ce31980890c69446611a82668ca31964328865f0cca3fcc14381faa22f02ac840511580aa014c041801307cd44462a48164a21315142635103890612a25f5c09117d53d1628785ee9e2f3d3c7a285f31e2d440661d83d0a1ff04fc048805ea1f7151c61250f98cca131a877c545091e131a874c5b30bdd439635b8576a1af092c03050d58aba1dc438a50d3889e114435c50cf8b6a0792864c6e108f5431639f86b8a1833e7c2d4476f8c4a1b1238bc76f0e2d42fe6b0844119b542f61608348a16b19bc857c6131ee542ae34f86df0fd942a62f785ed0b1616e2852c75105b133f62a28c2499c7185c036845c999f333c6718ccd02763382667cccf19a204f467e4ccf827e04e466750a3804a012c1d687770dc942862bf85a0a13f14ec74f509b8c2a1ae284cc6e90f5613ea84ac91305a1424e10182071a8d424661f8c56a11f0ac40e6857f18ae1a0c809508b8eee0eaa843c53d0d713ae610582071d71421630a81db187a0b8a840c40f00a92f760b68bdca0fb199433481c295db0604576507b8a7a059283bc0eb01ca41d62a384c0a0a700bc829500f806a403a839c013003241c67b384c4a0db118421e841d0756418e3bc8782a0c311c41f4502788921c7e1c484308deb05b41b59026822f3fcc0fc4003867a091c00181170002001c37a40038e3e1c743a286f321ee000c02e505f8a46047237ac2710de9416605d8011057a039282bc389007e006a82ac27903e9414e0518050a09b0f3401e85b8872f11bc2fe8397086541260ca90088f6b1f3c3da5045820a0c4281dc67b0cfa2a448028a18a0731d643fb869e9faf20dc40780cd113d1ebe15a81131fad050e3d78142a06f1ab435c50338d1e1b12818c48f205f1a64335502b8062014a812c5111fed408632382d4a0230e9479ec5810b41190632086431e7940262a18576a00b1a4c3645003857e036c17445258a9e1492800c3b3078a006a7fdc03b00e93fd676e8eef0be63bda774c1f3042d3aa62c085a3187f30fc3e64e438be63ba271dc2f11d5138ce7218e3b05de38ca7f2c6870d91391e0e585a89b2317a4285c50b1ce536367238d91087a3632723c43f0882391a77fc2790efd390679b8e4105e63bfa7e1c2a907013efe2848e729f7b0e9c3f2c7e51f771e742544fb58f3a1f927d3c54908b13e8e28684c09f43168c7cfc7c90ea93e7615882d29f1f14fc2808c249b2f))))) (q (q (q (ReplayFast.packedGroup 6 0x1db4174831301961a7c3f7879709a11e66006929511a11346255848324d10ea6158831921290e7e44e800d9eaa3f54094810d252a04dc36991cd130a003445b8fd50252043447484810b022d6487a87b30f824a1c4ab400d938e273c4ee89a922e212042a690f50b021a1492984d10f660e7c1d480f30f321f1c0068c54930b3f540928129021a4a543568673057645949338019036612841748e1b01961a3c45b8c550f361e543e48fdb130a43d46ec8b4ea53f0cdc3b6529d96be4a6e3678b72a5333be42565295a52a233a915d22b01152abe1d383a5155d4a5e1d28882a52b3f94949c6cf11dd4a467cf8cb089a31344293528d856216042408685251948e691c88ce980746b46584445980611128f1c7370f761572489c1cf05621214342891323c54a3e0e782b1251b1b7c3e18dd0a5171a14944c2b112251f961d287e4a33b46745b6528785621a143e34783821a057a20ec6dd08d21e0c20e52858a0a3092941c57f0fc14a062a39224a4ff0e642d3527d8a9e154c455527b839e3aa293cc0a902c916fe0f985be89a31e8c26852778032128292ac6190d71494e92a9252a3ef04a41a44fdd882e0e9c8818fdd0f3604343e791f7069949d61c683d2a4e71a1c91952718662142a937c39107dd49b61d3910324d746b42d4525f8196138c25545f78bee233a8add15b1faa459493391a903660ba40a4837d0552020c8e0c6cb0c6e46ee34786c8a2b73f945494fcf866e0b927afc15f02c229fe01b80ea8bef3d7c53f91c90bee457453f915b2382178c367878995fa2d6c8dd878915b929fe7af8a7f11492a3624087e494ff29fc2fb91c122ba178c473889311861e244414a858d5a3f3a53fc1291fa917de2fb86d30d9e2e1492f8aa70bef1b5c3698f5f0bee2c5c92f8a848bef3d7c8ae926b1faa04343698a7f22ca08745ac85f7170129fe8ae926b0dae497c54f8a7f151a1e242f18a7aa4b7496c43c525da4ba21f2935c1292275456e7af915aa4d311fc24091d11635499e8b291a90475499624c8f768f6b030c08345f795f6105c2fb8b170f6a2c2a2fbc5f90bee161430d903316f5498e24c91d0a4c31264335525f8d5a0aec19782e305ca0d242d981511d3d497627388aca4b713ac44c525981ba077c17452558f661e64881524f8562072490051c1a38204a47ea91c6a2b704a429e915b0a6147068e089df23820ade36989d2801b0adc00680cea38347045ac86d31685470647686d323822da4802915d24aa120c5778417249e1ecc3a98a27131a0ac418c81c905a1495e0d99234a47748ec2dc524fa49e14a28e0c6cd238149567af91ce8f13120c20b84f1074211cc25484450f121e6a91dc6b72475494e2418526a477057c0b180a500e52c2e2418f6c95ff004400c83d0959f0edc2dc431d91a2221427888a6862b0c54415882d063a20fa55fd1d9068d2ace5598abf2486229a559cab324762b3a559caff161613bc559523b89d213d455d4845910e1b344424315908a0c5491d4acf959e139c5955251820a0c1a927c10d0645493633e867b1341492e2499249892a3dda4e4d24913a215344e452498aa6153c4e0524784760d1a922d1d90691490e27684f710f5490624791d0a47f476400d9219824a0d227aad0bd024a3d527abc87d09de22b27aad0bd243204840824985931243d44c24e999eae3d542b78e989eaf15a42b38e949d2f3a5c7a9856d1ead476616382c900353f561a4865d1fa93d7e7af8fe524790c8e8ec86c8862b0c8c18a523d919e1b4c4764315862a216a91dc317140548e636b8872a46f43d4427484586320c8c4225235850a08ea919c3310d493f567ea834b051a1b12918c67b0cfa285290cc2c10d2648641884fcf868e3f3c3354f5fa29e3d7a916c31910a1470e36791c2a45319bc35682c70b2219aa7afcfb922ba46f491791c1245a0f044698b5b15fa2b74914841708e62cec2a68f5ea45b47042a392250bc6234c5ad8afd16762b7420b854d245948be36788cea45b11cc7af522b83320df2822c2c1208948a61e683b90a8e19bc356848f0a0a309406c92290d16006c163866aa453164400d522788fe1302912c48f0a0a13028f5c47107cd4576337861323fd456e29e915d23d6456a893c68f224d44e61c484368f471e8c3d94c3fa272455a321c643187d2c762a78b1c951f262454791e11445488e00b801301c9488634b85970cd5487e01b921d814e01ba90dc5570a9e2caa90ccfcd068d485e1058d4e964b155c59252158cce0d1a909c5390922130461d8389242300fc1e9520f8d2a19aa7d0cfa105b1483629c84912417010401e84c6a4131f246ec520789063eee1d290111f761f2a902c4811645019e2a48066a4071b4c5b15201862e0b428ffc6ad1ee547f602083d498730e9c61c5161874e45843cd84a8a3f7029403751f98d1619aa8fbc21d17fd3cc679884aea3eb1a341968308a3e70e9c2d051f18eaa1f2462b51ef85621a0c36f495792ae073c6e845bd8b0a18742de51ed85620b428f5c53b025214bc3348348a3d31a5c18651e780b2051a8f2c66d206d478e158831505a147861588315039e0b428b0c7c91e79457e01c8074a2bb14f48ae515ba2be45848ad91e096eb1d6416b4b6196ea1b3c5b051e1825203ac0b1515f802a005c8af51df807201c23f9c2f70fe63e72324c6490959) (ReplayFast.packedGroup 6 0x48611a9157024126761d084f11eb104860a98121154d054e33789ae824308d42c686110c12181c237866f046a18444ce834b0242022c35482a104d2054c35c49af8c221aa44d1c5430d71267603282a304d122ae44d84e91155265624e8432931f271427789b48da321cc36888ee930b228c27488b292fb25f4453497f89ea22624bec88509ce22da0cac00d032a138c650496fa1820b424b6c6cd10b925a600689678a863f624b2d03b0d3d19de33b867b1675254633b867d147521c634d85ee825304a42994195832a26ba436ceb51d8e17cc76047e5870e0faa0cac00d032a14347a247b7833a45e236ac6cd11dd065600691510329141e2418481164112a6158927a89431fbc34f4195832a070636a8872832b065425081c109522a448e590e1001a305c2a1819d1502141c2bd44a992ce070650a82c1057619a460c8b8113be12a42c087b71302070443a47b7964612044e944a9960625f45898a0f150e2c1c2428968894300342a184a90a122a442508fd910e1128600682c11522142460b854305763f6432e891322fa46044b284a0895312a400682c1057619743348c190f6e244c58889db16a6264c56b8a33153e0e948f08ef9220512a600684a90f6f06741bd85430f6d12a600682c10576197415784a90fca2614436891312a225964b689650da2266a4b6c1cf14060e9456e86d114f5244e289923290db244c4ca84a190da12844b2486d839e25b41d28cb10f9a1d6442791e110d925b656486d114f1244e4ca89a28fcb160400682c105760abc3348c19133a244c241896d130625bc3f2895492db25440e79297140525462418581138a26d44d387e58d0a1f92489c581122625fc4a8898f12d9268e2c089c1134626cc4c7c4810d0a404c8084913939a073c4c744a985820aec4c2897b160a16044df8913150627e424284a8930b19a460c447ba1d611ea0cac195130a28544b34a8196b2120c7dd8ada942b45440064a039806440a4b3ca91196525964b3920712c926be650800c932f150c2ba4985801a142465044a98d0a280a0cac195095223b23efc32f06f512a60068543243226144d7819d0fbe2a040868a15132e228c2418881074a12a43ca8fdb0a4e155c59949978a8606743ef8b15132e2b6424183a509521e6c3e48e46942b00344c289af033a150c3ef88a509062852540c00d033a150c89d8f5e942b3eec4414a038b024a3a4d7c871130a00348be8483132a26bc3688fbb14f526be7dd8adc932b150c3b44985a3ee230a3efc5130af512863688b5a832b00348a884a10329070616681c08e8f04841a444a18d0e23b20cac19509421d1c4c08985135e3d543ef899515422be451a83a7236a47823efc5811fba2a044bb8ae70fbe28224d7cb0312fa2c4c54385810fbe3d545074985832a12843a3800d0a861ab458b8985131319cc92a4985937a3f744d74747a3ee2d54583898916462bac2c08481074e12a43cd87c90396169a250c00d0a861ab430c895a832b1d1c50a8981094219cc4ef81951eaa07024b4c5810fbd07065c089991672070451c858125151f7e342928923c106560068a151302128433989df12d22a8454481cf0b023d54501868505621f7c3e48c57153a26140ca44a1a3ee003490c84a0942b47dc5ac49d394464a2c5474747a3ee003490c866d09430d242508746933b144c9394913941a244c580498f96424a345104985a3520d1a0cac6c5201218bc0ca4981890612145814747950a1b12250c6ad0cb612841c683950a8611540a590088bef151c261400d801a17dc3a38b5e8f330c9441b47478da61e64006c74716d21d1c94a91c5131e26042a38747001a0b041578669252a267491c8985245a131c1cc89cf039e26324e7d29105a126763a3800d0576274a4c7d2950e8e23424c2c2c105763f540a491788e8f4a54006865d0d9246fa006c99d16d22604338899d252a263c4ce8b7f131a00344c2899d245a26144ce9231001a073c2c089812472151c1669295068e087450a89cf0e8e09341498b2b866a0de250ac47f0752289a4c2c9810ce2267494a8985131f123c50a91c4930b00344ce9295131e073c4c0914f168a160459584851ed628a434289849ed726745bfd2951eaa47124c2c2b11309190e32185a2964f1a544eac66b138f1654892400d93aa1b34006899d138e274a58dc399244d271e4ce80e105d2271c469400d933a4a5400649dd876a131a4eac99d252a27548ad91c4933b1b4c94a8981133a19c42478a15237d273e3e0875305b20b44065864724fe131a4cec9dd252a48644e78f5518ca42f47e6810d0242411434b86cf167a26745bf90f50f661f046ec49cf93ba4a544e78349107e043459c90f50f6623a42428581250e28e250ac691150a1fe24eed2951302453c46249cf93021b4c36780e105d24a5447889c7a4ce26a60d98346801b00348e249858c961d649004981a52a00348e29295001a46fa4abc499190500362fb800d16be1b4c00687998bee4a5446d439fa1d611da006ca91001907064ef91e1147100367ea81291eaa00341cf8799246207044ab8b271302270c50a8b1b0b02073c1588319090642524abc00d16d200341cf87990382274c24084e91eaa48c42c08a2705620c6485544d18fda1a7a0e0cf55001a1e64918839f1faa04a433982bb22ca499c0d981c11ed6)) (q (ReplayFast.packedGroup 6 0x3dca6cbcd971b954cd66cd8e51027a3752999c13d1b394cc669285f31a6d4cbe09d818aa65b0f6422c532b8032005c16550f98a8a0f1c87c8c22a653127429651838c2a0f348c15119846a4464993c26b264b029c03853238b22075461153218da6289a988c66f0ce64c4298fc66f0ce2240c649531d90564c6e4259319819a200a98bc66f0cda17ba98ac0b102f203e2989c09b0132325a4fec04113fa0f524c5c1cd0392262a988c25d03c54c3e32382d0a46748cc33688eca467138c988930ea45748cc915530f8ce21b4c987889ca62313cc46784e3261f1ad42b95013a0261682986c7ad0e614c2e04d9238940713cc46748ad915a280c46953098d2e0c42983c3e10bdd4c1630885930c0d16fe34185bea60705f435e432382fa0c8a5cfc671173d4c061948a92a5ff073418b92fd85623aa297dc68f0edd258e008896280eb00dc03a4f2587ea3c9297cc545078e1302589cb1300352a165428338831b15b40c652f7813209c439b52f58d6e0582979c1b117cd4bc633886ab0a721ae2977c5370a8604ba976c6b704d1418e2a392a692c30e1420f9063075925164b081cd12894bae68b8389009d4ba67c7853f0a024b9e01f84c0867f0d6c15a833e9ec312147b052e5807e0392971c0b9017a14ba970c547098d451e24791469b2b04fc09c8d94942b196c50a52df8d9218ca930c68303e649826ebc545099127664ec8d729b3f004c02849d99b9a04ec6eb49a58392072c4ec49539b3e26940e489529b3f07340e589428e570d6c6cf4191812204fc87f872b03214b76011804aa5b70b843eb52d98d9a237296bc0b501f14b564e080e4823302d408c52d39c3608e2968c16b24cd4b3e0dc87daa59b148409752cb84ea402a964d1670c9d4b1e13f877ea58b007c0255265a4ca063a780c12d1dbf003c76f4341856a0d0276fc01707a5387670f82ef1c393a6676f85f31e011dee3bd86f693a718444e949f7813e27da74bce991d2d4b0e0dc828b03f14b0694681ff01864afe0428102a02302fc80852bd806203aa95dc46d071e0fba95cc1e30dfe4ade15c8329007a0b9295ac87711a6061c40c52b38ca238bc2dc527d8c1a49f2958c5370a5d4abe05b81069f3b0a3c0ff4643a2ca0d841bc463f819a3e721aac63f0c8507a6020835503d111e62308478a55b03847f551bf8cd246fa955c6a90c1e256a954c54508b94a9e7b384c0a54b0ca47f552a386522e3284fc6ab213d4a860208f54a52b491405f801aa52305f4096528f814211e2946cff303f94a2e2e88b46a51344fc1f7926f00320c040fe528782f2133475c516b8ad205bc8b5527f894e0eaa93ec58d0c0d44ae29c912aa4f71e5c3be4f3585ea3cd262acaa31df23152934c601086543d608990f4a4cf025c0c49265a0fe012a718c2f105de38c2930c2b5069e0bda92dc6710cd612cc17452558c2a43e42dc4c07980e08d490a4c078c22301a3b4c5410ed1116e036845a825314f409451858c2e46128d5c6012355308e3098c22a1af024c86b4bdf81222f7a929c537188d310629c8c40a48702dc8b44c098a7e3022723c6ad1c8d115e7dc804e88ab115c35b8454a4730fd4012804aa4670a8c150808aa46340e4551522d8a6e15da913c03f1f8a039a90dc03100a1149e0898526a43303345515207807e0f42902c2bf05c93fc67f8872515454806062812ea32309b413582a1048101960329190a12f020484b51e1a1d60aa28e6c0ff09c1471607f830c96272a7458951bf8cba1382001c093000546d6333865906152f560ce8bd495130f3454451a9886e013a8cac17d026946060b28161017232425a2c03f01d52a1e90d8a871689352e1038d4aa2f31a6493049df93be20b6193882ca2eb014c39f4c0383be300a126c221049945c61dc915b8926131a8a7c695232944962408ab8a05f1aac54e902e847b0a1411e502f892e40ba873c6b921ce0582875c2850512181a84ac2850471408e01a8052a02306040824fdd810a408a502c02b14093f360d9823e9e3f1b3478f4f6b85760b927acc6d311a52fd600a8bf49eaf05840b28e47017200fc0278f558712006a78fc32510813b1e91688349d8310dc2c783890b713ae605880f89d6b17cc1124e47803200543558135010e345e887804e872b0e542184cb18cde2c1c3378b1324c932866a88f1f04163bca416c3251059306628f873e823f047c0af817f01912c1e15c902e861f0c3c1834127893e14f42978127003526064c09205160d048e091852e98073ddc5738c02982f1a5c54e866a9807035c1724b7f870e006a5a9c38715cd27e64fc8d171d723a9a591d2431ead2c56061866a96271a648ca4b0381ae006a57cc33705c52b9e15e82bf00352a261dc8a88953b0b0c54e4ad7810e0fa226dc4db153f13543354a43867a290a540c497135d27e654089f8953b0b1400d4a8f90f213cc43e4a8981c22a0a543c55316452a1617582e905720cda541d00305d20af400d4a818422080c6944a7b81c20baa53cc69909360b143354a338a8e3d9c00d80d9098528563348308915b49f445d85571159283e8ba925a9407231c2a688b893f33b8c75c8d3e93bf20fc190887493b721d418d885a93671a344d949d38a86256a4e0c0bb017a19aa4dac6110d521ae24d9c2c50611116e2a4845a935f14f4296463d835e18f24cec4731339) (q (ReplayFast.packedGroup 6 0x132c08d8d6b158a02bc0bc846320f101de07b8fad0dd20d3466680771ae603f46bb8d8121be48e4114d28b1af903f600a80fd050e08a203bc34d199a03dc7d686e904160c146bb807701f90d3607b87150f264e046b793991b010c161ff8c891b0103de08d8d6b01ee05e46c240f7823635ac05780f681fb046c6b58ac5015e005c1828287050a35cc6bd8d7502ee03f4565905a860b046c6b58ac5015e28fc045808d015a35bc0b5904284534df43ed8d8681fb411c84480fd129a415208dcac5015e005c5e08bbf017e03040618d6d02364d841148d8705120a346bb8d7b1aea437c19e83051b0a17f46bf905f08ce40b2182c2291b0e030c060872084534d84562822926fa2b2c8824229817e35b408d83051aee35ec1428d75067a0a1c6b981af26c2022456280af002e41a481a8229023a17c42f98521087235fa182c11b0112030c0608017002a2f045df83051ae6176c1f780ff03f90c1608d8081001e082c5318ccc823735ec08d84710236030c0608bc1177e174c08d8acb017e35b41828d73002e03040618743069a1c74057801517822efc6c2863d1afe417c19e8d7515b217fc33584df270d18f66b6863d087210cc29d852e8c7b17c4300863d1ae91d0e5e08bbf1b0a119c6bf85fda70e17f49a9434d959602fc6b68173158a4ddc39b411b9596361c05f8d6d02e62b141a6937d0e6e1eec08d84cb017e35b40b984d91b0a360c3618cc71b01046e05f8d6d158a05cc9be87030236005c6c292bb07d635fc1ff8d810a46448c6be434d947e0d3434a869702110d366c380bf1ada05cc1828d7301860304007801517822efc33585930b162b646ba834d035e0cf43a190f7048607946b881cb1b0a1b143618a6a8e872b14057874320d21c74882811d08d214847dc8d7e95b30d241204acb98ee3602182cacb0182030c5e08bbf060a19ac00a85d503f5176e2ea85db0cd52b168638ac51b0d2b2e00a81f8958b4e4413780150fb51c865e08bbf0ba517f623785fd19951b8651f81048ab7118c63b938e837303ec5e08bbf1b0a06ec0de88a91b06159c6c381b91aea09f42328c77003200442ad83e925160fc42038d7d199a1b8464584971fe6137c6b58179271d1b862328d7f1c224e5c2f983852695156e6c38d7504fa31dc041846d07be35fc30585f326f6159c23283f915961fe45db8ad9158a11f42ad86e081f700641f792bb270e0fac22f8d7f1b0e361407d8d73037235d42f98403080e0ffc6c18ccd1afa32bc2b3838526961f9a07dcd8508be100c20383ff1b0633346be8caf0ace0e143f3878d040e108c6b8841f036617cc6ba400182ee31dc00085d90dc61b9c38680fb09964e6c3908d868bb331dc5e08bbf247235f41c6804b07e20fe46c186510ba222a41f5400182ee31dc000802301ee35c48238e2f0bb2361c9cdc4650506416a9b1d3631af533266bd86e719923612965c36d25954e661f887e31b094e5e63b8d7f1c22118423b5395899614842ae5393812e012a9bac17b1af53ad613e8eb4947f36049ba8a3e991348e46be4a3f9af6360463b8c891ade28fc6b9816704fe1cdc3978d850ada063c03f808506ce0db41558d769913360463b8a3f1ae6059c0bf817d191235aa63bc09b013e31da9c8cd7304fe35ea9c7d2390efe1b8a644cd7b191209fc17a9042a71b11ac2338d871afe0e3c890538b9c36090286fc09d013231de6b793811999299e86f8d70947f28fc2e8807f010a299a51fc167010a33342e88d431c6a07fc6b88a3f1aea0bb49b48d8704fa35ac63b8d811ade4dd404d817d1912410a863c2831af528fe6b88211147e35da63bc08518ee0bb48634c77999a025c6bd808717822efc9c58d710422084c6bb8d79147e361c14185d12512132c6c2846b18ed28fe043807f010a172c52f86371c6a28fa9c5c08521bd4e2612882a8a70f11c41f75385815a0dd29c1c461070a107a9c0c40722d94dfe0bb82f520b641e4844800703e94df62358d84a6f70144666537986da1dfc39490bb03d60bb417f8bdd10ca35ac19d8d6d20860624057936c962b030458a53779b024dd62318d84a6e7040c6b55371880e174463f83e8a6df02ac045536d826e04b288fc36b02da09ec39b86f5223e04dc432835f1ada0cec096536b84f6416a9b4c213040e35e417f8d72990b0e346425367881a408a967c26f04e209cc13b8d751ae64b3c6c34a6794ce07ea9b2c2f51af54d8e0bd8d84a6c302fc6b681751b094d7e0b78d84a6bb177c30a90a8a34b0ffc890431d863a2a3e54791a509ee22729adc56f0ace3a129acc807101a13cc40b535785c63fac9aac03d01cd22a626b84d30cd517062bf85c08313025c0c44841908222a29a9c4df0cd54d4654e8c309037040434c84e09003207c40080cd1035048e29e81229c1b32bc7064e11a6a238442208d80a6a3110c21e8d7e8e4311c439085d900320fba9a7c01307d14d3602083d69d3b023c74e40ed806e03b223cc43d08f217cc9a5c78d0846107a23cc43d08f14d2604d83f908fa2d5c02551999c6a38bc1354e418cda19cc19c89df174938c61898e311c8121068cc8840a68f07ec18853458d9e21f29a1c0ab00a94d06247920e875319f41d4533f890213a4255533d8a863eca99dc3c1228d309e29f850d184d4ce62869136a66f0ca41854f738492091c6f04dcb8c2e) (ReplayFast.packedGroup 6 0x7343b382d8947b34fc78e83f51e3127d64fa8a3d1a12081c7434a3d8422080c68349f59cee34141058e7493e3005400781e493c7184411a826a92c31f143a890210b451b8606e86e0929b2b9c174490387924422432d2b725451d9e7cf85a48e33185c13646f585720ca41bc837b0e320c22370c1d9186519467b488d1114e139445b463d8cde426a2ecc08503f5173e2c685e48ac319b43468fe923ea0c2c1bc8651153e4042222c417088a3d8226ac48f25f110ae1dc83cd097e2a0a212c2bf01ae30d21edc3bb1bad0e4e30a85b886e7088419f436b89d2475a1b1c51d09850d7e30882350c110d362158a728607076407182e88603340c73482071cb9056e17182eb017600dc0ad80710a8a039a17fc46302f61dfa0fac449227106ee0188b888363027c5a040fd88aa185c7dc853b08b903ee319863b08de182203dc0a704a632f203bc4250c1e2f5a000c0012722000403d8373199a35ec13a82831aee36046c381b1060218f46bc4001a6ee0002003c38713e1000607e8d6b01f602340418373199a35ec0bb8d81000235cc17a8006800301dc6bb80011af606c61b98ccd21a235c401180fb072603f46b58d8102ee023486c92c3037635d42e7936b0dce176203bc00106e63334108820b00ee35c40d88d7280ef03ec0408373199a082c0fc8d72800335ec0fa8d7301f602041b98ccd1b0200046bb821114cd000607d808d06e6333407e8d6b02ee416c82382ed00ee28fc05683931ade1a5c1808843000235e46b682c126da1bd20fac2ed01fa35ac6bd817701f602340418373199a3604003c77f20b6410c3719089000e48e40fa8d7d0b762d1a07ec0fd1ae64ddc18180fb06c602b46b7808d1af605b496342298ada158207ec0fd05da0c0c3b380fb06c602b46b78373199a0e4c17f935f1af635e41b5822906760d7c14185cb1b0d08a61b98ccd01f60d8c0568d6f01fa35ec1148d7519764da46b8430386c61b841b98ccd17822efc1ed8d7307261a541818d8309aa3fcc86c80fb06c636040568d6f1b0a15b41ed8d730e52023417f935f1af635e41b5818e86071b8407d8373199a0d8c1ed8d7307261a543718d81011a01dc5e08bbf07f20d3491c8d711afa43440d8830319090f6e3d286e301f60d8c0568d6f1b021b84265808d06e633341038d7107b6360c1fc856f272648e427c801d1afa128c2fec5b512050f6e26c86e086c70dcc6668d7706c6082c6b9436386e633346bb8a3f00ee040c17f85fc83730e1c1f340fb81f606e46b9837304163332145c5c9197d06e61b18d8103720a2c6ba828f1b0e02241b98ccd251617446be83d907b635fa1b1c1b904de0d8c6c0474585720cac172455b808216d44f18c84837336042e881b9147e28f207dc373199a35dc07d8d730ba20e4a07dcd811aee28fc3a280fb08ca361c144808a81f735dc07d855b1aea09e46c08c7726c6416c844905505da01dc51f8d7b05ea4dca3a2c55b1aea06bc13c8d8118ee35dc044845f08da11c46c28d7f1b0e4dd485d87451ffe3ad22adc373199a081c6b88d7708f30a149c441eba586434413540fb9b0203ec0f581ef850a0aaa0f5c0fb03de361c2dd81eb07b235fc1b98ccd1aea0f6c6be8b4701120aaa1edc5f308d200941fa8e1112c2167c2f441eb87e203ec0f78d8707fe35f41b98ccd004a360463b88651ae61194664804a81f721946b985bb06e6333407d8a5f0552361c04482851aea2d1c6be802503d60fa41ec83831afe36042348373199a31dc1fa847883d70dcc66683f11b0231dc2328cc9041a4e4c6bc83771add03ee4328d730b7636040f580fb1aea09e41b1cd8507fe35f41b98ccd26ea156a07dc3ff06e601dc51f825106c2010c1ed83df01f6006a0f5c2a10b7621946b98d81147e0f6404581eb08e2361a0f5cd851afe118463b8367050235ec361817b217607ac0f9836290cb16ec1b9839319991f6e7f981fa8e87014463f934e86e70dcc6c384072242004c02943739b0a360463b846506e635ac3a18d77259e4e046b7816b0e061dc4203856d219210ec3ed8d7f0ed64e547be47db9b02408c65743739b024e046b7935f06e51b8603b86e086e70dcc6bb8743815627d21b9c743259e4e046b78077147e2f045df87db1af20dcc6b78c771b0a118c80547db880e015488a810300a6020c26e82fd00263eaa3a1d3811ade15b46c247218066014a0dcc1b921b908a604b82ed00ee28fc1148d7926ee447a31ec2131ae2172c7174229845235dc1808d80845309ec9af809705da28fc149863d26f21c841148743009508a622f802504511c861b686e30e421d9c19d8bdc8e870fc49c68d848e4301dc51f86e30dd21d9c397886503124db46b6463d9aee17f610a8d78872745147178d711b020c041098d7886030bb417f830105f635ac0008d7a869b008c9c98d6f042202b46bb43058b1a16e208dc5c9168e448431b85e5072618342dc40fd80ee28fc08140f7870e469203bc11b1ad601dc07b93651ae503de2e88d811b0a31dc08d8d6b02f2118c00b80f707de132c08d8d6b158a02bc88940f7823635ac56280af08be36146c0817918ee444c6c08c77023635ac22f8d8502f22b143bf86e3002e132c26683eb1b060ff42028d7d2472333203bc0771b0a046c6b5845f02f2360463b80af158a410a03bcd811b0a31dc00b807707ce)))) (q (q (ReplayFast.packedGroup 6 0x3c74152809d1ce204e420a8d4f0042109a048c16b0162009c09f8091019e406c384872d219903c61668e07026e3fac08882eb1d261c1471b80f11b7a009c0488427884e3cca078c41501e11c1607881111ed6105436ccb6f02b903c617581111d263fac09b82cd1c0e353c01080971e66109c0788e36884f05b405880cf20361c141b6870d1e3a27ec8688ef08223231c088439b994a329c04080a701463c746a78feb05ca19a432e811704163bc2152d1590a76109c57341119a9e04447f580f1977203c2088ce071a9e00847f58137059a38dc0588111019e0a9473841119c0e0b3401081370162033c08886e90e121bc438282e505d63fac7b5814b1b7a023c85d805d00be090c3c2900d1e3a3cec65d90d107363c5436c8ef0918f413c17542a58e0a1c3403e8f33054a293c77892c31e2903c67b58e071ce202cc01082e5057e0bac0da8137059a033c38280f1011a023c04c8dbd1e3a00e412e82cf1976006c7788f1507061b62078ce07059a008409b8e710166033c08886e91fd603c417282eb009631ec7a384d9118d40360da8041219d31ee1fb926100823cea5b7d07b20191e160588093004e033c38287090e1a1bc402e82471e2a3dbc77889fb1e65034e17583f103b2034c0298d4e81a70b9417581d91fd63dac15f82cd03a6034c70392611e8e00845738383057e0b3426c8b5318f60e3c8b48f3b1ce23d0c74983a101663d2409c8b6f019e04443c2526187ee2d4c79d40d381a6381a06ac10302fe3a4a069c3f100a6353c010926101aa034c09b80b1016638dc5e38e70a4c3090c1f880531a9e008438486f124f63a4c9308dbd011e017409b813d252239c2930c3f100a649846a7527b8e121bc412183f100a6353c5ef8dbd24c3097478e820b1de217440fe4b859646221230ec61d1709443e00b910e9f93139c7e4927b07f54976921857aa47308cc0e15221892a039288fd2f90cca308a72ac3bd0bd90d061a08e55223d48660998131002e2b5a906c50509a947fe1988786993f1a441c38c9f07d147c654e801b0b3640c28e9c09523a51c962378430819303fc0644141822648643928140933f18a45eb4901839a25ba44dc99f120203344f345fd808217f2419c89b019a20ca8e9c43f23a5475e2478c4aa3a7118430f51b98b8a2d1a8d9c8a7102e033441f4341869e0d023f4c4970fd146b68d6886e864321cc190883c8fd31fa4296427b84fe09ec76e4ef9919e21cc0c388148fd3125c6238bc70fd10b5e77c82d6a35b0c8441b51a58cba19543318669271545ae3698b28a2b732bc2995159818a04ca5aeca8716b940860b490209f0f35bc7c34bbf804a2efa893c6712681109e2139328a23f0c6c930418982d6062287bc5370ae5437e232928e824f00540934f578d5a3d5a0cac59f0329000e0b98002a1ab10f49c14eb58a7e3ad2531c54114c52cee3548b3aa18f185c84f49dd8a8a27724e9c6a913a542ee04792c4985b140c6164c118a72304244bc155112d23ae0a488eaa137123c974500d8302403283fc6a7224d049e0078126960f19cc583497d90f625f283cc2c324412b0e1c3915a95732ae456485531585417e86a8eb888b31dac22c505b8c0a18242389158a05b078c0f381b325d9409e052911c9fcf00f47f3502181224cba80cc0e501d200fc620500b82e24b5a7ffc03b071211241e94fed851a18045e6462382f6188a72ec57f09d239727d0c53923aa304269fc57f1a7e46b48f94f8b8a0a35ca7c3c00d0c2e47fa7b0c617068a474c8ec4f198806448275fc547228d397672e8fc69d6b143c2614e878a823eca3c1c0cb0f0539de3b583509cd3185c81b45bf8afe16fa72ece3d0f3539163558491241a257a5f3c1b70b5e2f9a0a0c0cd0281387e0e78c569b0f168c7cf8d7e941f2d6c08989408c3b2dec30e8b8092ff1824302828d0c7521ee43d84ef12fd21ee43c84e910f52276507925d113936162a284c09b07162c9074d81846e070a6bfc2b305ad35f60e68d7ba3e20b626bcc5b10bd135de19782e30cba1a926bac1130681149e2ab85269ae7123c61284c1007e35c61c383d299630ae46584d6f8c1e47fa182c60d060935b610a8d309ad70ad43f04d5d80560eac3bd805e9ab7073c3e28751261e168a69fc4e523ad2ad67538ebf05ea387a557caaf156a34261d18ae29a0f1a6c8e34d05a45e23ba681c16b03153336911859d1fa200440724cc98afe1a04325496f856625ba663c5cb1f3918be347862f0d8932be29681329933357421f8d5a991336347224c7f807e46e41ea4c77803e00a40158d18987b0e441f34bdd8022005407341a18102068241cc8111142033441c4bc188ba14ec21c8454977f0fdc8b5907f272527de4fb9019129d2e262b488ba96df119c64c4353835e0d4c87b4b41817a46ca59dc61112b52b2e60981db072523c605c812e91d702e4469c17d025d225e05287a3806e01c2222cacb11e211142828b3a888b151444b853f088a471c2888886888b23ac29c853f088a1e8a463c2e51c6e0afc08347a389c6132c46388ad11ca12147b087a31fd9111626588eb0a7214fc4698473238e177446388ad11ba0e8c2224ad9839a3e82565c69b0a7e471a562c1db08571adc2158a9f987a0ba2535c60904d611bc8134a67950e2dba531c64d0cae3e2a51fc019047208fc1468f868ecf) (ReplayFast.packedGroup 6 0x228427488b0a6fb41f4560537b876228ca9bcc5370d712cfe00c801303c90a361468b3e8247125c091537783260dea780cc371e0244aa9bad1d5009d4cde15c832925464ae4184515b85724cda299d15b017214ca9b9cf670cd54dc6338866b0d62130a9b6d2e700354da601884c6a6cb19c47b38c16a6bf038c9af527b858249ec1a4532f84ce4cbc13452e7a5ce130a9b1c0b9026519de81d8676a6c31b4c5b251a38582468c85e49338da624ca276c8cf09da22d28f8c6a923e14d7e06d801aa6a713a444f42d78902033416b84aaa41f2d04907534b89322c9a89bc0b901cd2aee28091d68aaf2ae42a7855715753f3e0708fcf226d4d06036854902c14cd62a09276996f2b6c314d229196d189e313862901152f5e3b58bd68ecb0ad41108764a65f00e40f353299c3608fa987d1a106214bb61c88faaa5d3121484747d584421f5296fc2b121211d9620b848502261d942944143828614a296bc31f108d42fe96f86c4a033123c5934f3ba5c640624eac68f13a939362638f47092a124c0ec81d30035172e2e583089c9305fc0844dbd8a8e30ec2618495219536ee7278e49087a39326dccdbd19b3336421f843d1b71336679c84431b752ad655a90bf087a110c66c4dbd9b7a3d0c2208f3aa59f18dc36550cba196058a95fc13502c14ade0708f6aa427484c6084f719ee21b12945c2db175d3f3e0708fce987b19a461e4fcf8cd23f3a402d28b10094aae5ee82e8a51f04bc47889f118654a2e066882ea4f7404418552778c2e3a7a4cad2b1132a14c28b0c48109ca4582934c46308ed128661c84a0a4c3185c4ad434182260d027dac5851f69497e2a492aaa4533f942f7474b8e96374290acc7324be1d12901c61700da09aa3a5c74b0f9945e600a927699931214664435f846a48541af51538b5a19aa885c5590cd50b2616482bb01c9106e29d841aa20b1b2432d8537187e14b2710c0ed00363d9c70ec3b51b09335e44b815501ca03a405e8ff689bf137c34b83ee9607037458141ef815a07ba64cc0b702092c5658a8104956b326466b4111956a044470e8e20a19f31ac0b250cd83b609b2821c613208541a630790438a823a7a80ec2b105a9406e2408d6a9e8f3d1c174500d81c2303c33492e09fbb0384607866909853d8e76c8d69040e3c42758c213041a3ac217bc203173107c615a81f106ae0bda6f7cf6305d137866f78ceb040e37827cdc53f1f653dce2898fe89edf1f2c02d8727028d2a362bf8a8c9ec719a489b4c378a7230da7a3c669098d3c6e30a8b9e9d2b038463d46498c920b4a38cc06d0e313a4e85d901d201539b607092e11ccf19a41724d158412345272ec5e91c971a243524e3b874e397270cc53f22a5376e29f85729b2f082c6b44d93842234ca6c7c491018d2f1e5e380bf021606048224d8d8cd60d149694ca78da62b32652c46f0d8932267368e6705e638625d7c041175d2936526847314a531ee2a384c897bf19bc3569229232d0dc621f837093931b3490149359392365a496c92d027a04ec6ed492d800204e46d2492b925a24ac2ab8934939717cc78d49c9a66a04fc09c8d92851f272414789ca8e971d2c1264bc582ba003409a417782d605dc74a4b758da62d7a5b7c8ad1ec52d8e14d8998964b37443e487f512c92c4e2868afd8a7e1322560cf67098d293e8bc8b12943f14d42a549fb8d9a2bf224fc6ab0cd6127624f849d00350d3e51c8aa5069e29d24ebcd8d1912363c2218e4a9387119423e4959896e3e6a463c1cd16ea33223c2c44f22391d0e27788b48e0f12f407447058c22166c11986068dbb0bd47a945a5a33a2da2213c4e911490e6e237926886a7101c9b885d100321d0c04081fa859f133480542a58afe07342d2428f93ae155c4e1428d964a2d8a113c54f0a9a2b020f5d10b0d3d04461798e3a81e3125c27040d5902a033441e40d39096216c274884c813b11944ac40999ee60002048ce0701e23dac0488bc71ce202cc7f582eb05ca0afc04c8f1d20d632ec8688dbd1e2a3bc40d7809d020605fc1bd8fdc813b009c15f824303b22b9c1c186dd0de22f7c06a40999e660b9415f82eb1fd6381c0788f6b01222f1c7388099013a36f409e80031e2a4afc65c409985ca0afc1758feb01e23dac0488bc71ce20b3470381d901a6040c03f817f009a3a4c3838d4e812303c47b58e071c6e02c40488111014a07ac78e8feb05d60b9401c809d23be199c0da824304ae098c1528f151ce209c40b884151a9e008404c8f3306a60cf477881f9051e3d2c30382270dca1c3c882804b01f211a41f884cb0ed63d0a113d069206a089c08e85f30a423ee47a141eb822203c483582ea82230bac7038dbd004e024471b80b101e23dac166811104860b9415f92911ce204f40f58f1d0126287a0f5c09101e23dac08882e5057e4a447388feb048638dc12f825103d63c5477883531e6504467038dbd004e024471b80b101e20b340888f1d015a0b3c7788f3313f61c3c80b80cf027a39c40be8bc505c904466de8e371ed6024c0888f6f19720a34778826f1e663d2c0bb82f51c0e38dc058904308d63d22088cdbd1c0e02440788f6b059a3c54088813d1ce24a4406282e48223091c0498e07004e38dc0588a1e813b03c401c839b00dd02467038e371d2603c47b582cd1fd60bac17280911b7a00e41cd906b00e2)) (q (ReplayFast.packedGroup 6 0x63a6b0c03f00820baa69ecd671ac217cc69e4f4198961994330865b1e81506e29f85ef078e16c474f92f1283344e402754158a7e0b842d984c70cc23a7aa09c3730b2a23b290ec619243a11527a3d02b0e42408c7a34f418a7e3a7c2d98f4705ba496c2b94d559e2a35541fa8f40993f12f41da8c9ea7cb234427588b69e2b3d2c7a185f31e29456e815872105d53f0e3098ba2995740ac390902305d219a42624595865e16542718d770d4a195c34494150bd2076c61ec3ed15bb02246554595987a16544414639a12e18e40d187de959b2b745664cab81063ec47e14c3d865e143c65594148b2b0cbc33985951aee50747c24595865e3f948ad868928461c442ca86730fbe0de47d880ad0346021431c817d225630f49c5876b27c9416686890d905c6416417545958ce616529f2c8ad1e2d456e19787df06f202b40d1808522b60aa22cac2bb1ed61654a0c515ba83617a22cac6670b2a165c33fd35f05c916f665f86c686e70dcc271897d1aee0cbca0986a486e723b44418fe5116a456c4528481065e23bc42c8fbb0b7a23643e894170ec24f94413837310cd16f633f84811f7616f446c85dd11c1508e8158fc105d5504e32e868928260b92a10c47315f52b763678adc9f6b0ad47da4f8d85c60b9401e8f8ca4d70a2431b518f874a49ac8c753ed8b6a4fb2a0fd41b0bdd50762da87211981506e84284bd15895066259866aa82f42140ed93dba7b60baaa0ac32f0d4a1a2432d853f189635e474f5413807a4d5e073801707d54c8e34486c8a2b70cbc952868d26ae02dc8ad51718a7e0ffc9124fc987423f22843c6ab210d43e66098a9d20613f2e87c83c70a8a184c8b8845d00722b04991806f010610e47e54c839906271c60b49b7a45226da6e0c43d0886370261ac4e91869504681f857aa81f1454779540d8a6e3eca256c64509592b3e0ed861705d250343338acea81b076c174894d0cce461254fcfe12206032c1cc8a9ea30f461c3e653c58b0a120c9e2540b8b0a120c8f754098a724cea843c6150cde421aa03c66f280b1aac8434a81a3aa2a027e3c31f094130d60ed8c34979f2f3c3654c35986a3f1aa01d1711e8e0f345414d3b9a9a35542f98d3a9787414c5e1826ca803076c84282e307660f145734c35a67e0e640658c3507252c6e0e9894c8b4316042d08b1b0dbd30d63338c34a7ff0f1c61b4ac5958a076c99c8c3522e20f345735049858e08c41a34def8c2a3a7a589cb132092074c6f753fd8c2642a29fdc1db084a30d433382bd20020e4a64fcc9f05c94f369e68882a7f3076c1e09338894b129479e53f7807a44b29fad3ed21094fce0e691eca7e32b9c17153ef8b16449a9f6d3b905c54fae2da8ce2a7d3075c57c41ef8e3207bc90153e79cda0ee42c1527980aa414c8159278a7cb0aec3b68f6b0692077c89b53e387722b9a9f0c1fd0022014a9efc0df01b2304a5d7ca7b01c22ebc73653dda34a099a06ac0d511494e661ee8ae6823f041c08480c1023d4e5e611939721f14ce68018acb0726199c1814c9f8cd24ce220dc6ab0835270e05089c296c3327c3f2422988c608a20c6c09f031927264e48b6095132a247e751978cba1b22834c4b727312566354906887170e2c4ac4127802e049a7abc6b11ead2b569148ad493bb124c4ee505da0ba003c8b386b10d5a1aac0178031219529ae53586068ac30cb42b04ad98d5a465a238c32515b1046e238811aa6af0ae49ab409d84ee0272722c6711c8906c60b781b0845305bc114537f84fe4dfa88cc6112231300e9c088e2831b05bc0c6458398064f0a1cec39d0b0616829edc03f14894f669579205020d43ee07090fa90c3217c2748860a7af196c61e53d587c62b9a684c3a51a113c060438f00a6e71a3c3539372a4eb19cc1819274a7a719ac1c684b7240d4f468248fa2a79f26345b48a2716da0dcc5325373938e4dca9e6c4f511494f2e6048a92a793031c1a44b278ce62d4c59353c7890a35aa99cc2bd26be240c573524b89c615ec328504987860ec49af8f6726712f560ce854317aa02e40b0500d83ae4aaa7e7c0e1201a492c97046318a1a259c7e7462f8c5e40cc3189048a6670c7c42c42ad84ba0ab2500c327063e2802213c427116919ee33d867d1431394e15889f2963b140c615428d963a0a326cac4330a6927664ec8d952666394a9e2c4170fa9285e33c8a16a7870b8c17580dd15cd2c0e58182e8a7832c0c57382e4a77f064c1be53bd866e3daa9ddc31f10b9188e2358622a71300f400d535585c60b944f89354a5570af4955490b8da6242a3eac2b50fa9285e33d867d142d24c63698930a4934e241334fdd8a8e03848b88fdd2492130a8ebc61717452f7e2c58695091e140484d91d707722f7a4a8d03b12a1283e5078a7689ef13dc46753b987720af49af50198ce240629dbc66f0c263a1a9dac613213d4ece24d8f76a76300fc07342d785660b5a515c6cd0da628aa9d7c3a115e54eb60ce800ca75714fc28e53a9a70e1b129d3c0a70f454e9693e8a25274718ac21853919c6a4e429d0c9c101cd4e7e01c803d02c94e7624d91cc9407280c4525399817a2d12866c61521994e5e2c7859126bd4e5626c8c30a72307ec143826694f319bc354858d14f14e3e0408070a71b4aec22a51cd8d3247329c4d1df04d14e0e7bb858f19614d4e9a988aea703) (q (ReplayFast.packedGroup 6 0x35240fc488582b62214197891f03ae17ba48fc37302b6221400c80111506247c25e84bf065e17bc2d889d9164625da4ecc32f0bde16c474f86a9283525de33990c4923f056c1978373123e221400c85ef0bda47ac7a09033238d247e0ad832f0bde0dcc44285ed21521abc2d582bd0b9a496a442c15b06e6247c4424935926a081c4ec491f865e17bc1e685b507724d7c541488582b60cbc2f6867306e617bc44290a90d6e500c16e86af01c6400c68d488582b60b8419783730bde077ca0a8f670a3a13120add15b02b51c066b083890cfd0ed6808830685e72dbc0d7ce67119d056e0d7815b05d60dcc17985ef27da0c12179c37305d60b8c15e86670eda35dc28784bd09760c1459d85e90ed6172430582391a921f7a178c76b197e307a0d7c15b035e38ca150d2c3198e49f20d7c15b06e606bc15085e90d5218344ad853f18790a8672585dd0a1e2cfc56e918a835f056c30881db0bd217245eb415b835e0bac1b9815b05c61c049dc82a10a7e198c74f80e3057a19fc1da861883071154321885b03060bcc1784701835e0b8c32e86c9054206bc1b982e30cd2312c28786d511d9193e82c83788c87275c48f8a5512ee2bac11081131c2d165696b8884835f0dcc0d7804115a2056c1b982a1035e01042ca86731f09165629f84bd05ca198c5738c9f1d3e0ee430c41af86e60a840d78c4b0cb61a9429f866121d23a7a11dc23b047e020404280890c85087e7178378835f0dcc150850f02b614fc718859501b6038c3398b8527b23d140eb85b321a240dc74f92f11f9a04cc32787130e6a1afc37786fd0e0219fc820802b012a087c05a8279035e0e0c8144b858bda17446914595a0d642b2150c37305420b8c15e82eb01c6056c33f86630b2a4ee425f83b51311165615082e30cd20dcc2ca8d7709821adc854459585420b8c1b982eb02b61474339866309761ae456e85950c3217741f6459585420b8c1b982eb01c6056c28e86730cc612ec35c93970ed6115490e903f1c710a86150815b18790a8615085950b6a34ea591cb231709308e7b38d8495a3075c1dc867e8b2b0a841b98e4b1a6a038c2f781d705be036c33985948c733d341068f108b2b1dac38b8d1a85430de40ad851d189e1f7a0adc37305420b8c331815b0a7e18f474c863882b70dcc150815b0c2a18e42ca83788c7335dc2f745958ed60a841b9851d0b2a0bac25e815b04aa038c30b932505c60af495190d905464f6412187df1fca068c31c8167121916561b9859511cd24361bf8205042634c466a8d2b1a5e2ad42308c7712190dfe088885715722b420adc2e3057a197433186690eda19cc8c8815b04ce4e2c6a4837e82b70b8c17580e30cce198c151932502b6308c93085ee85430a840ed85e89d33143ca0f42a18ed60a8233fcae70cfd399e23988929c63399c26342a185420de269dce4b0bdd2c8e59193e49a6b399c26248718a7e1ae2150c25f03b60dcc2f786890d4a0a8425e84b91a760b92150c1db245241ac1b9825f03b617bc34486a50a1e4bc443882a104a2074c74c81f90e2e256c31c84bb27b222b47738d351102211c7188f169a6b34d477e941311cd3bf622a8e31041a2ad44244d359a6a0fd47834ee781223c341068d649d331a2435292a50976013c4ad4d2d860a3d5451246278c4e34c41fb8f028c4f0fe41f98d2c86e7189c1b98e339d3217ba4cfd0272199189e4cf92ab06e60cbc6bb82e30eda4f6c28b8667060a17a43ef8571033e065c59d86270ed60de484a860a933f0dcc719899f065e3a662f68e3f8ed6172460f499f9c6616bc0ef899f06e61aa43398f6b1c7e17b42e693a09c7f267c7b58e3303be17749ab4e33933e0dcc35486730bde17a419785930d123dac01e93a09c4f02b48f0499f86e638cc2f785ed03ae076c2d98e2704721dac4cf4e339c6638fc19783789c7f0dcc1bb80ad197638fc2f785e90d123a643524e3f83b638fa74cc0ad0d5219cc28b85710d722cec3068a5f0bd2164c3b5860a9c7f297c93e4e339c660df271cc32f070138ce1b98cbb0fbe17bc713c76b144936ce0f989d89b2743641be4bc19782424c68f820b1d752f067738d931d5d287e7d8917f178210cc50f496d92da216a69dc66312b534ce7928f2a8be717cc6994ca1807a3e943358fe70b1e07924e5c0971ace1cb437390bb009600946d945f39e0a0fd478542499d4e36c41248edc834f069c104820b1a75069e0d38f1313963c820d3c20d034d0bc674c82f11c6617cc7134c5d99423174104820d1a8d317669982151dcd0bbe62e82ef1e6a38e2177c2f305de38fa62ecc5d1df95076044808305520de29eec6d311990dce1b988e6a663117421a50d1a1a20de2936c0170026039a759c6c90da93aae35b857297270e4c30a86b9232200ec2278785264a2e4c04093dc86e70dcc34d85ed23761b52752cea306f135260408d489d47313c1bd4d49810a068a69cc4431d39349612892569a470ae434b8308989f02b462781a29a3717341c8801a9a270854109820d1d492b561028d2504923352568cd1b1a4617cc6894ab9842608347598ea30be63aaa2abc5571572089c5684ac98ed6115255bc76b009d2ac69148ab715aa2ac49368ac8834f069c6a485f31a713b9618983789db7008400f80009c873b6c7218ee49a6f4cc46974d2b9a6e0a0c6954d67812e) (ReplayFast.packedGroup 6 0x304c2f7459582360dcc33985950d1639cc3c384d314f6287c2f483d903be16bc2d993a10cd6256c7b582bf0a9614d494887de943f0dcc73984d30f0e19cc2ee8cfb07c617241e782bb0fbe35241bc906b19763a8c056930504be287c4ad4a7b86e6046c73984d90f0e0bac522801322421ffc1f485bb0ba20dcc08d84cb110629ec0d78f4b1e9238dc6a78f331de211ac024937e94f706bc52aca7b04260834756496d87d224d652a84e08b2b17b408d896d06e619cc2f7858b0b2a00f416f81d715b9165633983730d2a223408d82e30cd2045c49a859494f734741028d308b2b147c18e922714f616544424a7b8bd63304102820d1a3d24d649a85ec92ef423459f83e8926b046c49a896d85ca0bac1b985ef03be4f5249ac373126a0b7c9f785ee926b046c17182bd06e60f8c9af488d82360de240cc1db0bdd1ffe7d887de8c4f35845a945f3909207cc44845eb8c4e17ca2dbc88d0da62252194c563240a040a16dc2db06520fdc1fc8f22865335141f98d4085b734cc6a34189a1f60c7439f411b995a046a0afc6a908ad046e0af811b216a25da0afc11b22a2046c4bb815f05b60cbc28f818885b72a242db8b9e83130dcc197811b12ee17ac0af818906ee16d461982e916a600ec36c91be831319cc06b80e101ba0b74903934b0bd9057e08d915106e60ca4197811b0bd60ddc4bb87ff1f9e0c7428f8137059a0b6c35b816502be31ac5dc939f0312220a16dc8190cce0b6c2dc48198ce60ba492c8aea8fff19cc06b80dd05c20b745658c13060a17b4006823d189617440e145eb823619cc4bb85eb0ffe16c44d147ff8bd625dc2da85eb12ee046c197832906e62a247e2851f10321ffc174481995122bfc7e2867301ba0b74609920f0bd917ae4bb832f06e619cc2f582db172517ae4bb811b065e17ac1b98673060a30cc17485ed0cd2197415f82bd26ba4ca42e883e507c6448400d804306fa0a440c98bf88bd7046c4bb8fcf065e0b848a885ed0a3e0c742e88bc0823732b408d428791b20e944524117850e045a08dc32f06e619cc08d82db187910ae1ad8818823725dc08d842b05d217ac1bb832f0ce625b428f8a7b0b621ae449a80a70f0924d619783290bd60ddc4bb811b186610ac17482bd1b2625b428f8a7b0ce616c435c853722b224d46678814926b24d440a4a7b8cce2c8a4b6c5eb06ee0cbc1b985ed0b921fe42bc91c68dbb24d4667411b92ee0cbc1b982dd1a464aac08d90430a3e29ea08dc373065e17ac4bb82dd1a460ddc913811b0a3e4394854411b92ee0dcc19785eb05ba348c913832906ee4aac6c986730bda42a465f86b70af60c7436e828902351b763fc84dd110617cc1c581af0dba25b2691d3ef0bd9346e7a983f51ea133ee2e288a899ab1a542e293a0997f1a547db45eb8bd632b63548cab8d56115a64fc67323a2498c9d94c958b1a183482d45eb8bd625dc0eb81df06e60b6c1978673189617b2627c1d71897162c56e4c3d92ee2e4e0ef8aeb83ae16bc5754b8583e62042575c5ed15bb453c9a5801a95a30f648308c1e93b338447068e0a92b31aa42c991268bd717ac4bb89d912b2410c9da845693b325dc2f5832f06e619cc4ec8501255617b434a858b15ba0ba4619866315d62e4c11f837d033e065c2e485d107ca2b425b7cce50406339a591d0e50b712bae3068e9f0ae20df256ec977065e17ac4ec85ed0b160dcc280867305ba489c2dc86af11512766194837313b20ba415f87fe93b317ac4bb89d9065e17b42c592271d5616e24ecc3730a7e276455d4ad18522022a2f5c32f06e617ac4bb93970a3e0c74955873f14f719cc9fe83b707962b9c00d82e9016e3e5c8a785ec94ab021c80f491f802e0f522f5c32f0bd6247c28f8977085710aca014977865e17ba48fc5eb05d20afc19483730fff0df420991be8bd70cbc1b982dd0bd6147c656900301c617b485486af203117ae194832f0bd60c74955891f178117ae1b9848f2006038c2f58c130e0216c41be8fb106e6123c2f5900301c6304c38092eb097e3a7a380c4c10d6e16e22f5c0e320060dcc16e832f0bd640643588d7286e70dcc0ad863980aa06642bbc0ab06f90dce0ad83730c721c0419787ff0a2e15242bb47ff993e39b2380c15b22a21c022bbc19d0aed1c060ad8639065e0dcc28b854701c239b453d93e7256e0b9476f89630cc61c0474f897703321ffc60890ca92ef151c19780e105ca198c74f8e6d1ac2433c71c463982b60dcc28d851d033a151c2bb437382b60dcc1978d7718e61a947c489670cae197417280e1113a25dc2d990d112b614f445686391ad125de1b9832f1cb90e2e7278c9519f50dce1b9815b071625dc2f785b5076e4f0a4bbc373071635840ad85ef1fba25aa1c5c15b0bde3f744be873f216a0e2a11bc00d046e45921c5c88302b60ca42f78fdd06e63f1408385b10ce625f439f89a30b6a04dc166838b03130d9c0d78d631c9e3b5470980230162033c384872d0312084475083771e550e2e0ad85ef1fba25f439f83730b623a7c29e8fc50ce6268c2f680dd05ba0e2c83f91c6910b354476282071de50dce0ad8e9512ce2acc39f85ef216a220c2f785ed02b63a544b38ab30e7e19cc2e885f306e61ae42d981af1ac6081c76a43739d2a2acc2f685c90a7a40cc179415b86e6056c197888519564eac7a3491f9b26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18143168cb8914f229c42d4999829229ec36448a790d20ad442d889511c622dc45386830afe12047de476597022bec51c8b39133224fc5ac876514e929ee32d92b094e72a5c5524a4980b62922533c01b168202dc270442d885a18ac3024a5f81060fba526c6110c86182430380132745292e0d788829493044c6c44a4787724d7a521d3a5047218b43654a3f8132377a1b9c3730861287e01b80e6876b0ed41a44a0f95ea2cbc1b58b0e935f4aec22949779816306a486c60f1d0d147e307851e91bb0d2445d88f091a30eec95448bb810a491a454c3a7235e47ca446d2e301cd21d61d8935e90db109c476485f87b2245c302420181120802423cc771b5a008c66e4187830e205a40cce9b1d420fd4687480d81c6182a3ffc0e3254d1f7e79e90a111bd1df61e693e28e9744e478091628e03213442588551092214c69f88508bf712648fc41518d5a0d241a381510bf61ae237acb1923362c42327c599147e0c3231dc081010618ea321d32704cd189e29b91dc8c173d9c9e8418791a2061c43a45e58d564de22eac6670cd24ee43804595a37e0faa2bbcd1b1aad147e3548ba2886b13ac428442997720d221fdc5a918ae0dfe1d38af486e718ac3654329a1e62d2a186c42914e50bae5868fe1169108361d38b1682af1b3c472414d8d9e289a08dca8714ce2d742a68b3c82231b4c46740fb8cba19a44354091812201540548576812304448a8809125460dcc088811b255a03ec0a692a506f2035c34c82b910ca055c2ee81e5843e0c220abc5e902ae074c0c4c3e30035055e35586a9211a2cfc21c871681f7024415c83730222046c33992a302ae076c07d89570bd1055e0888091254a035c1b992a32706024443282b906e61a64088811b0ce64a9406b92a319421bfc332830d09b63fa42f74091822245446568090829b147c0c440918222046c048814d03b642141c393c2829b04441b980910236175407dd3c303a607649e0409183ca044408d85830b1e004c00b83731ef219cc04882bb269619ac34585ec8123046c1bc811103ca0fec85a8373023619cc2ee8f790d164a342c1858f003204dc2659095211a03ec17585b312b614f43ef819303320ca43648e27029a297c21a91bd1106055c0d7809082af06bc69e820d1cd63bec7168a431dc103ee0f283fb211a044408d85830032425485a83730ce617747bc868b251a163c3358013002e0b7c07d926b0b2a064c1948ba70d9205240ab85b123aa220c5f185e511ce0dfc7fa886d1e2a081c7ef8a4c8bcb23348ce8d5506ff0dfc55c8ad51219165608d837a87f7044408d81e50b060dcc1f185ec81f71834696927d21d60b7c5758c9f01f5079644685e50222046c1b9867307f60b9406e81e5036e17bc4548e7287f7179430581c50222046c1b98669057a0b7c0f2928b0072165422a83fb196e39cc27189af268a2ac21fdc60b05be4a2c15e81e50072115432e8b3f038a046c1b985ef1ce6138c89086c50c4e0fec3be87c50b524a722cac5e50cce0aec3058b3f19760714149811102360dcc2f791211ce6322c271853d0ff2256c623810d159a190c3078595253a16a43e1875f25264f3a2cac64f25361652327c3a51146207c3a5885e8c87189c1fd877d0f8a1d842d48b73145a429c53443fb835e0fea313cd09275e2c32305c11102362eba2f2c11b02224f0c1b985d587c617a22cacb5f074a2c222a7c3a3074a2b7a10ac3e30bc904466568110822f3e34185411182360de41b981110d320ae495182150236045c37a8abb266a076c93a41178d320ae443292a5254619cc9d08f8d061a17547174111842a046c1b98fbf0222206408d8379022e046c1728111042a0dcc7df854f03be4f542f6454fa60e25da08bc111007a0b7c10a811b06e6045c57581839f7e17b2088c11102360bac0c1863d282e12fc99c4183842a046c1b981179f7e17ba088c11b06f2046c175921f0eda0b8c15e90950ce619743348117211a199c10a83731f7e0dec05682a90c4e0a2455d93a100260fa4983904302360b8c333821506e61db4175837b1766494c2b18c8b0c16189c5488fbf0a9e1b5442d81830c8604447fa82f51a95153e08d8373042a3efc87045258d621aac35786a9009e4bac99842158236085433182e505c600f41b987170a4a1e1c3ff910f01cd149608d82150cc60b8c40c811b1d49085608d83730ce6287c3458787042a4a9443282b927423e348da42158236287c10a83730f0e505c75242158bd2046c1b98a1f0f0e19cc752821505ca0b8c0ec8cd4842b165450f837302363a94863868b0bba39cc15d91590c9e08540ec8d6100d6115420886c909b2046c17580cb06e639cc27187870a4a153c42e8a0f1911153e5668847101a218c2a78a60901b47244068c15118520365138c891176044c40648479e6e3ac46ac452591ba221c4238a4b14921494523484786b6211a46eca7b11ba47241d28a0f060129ee42c835b10c6298460a8a56842b4f541b941a7834e390c7fa82151a6d287e2f6811b06e60f8c50f82eb05ca0afc53d4a1f86e6165450f803d05be17bc575c673189d29ee7bb85ee943f046c171862727fa17ba2cac11b06e619cc2ca92a3254a219415c8699143e1e1c9d08f8d061a171c10f4a1f86e6165434c82b910ca4a9408d8673143e147c9d08f8d1f2d287e15c903101b6) (ReplayFast.packedGroup 6 0x14cc172411591da46ec07781150d4e42d42f342ad80720ab208ad1bb022a179a294c6310121045655c80910bbe2ae404880ef0cea077c08a852927f6032c85f869110d914a608a867501de2ae40ef849e822b19d40778ab903be02441f882a10a62128433d8a03022a0a76369898c822b4d843698b43144e07cc18f84830cf218344b287ef0fea1e5c3d88d6b0e76440c54f8fe10a52161c2c4802d038a045436d821704321b9414e804a8a5318342c684830a522a7c2088a7a8cf703bc55c867503be473a298c58d012214c421281db27f60c1416e92392001077e04880e11512151c7ee850303bd19d60778ab91522024431886a70ce6268c3068a170c2a150c0ce867b0cea2ddc5178b0f27020c7c4b287ef0f2e1ec42838b4d15ea12ac3c18f6c8ceb19d43408857140e1614069895514424ccc11084170fe22592340c31f11ce141c1a0467595c62834588858516022c1433a897a8cf7294c5488a5713e61a9c33989a30c1a150c0ce831f14de298452c84e912ca1fbc3cb87b1267e1e0c5854675882e12143ea4531a80217b2077ca9101dd127e990867d0da64f748e7898d16ca29945a193c515dd0f169fc85ec869f138c2b942bf8cf61b4c99091cf16be3f1c577420d9252248424289228387310443a8c3a8337177c04841339c7e17ba077d1bb11da0d3c15f8f69069e4c8415f820d069e04cc07784a1239e285c18f82b50a621a7c30b909f0fda229c4ca413382660afc10680ef0d4e18540ed8def0a3219440e1900d232210545e082a30f0a066c85f434f8bce1a9c077820d057e04cc0488867266a285c339861503b650042f28313069e0f1424f80d30d3e1fbc3cb8c35153e284a24fc49f180622ac2418340893f076c30a869f0fde1e5c61a8a9f16410f162138a170d3e1fbc3d88b0514922b321a7c1db0c2a285c4c2869f0fde1e5c4518a9f186a2c7a1a0c5851ad61fbc213896482672a4c15f820d01de04cc8cb8537066e0b8c17281d9111904ce0e08681130204cc5bd8a3914ea0ad42c287c70ec60d3a15fc0ef0bce056e56293f903b6056c19b93f4841b03bc15f877d041a19cc308940d0ca1083624f83c50d0219cc0778611057e50343be8341147219cc308940d218e0ad48e78b7116f62ce41068a8c893f29d41e2c77d01de0afc3398611281a3da407782bf0ce61844a069321063e0f1450b80ef0efa0afc3398611281a0d0424f90c70a631a7c3f7879716ea30e45078ae50afe406a24fc6730c2250348e743c58ce603bc30882bf281a12821a0c6110ce6076c2c68341060a17b41e283b30c86253457382330196127c33a88ed0ca217b4a0083130ec90afe3be80ef057e21a429888db14ea260449f88610fa228e4340893116721a045ac854d0f5e15fc5bd493196ce07cc2e048618d021ec449c857f1ad6286c51190f5145114c63be82bf1ed203bc3be82bf10d221845ba8531114f285c34f87ef239e229c498857f125235ac48549298906120449448a7942e1a7c3f787b10a0e229c6b58a27144243d450c48a78afe4d82434c6110ce60d042a58fb290c30afc250c6d314c90d060ed8340857f1df4339890d057e128443488db10b61a044c082b5114e300c2bf820d2025128615f8673121a1df450b886111b2267c0699333141a1284503499f884e0c7c15a869f0fde1e5c4cf8a0f0a0e4a0a4cfc797141e2c145188b0090c319cc4868a6910c2279c4f489ef1c762792430c31f10c2285c339890d0d3e1fbc52b8c3914a50afe33980ef121a076c2c68305149a08cc15f8091280210242bc8377133d0afe0ed8305146a0afc80085ec946b076c57c467f86060b8c0e9867e8efb03bc3be85e685f3133417c4a318afe4f1a3bed3f903b6056c19b877d05c51a0651a8a1b0d0228c251ac6830d0a2cc24cac8bd09061b7c46b858511a903be8cb80ee927b4ffc7e5477d8efa0c12436ca170da64f748e793210d8a29945b285071f691d9634f87ef0f2e1b168b5933f239d14c618f932088673f0c2f340ef91da03bc08842e9878217b2099c1c1146a2a84174893c81df179c077813315720244171803d03ae203489b80e7086602f4958443382662ae404880ef05c6075c40686a7208649b42198765266621b2219c58d0c1a1b2c53d839b27490d0672a83048387451457581fe81df179c91e81330ce64edc19b81c3068249b4189899901de2b5429b8433132a14c432d8ca486832f7493693b70c1a179452141c381220b84339900301c63e6c40683c1182618347d1865b1ee2070c7ce86c485d329c45aa834116f104ce2f3813305d22b7c91e46378c6e49ac575cd4906f92b7e33985b30bc92b0601c8a5f00dd04ce91e85e715820b9418986a7208604cc56ac86d0ec92666042899890db21b450b869f0fde1ec456688e71186105c4494a499622105c571413395820b9418986a720860ba4365862d19724e9451280170822041c099886d22be44f456a8895102e21a442d88c5149220a256aca170d3e1fbc3d88acd914a230c4338bfd10292b06172833701220d8e70c923c83bf075c0ef8ac11ece0f041b14ab9838223b2558c0e320312a6624b91d0952f44ec4788999810e4b3a49cc93916622d3c87a8b66869f24fc53a834f147235d45ac4533933248b2219c5330866021c077852e841b083457d4a8795321b5c5af4a7b8c12)) (q (ReplayFast.packedGroup 6 0x93e24287e117221d7417c405b924e2c444bd924f00b607243aa8419049e08741108a5723763f548828347133248021d4c2eb107a0c9c4738111064e19d440a86cd0b0e19f431f87590fee1a7c06687570f3a4cfc15886370bbe19e43258a911306141c59781c90b0a0ea2325cb7d16b61614241864a8cf3138c87b463789ea1a6c4228a9110f5161e33e86370b0e2e0a31bc67d0c7e1d643fb869f09ea19bc30a85e50cf21d3c2c38b7d28162d6a2c3c66f0c2a179431f8759056218dc1c9857d0b0e192a31bc66f0c2a17941cc86371522141a33cc58b0bbe0e4c5638399090618da33ac11105d624cc15b869b0c7e033436987570d9a2db43ce8a910d890c9e18283ff064d18de06692990c7d161e24188c2864f1a6c2f683270d9a4bec51d43278d3617b408882eb0cfa4bec34d91cb108a45dc27a858682230c9c0884631815609b2317c67d2072493a193c32707823e8c32d8eb2864f14fc33783270c2a18f42f286a91d82013a193d333064d18b618f862b864a20aa193c2eb0cde1a6c3159343064e162c4a883350e2218b43ac87f70d3e14f484d8f8f0d2a4b52316c827107a493c42c462b85d6070434d8b2a8c4f0acc4f945c38c2a09b227bc4f7194d161e3668587128228ec3f780cd23111626158831905a63fbc4b245878d9a1a7c51d831913c114f63a188828a671b4c7634531846a29aa140c281225114a688c803b13c50c561828409081a0ccc18a82a111090d0e6008343056a269a23cc04f0cd510ce2e48f7d183d106e32187a30102090220bd30f06910efe333858f0b222c0a1d9c9a3238d0c9e34d85ec86471a6c095832710ed0bae34d823a84d337cc67782071bc909660bc905e847723b411bc12b0da9085e09591c683bf1aa488541c3825632ca0cac32710dd056e2a0857282a316bc818412ba00a0382092c415179209a208ac8c5082e2252077c0c723421382070ca9101de0aec1a383490256049407086e1046248fc364868f0766179a070c0ef0576045409591f7068e19cc070854922ba35bc7c381950a52067485c8c1d00f60c4c92588db2222259406587ef0f2e0baa070c0ef057604541a4812b024a042c1a380910ce6056c364800d046e196c3478c3f01c2146432881c306f60df418982930d9605442f38c332002071410b88ec83870aec3a386c9001a30fc3478199057e307c2f340e181220aec07081df181e4b841e1912c82b704548a8812b81de0454095815b218e161c353933505760d1c11a8c3304a20df47d886cb237618da0add1bb05760d24048815b038630cc9559137077e179c9da853c838746ec15d8349068e02440d981c3187e096411d8bcd24ae2baa11dc67308364a3c1de823a84b301fc191847906f908ee0978017158211520e1c6a70ce6410c48691050a61056e8dd86a7086504ae07782bb022a0d1c11d815b03b20964128837d0ce640dc15d8347045a08d41a481c30a66152c7d88c0b025618ac9674533864619cc81b82bb06924bbc00b91bb270e1b2a0e1c6a710e23ec48e0415b81de30cc15d8115068e08ec11883490122161c0ad81c3226e00fc29991bb0bcd14ce1c986590d91056e077823b1866161c88282bb068e08c428c815b0a65161e15d8347045a08d48dd8a96847703bc08a82bb06920d1c2c381b30b1200f4170912d226e0dec11d860d25e223aa10bc9650fea1cec46782171d2e17cc6dd82f510b11626476811101de161c2c485c305760d1c89984788b87138c08a809101de44142b282bb068e161c2c48bc91ed60ddc149831322be07148dd834902164b0c1f8836708f2423403f928f025e005c21885b50b8620a444a88b710b6238c40b89d7156a016c0f980f5139636722e1c9650fea1cec4708ee910b116260778587022a0df491e8323033e18b415f86ca8b0f03bc15d8115186648f41a4910511e223ac24ec08500fe3dea08ac0ef057604548fb849d152514ce2c485e6893b03bc2e1858703b204540e9849d0a660aec33986270bce18ae35389d48b8714cc07782bb0c56170a316cbcf22c918ae29980ef022a4a7c722868f0bcd170e19b93548a672a4c2c381150ce616cca06413396c62a9208aca93022a04cc31785e682672a4c07782bb022a2be433985b32679045607785330266161c01e81150ce61a9c34790490b124e842e190328b130aec339830301b64dca099c11501de0aec299834702664fdc2c3d29f01dd04ce0778133253d14f618288dc8a674ef40774531857614c41a4413381de1a3c15d86a70ce6162c0eb866b0a66177c0994533869222ec06343b395960ecc2f6453191764a3a08ac0ef066e1db408a81db0bcd045654980ef05760cdc7b583470eda00f489681b311ba18343398f9b226e0d22077d1bb01de04549da85e686833e945d442bf8c5a18ac045419b857a4fa2077c11501de14c42998a8111da14c41a080ef022a14f409385890122161c328819b057d16261a08a928b0f038472683c307622c6c00d434181de18bc1a0453381de04543398611280914c608a80ef033614c429e86a7131114c697d8340833703bc1a085310c5e066c53945318682066c0e0434191da0d042f344a1a28a0df21a0c0ef0a6614c40ef81150d4e14f474f860d1502128499986d3142e2ca45138b0916ca2da424083408a672a4c298c0ef22a203bc08a8337232e) (ReplayFast.packedGroup 6 0x21c47d98e690bca074411b86710a8a185c7d983fa83a3459c34d88ff135a274408983351841071e0d485f10d36074431581a90c4e071a0e8c1c703521b3451d84a91335071e0d485f10d3645cc31582370d9a06a408891731812167c70c89b703d649342c0843b129627144c789ab12ca2c9411082b50fde07440e387e10fa6121c24484850bea10745ff41eba49a250c4d084ef053904460d4869b02220c648e792ff03d50c6608882b683d716041a7890a822308dc18c811103d606a436692ff1421044611b811106330d5411b836b03d504460f581a90d9a044497f891082231b34088885c83d708dc0f59173220a0c621aaca630d910446158867d0b0218fc08887550e9e1f2425286de869f033423841eb835207ac97f885883d706a42c089a722e62a444df867d135607ac4e2429d8d3e1fbc3e28f8083d70ad427441a9846e1a6c0d4861703d619c42a28fb321c207ac28f823683d706a40f5829d27ba08dc2a08b1112760d3c088429d8daa190436a8a91084e259432487ee83d720ec15b8373046d06a624181a906aa4f7468382370a8a19c43079037053a073c36981eb25f614ca1aac2b70353120c2cf883d035230a46048e190c52264c6ad87ef166613bc4b241a9846e151433886cd0c1e40dc0d48827039e1624168875525f61f243be41a9846e3fe430785451ab6073c1aa87ef14ee1a7c4b784e30732375ca0881a886ab073c1aa44838906189434d859f0da624cc8e781110a664c1c7b44625856e120e11b848306d718941b5897b022223da312c2370a82356c3f78951069e1a7a241c23710760dce8b9897706330c641b5c541069d0c664b289bf139a1fbc241879701aa12aa11bc59f0d3608dc1b9836b0c4a0c6427981c5140e0ac47548af68c4b0dac31292fb13f518961b9836b0c4a0c6618c8a068c4b13cc0e28a070562424457a437393760dae0e0862d0d9a0dac27981c50d3620f43698373264218dc8e3437389e61a6c1b986710a7e078c2d283fb1f66097c31245898566394a1fdc69b14764bfc870437389e6071434d858906e60fec42c82b123da3aa43aa87c90b520e9c97d8b1087f72c3c517918707f50dce8488c5705621f2c3e68a0d0f3a1d641d3837286d723f43b288fd0d9a0dac49984f3038a200c34e82b11d52204a1b5c36b0ecb0c64401436b89e607141b591ed0eaa1f242d483a7124d0dae4888907074e16a43e58a910f3a0dac484469d89e616940f1462f858e1d9220dc41b21650c8e36683228a671a74990898d0c5e2d920f5ca65207614cc0f54783864a20f23bec8e11c3e209a216c6a9085917ee33685fa8ecb166c6c04763878e308a3b0c31727e51d763538b9e8ea319c4920474783b64ce2186c59906191d0e2498e1c8deb3f9409546e1806e388236dd0b11b19188e14186228d8b00dc66b46958a723cec61d46818d9a21045fd467b898e010c9be46798d9a210233ac22f04c2268a325c5191951189e0e692ff0c4e3aa2324c1cd0ea2258485b93f3113513468dd84d08c8308d48ab4637a5fe0ac49ee909125f62d92279c6d5237613ca317c1cf25bd18ae8828fd50c4a316c0978015001e005c91a8abe89d313a424090aa8c4b04ac5954589a3960b341d385a90f9a1d642c445a58ce21aa430888708b13210416c44f7839a252a27ac1cd25bd13ce02d84d18d36179a24fc0ff061510ce175882c883700dc20d442d860a29e419343a98dea13d44414373819a192218acc65217a38d418a43438d320ed219fc48f239a0c9e1e683b921f10c568d0830685f305fc183405b80b6401436a42bf8086006a117c19d0a862f5495f41538c4a471a045c4090af5016e175862d00b62162032c9670381016e02d80650752022c2a384f7267613b2045c22f0752016c045806509a2054c30a8ec1009e3c6a127c54707264f7c92a422f81163e8403241538c5e0a72045c69b00b601942c38305078217b497d91c680cb019417c808b09c6016c0e084d105621a6c4b38a8f1ed2177c8e7867d09e62da45a18b65090607cc2c28a5d0c361fe42d2408b80b6019412786150cde0be4760867d0d3e013c4d187ef0f2e341c0458399072619642c590be81171a6c36991cf22062d0a032c24f00b6054c501869b05d60be40328315086617b2032c2f905d6016c12786150b1a0c14535812109a2019433e869f0fde1e5c3b0822f043a0e641938343067e043424f9231019616240c982bf0116181421683728b130574129837c893f2d6c8818b18864f29848818a5685f3093c843805a849f0be412785890c56134434d829d093e18bc2ef8a8e849f0be402d85890382134412783270c5d093e0ce8543069e19f434f87ef0f2e1ec412742f98b12134402d82f90c6e18bc5408f688c6f0a7417cc05b05f20702315c69b05d6016c2c481c10f6e0032127c99312ea25ec12789868b13016c2c38305073213443158a030b1118ae30694068b1319f434f862f0fde1e5c4bd9103130d161e30686a90cde268a268c2eb056e0ea602d81c105d61a6c3db432789c6259a17cc19d2459093e58587831fc1016e127805b05d618aa127c31f00b504460668641233e1a7a02dc85902220c9c175866f0d360ea44df8ae3196a473c02d86150bca2c14524824f161e177c9e680d50b11093e1588b110cfa07cc2c28a911602121412791ef09a1))) (q (q (ReplayFast.packedGroup 6 0x87e18982d70496087c25741c38122070a16bc18306262e320cbc197038507760ed8b8c832f065c0c1831303b9092e0c182b906260b920eec68d05723fac12581d71719065e0c18197022e0c4c0cc8195832a236a0ccc2b90d1a0b9c7f580db0bb22e320cbc183032e02447b985e6832f0c4c0c192a3200a065c0e9811705ae27220cbc0910572045c18993550d7a27220c1c183032e045c8d685e313bd065e3128183200a3dcc78f88ec8307065c18986251f7e277c60e8183022e0c4c31281971f7e14cc0cc90050cde18542f2858b062a0c1c0748321089e075485481dd07c60322190c0e913be1854337854107961ae402986410d810c1e30a84d515763e3c84d85a50b6a039400a841a832f060c3128313060e277c60e8183060e277c0cc8313022e14cc33786250c2a0ed42c58697064225f428d83fb089e42a4390873f0ba2065a227c5b509e623b21fdc6150cde15041e591750d710c8608b85330cde18542f28313076a1a5c29f85a510e218a4330832107f6190c2da84c7244646a21fdc66307f50c863318697127a039405b830a860f045c107c5dd11b1060e31283130306083a0cbc30706f6065c58a420f8bda0c8418986250bd2066430a844f03aa083a227c6150626149c2da844f15fe083e315820e889f113c1369199041d1af62888fe88d3b24b472b892d1b32374a33ec615060a42ca33ac6151c6a07ec95980812491107620e837a81932a7400d8a4f22ce0322324c58f093d190633c91b2889f1124227804f24c118ae10f93908797185400881dd079601ac315463780b60c8a315c3052321127e34c8a9d093e006a314c61503ba0f3485441d58c2a16440ea85b88c4f19948c18f668a9f488c83945338f32236a277c6ab0a764982127c69909dd084e1e3824e8333401478f81990641032616280c8833323b4299819906263efc0cb819f0425135628084d48a4f1a348a44325822e2dc20ccc527064a0662293c6d303310c961928834833323b41908fe503321774293419986260dec0cc81e30b6616bc1899005043e18a42a7866d280a178c189837923ea389c33190af0c4d18a610f8fe90a0a083a0ccc31303320dea305c5490c26439a0ccc3130a9e18a42f18fe926ee19b488d81991dca423488691f50cc642bc3054627a45e189a314d0050a4d083e107837a8c4f47243c48b6c8b9748bc4204527822e4a72283c0db156112be183924306f50c5618a86972345107635e8378845f06148f34117822e08bc47643b5858249ec63286971c6a0ed216bc627254908be346859f062618947df86a50a26143c11782b905ce121c5cd80910da108be190862506261a343528513045e14dc28784e31f7e13442578b3b22a2229416b8831105e107441d44af8626189434686a50a2613442878fbf22a2229427184f705ae20c48c7882e890f1a342e541cb839a072c4a342e785720b9c7f5824b03a62e32117c3130d1a1894352850f0a26138c7df859f0bd2121c1178feb019618a45c689d3038a401428384af0f361f2429344af895e48547f083a52249149e6e885a9074a2202283c09122f908be312848706261a34352850f0a26138c7df866d0b3e18ac190900509a2141c9bb9067045e19d488b806d079e2abc38945078a0e035425587951fb60b5c29389cc85af073416b4527938a27844d5852711f918ae31283130d1a1a9428788a4890f0c4c34686a50a1e18ac18984868c570c4c3158c1d064118ae189868d0d4a144c28784e31f7e13dc06a88a50a0e12ac3cd87c9252e16a2314c68d0d4a143c23844878572167c24393548c4f0ae434680910a16178412542d7916a219c16b881489a31ab42684625a00a341217cc1cd10750b9e15c848705f20b9c4f885d98612350c18580850209121e15c8b8d1fd6037437f830886d719a416182c525ce130c1b580e485f32f74125c30b0612176464c4099800202641258dfc841f0be42434205840a083a109c379090e4234886420f9a2634546884205841e08141098d2689ef072c27b460b949629522b0d2231585153e1898ea31dc914ce189837a843b18442998d7f038a09b41338059043a051c3918a0a8a671d3c3ab875f0e4e282c0a3821d00b22302277c2c5238913a6456874089a30b042b090bc82af055c46544a5a4462772244c50306d6037c1e192e0890f26cc92844838e8628cc1e480df099110ce4ff83d30989107624084e71f750c8e5b5942115b5085e70d864283b34d6c76b41178866045c2cf878325464ae418982b90d360c2434b85e68193126c0644117883a0c4c5c68217064602440e981d90d36167c2f38c1d0c161a5c189811688e31a5c08bc2b9022d0c8e191841c842f1a6c10b8782883b401478f43fba1c60c221b9ce831daa3b3476c856d0a9d0dae9bd906286ab3fdc91083da869f07440e0431980da183c2a481ef240631840b0823301723e9c82b845c83a3167c26881d0856f071c7f342b5968a117214ec40919c508de5da90fd17b5074634d81d1238d07ae05b8f5e83a3454407041c7803246da088c1e309e503860e386cd02221a6c07093ba838f18b408841a9a66a4d52088c1c102221a6c07086d4822308dc0d481110ce215140e381eb0c2e3ecc0e892ff145507ae0e381a903a21b4c99084a91319074615b81c7846e04442a28671035217c436681c70c2e) (ReplayFast.packedGroup 6 0x100c1cd83ed27ae3ea21cdc40309ae134c976435f84521b9c85d430d89964042034cef5077e0edc777838f061a36c405180a71dc609dc1388ef71dba0e6c0348fed04090c3677a83bf076e3bbc77884630452109437886f70dce1e4c1af8ee301560c32212cef5077e0edc777838f084a34a405580a91dc63a2413b82711dee3b741cd860108763ee486b90ff0a763a9c6f892e303664e22212cef108c608a404684250dd61e4c23e4425845242ea1dbcef108c608a41db878f0dce109477180a701560c346d8442584ea3baa1dbc2291de2023423b843f087a36c477680a71dc609dc1db43bf9de23bd42318229055636c405180a7014a34a477183bf13860d7c77b8eef01ee0c8477643bf9d120e5c778435f84523bc4046847708760d7a1cbc1b10f150d7e7be82291de2319c4e18ef70b920e5c95d8a990c750aae7788ef508c608a40468083055638a40bc877f0e061e2c3b884770876110c21f8eed1dde3df4290855d05ff132c2668bed1de50aae7788ef508c60234041808105563a249c28ee305fe0d7a1dbc0f71ded0d7e1148ef1011a1e2c23b89c308863bdc07b8eec85ff0bfc77542ab9de23bd423182ab099606c41148ef1011a1b8c3c58477088610fc7768eef0ed610049628d28851710ec21f828a84533bc404183f104523bcc1fc83f31a523bb405580a301520e1c07b8ee31b623a241f38ef70ade132c13b82ab9dea05bc7788463011a43248f1843b087e1484145cf7d1ddd08a61f88ef101060edc07b828b0b923bb426582ab07b23bd405580a301523bbc66c8ee31b623a241af86ed0ee61ee40d890d5045209c42f886bb0c423b721dbc0831dee0edc7768b470b763bdc77a808d077b188c77543b79dea3bc4232808d07ea34a405580a301523b8c6d88e8908860d7c2b6847a86bf435c7e08ea6863344b476e430da17634a215ac16f1de90aae6948ef107ea2d1c77641d181ae07443cc42818bc20242125c6a3113a2f02109c1d50bc62bfa0fad1d9234907be358861503de07d42da825708b907d635686a903de438c0cd86ab0cc6197c32b86610876185412184f1077a2f0c96486fb0dfa07d435f8717005246ac3a087350e9205d414041f58d5a1aa487186fd04a6080c38541ef8cbe461435586a9033618540f7826b190207d402741ef8d561aa435885b50c2a3ee4229419b8cde037603680dd1b96182c043852481bb03749f581ee81bb4fac06e854900da1c64109819b0495037606e85e30121092e6309341017201b42a486150569066e30a866f0d720ddc33086570cbe198c8618e4705c613c400a8b4502c5037603686150cde076c5678425219a480c1df85b901ba0a141de83b7012217b400d831903de092c155823103363d5c7d391a7182e40bc9eb4235980a08d4603835f061a19741a5846f0d923dfc7b0451b8c2208d4603835f187e11bc31d8f7f2491141e2d384ad8f3a12b2278c66f0b721abc33544db8d16138226acf0b1e56082c6b144af900a21e204cc099147d121e0088b3488e319bc2f3434385820d0c8a6444f98b6464a1fdc38f009d0d360418524801b08c400643058a8e3e2a090c6150b1a048411a83050a620d3429443cb891e141434592810bee0ee44b643b58c222f5a1d9c14d10b90e563358fa5018a4a821b4c0a523bd0d9606b8a0113b505860b2816101724af2102c20513f10d4e020803b21650a6e6a68d530a463402146c29b051a2cb2194cedf12c6156a192c9c119223ddc16f85fa8643118421e87e6862b0094025930b012e3a3a183d1791f490a6e1468328849f0a6c127881c85af3b6479782031e210a6e14d8872849f0a6c413424b81120d9210fcb8510050796961914504c90776007891e83af10543188054832f0e544bf41959f3a1b1a0c1c3ed07d6020c6cf412b8fb20e0208dc9a51051045e319811b0c3a3d3a028c051177a4da206bc31303060ae406b8197171a0b9409586b1022e075c0ca81dd08e20f8c2c141dd948e14043ff41958306035c09581970d320c4c15c81170bbe17741838195063a30620cac18301ae04ac0cb869906260ae435381170bbe02442ee81dd060e4ab40d286f9054e4ad438586cd0265045e18980d7022e07940ca8fbf150d07960c180d702560f8404841978256035c0c18313032e162c6588b8c832f035c0c182b90ce604ac4ab831305ae092c01e81e5022e060c0cb812b01ae0ae41258507113e0b5c01e819506263efc33989f1054e1bfc4e391e909b61784815887f18ba13c44644197832e060c09580d705720c4c43292a30ce6255c0f2c1d315ba006c2e3824e832f060c06b8699266d04ae189818301ae04ac0ee86990572065c0f28307054e087a183c3530611087e35486a70c661c2c3a48a9b06d215aa0f2cb8d05721a640f241978626060c09580d705ae3fac01e81d70c9232c2095c12b01ae045c1898d91032904ae06b81830626024428585e681af065c06b81830bba04ac10f4197843e045c0c18197032a0c4c06b82b9090e40ca10fc6d1032f035c0c180910bbe401408b92d90306045c06b80910bc22dc206bc1830626065c5c682b91fd6035c2ec86930daa087a173c4e312ce194210fc183032e0c4c5c6821f0b660c4c5c682b91fd6035c2ec868d0d26195c33983b2843f0c4c5c682b91fd6035c2ec868d0649065e10f81970305)) (q (ReplayFast.packedGroup 6 0x3bcc637876a80fb05c4386807d0efe210c64683571dd506c60d8805103763bb42058543030a15ea0ddc137005209ec5458ef082d31cbc15a818a817b42ec0478a7c80a3014477683ff017904760b7809f0f1e1e441cb86e70e5e42ec96e8d671b620a64753906b1dc501460288ef31de200a477a856708c60474744904b1a524c2c5df86eb026e1e4c0b387e6823b00a40dd8ef500a23bcc778811d1c5202f41678fad0dd24c2c2038d28823b00a40bf904b0239053e5f0900a823b34a413a81a280c300c403040519de200a4028827b023a3bb4744809f017a0fc498586eb0f26053c0b38ef50ada49a20b3c0290876110c3d18db0829f0474776930b0dd21cbc744809f026e2a2c6d8814f1cca05a40c5856d1de9047620480bc80a33bc405e805108123bb2028c051166e34a2028c0510052026c98586e30e1a01f413a80e903463bd40b3817f02fa118c7148e6522763bac80580b510861fec1ab88630a9a047213ac13702aa0aaa0ddce65029245ba05ec275017a3bb40dd8ef085572a2c6d841bb8376220a13acef300a20c747398ef300a22272120c5ad138102f601f805118ce31a4479838707a210ec1558e65017a4ec400a80af017602dc71482410b16453c4e086891566503a120c171070e0f641f583e9122e2b4477784cb0112117c77a900b0a461c3c81a8423023a108419d82411fe902f613a8051007e23cc2d680bd017600fc479838707a2184c6338c691382173407b83eb10be3bdc26b91d10d163bcc1d4861c84eb014401f88f3070e09d2155c051007e23cc05c8387276209d62c180ea837f133477a4051837e09d47798ef100520aac1f983f91dda34a425b84bf00a10aae13a8ef31de206fc14bcef50ace21f20dfc2751de63bc40df83ff1dda31042038d2926161bac3c9829506423bbc95d8f7d0b9210ec77b84650fcd06fe13a81be852b159c77a41bf94820fc477884a30052101c1ff8d291dda310475f802526163df43d186e51dde36e43bb81be84eb100c13a427ba09634a213ac27b087609d213dcef1097a3bb40dd84a3005221f490d8d29004a4c2c37186e50e1a1ddc1d583af00120e142cf8eef24521dac44384cb09b23bd42aa80f91c5106ee01483f5037634a2114d30b087a0e14114427594963bc2114d08b0dc907864568ef4837f0e141d541b1966e3a220c6c0e901ca02f42604119805e0182051d03f006e055444b835109761f748358a4480f33ea43f2407580522ef2034cf831a51018e144846f06e90186014804c80bb110c6ae4045881e0154014c0291b62029c7718ef500ba3a240b78ef10ada118c04692cb1dd500a677a805d1d123bc42b684630452023403084770f1a1e2c3c8906f0e5e01140c6805f0052007c0d88ea71a522f24771829700c501160348df100ba3a24022807f026e04ec1cd40619de2110c0308eec80d33bc477a805d1d1215b42318229011a009c09f83151dda01841cf805e80c301147788083087610fc38f8eee80bb3bd4034808300fe02045fc80ad1b623b8c02e8df100ea1c6c0308243048e109476e8e6502ea06fc11c813d01662462030c0750de201fc040808317f236c40548d29003e0114778808d175a0dc40308eed1dde10ec38f407580fe02040418bf91b6202a41af8d2880bb01fc040808317f236c40548d29003e01a432e866904523bc46338c690176017403a81b505be3f9c1c181e703c2167c2da82431dda110c5d6877b075901d605480ad0409017605680a901450116290805d008a399403a8db1027604f47448df1015202b403c80a3807a081203cc0690a4201740228e6500ea36c409e8df1225604dc333865d18ce31a49d0407580d219a429080450a5e14ec35b912b0a6a399402e8137014a3a2409c8df1017600dc03a80ed05be0aec57382bd085e106a022c05d026e3bc477a846300d201fc062812d1dd60d140bd8edd008a36c405180a7014a34a47718e8925ee15b41b6872f1acd0116034805d026e3bac062807f025a0d1476e8ef502f63bc4231808d008a3b8c0558d2906be4daa022c06900ba04dc062807f025a0d1476e8eeb04f63bd40bd8293048e011469480a91d1204fc1648df0808b3bc477a846300d2199c32e8669011a319c6348045003e474c30f82051dde110c1ca8eec80bb3bc477a846300d2023413a8db1061a3a2405480ad1a523b8c03c85671de60aac17f8e2900ba04642298e6480bb007c38e86f30e6e0a5402e4453815a3b8c0548d290452109487e42ff818213648b442ab9dea05ec775407984ea36c417f807905550bfe0468ef104523bd423182751b620c347448453062a3bb4034855d09960bfc71480c122d1114e3dd879108f90c361868eea85ff3bd404182fe862b110c1cf8a04861b3bd40b78ef10ada09d46d8808d03163bd40b78ef10ada118c114808d0e521cc43dc87930abe11dc35d86c3087e3bdc84b8eef0c0209ec15542759de23bd4231808d014e02947718e890ada05bc18a8eeb06da09d40c687290f721fec2ae830d1cc90c567788ef5014a3a242b680a71dc6028c6948229011a020c7148d030e5a1cc43738793062a270c7768b470b923bda164c0310591102e205902a884b01a4333865d0cd202046338243048e1b6c76e43bf8ade49921dbc4611ddd0e6e4788e6480d33bc40418c6718d23bd403485671de6) (q (ReplayFast.packedGroup 6 0x1f605e8db11de200d40178ef30ace118c0028df1026e2f4c21d84491dda00b425383f300fa11dc3c790470ef21ea494383ab075e13fc714838301c211b426f8a9d061101f67788ef3017a36c409b8411006a2f4c2248eed07e600146f8802d087642742b38463021a027c0508e891dc601f4129906b1c523b7475384cd035a09642458142817b02f40318e88817b02f405fc0351de902f603a8eed08da3bcc0028df11de200242218137027a399403e8e291dea025423184cd01f102d6078812e80fb05f47ca80bf25de15ca031c0051be204fc00440359de600146f88d2900423bc42b384632691009e25388788013009c77180ed1a5200240688041000a37c401a80b31cca02c471485b500c643f412182470631018e05a9010804f03b40028df1006a02c47148009019e090c01383f1016a0e1c84683e6804f03b4694800901a201040028df1006a02c471480af1de202540138029017a42ec21f86e71dde3d540d98ef51dba118c03e8e8900c63bdc775817b14b503460768169019f34a40028df1006a02c471480b31cca0604057800900b243f41f880b5070e0fac08591690d2e411436c8bc6806b00240028df1004e00d402b80ed1a5202f485d90fd08761b94121901701a2033c25182cd02d216d40f44169848601640148205197a09220b3c38922023df2076c075001100d601a8009000a37c40138ef11de63bbc21f80ed00ea34a2076c3f9017900d60048ef1012a00146f88027006a34a40768eef087e326c05e86f107e21c24823838701a2033c77a80f70946053c00f85fd07d60f9c28a8ea7040a1b1c2ee81cd211a0a3427783ce81db002402fc0ed02cd00d680780099de200146f8802700b23bb45458a051a521bc4384800907e20fcc779803502d21dac06884550946007c0d740099de23bb45458d29000a37c402f8ef30012128c2028035003e145a0b4c0051be202c40598e2915da3992004ca050de21c2404a802700ba0024068405f940a1bc43848095094e253c004805c806b02540028df1004e101426c8ef51c52053c058870f20de405c502805f01a23bb421d84a3006a25aa0b3c3fd0ed5053e0028df10996136498a8e2881db132c0028df100ae136477a8e2902f23ae47d686e92176403c694407d800a37c409f856d00f9015e1f880291dea053c02b80ec829f0fc41c4846d0ed6053c7be85210a563bc426580051be200a423181671c52096423a856d08e603e47448db1029644720b3c3f1000a136405a8c25006a0f420a7c3f10ed6132c2368029087611247788db1012a118c07c8e2900ae02d207cc0051be200a4058817922263ae4137870f22fe41bc87f8e8881db34a41f8876b099600146f880211cca03b421d84491de202d46d880951c5204f40a7805e81db0f641c4876b1efa494c89583d1079e3bc402085dd0c6d007e014801f177a3bc400f838707fe3bd48f58ef70fca16ec694809b0779039e21d843f07a200ec6d84051870e0ffc1f38ef5010e1f947788d2918ce31a477983f9157a13340288e28803f007c77685651de2011469480611dde01a6201876a80c34c2c5ab8320803f00146f8801f1c523bb477984a7037e226200fc01f02fe1ff40bf8eed1de215946338c691a524c2c375879306423bbc95d80518b9a171458a401f932e3a247768ef3000a37c425380051be2404440381391cc90016028801f0376001477680611c5202dc778816700d244bc6948169143e36c2034c53f15764972030cef100c234a403480b91cca00147768c6718d206c498584650dc63bdc38685d70996402a034c0051dda06ec779802900d20fc41fb921b1a5101a677a80e71cca06ec77980510aca00a426682cf0e2a3eb43d686e909f2128c13d801f00a200a463490bb1b62401c03487a281cf00140dd801f01da23ac5d98c4101cd03b60dd857900a1039e07480e7007a1db2034d33501d9001602880050a8212fc1c383ff240d001601f802900d23bc40028db101f20e1c01f81bb003e01440b4843b087e3bbc2368f551efa0ffc5a393b112c60f9c5ef87e882d306ec77983f921761bac3c9808f00a2159413a8476800b06ec779801f0052401c3d1844908763bc4777846102e234a404d83f902d21e3c3c686e708464b740258ea7000a41ac12b841f01ee069a0b8c1bb00a210047d7857a81f306ec7798029015e02dc05c8e291cca05c41458db107fe06fc07c87150f2605a402b8d2882d3007c77880290f4606ec77980510aca026c1fc816885170ffc05b8e29017239940b880af03763bcc0288565037e03e48238fad0e5a1ba48108e891f5e34a485d83f91de106ee00f805118ce31a40dd840305163bb401f84bd070e4ec44799207017615043098459265a162c8a7428b9de200a48258d29036209d62318ef483770144014801f0f46150480381bb0a1a140425e8e7683770144014801f0f4615048038c6924ee03a20d8c01f00a215940b3930b16ae1f9a0b4c43b08920edc23b401f803e36c40aa900900a1007e028801f201101f604790bb02d21ba200fc1b11a52007c0dd8eed007e04dc02881491cca01f4714924324a63bc405a828b017902d67788d2907f21364779407d816a05c4694808f1de209d4386807d01f211842658eef07fe1daa13acef11a52007c04786ed0dc6326c02f90bb1dde10ec1f883f90712) (ReplayFast.packedGroup 6 0x7a61f583ed003208020f2c317203906a672588e082af02442f186a50cba195c4b381a8829b07940a686a50cba032c1728e4b1f1220e44b3815683cb05347258f8916fa032c352865b029a392c75a86cf16c90536352865d01960b9441e814d1c963fa40f0c1f3062e00140eed14506f105367f4814d03c24c640f28fe9141905364b381dd1fd205320f2c6a50cb6032c7f48eb5029a07720f0cfe90d4a197406582e5134d07767c48fe910b9076e70a8f5d019a0e941d0880f1b96223a0b7c73f048619b421d84ef115a0c1c6b4801b1d3a00e46e240bd8ac20f9a032c6d509da14f403281db11b1019621386f509c605bc03280bc83b71b344779005069d075e2a6892e83a315c431e41cf9bc22dbc108820b1bb906fe6e68ce10416373a0ddc859063621ca0d8c1b10412485a0d8cd6d000906b60ed82e2834f23544078db310a5068667e83291855023e047809b012a3342047cd0d011e36920cccda11b4a10f46d1418da6ce40ac615418b91f6409447c41819b7e370c1fb8cda82f70ac43f94179831a13220bac4ef08ad05c60e682d90ece12b43ab416fa23e016a0b4c03f24460394120921082cf0cac0cc413f8ca604fa0acd13d03c9053e2a3848281630304058414b83a220b20a1c40d178504fe33093d6827b0b7c2ea41399ede168a097c6a926e904861fd91a8823f0cb43c3411d846a146a049c48f091100b60e785810566088485b8fe3139e1d543a7802d08321f3c3af9155049a17d42fc8a0b012604f4220828308d205cc832411985d21854978866f0d5a1ae443883c500c204840ea85b92152189c9c886670cb201f419a81178d92045c61684bb0686045c21484e0822b03ec2f640f9a0a6408c22e40ef839a16a47cf82d481db381c3518e1281cf0e8c0e690c10ec103863aa87c90fbe4a72068c0d10a2223b2068c6d30a1a233a067c83d05b222d446188e10b121d6466440bf8b7e314c85040bd878214fc613850d007a0632059ce4906f902c617e8106813f0454474407d8582105a03bc66f1b0500be27b802e80eb1d0c9b64073a55e1ed408f406988e6281a031c50d1626038c406801903a64fc2030c0d70c5a20fc18b885a80bf08b41a540579bd637ec1038cf480a3068487640458e42075a01ac3ff0fc900be41181c9106d00a65c782a8804f08142f0824a803f33fc72c820b1cb500260be80ee800b002400283ff1dd9001600f8ef300120fc40028df1006a34a4010802f1dde129c1148ef0803f100c004c0351a520024776801f07ea3bc200fcef5003e002477680351a52009c0a78fad0dd24c2c7784027803e002477680051be23bcc6158026803f3bc40178eef00123bb41c280351a52026c1fa930b00c210f485186e30b3e1dcc9149123044e3bd2004c3870012132c8f587e51dea00d46948ef101363bdc2dd83bc801300d469480f71dee3bc404d801f0012136477a8e29029e05e4823939b1dd500260048ef1006a34a477983f9052d007e0048ef101ee00d46948abd07f23bcc28e86c70a2e00bc60881e0801303dc1c38035005e319c634804500121f9400f83e700a201dc2e685c5079212c4044866b116607d47fa4009808a00a4744802f000a37c45db8f8f00ae36c47cc80090b6204dc09e81dd11a6399202bc0051f1e01142a080291d12319c634803b08a223cc0ac80291d1231a431e91fa808b011407b8ef7000a22d407b83871f1e3efc3fc83e50bfa0f3c568805b0c3901167788387005e3bbc00283e71f1e3efc07385fd079e016c57d403580ea101c0028df11dda00bc7778ef1087a011477984a707e600d4555905308a900d6776802f1dde3bc40228ef307e6001421e8dd715fa0a5455640299de2018c6d880351dda00a402f843b223a00ec0398057005e3bbc634838701ce3c6c1e9405f9dea3bc42b6809f005e3bbc233816f219200d477680f71dee09dc77180631b6200d4776803b18ce31a413e8edd21a6330a01ac05700c636c477a8ef10ada00bc77780610069015e77a8ef10ada027c0178eef08ce00146f883f107fe3bb40168385087a018423b8d290f1e10143bc927f1de500d68298d28805f00bc744803500c636c201ac035089a112c6338c690d7100d60178e891de2027c01a8eed1dea05bc2b68057031604dc5e98d2907ea04743f14057806a3bb439686e72616017c694402f805e3bc403480351dda01f4371930b00ae34a203ec02f0e1a053c77a405780ae04646d8405780ae017e0149081005d015e02b84cb005e00146f880291a52023c004813d1cca11b41c784d922fe3bd4714826f016205e4889846b1e323bda02bc069005d00d6017803500be36c201ac02f081200ec014844900e238ac1c48c6907a23c6c7ff402f800a02f46d880bf005e00d477684490802059a01ac07d026e02fc01a8e651dea05d40028df1016602f46d88ef31de227dc02b407d817a36c405f802f1dea00d47328ef3000a37c401480710892375c7788eed07e6159c253807d09f213fc26584cd0d36007c71493591f2a04e4744407d800a37c405987a7202e253c09c805793d63a2201acef51de202f46d88ef30ace01f401a814b1d1205bc04f818b0e621e4c0678eed00ae1f8a067c09f0ace05bc0c587310f260fcc3f1403580fa02f46d88ef1006a3bcc2b380051be22f4c224844b1dda375c25385731249))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc0f1836706ee01ec846828506c24dbc046802f1bd2371c6728de71baa05ac76d83be8087199c163840707fe0f740e78ad900f6010a066cfe9018f0d2c1a380c1977203ea05bcf65227e0d1a053c0190bc602fc031832f1fd2032c0538c2b10724c747eb82270271029e1ff8018814b0ffc6154019817e018c1978fe9019a02dc0658019014a1c8405385b50bd1029e6158839095e4c740f985ea814b032c031832f018e029405380d5250a1e1461540a5818e032c3458fe901e202949428c2b0f0a01fc08180c104590296078801900c6031c089832f1fd220e498e84151fd207cc37e837d014a104c7c9800f00de01c412d91b081e3018c197868b029a20e47f4883d263607cc1be80c7082a006437e8113014a17a430a8f9701e218f2089c063018e032c19780d5185633f47fd40c78d16018c1978147018e044c7f48c5b211a08d2089cfe90bd21854135817b022605fc2f48fe9002a07540818087168d05fe2f48615232219f42c6885e82272ee411883490cce03041c981a316fd031e06385c30bd1031e3458063065e051c7f480c70cda3fa4345817f02262ee40608348847316342f441138482005400b8113047109060818085122a1374969417f80c60cbc7f4817b17720d2c0bf80c701961a2c06a822d8936005c007822d185505fe060932b02fd05ee3458063065e051e0a680d480333fa400c40b79fd202dc00cc1fd03fe0064089c08907d101be037836f00e103c63c285b8818f104c1be40b7819a1a2c05f8063065e3fa40638053016d031e91180e907d2123c49a40b7817e033406383d9016e1a2c031832f06263fa461586c101e22ee426e853503460904122824700e201640bd926106fa20f410f854120d6094c13480570696219c55187570e4e051c0a2833d02262e246ff42479fd2018c12281a317720f6429a86c10cda091c00a8017018219ac2f485af252a19f2123cfe9082617a431e84550af2152a122c2450206104c24e4245865e005c5fa83e9211a073a120c07f010608d612281028347003c009817f95ae040a0bdc6c106ee05fc20980a5039e068c007914317ea01c42a0863c81e302fc05b80cd0d1603c424c84e081e33fa40318313065e1a2c063821f02f60fa42ca808709c203c49e4417b87b205ec02c818393b211542f9417b907a219c55187570e4e03c40a28113117e07cc42740c78d16018c1978fe90cda2d845a383870106021c0bd86c10306040c27091bf01e2123c06385fd039e0ddc1a4826910ce065436e8785190e256a0cac42b1005060e24d84e10182454c8a0417b890e00fc53340b7819a1a2c05f8063065e19b40bd90230dfa060c05b92e48307408c6738df91bee0fe4441417b82f6014e02a805301064d3a0bdc5eb11050336031832f06263fa455e88b1107a213434181f3019a05ec0ca81830fca17aa0cac84d032a3d9489f88b9068e08d2066c063017e2024197883d0196033444c83eb0fca41ca11ac35b10cd08b69b885ad0865055e811902b0991048e0e683a705aa1d543ab87c90a0d02fe091813902ae02fa109c1cd2539066e0f1815e82eb164c2e48f7d0c09057e44181af005e347476583f71da9055e4b385dd0bc2018c189866d02ae3e1c0ba92810732057c46c41759f0e220c46c828702bf240443341578bc2220c2ee8305079e233c449899d114902fe05f88e082530dfc0774127a5fe2332091c123017e1784458412380c60cbc1898fe90246497c09481270cda152493c940512b61a9c2744129824615247ec41278c2e184c41e884d104222bc25488b282472af405f8063065e3fa445885dd107a213444580e7115d03ae15880ee817f22d405f85bb0bd203ac09190b524be32aa091c0630b761a2c2f4832f1fd219b40ab8123280a16cc2d885ab09e2049c08183d90b2a04a4995415792ce19b47f485bb0d16057c94685e90c72055a075c0bf02ea3fa42dd80630bd20f2c19786610cca126c24b90b50336084c0ce93ad232a18e4075815703fa44f40088aff247503ae2dd85e901d600440fe8156842716ec109819b00c61a2c2f48661216a125c24d86690cca3fa41e5832f0cda08b419293d314fe16e497a8969026908b67f485bb0942084c0cd85e90cc242d424b849b12ce2f1420a81568427316c9df419b8b7617a433090b50cca3fa4150860d0b0e066c0298156833716ec2f4819b0b724d9c0ab419b8066055a0bac5bb0bd23fa41e5819b042607f430a804512ce055e44181af02ae07cc42c4157910616ec2f583d901ee2d847878c1f20a102fe09c80bf0bc6209c7f48859249e1d543e48dd911b102fe09c806306263fa433685e3116a055c46c817510b207342dd913512de02fc433861b180e1b1c82841759b96497c0ba422783e61a0c2bf914b0f861efc2e04221882a40541364209802a003c7e88ad8816f02dc7cb89c083c31ac493c873e835309b4019902c82af0ffc940414d891e138209cc063065e20f2031c1e100c620f404885e311b1018e1138d77038a024411081a90afe0534352865b119e259c40a8157114a14fc0318ff70aea209c44981850271055e11088cf044e06a42bf8209029a128c24088a902ae224a113c1e1107908867c49292841339cc45a420184020fdc1f98d6484033d6c1fc8d5e83eb07cc18b800483c307847f4885883c33fa472581e10351) (ReplayFast.packedGroup 6 0x4094815404d847a0df2015c6af0e7e41749b380670099007e85a85e303c1002e85a866125f1002609c8009041e002400f80bf00160734031868907c617742f0832f0cda220c015848f031a01640658cfd18563e3c2198041035e347202cc18d1106073418990a50e72086410d805f00b20e8c449405f891e33f42a292db25ce171484192d480b306346b986b100b24b6c0b48d1880b30684672402b80c60c4c441832f00b1002e0e686890bba1784031832f06263fa4336800b110621641588ea901ce239c449802b00b30354452828702e100ae2c983e3091e33f44ac854525ce121c4e091d90595007e00485e100c60c4c7f48abd0272007c01581cd109a0ac416880e70eaa222c3e485a907320e946eb8898805700242ee88ae803f3fa403183130012177409c80cb003e0e6442680eb115d007e03180bf0012177496d85e12056032c09c8abd06263fa4015801f109a22bc15880ef07ee010e1fa8ed48057002409c85dd039a22ba00fcd1f1a320fcc68e401981d200c41aa40098032178c0318009065e3fa441e884d1162089c4574009803202fc00480a500863fa403180190d16002424780bf014a0ffc91280f10d6e0cbc24381fd080e178c96d84a307e21a6c01583770ac62f0413684fb005e1e943d5801f0e1a1ba48058cf92176362a021c063065e121c911868b006e299a015c019001229040318fe9017e02941ff8c41065e488c1ef8431090e07f420385e325b6128c1f880230056010c7408e7d08860662021c059008620f44088803044e203a015c063065e02fc00c83f10bc600247f48a41014a101c1ff848703fa310491183df0862008c96d848f094600ac02c80430316241448d8227123901666d38cd31b5236ac0128228808731dc09d8cff1cc20c041148e5e805739d40478e811ca239f473f8d9b08c200ac1c2906d1cf60eac6ae810f258e1dd2011c4a30d36008c41e81cd111d008e55a82070046010c02c9099272501667458d9d08823a32021cf051b823c2a004c019080e19b40318fe90d16017c053832f017e03a436092c11772010c00480190bc60c4c1be8fe500de01ec835805904d20234042883c811b37346f6833d10cd0216042808d145e0d6c472408d95461d5c39381f3141a28b44878c0d039a0cf46ef4085810a29b2037c06f10cd02160f98d7d13d901be031832f107a018c19780e91fd2178c336868b0d824b045dc831300de1b2455187550f92476c5178b7d0e5624da037cbb901d2069a02fc0431fd2018c004832f017e03a405380190bc60fc4189869b06ce017c41e886715460acc3aa87c90e7601bc1218085000205641ff808d11aa214c0f98ce71bea34e46fb408d800207340468e9d0246315c450408d84360a4c1be408580c60cbc074808520d60df2042c05900c60cbc41e831315461d5c3938fe9011a451403d8269152206540a2833d1bda33a41038dde80df0fc40f1802f19ca37a46ea8dc702d6379c2b784fd261a359a02fc4070031010e00c8407017e006405380091fd2018c19785e301d20ddc34583130cda1b0402181e3039e3e747b2913f03fa07fc7f98391002206f40448d49092e47ec651809908721da48fd818501d20f5c4ec88f5129225747f88970808702fc0048fe900c60cbc00c85e3014e03a41bb805f2522021402183f1062602340e2913d037e01bc00080b51b923a4c67340b583e620f416c87550f92315c516409d813a33aa037cfe900c60cbc0748377011a44f4360831304c60da48d88fe5016a01bc10f8867032a37ca04eccf7013a33c205acfe5155102360e78f6503fa07fc0ac836f00224e3a042c41306ba017a021c06306ee0cbc07485e30d160c4c7f48043010a021c0be81ff10d6126420383ff039e20440f1808d107a01be0e2917b045d010e3368fe900c60cbc34585e301d20ddc0218313080e0ffc1ee83df0d82017c037913d03c602d40f382cb007202341a0866b1182180c060408d80c60cbc0748377030a0c4c7f484971fca20440638ccb01fa0232063c83d10ce3fc410e8b5106b6287205ac68b0cda06cc0db8fa5092e3f9405a89b50c222304304844b032d02d60c2863319960a445fc80fd13b224745708a5113720504574406f8d820f7c1ee868b0cda073c7ce8f6503fa07fc7f98011037a02046a4849700de1da46518fb902b2276404c897280bf00548a181fd039d010e8b381312522125c8a18407251a073a004c063065e02fc07480a70032178c34583131fd219b4004804307fe0f741ef80c7023a082420980cd016a017c1a48bf9055e03f48ea89d915c226e40948af0819b05f407d8348818f018c19780e900860f741ff84070bc61a2c7f4866d023a0df41048113018d030622a808d93b22242021c0630bc60cbc0f18fe9016e03a41f88043069202341a3404380c6178c19781e301d23fa405b868b0cda010c060834a80133fa403180b7065e02fc07480a70032178c345866d019a04e408e8009080e0ffc1ee81cf0412031e063823100f60afa004c11d0d5a178c3458063065e0c4c7f4866d07fe044c1be81470cd2125c0048348828f071c0e28fa50682079c157803905aa03f43aa91d50f92276462b8af2822734941a3834b0cd203c65dc886a819b018c2f1832f03c63fa405b868b07e219b40668043069202365dc844f011a101c0e7408d80c6)) (q (ReplayFast.packedGroup 6 0x177401cc3cf01d220f44418039008a010c425404589ce383c68493ae80872224073889e807320f47eb931d039a463c0738888805b018c19780e90002000c00484cb06263fa488a876b07da07a43f283eb0106004c038802d107a220c2f581f32636060a016c839107a220c448885511420ac41d084e71e6100a64248fc9109500062038579000215cc29b853f0a861ac42f080090996018c7f4866d005207f489f81bd22f21a84335402980c63fa40048377065e03a40e785e3005a20f2000c063065e15cc29f85430a6e1784001800909963fa42bc8377033e03a435883f10cda1a842f18307038e078c8a1934d0036090c0838f7d007218d45f1938701aa00044ec8e9d0139006641e81cd11b1002e0ff80892511000e031832f107a056c031832f0052011400185e303c5000e02285e10052006400580030bc6010c7f48063228a0cbc004802f09960c4c62d8109008e37a47648eaf1c460bd498e4043808a178c2f080290032002c0018fe900c60cbc004802f0626010c023c047263a019a023c8cf23da13943aa889f103e482445040438012018c19783131fd201240e488011c02080c6fc85e3016e010a022c0290032002c00180090996018c1978fe9113a0114023805700b237a498e883903e607a47574059839220047008211040633cc9f08df8808f000c00580190052011400484cb00c62274197804700af1774017804981aa37a2023c0290012132c84683ec808b00242658063065e3ff40f1802b8bba0faa014c0470c2e00a4015804509de000c00484cb1fd2015c2ee85b5227a012412e82f101f9012600484cb113a220c2de80490bd6082c16d40579fca000c005802b0c2e00a402280470012132c031832f038e47f435884ef0cda1a848a1889d02de22b40ed88a48093132c4568d68808f00a401586b109de000c00484cb00c60cbc33686a10bc61784183914303ce156c01c938c808b018c19784150e422f242f181a88057185c0158407008900b67eb931d008e423c41c402b8c2e13bc00c800b000600242658fe9005617742f1889d1fca00b4961914504cd00b600484cb115a3d8a015cfe5005600242658063065e3fa4024802d039a0a3470a8057113a331c2f0870503f901262658fd7263a0734023908f1072178444e805e808f132c2428833041900ae7f280090996018c19783131fd200ac01681cd051a385467a8057113a08442f091451c0500b600484cb115a37aa015cfd7263a436c0e692fc8053185c00c800b00060024031832f1fd249840f7802900561b0437d81cd1fad00ae30b841502861172014c4cb2286041c00f841526ce117200fc7410e7e133437740198016000c031832f0cda15247c38019003e3184277806d06ee432c8a18718803f000c00c85491fd2018c00484cb00e619b47c3925f00160cbc189801f005e219c159802910463aa4412402990ce236401688e6803f078c0218de91b8e13346f5400b800600240058fe5119e13948e4400b80c60cbc00180e90a9200a400f83f1003219b47c380cb00120c4c015800b24c2010a014c0e9082a2cdc0b0400b8cda018c197800b01d21524015895b24c2497c09b8d1f00522d142238015015e02e476a8ed1047e398c04d84611d6e2e5c7644043839207344c5894518aa25e200fc00300c60cbc07480190cda002c2a480090996227463f902b0e7e49840178d1f1d9a010c01440198012132c00f85e31139002e0748c9117ea03748a1400380c60cbc001800b090e00643b1803d223d0066031800300164b6c00c854500120cbc7f4866d110601240e6802f10a626d4023805880df00242658fb107cd0126031832f090e00242658049092a41a43708ac8809315140ab86fb0012132c6c28075017619b403c400b8006018c2a2801902ae1d0c21d800909960cbc1b38c3b0986132433083c724c2078c00591e5005e17a422883e7264617448468fb1115a073c5e089f503b206446d7400b8a8a1324261866124c20f1c1cc800900c630ec001832f0626219c01790b70eaa1d3c3e48fdb0b52203c46490f51179000e3368f87000617dc63d8dbd08a23dd2001c0090016497c00c806f0006220c023c4eb024e2322001c06f0562032c7f480630cda3e1c0a781ab0a8a002426580730016497c00c8157065e0c4c02c81e3000600bc15886851c46347c0f280f501e61d543a788670f921d6c0f888d90f42011c024839d0b42361c81488cd0c8a1544267400380c60cbc0f180cb06262b4c0e5800301dd01be065800b24be018c00c8009065e0c4c7f4806f00b2254c16c87550f92214c6e8885680df10d444140198a8a002403183131fd2178c2f083db1fee032c23f866124c2006492f806f00ce1a1415881e50eaa1d3c3e486df00f623546e888de80f70ac4463858511ad01be0e481cd132100a6766800380c600242658fe9255e388c09b83671a3e00949688e8306ee05540a48ec917823aec6d68e632586000c75b401980c6178c19785451fee198493086690cb6002426583db188a17843a1801914be00a4467406790a635ec42a402980c63fa419781e3090e07f40378029005e019a037c009099619b47d8926e80cf00240318fe9065e121c0fe866d00ce27d42b4856f1dad019e265908d24dd00a6031832f03c600242658bc1005200bc02fc8ad1db101668eb86610e7e) (q (ReplayFast.packedGroup 6 0xab452584d48017018c00c85e1003e1c8400180010012132c006889d0bba0cbc7f48a4b007213541bb8009099600642ee85e10006003400092290016227483d82f31105007e00c85e1003e18e400c85e100c63fa4004800d0bba000c1978038803f007c00580090996018c000800d0032178444e868900063fa4336873f004e0ddc01487b5021602c408381090d92057436e85d3002e021c62d8f63008e0ed46ca402980c6003400080090996006401383770bc2227400f85dd00060f3c423832f1fd20d9c0cd8883149600e4121838b1032060409b817717d5007e00c8003000217842ee800d079e0024265889d1fd210540148107003d00a6031800d000200242658019082a009c1bb80030bc217741e7889d065e19b4007932518d648a4a028f63051e0a342ab81cd06e5002e00680190bba1784815800909963fa4957800300020f3c44e800b003f220c5258577071617ac17a80288017018c197800d0032178400484cb0002227407481e11fd2002a00cc01900c60034197883d1fd2002400080030626178c470801f11b1006600484cb222a003400080030012132c0318fe90032178c44e873f0056292c428802d119500ae7f480630012000c000800d0032178c265889d0e7e00ac52588e1005b132c0f9800b1e1500ae00c85e3000600340048fe91106283450380691f910066031832f107a3fa4004800300020034470801911b1007e26584f50e01006626591db0f9a1d643b08700801b00b400680010032310400f8c7b01be018c7c8800909963f9409c9075092605249228003112e0ddc015866101963fa419783130bd20fc47be800b07de117c456804303920112016c003003e006463d800d01be018c7c8802b005a151c000832f0bc2012459d815e8093000c00c8c4100c6003400f81931fca31ec06f8fe920c6225c7c88377005641d43308b9f092600b421b861904860994961822b00923d8c915820108be010a006c02b003e006462080090996151c0008003001a17840ab922911060bcc4568200801b007c00c8c7b01be018c19790630056032c620802d1fd200242658547062612840068b3b0c5e00bc022c0cf11b10036016801f003241d463d80df20c63fa4250907d00020034016801f003241d463d80df20c63fa4250907d0cc22e7c026825506f900ae00c801f20ea178c00484cb092600aa00cc063005a0004001832f008a17742f08fe52426012452580191dad011600484cb006900b600f8547005a01142da84c0808b00b400f86610b662e7a016c01f00c6151c197866d03c6071c016907518f619849798b9f0fd6097c022904f06f90116001801f0a8e19b44da8c41086e41d432d82430012132c022805707ce117c021820105b6365c2f540578d9201260008009099622b2022c003003e151c33689b5188210dc83a865b0486000400484cb07e217849d483ef08be22b4021c01f18f63fa400484cb0a8e01cc25180450092010c6b28f0d04163cb2021c137008602545d6814900ba1bb45f183850efe3ca41398f08809336d466f820b1b6d01166af8f0704163c9a021c095062a01741c28cc4805b018c19781c7000601041ff83d2803f018c1978007003e105439080331792178c816936702f1007e00381c500c60cbc001800909963fa4336802d0732010435085b52286078c0e381e707a6041c0da81b70bc2007c33584b5136a010c0008063065e0c4c41e86c910ce038485b4043836a26a2016c063065e153c003800100061a5400484cb1fd220f401685e10bc63df489e87d70d42132426286b70cca1b249c3860507de020c0438fb123be363c0d388ef10b21b3c093402d80c60cbc2a7802d22421b1a016c06311060cbc34a80010012132c456800304020bca003c063065e1a5400080030012132c7f483671fca001c4568043255e488c022802d00ae01242ee85e307d5015e7128ed91d9e3a14690809702d600941fb83bf1dad01162438415209628dc018902b166e02040bc85e303f21adc0d482d7005e076446740438d2a132c45684a30992131435b86650b72012402180448093084c41e40459bd6348476c8ecf00420fdc7be8ed304523b5a021c407222900b6031832f2446002426580011f6201bc2f083ee800f3f940008063065e1a5400484cb06263fa41cc8043008a178c1e18007019612fc07280bb01720d2441e88671546038459d802f019e4a72003d3671fd2018c0018007005a0ddc02283c3264a002419786951fca010c2f18001107a012436e810d099622b41cc80590f66017c02b87550f923f4c45e82a5117d017e00080091fd248dc4284059907a1d4c3e0805710a60a9442a4057907a1d8446c4049901e202c40892e91005011e265892b0aa6075a022c0430012132c3f240439fd2018c0018007005a4d9c7f2832f0d2a000400484cb0bc222b45258ed71aca081c786402da28a43642ee85e112c5001e9b380630012132c7f48043000e007c005c66d0ba2002a003d3671fca018c1978695000200242658bc1000e00b41ff88ad110634841fc8ed6808700242658fe90165001e2658fb1000d00b6031936717823f9419780010012132c7f489f5005a20f40e680430fca177446440438bc64a72016c4eb0ad215bc41e8883039a17842f188d510a607cc78640019bb6259c00080030012018c1978fe9005a) (ReplayFast.packedGroup 6 0x8c03282ee804f02b415482890d95008e0ce81d10c7a14fc06980e9263a382200fc68711da1b4c00e868f0d26077400f800503e6289a00fc68f0d0e4d84471401d8dea3f940304019907a2a8c43340138dea49ca006c3ff000e2c741f08013001a006400e800d163a004c2818c411d7e290400387d71efa2c748a3801915763afc3c086b707c2140c6208a4100460f7c2d7875112fd003658e80131d7e00343eb8ebf163a004c3c082e107ba19fa006c503099600240068b1d000e2aec6208a4127f20cd403083810d8a3df46dc85b6801b2c740098ebf0f020f8455d85030996003400485e70b5e1d448e3400d9d7e2c742818c410026094401e80071576290400c801f24463df40118a250019008e19b8365034a070404f81871d21007e0038b1d002600641f0801d8e8e179a00cd27105c2142a009c503000e123c00e801f002649c42859003207a040c00c4013800e0f848a386b714822c7475f801d274e09ac7b2801f0a06310419b801301c64e6417140139efa4e9c2798012803f007475f8a4109e60f8458e85030996002415187a30bce075408c867c803b451c35b8ebf14822c7400383e1091e140c133826d1eca2f4c3d1889700fe407c102837d0033136c19b401393be0ccc4718db9137a07d4504400d8c22079c0db82330085001e0098007001a179a009c3e1000e00342f740078032001c00e8615002603fc193801e8027004c00c90311f2e008c25c863c8047001c00e8615003f0034854401d802600640a84007803a123c34c8c2d0782140c75f8007091a1382003c3c11d7e50246168a41002600648188591091e01dc30a80070d324e4403e841a803b004c00c90310b22123c03b8615001a001c34c80d7003a290461683c11f464ceca048ebf0b5e19d402d81170835007600980192062163c2c8800d0c52127a00cc1ef0d56001c090400d800e006400683c7003a1aaca0c401d801a0064282833e801b001c6558c090026123c33886990032141400e92e7250a007c007838d001a28cc70d8347206215f4065839901ae008c41e886315461d5471e8a8680470e6406b86d7150e1d9c4d8400f801e039200fc50518e5007600c85050026001c34c848f0ce21adc35885450a8e14e425f9031071a007c83c85e1003a0d4c219401f8b3a0d040088216803b1a6400e40198a0a004c0038699091e48949408d851856310435b86b118e61e1c818848717ce106c00c8ccd003b171c03e40198d3201dc9c8807c8027199c15c82c5002600648c1801d250214140728c2a803b00640098615157600743ae91c6803b0064009866723062aec16282b9000e123c0728c2b098e470c80284448033007400982c505860b0415c8007003e17bc2818b1d1d7e0064072401f803a004c16282c305820ae4003848f0a0a006483b8c2a803b004c16282c305820ae4003801f21de006c072838f08b5004e00982c3058a2dfa009c013058a0b0c1608667000e123c8c1909b003e00fc02083c300760d4c00c86b70a0a05943a584f3195e0c8c34e893e8027401400382c10586004c00e801f891e185c0358903007a42ca00ec0132136001c16082c3003214148e34019891e4b9c35b854706a630ac3c0841a80270b1416182b90cc6475c00d80130a023e3c55d853f06d6488c1938f8b033a4f2a009c2c30cc6475c00980190c2a06940498305279500660098663173e0692009c66323ae0b0c16082b9000e004c00c8b9f1a9246940f3864280330b0c162801b05721adc00c80e515850066009811f0586024c2f74013858a198c78d82c3023e00a40c48114800f001c00f82c50c22006401386a9173e0392003c0270c2200fc01b92a9004e007c16080df003200fc01e86110cce413401b803926c6426c018801d0026090c0228505000e1e1c17e82fb1efa05d42ca83f11df2141400381a50996008c0164045804e007c3088667209a01141f085e6808b007c333803900263df430891210c09009e30892f1003e009c333848f120618447be860501ee184400f8667091e009c4818f7d0c0a004c78c8c2a8087181c3928608807318449784027803e0b0c162801b070e007c16182c5004e006c021842d20e2141410a402982020bf420e4027803e0b1416186670ce2009c01480c90072010e1d88b1c8073007c1618f8f007241c428291c70d321dbc2f64039803e0b0c16280190d520c9c0f340298c22123c2a392e102c63d5412b8608804f007c16282c30582123c00d8027103606242818387186e4b8490c4027803e0b1416086110d522e7c096401f803e14142818026803f007c35490310b32166c4ac8c2b005203fc00d83c3047100a63548f972061009e4ac86a90b9e40c200fc6a92062256400f85030a0a173a00fc0270d32006435490310b36007c2c689590c22123c33882b72722077c01f8031006e426c06f826b0bfe00a2016ce511cf6366c73f8e751d0205cc13f91d28053035c2478d85005200ae3638aa6805313cc0d28339030e001473c82071a15009e08f86a9206216344ac85e6803f03fc35490311f2e19c425d89b480330064354848f160e0ae418180db0ab1006637a8f8f0e8a4a9454a400f87fe003c07f801726a2003c00b80150d32002c3838a6680170cac0e1400397de2fc435c40018032174400c80030002178400484cb001a227400f87210016)))) (q (q (ReplayFast.packedGroup 6 0x2aec940854f224200aa007c0150a0a001c2f185dd273a0f341dc83d9009e43e2003c0070016140c6398014800f001c00a853f0a0a00248028aa6800f005460480070a0a0024543400798120054912850500ba0024007918d0072191c02e80cb01ae005434c848f0afa013416987550f9216049128399000e0be42d4403998120054282800900724632003c0d9007e001c8f8864f07620c1201cc05d002a4894065839900710176942801480b7016c7a1402d805a0dea02dcf490a4639c2023c055008d01661fa888280af148409a40558a72230a007c03f001d00262658008807300e43b34015802a23b2028c4911185013635682c10025012e90581e6809330dc46140478a5a230a020c513000100f679f8f390a4639ba001c0030fb500ce0018fa8804f000c4af402580064a32010c0031f55007600186b88027000c335401186c6144400080110dea1da4553401186c6144400080110042004c00e402186c6144400090250cb60044489401d86c614440008aa68037000c7c3401187761514520801d0c2e26bc00e861711a201ac20a854507760d4401080250022393400d8511004d006e260801b1f71009e00180db0572035c2598c8326021c42012c021003a185c468806b077615141a88ce3094a05e4288850d1f721aa42c9936502a61c12010c01d0d56475a00ec01d01a2311200ec021003a38645cd91c680431af42f1801d1c3229042f081670d8e078c15388ad005e093c75e401d8a3e17248028632802b007436a4011801614347fb83bb00363ee41a84003802219bc3598673000600cc0f18bd903660492001d3170022103c91980150022000c337866d0d6619cc62c811b082a09b200ac011002a02a400880030d6a19bc3598673044210545de845d0221005600a80110d6a1acc39080f909e5005600e86b5002a1b342bd8f58802b103c008c021004e011c01b8015002200945d88b99174a2e7413980a10cde19cc0f182430b7619b4720833506ce0bb482a90890e9a0a7a012c6730d66000c33781e3265e06ac336820b18e2317c2f783f104e2090c337866d0ce20094636930b0dc61bac39e8793044a17241f0840318f231d486f89c300ca2c5c5b891611671009633885fc802319cc01086b3000619bc023801503c64cbc0d58011004e19b464b8ba118fa318c98985ef263e00941f882790cde19cc0f182430b76000c2e48c9d08ca012c371873d0e663bfc111905506b2323a010c0030cde19cc01e81e30366441c1218bd90082008464b8ba117a201246494021807a06cc5ec80410cde19cc0f18243220e011c010820b18e22f2c636804988860fd474e40218ce600f488381b317b2010433781e30486009c3368bb1170e2eac5d684430dee17bc3c983f121be008201ec047002900862e48bba802b00540108b950416310a010c21105ed00560018ba11892081c6314003a62e1ad433886b30ce6012400a802101d201441bb80d50005008600a80210cda2ae2010c049007a19b433883770099005635a86710ce6015c00a841502c1005602b8059026e01241f8803d0526193432a866d0ce6016c19c833506ce01746178b9518a205b400a926703da0084188805517d1017602b8059007a04dc1f8866f0cda19c433988ed107a00bc27981cd03920a740369353046d016e024866f0cda19cc476883d003a31340e692d880b31ad433886732622460202bc0570ce219cc07480d5007a1ad43368671171602ac840924b17f5015e338867301d201241f886b50cda1acc47680570aca022c02c8be500062fdc04b802500960ce437483670e5e063c0b68bf280b319c400e86730cf1015e338866d11da007433980e9007a1464328868080ab1ad43388673202207aa026c19d05ce192a024c6730cde19b40a588ec808f1744013401591da43c400a4045840e001201ec0270cde19b498340278cda11c2011c01d1fca23b200ec01d0381007e525803703623c7200ec6c90d261a4434d801c80370ae40118026802b035c36680150cee019434f4015952223ba005c88300160e1c15c9131002a006c022803d003d01161c39131057206e404490dd062100f604483e5268d006e005838722620ae4339801b007a03fc061876b08f100f602384dd195a2c1a00dc00b003617143f2401b89b2002c00a80ff020246e432f838722620ae4048867301120f9400d8c8503f600fc6398a85061d005600583870572005401e8597037a0fa4043830f065617b201ec015070e44c415c8673007a011402384dd195619aa023c1b9010e0412022c38722620ae4185832b047500f60088387057200f41f483e712b20f542ee823a807b020c043846d192a416c30789628017002c33982b9071e013c01e8390803f0fa468b82b90ce63ea426e85d12611002e0059131008a414c02a808307d20f9c1a682b90ce630c400f8308808b0ae4022804707d64e54639404781ae1c4415c86731f52174450a404581ae0ae404885ef035a0a9c51e82eb026500f634685cd0bd900de01c883d006e0c7c476803d0087024400085130dea341201ec0d7037500e618b803781ae2162018c50f000100b6351800080531e1c28280010661009e1818f668047074c0fb823320f9007e26e85da803b1bd419a868f0d0e179c34388ed003e1a9c1bc868f0d260dec72481dd0d0e007437a802703a2) (ReplayFast.packedGroup 4 0x1dac0a4800d004d004e00a8547000214440094011802a151c00085110022256c3518013806e49e43884011802a002400085111af1002e0288046801317842ee80090502002c00086a3006e00c4003802d002617443b58021004a00442a3805502564c0c02d4011800e00dc3b5801b173e009c008801f04c2095412f867a804f12cc0a4805b008d006e003801a804b17840188a4b0043178400380010d460024009876b005a1514930845501464424a0e813e802700b42f08281000200c400384b90026006e7d880bc8027000425884b9097a00b42f085dd00120a0400586a3006e00c40038b9f0326004c0b185d10ed600cc0238005018a015c163801b0096292c6a782071d8500460f180370021004e228803b1ae100460178ec2801f016c006c03d00b20a6a005c0010d4645b488b83808013001c2f08ab6800f0054003802900161a2c2828009000e123c3de800f01c6004c0109171002200340d2812f054e009c01284071df227d2010c013001617a2009c00f091e0f841f183e500264894358878705ba0082009c00f07ca123c06d80e325d62c9a007c6f50a0a00247c78aa680171414005800f18560f341dc85b51505003e005920d0d16141424780e301b604bc609813d0025002e282800923fe001e00380150bc61414004800b001e)) (q (ReplayFast.packedGroup 3 0x1c07480370002003c0298ced17e21a2c02c8e0509a62d1c2fe80891bc6000c022400f802a177446c8015001e0024003800d01aa03a401b85dd0bc2002c0e692971bc627f4702400f800e2292006c0151fca0dec0ce8d04801720f4004c0430029001e00a80010d4600540008511006e001c8118711001212e46bc801c800f00540008007222e1a8c1bc4007802a0034024800900021a8c0058511000e00dc3b583ed07d6021c00b92cd001d003600a80010a22001c00480910016488c1f5400b802a0004288854724f200dc351801300120044003876b07da0fac0058ac3001a0e048468f1b0bd1003600a80070a22) (q (ReplayFast.packedGroup 2 0x87c31f83b28027005400184cb001200dc006800701d2003c0094011802a000c2658009006e003400380e9001e0044009c04100a633b401a8e0500b2381a008c00700464722001c0150006100c0004003916a005400480070046003400085090b9600540008009006e003400380e909c603b400a800d0012) (ReplayFast.packedGroup 1 0x461b4400a80010d460034004800701aa005400180110902002401b800f00460034005800109c6004c255879f0eb2006426881dd000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32711 : (runProg 6 (evenMask 217) (s32711,get4 s32711 0) p32711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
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
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h56 h64 h76 h84 h94 h95 h99 h104 h111 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have good : Claims4 f s32711 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4734 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u67 67),(R (R Z5440 u56 56) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1848 99),Z6172,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2761,Z7124,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4845 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5606,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z6456,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z7406 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z538,Z4952,Z538,Z538⟩,⟨Z1376,(R (R Z5758 u56 56) u120 120),Z1376,Z1376⟩,⟨Z2269,Z6769,Z2269,Z2269⟩,⟨Z3388,(R Z7604 u95 95),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),Z5278,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5869 u56 56) u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),(R Z6896 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4775 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R (R Z5485 u56 56) u120 120),Z1032,Z1032⟩,⟨(R Z1895 u5 5),Z6256,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2842,(R Z7206 u95 95),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4863 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,Z5648,Z1210,Z1210⟩,⟨Z2131,(R Z6536 u95 95),Z2131,Z2131⟩,⟨(R u116 Z3106 116),(R Z7479 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z628,Z5012,Z628,Z628⟩,⟨(R u20 Z1405 20),(R (R Z5793 u56 56) u120 120),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2295,(R Z6803 u111 111),Z2295,Z2295⟩,⟨Z3449,Z7696,Z3449,Z3449⟩⟩,⟨⟨(R Z805 u76 76),Z5318,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1723,Z5986,Z1723,Z1723⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6938,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4798 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1075 u69 69),Z5514,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1931,Z6348,Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R (R Z7262 u95 95) u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4879 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),Z5679,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2183,Z6672,Z2183,Z2183⟩,⟨(R u64 Z3221 64),Z7525,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5055 u56 56) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5819,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6831,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3521,Z7747,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z856 65),Z5382,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1752,Z6032,Z1752,Z1752⟩,⟨(R (R Z2637 u35 35) u52 52),Z7023,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3763⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4817 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1118,(R (R Z5563 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u7 Z1981 7),Z6404,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),(R Z7315 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z485,(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120),Z485,Z485⟩,⟨Z1328,Z5712,Z1328,Z1328⟩,⟨(R Z2238 u111 111),Z6732,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3328,(R Z7573 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z702 u94 94),Z5229,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1577,Z5841,Z1577,Z1577⟩,⟨Z2426,(R Z6869 u104 104),Z2426,Z2426⟩,⟨Z3591,(R Z7837 u111 111),Z3591,Z3591⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5416 u56 56) u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u99 Z1799 99),Z6104,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u116 Z2700 116),Z7084,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4742 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z975 20),Z5462,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u116 Z1858 116),Z6188,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2770,Z7133,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4849 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5623,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),(R Z6476 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3046 121),Z7413,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4957,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R Z1389 u95 95),(R (R Z5771 u56 56) u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2274,Z6782,Z2274,Z2274⟩,⟨Z3415,(R Z7620 u111 111),Z3415,Z3415⟩⟩,⟨⟨(R Z779 u12 12),Z5290,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1692 65),Z5956,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),Z6901,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4782 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1049 u5 5),Z5492,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1903,Z6280,Z1903,Z1903⟩,⟨Z2864,Z7217,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4867 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5652,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6554,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7492 u95 95),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z635,Z5021,Z635,Z635⟩,⟨Z1421,(R (R Z5799 u56 56) u120 120),Z1421,Z1421⟩,⟨(R (R Z2320 u46 46) u61 61),Z6808,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3469,(R Z7720 u111 111),Z3469,Z3469⟩⟩,⟨⟨(R Z810 u76 76),Z5325,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1732,(R Z5996 u95 95),Z1732,Z1732⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6953,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3727⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4802 u12 12) u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1082,Z5524,Z1082,Z1082⟩,⟨Z1957,Z6358,Z1957,Z1957⟩,⟨(R u57 Z2947 57),Z7268,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R (R Z4883 u12 12) u76 76),Z436,Z436⟩,⟨(R u121 Z1280 121),Z5686,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2188,Z6700,Z2188,Z2188⟩,⟨(R (R (R Z3260 u95 95) u111 111) u128 128),(R Z7535 u95 95),(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R (R Z3260 u95 95) u111 111) u128 128)⟩⟩,⟨⟨Z679,Z5197,Z679,Z679⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5825 u56 56) u120 120),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u126 Z2394 126),Z6838,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3531,(R (R Z7760 u104 104) u111 111),Z3531,Z3531⟩⟩,⟨⟨(R u20 Z875 20),Z5389,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1756,Z6048,Z1756,Z1756⟩,⟨(R u116 (R u99 Z2645 99) 116),Z7040,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3780⟩⟩,⟨⟨⟨Z289,(R (R Z4824 u12 12) u76 76),Z289,Z289⟩,⟨(R Z1126 u94 94),(R (R Z5574 u56 56) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),Z6412,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z7324,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4899 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1339 u94 94),Z5727,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2245,Z6736,Z2245,Z2245⟩,⟨Z3355,Z7587,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),Z5245,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1611,(R (R Z5847 u56 56) u120 120),Z1611,Z1611⟩,⟨Z2461,(R Z6878 u111 111),Z2461,Z2461⟩,Z3608⟩,⟨⟨Z915,Z5422,Z915,Z915⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6114,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z7091,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4746 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z982 20),Z5472,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1871,Z6212,Z1871,Z1871⟩,⟨(R u126 Z2807 126),(R Z7158 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4854 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1177 u95 95),Z5631,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2115 121),(R Z6500 u95 95),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3056 121),Z7447,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z606,Z4965,Z606,Z606⟩,⟨(R Z1393 u95 95),(R (R Z5783 u56 56) u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2282,Z6793,Z2282,Z2282⟩,⟨Z3425,(R Z7627 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5300 u56 56) u120 120),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5968,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2542 121),(R Z6912 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4790 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,Z5501,Z1054,Z1054⟩,⟨(R Z1919 u69 69),Z6296,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2869,(R Z7224 u111 111),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4871 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z5662,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,(R Z6572 u95 95),Z2164,Z2164⟩,⟨(R u126 Z3198 126),(R Z7498 u111 111),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z649 u69 69),Z5037,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5809,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2345 u111 111),(R Z6813 u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3475,(R Z7735 u95 95),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5349 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1740,(R Z6010 u104 104),Z1740,Z1740⟩,⟨(R u116 Z2598 116),Z6961,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4806 u12 12) u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1103,Z5537,Z1103,Z1103⟩,⟨Z1969,(R Z6366 u95 95),Z1969,Z1969⟩,⟨(R u121 Z2951 121),Z7293,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4887 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5692,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2212,Z6716,Z2212,Z2212⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7553,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z685,Z5214,Z685,Z685⟩,⟨Z1557,Z5831,Z1557,Z1557⟩,⟨Z2406,Z6844,Z2406,Z2406⟩,⟨Z3564,(R Z7772 u95 95),Z3564,Z3564⟩⟩,⟨⟨Z883,Z5396,Z883,Z883⟩,⟨Z1760,Z6058,Z1760,Z1760⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z7059 u95 95),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3786⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4834 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1132 7),Z5582,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6430 u104 104),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7357 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,(R (R Z4903 u12 12) u76 76),Z493,Z493⟩,⟨Z1347,Z5738,Z1347,Z1347⟩,⟨Z2253,(R Z6743 u104 104),Z2253,Z2253⟩,⟨Z3375,(R Z7592 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z5260,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u64 Z1616 64),(R (R Z5860 u56 56) u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2493,Z6887,Z2493,Z2493⟩,Z3613⟩,⟨⟨(R u20 Z922 20),Z5427,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1818,Z6132,Z1818,Z1818⟩,⟨Z2719,Z7097,Z2719,Z2719⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4750 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u20 Z994 20) u52 52),(R (R Z5478 u56 56) u120 120),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨Z1885,Z6240,Z1885,Z1885⟩,⟨(R Z2821 u120 120),(R Z7179 u95 95),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4859 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1187 20),(R (R Z5640 u56 56) u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2123 121),(R Z6516 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),(R (R Z7458 u95 95) u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z621 u5 5),Z4990,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1398,(R (R Z5787 u56 56) u120 120),Z1398,Z1398⟩,⟨(R Z2291 u76 76),Z6798,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3443,Z7689,Z3443,Z3443⟩⟩,⟨⟨Z798,(R (R Z5310 u56 56) u120 120),Z798,Z798⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨(R u121 Z2550 121),(R Z6927 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4794 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1070 u69 69),(R (R Z5506 u56 56) u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1923 u69 69),(R Z6316 u95 95),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2875 u120 120),Z7253,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4875 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z5672,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2173,(R Z6600 u95 95),Z2173,Z2173⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7512,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z653,Z5049,Z653,Z653⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5814 u56 56) u120 120),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u126 Z2380 126),Z6818,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3509,Z7742,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z849 65),Z5368,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,(R Z6020 u111 111),Z1746,Z1746⟩,⟨Z2611,Z6993,Z2611,Z2611⟩,Z3750⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z4810 u12 12) u56 56) u76 76) u120 120),Z247,Z247⟩,⟨Z1109,(R (R Z5556 u56 56) u120 120),Z1109,Z1109⟩,⟨(R Z1974 u104 104),Z6386,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2955 121),Z7307,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z473,(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120),Z473,Z473⟩,⟨(R (R Z1314 u30 30) u58 58),Z5704,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u99 Z2224 99),Z6725,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3317,(R Z7561 u111 111),Z3317,Z3317⟩⟩,⟨⟨Z693,Z5221,Z693,Z693⟩,⟨Z1565,(R (R Z5835 u56 56) u120 120),Z1565,Z1565⟩,⟨Z2415,(R (R Z6853 u95 95) u111 111),Z2415,Z2415⟩,⟨Z3570,(R Z7808 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z907,Z5406,Z907,Z907⟩,⟨Z1764,(R Z6084 u104 104),Z1764,Z1764⟩,⟨(R u99 Z2658 99),(R Z7073 u95 95),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4839 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5590,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2053 u56 56),Z6446,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3020 57),Z7401,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4940,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1365,Z5748,Z1365,Z1365⟩,⟨(R Z2264 u12 12),Z6750,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3382,(R Z7599 u95 95),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),Z5271,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5864,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6891,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3635⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5433,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1836,Z6148,Z1836,Z1836⟩,⟨(R (R Z2744 u54 54) u61 61),Z7103,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4736 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z971 20),Z5441,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6176,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨Z2764,(R Z7125 u111 111),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5608,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z6460 u95 95),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z7407,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4953,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1381,Z5759,Z1381,Z1381⟩,⟨Z2270,Z6771,Z2270,Z2270⟩,⟨Z3390,(R Z7607 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R (R Z5282 u56 56) u120 120),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨Z1659,(R (R Z5870 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z6897,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4778 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1044 u5 5),Z5486,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R Z1897 u5 5),(R Z6260 u95 95),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R Z2850 u56 56),Z7211,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4864 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,Z5649,Z1222,Z1222⟩,⟨Z2136,Z6548,Z2136,Z2136⟩,⟨(R u116 Z3117 116),Z7489,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z629,Z5013,Z629,Z629⟩,⟨Z1407,Z5794,Z1407,Z1407⟩,⟨Z2310,Z6805,Z2310,Z2310⟩,⟨Z3451,(R Z7707 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R Z806 u76 76),Z5319,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1724,Z5988,Z1724,Z1724⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6940,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3719⟩⟩,⟨⟨⟨Z87,(R (R Z4799 u12 12) u76 76),Z87,Z87⟩,⟨Z1076,Z5517,Z1076,Z1076⟩,⟨Z1937,Z6350,Z1937,Z1937⟩,⟨(R u57 Z2941 57),(R Z7264 u95 95),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5680,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2185,(R (R Z6680 u104 104) u111 111),Z2185,Z2185⟩,⟨Z3231,(R Z7526 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5193,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5820 u56 56) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),Z6833,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3522,(R Z7754 u104 104),Z3522,Z3522⟩⟩,⟨⟨Z859,Z5383,Z859,Z859⟩,⟨Z1753,Z6036,Z1753,Z1753⟩,⟨(R u116 Z2640 116),(R Z7027 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3775⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4819 u12 12) u76 76),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1121,Z5565,Z1121,Z1121⟩,⟨(R u7 Z1986 7),Z6406,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),Z7316,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z486,(R (R Z4896 u12 12) u76 76),Z486,Z486⟩,⟨(R Z1336 u94 94),(R (R Z5714 u56 56) u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2242,Z6733,Z2242,Z2242⟩,⟨Z3351,Z7578,Z3351,Z3351⟩⟩,⟨⟨(R Z703 u94 94),Z5234,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1578,Z5842,Z1578,Z1578⟩,⟨Z2427,(R Z6874 u104 104),Z2427,Z2427⟩,⟨Z3593,(R (R Z7843 u104 104) u111 111),Z3593,Z3593⟩⟩,⟨⟨(R Z912 u84 84),Z5418,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u99 Z1805 99),Z6108,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u116 Z2706 116),Z7085,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4743 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z976 20),Z5463,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1859,Z6192,Z1859,Z1859⟩,⟨Z2771,Z7146,Z2771,Z2771⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4850 u12 12) u76 76),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1167 71),Z5625,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),(R Z6484 u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3047 121),Z7415,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z545 u67 67),Z4959,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1390 u95 95),Z5772,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2276,Z6783,Z2276,Z2276⟩,⟨Z3417,(R Z7623 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z780 u12 12),Z5292,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1694 65),Z5958,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6903,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4784 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1050,Z5493,Z1050,Z1050⟩,⟨Z1905,(R Z6284 u111 111),Z1905,Z1905⟩,⟨Z2865,Z7221,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4868 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5653,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6556,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7495,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z644,Z5022,Z644,Z644⟩,⟨Z1424,Z5800,Z1424,Z1424⟩,⟨Z2330,(R Z6809 u95 95),Z2330,Z2330⟩,⟨Z3470,(R Z7723 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z811,(R (R Z5337 u56 56) u120 120),Z811,Z811⟩,⟨Z1734,Z5998,Z1734,Z1734⟩,⟨(R u116 Z2587 116),(R Z6954 u104 104),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3729⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4803 u12 12) u76 76),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1088,Z5525,Z1088,Z1088⟩,⟨Z1959,Z6360,Z1959,Z1959⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7278 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z440,(R (R Z4884 u12 12) u76 76),Z440,Z440⟩,⟨Z1282,Z5689,Z1282,Z1282⟩,⟨Z2189,(R Z6708 u111 111),Z2189,Z2189⟩,⟨(R (R (R Z3261 u95 95) u111 111) u128 128),(R Z7541 u104 104),(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R (R Z3261 u95 95) u111 111) u128 128)⟩⟩,⟨⟨Z680,(R (R Z5205 u56 56) u120 120),Z680,Z680⟩,⟨(R (R Z1497 u94 94) u95 95),Z5827,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2396,(R Z6839 u95 95),Z2396,Z2396⟩,⟨Z3534,(R Z7762 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u20 Z877 20),Z5390,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1757,Z6050,Z1757,Z1757⟩,⟨(R u116 Z2646 116),Z7054,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3782⟩⟩,⟨⟨⟨Z292,(R (R Z4825 u12 12) u76 76),Z292,Z292⟩,⟨(R Z1127 u94 94),Z5576,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),(R Z6416 u95 95),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),(R Z7327 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4900 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1340 u94 94),Z5730,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2247,Z6737,Z2247,Z2247⟩,⟨Z3359,(R Z7588 u95 95),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),Z5246,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1612,(R (R Z5850 u56 56) u120 120),Z1612,Z1612⟩,⟨(R u64 Z2462 64),Z6884,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3609⟩,⟨⟨(R Z916 u84 84),Z5423,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6120,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7092 u111 111),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4747 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z984 20),Z5473,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1876,(R Z6224 u111 111),Z1876,Z1876⟩,⟨(R u126 Z2815 126),(R Z7163 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R (R Z5635 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z6502,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3057 121),(R Z7448 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z609,Z4968,Z609,Z609⟩,⟨Z1394,Z5784,Z1394,Z1394⟩,⟨Z2285,Z6794,Z2285,Z2285⟩,⟨Z3427,Z7633,Z3427,Z3427⟩⟩,⟨⟨Z787,(R (R Z5307 u56 56) u120 120),Z787,Z787⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5972,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2544 121),Z6918,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4791 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,(R (R Z5503 u56 56) u120 120),Z1056,Z1056⟩,⟨(R Z1920 u69 69),Z6300,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2872 u120 120),Z7226,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4872 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z5665,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,(R Z6580 u95 95),Z2166,Z2166⟩,⟨(R u126 Z3204 126),Z7500,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5039 u56 56) u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1442 u84 84),(R (R Z5811 u56 56) u120 120),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2346,Z6814,Z2346,Z2346⟩,⟨Z3498,(R (R Z7736 u95 95) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),Z5355,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1741,(R Z6012 u104 104),Z1741,Z1741⟩,⟨(R u116 Z2599 116),Z6963,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3737⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4807 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1105,(R (R Z5539 u56 56) u120 120),Z1105,Z1105⟩,⟨(R Z1971 u104 104),(R Z6368 u95 95),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2952 121),Z7294,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4888 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5695 u56 56) u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u99 Z2217 99),Z6717,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7554 u111 111),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z687,Z5216,Z687,Z687⟩,⟨Z1558,(R (R Z5832 u56 56) u120 120),Z1558,Z1558⟩,⟨Z2407,(R Z6845 u111 111),Z2407,Z2407⟩,⟨Z3566,(R (R Z7787 u95 95) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z895,(R (R Z5400 u56 56) u120 120),Z895,Z895⟩,⟨Z1761,Z6060,Z1761,Z1761⟩,⟨(R u99 Z2651 99),(R Z7063 u104 104),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3803⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1135 7),Z5583,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R Z6432 u104 104),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7367 u95 95) u111 111),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z509,Z4923,Z509,Z509⟩,⟨Z1349,(R (R Z5740 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2254,Z6744,Z2254,Z2254⟩,⟨Z3376,Z7593,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),Z5263,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1623,(R (R Z5861 u56 56) u120 120),Z1623,Z1623⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6888,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3620⟩,⟨⟨(R u20 Z926 20),(R (R Z5428 u56 56) u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1829,(R Z6134 u95 95),Z1829,Z1829⟩,⟨Z2735,(R Z7098 u95 95),Z2735,Z2735⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4768 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R u20 Z996 20) u52 52),Z5479,(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨Z1888,Z6244,Z1888,Z1888⟩,⟨Z2825,(R Z7185 u111 111),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4860 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u20 Z1193 20),(R (R Z5644 u56 56) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2125 121),(R Z6524 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z7464,Z3071,Z3071⟩⟩,⟨⟨(R Z623 u5 5),Z5006,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u20 Z1399 20),Z5789,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2292 u76 76),Z6800,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3445,Z7691,Z3445,Z3445⟩⟩,⟨⟨Z799,(R (R Z5311 u56 56) u120 120),Z799,Z799⟩,⟨Z1713,Z5980,Z1713,Z1713⟩,⟨(R u121 Z2551 121),Z6932,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4795 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u69 69),(R (R Z5507 u56 56) u120 120),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1924,Z6328,Z1924,Z1924⟩,⟨(R Z2876 u120 120),Z7256,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4876 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),Z5673,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2175,Z6628,Z2175,Z2175⟩,⟨Z3211,Z7518,Z3211,Z3211⟩⟩,⟨⟨Z654,(R (R Z5051 u56 56) u120 120),Z654,Z654⟩,⟨Z1447,(R (R Z5815 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u126 Z2382 126),Z6819,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3512,(R Z7743 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5370 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1749,Z6026,Z1749,Z1749⟩,⟨Z2613,Z6995,Z2613,Z2613⟩,Z3754⟩⟩,⟨⟨⟨Z267,(R (R Z4811 u12 12) u76 76),Z267,Z267⟩,⟨Z1112,Z5559,Z1112,Z1112⟩,⟨Z1975,(R Z6392 u111 111),Z1975,Z1975⟩,⟨(R u121 Z2956 121),Z7309,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z476,(R (R Z4892 u12 12) u76 76),Z476,Z476⟩,⟨Z1316,(R (R Z5705 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2225,(R Z6726 u104 104),Z2225,Z2225⟩,⟨Z3319,Z7567,Z3319,Z3319⟩⟩,⟨⟨Z696,Z5222,Z696,Z696⟩,⟨Z1566,(R (R Z5836 u56 56) u120 120),Z1566,Z1566⟩,⟨Z2417,Z6857,Z2417,Z2417⟩,⟨Z3572,(R (R Z7809 u104 104) u111 111),Z3572,Z3572⟩⟩,⟨⟨Z908,(R (R Z5412 u56 56) u120 120),Z908,Z908⟩,⟨(R u99 Z1792 99),Z6086,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u99 Z2659 99),(R Z7077 u104 104),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4840 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R (R Z5595 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2054 u56 56),Z6448,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3021 57),(R Z7402 u95 95),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z4941,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1369,(R (R Z5750 u56 56) u120 120),Z1369,Z1369⟩,⟨(R Z2266 u12 12),Z6760,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3384,(R (R Z7600 u95 95) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5274 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z5866 u56 56) u120 120),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6892 u95 95),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3641⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5435,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z1839 u35 35) u52 52),Z6154,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨Z2749,(R Z7104 u111 111),Z2749,Z2749⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4739 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z972 20),Z5442,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u99 Z1853 99),Z6180,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2766,Z7129,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4847 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R (R Z5614 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z6464,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R Z7408 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4955,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1387,(R (R Z5765 u56 56) u120 120),Z1387,Z1387⟩,⟨Z2271,Z6779,Z2271,Z2271⟩,⟨Z3412,Z7608,Z3412,Z3412⟩⟩,⟨⟨Z758,Z5283,Z758,Z758⟩,⟨(R u1 Z1666 1),(R (R Z5872 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R Z6898 u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4780 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u5 5),Z5487,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1900,Z6272,Z1900,Z1900⟩,⟨Z2862,(R Z7212 u111 111),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),(R (R Z5650 u56 56) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2138,(R Z6550 u104 104),Z2138,Z2138⟩,⟨(R Z3120 u128 128),Z7490,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z631,Z5014,Z631,Z631⟩,⟨(R u20 Z1409 20),Z5796,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6806,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3454,Z7708,Z3454,Z3454⟩⟩,⟨⟨(R Z807 u76 76),Z5321,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1726,Z5990,Z1726,Z1726⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6941 u104 104),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3725⟩⟩,⟨⟨⟨Z141,(R (R Z4800 u12 12) u76 76),Z141,Z141⟩,⟨Z1077,Z5520,Z1077,Z1077⟩,⟨(R (R Z1945 u46 46) u54 54),Z6352,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z7266,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4881 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z5683,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2186,(R Z6688 u104 104),Z2186,Z2186⟩,⟨(R (R Z3258 u111 111) u128 128),Z7527,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5194,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1490,Z5821,Z1490,Z1490⟩,⟨(R u126 Z2391 126),(R Z6834 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,(R Z7756 u111 111),Z3524,Z3524⟩⟩,⟨⟨Z864,(R (R Z5387 u56 56) u120 120),Z864,Z864⟩,⟨Z1754,Z6040,Z1754,Z1754⟩,⟨(R u116 (R u99 Z2642 99) 116),(R Z7031 u111 111),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3776⟩⟩,⟨⟨⟨Z287,(R (R Z4822 u12 12) u76 76),Z287,Z287⟩,⟨(R Z1123 u94 94),(R (R Z5569 u56 56) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1987 7),Z6408,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z7322,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4897 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1337 u94 94),(R (R Z5722 u56 56) u120 120),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2243,Z6734,Z2243,Z2243⟩,⟨Z3352,Z7582,Z3352,Z3352⟩⟩,⟨⟨(R Z704 u94 94),Z5235,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1579,(R (R Z5844 u56 56) u120 120),Z1579,Z1579⟩,⟨Z2454,(R (R Z6875 u104 104) u111 111),Z2454,Z2454⟩,Z3595⟩,⟨⟨(R Z913 u84 84),Z5420,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u99 Z1808 99),Z6110,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z7086 u95 95),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4744 u12 12) u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u20 Z978 20),(R (R Z5470 u56 56) u120 120),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u116 Z1860 116),Z6196,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2803 126),(R Z7147 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z334,(R (R Z4852 u12 12) u76 76),Z334,Z334⟩,⟨(R u71 Z1171 71),(R (R Z5629 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2102 57),Z6492,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3048 121),Z7417,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,Z4962,Z599,Z599⟩,⟨Z1391,(R (R Z5776 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2279,(R Z6788 u104 104),Z2279,Z2279⟩,⟨Z3422,(R (R Z7624 u104 104) u111 111),Z3422,Z3422⟩⟩,⟨⟨Z782,(R (R Z5295 u56 56) u120 120),Z782,Z782⟩,⟨(R u65 Z1695 65),Z5960,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),Z6909,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4786 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,(R (R Z5496 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1909,Z6292,Z1909,Z1909⟩,⟨Z2866,(R Z7222 u104 104),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4869 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5656,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6560 u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7496 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z646 u69 69),Z5029,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1427,Z5806,Z1427,Z1427⟩,⟨(R Z2342 u111 111),Z6810,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3471,(R (R Z7724 u104 104) u111 111),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z817 1),Z5339,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1735,Z6000,Z1735,Z1735⟩,⟨(R u116 Z2589 116),Z6955,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3732⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4804 u12 12) u76 76),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5529 u56 56) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1960,Z6362,Z1960,Z1960⟩,⟨(R u121 Z2949 121),Z7279,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z459,(R (R Z4885 u12 12) u76 76),Z459,Z459⟩,⟨Z1288,(R (R Z5690 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2196,Z6713,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7542,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z682,Z5208,Z682,Z682⟩,⟨(R Z1498 u94 94),(R (R Z5829 u56 56) u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2402,Z6842,Z2402,Z2402⟩,⟨Z3547,(R Z7763 u111 111),Z3547,Z3547⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5394 u56 56) u120 120),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1758,Z6052,Z1758,Z1758⟩,⟨(R u116 (R u99 Z2647 99) 116),Z7055,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3783⟩⟩,⟨⟨⟨Z293,(R (R Z4830 u12 12) u76 76),Z293,Z293⟩,⟨(R Z1128 u94 94),(R (R Z5578 u56 56) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6418,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7353 u95 95),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z491,(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120),Z491,Z491⟩,⟨Z1341,Z5731,Z1341,Z1341⟩,⟨Z2248,Z6738,Z2248,Z2248⟩,⟨Z3372,Z7589,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),Z5250,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R (R Z5851 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2463,Z6885,Z2463,Z2463⟩,Z3610⟩,⟨⟨Z917,Z5425,Z917,Z917⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6124,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z7095,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z987 20),Z5474,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1877,Z6232,Z1877,Z1877⟩,⟨(R u126 Z2816 126),(R Z7167 u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4857 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z1183 20),Z5636,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2119 121),Z6512,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),(R (R Z7456 u95 95) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z618,Z4971,Z618,Z618⟩,⟨Z1395,Z5785,Z1395,Z1395⟩,⟨Z2289,Z6795,Z2289,Z2289⟩,⟨Z3430,(R Z7647 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z788,Z5308,Z788,Z788⟩,⟨(R u65 Z1703 65),Z5974,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6919,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4792 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1058,Z5504,Z1058,Z1058⟩,⟨(R Z1921 u69 69),Z6304,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2873 u120 120),Z7251,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4873 u12 12) u56 56) u76 76) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R (R Z5669 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2167,(R (R Z6584 u95 95) u104 104),Z2167,Z2167⟩,⟨(R u126 Z3205 126),Z7502,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z651 u69 69),Z5041,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5812,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2347 u111 111),(R Z6815 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3501,(R Z7737 u95 95),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5360 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z6014,Z1743,Z1743⟩,⟨(R u116 Z2602 116),(R Z6968 u111 111),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3738⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4808 u12 12) u76 76),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1106,Z5540,Z1106,Z1106⟩,⟨(R Z1972 u104 104),Z6380,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2953 121),(R Z7298 u95 95),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4889 u12 12) u76 76),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R Z1312 u58 58),Z5697,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2219,Z6718,Z2219,Z2219⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7557 u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z689,(R (R Z5219 u56 56) u120 120),Z689,Z689⟩,⟨Z1560,Z5833,Z1560,Z1560⟩,⟨Z2411,Z6847,Z2411,Z2411⟩,⟨Z3568,(R (R (R Z7788 u95 95) u104 104) u111 111),Z3568,Z3568⟩⟩,⟨⟨Z897,Z5401,Z897,Z897⟩,⟨Z1762,(R Z6068 u95 95),Z1762,Z1762⟩,⟨(R u99 Z2655 99),Z7068,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3805⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4836 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1137 7),(R (R Z5584 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2048,Z6434,Z2048,Z2048⟩,⟨Z3018,Z7398,Z3018,Z3018⟩⟩,⟨⟨Z512,Z4926,Z512,Z512⟩,⟨Z1358,(R (R Z5744 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2256,(R Z6745 u111 111),Z2256,Z2256⟩,⟨Z3378,(R Z7594 u111 111),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5265 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u64 Z1626 64),Z5862,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6889,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3632⟩,⟨⟨(R Z943 u3 3),Z5430,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1831,(R Z6136 u95 95),Z1831,Z1831⟩,⟨(R (R Z2741 u54 54) u61 61),Z7099,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4771 u12 12) u76 76),Z35,Z35⟩,⟨Z1023,Z5483,Z1023,Z1023⟩,⟨(R Z1893 u5 5),Z6248,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2836,Z7202,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4861 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1194 20),Z5645,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u121 Z2126 121),Z6530,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3090 64),Z7475,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R Z625 u5 5),Z5007,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1401,Z5790,Z1401,Z1401⟩,⟨(R Z2293 u76 76),(R Z6801 u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3446,(R Z7692 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z800,Z5312,Z800,Z800⟩,⟨Z1715,Z5982,Z1715,Z1715⟩,⟨Z2556,Z6933,Z2556,Z2556⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4796 u12 12) u56 56) u76 76) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1073 u69 69),Z5512,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1925,(R Z6332 u104 104),Z1925,Z1925⟩,⟨Z2877,(R Z7259 u95 95),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4877 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R (R Z5677 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,(R Z6656 u104 104),Z2177,Z2177⟩,⟨(R u64 Z3219 64),(R Z7519 u111 111),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z657,Z5052,Z657,Z657⟩,⟨Z1461,Z5816,Z1461,Z1461⟩,⟨(R u126 Z2384 126),(R Z6824 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3517,Z7744,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z853 65),Z5371,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1750,Z6028,Z1750,Z1750⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6996 u104 104),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3756⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4812 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1114,Z5561,Z1114,Z1114⟩,⟨(R Z1976 u104 104),Z6400,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2957 121),Z7312,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z483,(R (R Z4893 u12 12) u76 76),Z483,Z483⟩,⟨Z1317,(R (R Z5706 u56 56) u120 120),Z1317,Z1317⟩,⟨(R u99 Z2230 99),Z6727,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3321,Z7568,Z3321,Z3321⟩⟩,⟨⟨(R Z699 u94 94),Z5224,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1569,Z5837,Z1569,Z1569⟩,⟨Z2423,(R Z6858 u104 104),Z2423,Z2423⟩,⟨Z3574,(R Z7812 u111 111),Z3574,Z3574⟩⟩,⟨⟨Z909,Z5413,Z909,Z909⟩,⟨(R u99 Z1793 99),(R Z6092 u111 111),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u116 Z2694 116),Z7082,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4842 u12 12) u76 76),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z1145 7),Z5601,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2055 u56 56),Z6450,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3022 57),Z7403,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4949 u56 56) u120 120),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1370,(R (R Z5751 u56 56) u120 120),Z1370,Z1370⟩,⟨(R Z2267 u12 12),Z6764,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3385,(R Z7601 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),Z5275,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z5867 u56 56) u120 120),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2507,Z6893,Z2507,Z2507⟩,Z3653⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5436,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 Z1846 99),(R Z6160 u111 111),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2757,Z7107,Z2757,Z2757⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4741 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z973 20),(R (R Z5461 u56 56) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6184,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z2767,(R Z7132 u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4848 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),Z5615,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),Z6472,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3045 121),Z7412,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4956,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1388 u95 95),Z5766,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2273,Z6780,Z2273,Z2273⟩,⟨Z3413,(R Z7609 u111 111),Z3413,Z3413⟩⟩,⟨⟨Z774,(R (R Z5289 u56 56) u120 120),Z774,Z774⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5954,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z2521 57),Z6900,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1047 u5 5),(R (R Z5491 u56 56) u120 120),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z1902,(R Z6276 u104 104),Z1902,Z1902⟩,⟨Z2863,Z7215,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4866 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5651 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2151,(R Z6552 u104 104),Z2151,Z2151⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7491,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z632,(R (R Z5018 u56 56) u120 120),Z632,Z632⟩,⟨(R u20 Z1412 20),Z5798,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6807,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3456,(R Z7709 u111 111),Z3456,Z3456⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5324 u56 56) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1729,Z5992,Z1729,Z1729⟩,⟨(R (R Z2585 u54 54) u58 58),Z6951,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3726⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4801 u12 12) u76 76),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1079,Z5522,Z1079,Z1079⟩,⟨Z1956,Z6356,Z1956,Z1956⟩,⟨(R u57 Z2946 57),(R Z7267 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4882 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R Z5684 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,(R Z6692 u111 111),Z2187,Z2187⟩,⟨(R (R Z3259 u95 95) u128 128),Z7530,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5196,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5822,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u126 Z2393 126),Z6835,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3530,(R Z7759 u104 104),Z3530,Z3530⟩⟩,⟨⟨Z871,Z5388,Z871,Z871⟩,⟨Z1755,Z6044,Z1755,Z1755⟩,⟨(R u116 Z2643 116),Z7039,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3778⟩⟩,⟨⟨⟨Z288,(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120),Z288,Z288⟩,⟨(R Z1124 u94 94),Z5571,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),Z6410,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z7323 u95 95),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R (R Z4898 u12 12) u56 56) u76 76) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1338,Z5723,Z1338,Z1338⟩,⟨Z2244,Z6735,Z2244,Z2244⟩,⟨Z3353,Z7584,Z3353,Z3353⟩⟩,⟨⟨Z705,Z5239,Z705,Z705⟩,⟨Z1606,Z5845,Z1606,Z1606⟩,⟨Z2459,(R Z6877 u104 104),Z2459,Z2459⟩,Z3606⟩,⟨⟨(R Z914 u84 84),Z5421,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6112,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z7090 u104 104),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4745 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z981 20),Z5471,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u116 Z1864 116),(R Z6200 u95 95),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 Z2806 126),Z7148,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4853 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5630,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),(R Z6498 u95 95),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3055 121),(R Z7418 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z603,(R (R Z4963 u56 56) u120 120),Z603,Z603⟩,⟨(R Z1392 u95 95),(R (R Z5780 u56 56) u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2280,Z6789,Z2280,Z2280⟩,⟨Z3424,(R Z7626 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R Z783 u12 12),Z5296,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5964,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2541 121),Z6911,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4787 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1053,(R (R Z5500 u56 56) u120 120),Z1053,Z1053⟩,⟨Z1914,Z6294,Z1914,Z1914⟩,⟨Z2868,Z7223,Z2868,Z2868⟩⟩,⟨⟨Z387,(R (R Z4870 u12 12) u76 76),Z387,Z387⟩,⟨Z1235,(R (R Z5660 u56 56) u120 120),Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u58 58),Z6568,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),Z7497,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z647 u69 69),Z5035,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1433,(R (R Z5808 u56 56) u120 120),Z1433,Z1433⟩,⟨(R Z2344 u111 111),Z6812,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3472,(R Z7727 u111 111),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z823 1),Z5348,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1738,Z6008,Z1738,Z1738⟩,⟨(R u116 Z2590 116),(R Z6956 u111 111),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4805 u12 12) u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5534,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1968,Z6364,Z1968,Z1968⟩,⟨(R u121 Z2950 121),(R Z7283 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1302,Z5691,Z1302,Z1302⟩,⟨(R Z2210 u35 35),Z6715,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7543 u111 111),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z683,Z5209,Z683,Z683⟩,⟨Z1554,Z5830,Z1554,Z1554⟩,⟨Z2404,(R Z6843 u104 104),Z2404,Z2404⟩,⟨Z3563,(R Z7767 u111 111),Z3563,Z3563⟩⟩,⟨⟨Z882,Z5395,Z882,Z882⟩,⟨Z1759,Z6056,Z1759,Z1759⟩,⟨(R u116 Z2648 116),Z7057,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3784⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4832 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1129,(R (R Z5581 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z6428,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7354,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R (R Z4902 u12 12) u56 56) u76 76) u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1346,(R (R Z5735 u56 56) u120 120),Z1346,Z1346⟩,⟨Z2250,(R Z6739 u95 95),Z2250,Z2250⟩,⟨Z3373,Z7591,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5255 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u64 Z1615 64),Z5852,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2472,Z6886,Z2472,Z2472⟩,Z3611⟩,⟨⟨(R u20 Z919 20),Z5426,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6130,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z7096,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4749 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u20 Z992 20) u52 52),Z5476,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1879,Z6236,Z1879,Z1879⟩,⟨(R u126 Z2818 126),Z7176,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4858 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1184,Z5637,Z1184,Z1184⟩,⟨(R u121 Z2121 121),(R Z6514 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),(R Z7457 u95 95),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z620 u5 5),Z4983,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u20 Z1396 20),(R (R Z5786 u56 56) u120 120),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2290 u76 76),Z6796,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3441,(R Z7649 u111 111),Z3441,Z3441⟩⟩,⟨⟨Z794,Z5309,Z794,Z794⟩,⟨(R u65 Z1704 65),Z5976,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z6923 u95 95),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4793 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1067,Z5505,Z1067,Z1067⟩,⟨(R Z1922 u69 69),Z6308,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2874 u120 120),(R Z7252 u104 104),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4874 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),Z5671,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2171,(R (R Z6592 u95 95) u111 111),Z2171,Z2171⟩,⟨(R u126 Z3207 126),Z7508,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z652,(R (R Z5048 u56 56) u120 120),Z652,Z652⟩,⟨(R (R Z1445 u76 76) u84 84),Z5813,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2377 126),Z6817,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3503,(R (R Z7738 u95 95) u111 111),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z847 65),Z5362,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,Z6016,Z1744,Z1744⟩,⟨Z2605,(R Z6989 u111 111),Z2605,Z2605⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4809 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1108,(R (R Z5548 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z1973 u104 104),(R Z6384 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2954 121),(R Z7302 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z472,(R (R Z4890 u12 12) u76 76),Z472,Z472⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5702 u56 56) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u99 Z2223 99),Z6723,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z7558 u104 104) u111 111),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z691,Z5220,Z691,Z691⟩,⟨Z1564,Z5834,Z1564,Z1564⟩,⟨Z2413,(R Z6852 u95 95),Z2413,Z2413⟩,⟨Z3569,(R (R Z7791 u95 95) u111 111),Z3569,Z3569⟩⟩,⟨⟨Z899,Z5402,Z899,Z899⟩,⟨Z1763,Z6080,Z1763,Z1763⟩,⟨(R u99 Z2656 99),Z7069,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4837 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R (R Z5585 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,(R Z6440 u111 111),Z2052,Z2052⟩,⟨(R u57 Z3019 57),Z7400,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4934 u56 56) u120 120),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1363,(R (R Z5747 u56 56) u120 120),Z1363,Z1363⟩,⟨Z2259,Z6747,Z2259,Z2259⟩,⟨Z3380,Z7596,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),Z5266,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,(R (R Z5863 u56 56) u120 120),Z1649,Z1649⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6890,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3633⟩,⟨⟨Z958,Z5432,Z958,Z958⟩,⟨Z1833,Z6138,Z1833,Z1833⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7102 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4774 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,Z5484,Z1027,Z1027⟩,⟨(R Z1894 u5 5),Z6252,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2837,Z7205,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4862 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1206 u56 56),(R (R Z5647 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2128 121),Z6532,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7476 u111 111),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z626,Z5010,Z626,Z626⟩,⟨(R u20 Z1403 20),Z5792,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2294 u76 76),Z6802,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3447,Z7693,Z3447,Z3447⟩⟩,⟨⟨Z804,Z5313,Z804,Z804⟩,⟨Z1720,Z5984,Z1720,Z1720⟩,⟨Z2560,(R Z6937 u95 95),Z2560,Z2560⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4797 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1074 u69 69),Z5513,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1928,(R Z6340 u111 111),Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R Z7261 u95 95),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4878 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z5678,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,(R Z6664 u111 111),Z2180,Z2180⟩,⟨(R u64 Z3220 64),(R Z7522 u95 95),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z663,(R (R Z5054 u56 56) u120 120),Z663,Z663⟩,⟨(R (R Z1469 u30 30) u61 61),Z5817,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6829,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,(R Z7745 u111 111),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5379 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1751,Z6030,Z1751,Z1751⟩,⟨(R Z2635 u52 52),(R Z7011 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3757⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4816 u12 12) u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1115,Z5562,Z1115,Z1115⟩,⟨Z1977,Z6402,Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z7314,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z484,(R (R Z4894 u12 12) u76 76),Z484,Z484⟩,⟨Z1322,Z5710,Z1322,Z1322⟩,⟨(R u99 Z2235 99),(R Z6728 u111 111),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3323,(R Z7569 u95 95),Z3323,Z3323⟩⟩,⟨⟨(R Z701 u94 94),Z5227,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1574,(R (R Z5840 u56 56) u120 120),Z1574,Z1574⟩,⟨Z2425,(R Z6860 u111 111),Z2425,Z2425⟩,⟨Z3589,(R (R Z7834 u104 104) u111 111),Z3589,Z3589⟩⟩,⟨⟨Z910,(R (R Z5415 u56 56) u120 120),Z910,Z910⟩,⟨(R u99 Z1796 99),Z6100,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u116 Z2695 116),Z7083,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4843 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R (R Z5605 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6452,Z2083,Z2083⟩,⟨(R u57 Z3030 57),Z7405,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z535,Z4951,Z535,Z535⟩,⟨Z1375,Z5754,Z1375,Z1375⟩,⟨(R Z2268 u12 12),Z6765,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3386,(R (R Z7602 u95 95) u111 111),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),Z5277,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1657 u95 95) u128 128),Z5868,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R u57 Z2509 57),Z6895,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5439,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6168,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨Z2758,Z7114,Z2758,Z2758⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32711 ok32711)

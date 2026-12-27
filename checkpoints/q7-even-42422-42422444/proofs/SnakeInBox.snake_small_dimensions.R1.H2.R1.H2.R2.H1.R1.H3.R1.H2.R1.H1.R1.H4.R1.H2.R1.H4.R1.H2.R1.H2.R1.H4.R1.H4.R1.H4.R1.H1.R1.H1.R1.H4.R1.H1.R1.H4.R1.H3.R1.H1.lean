import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s28512 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 9372062965723380514840) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 15435874368) (lf 14161633475) (lf 14161633475)) (node (lf 108203214755541699262988326) (lf 828753600296828940) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 10847144907794593103878) (lf 9150566931048665137180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448523) (lf 139653412798566) (lf 14027448523) (lf 14027448523)) (node (lf 69826438324327) (lf 7674638249566820237332) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879587985) (lf 1053941278180196404) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 8265096202707324796972) (lf 3288719399) (lf 3288719399)) (node (lf 14967005335) (lf 5903624711100845686792) (lf 14967005335) (lf 14967005335)) (node (lf 1859763) (lf 7969732114849716273178) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768329) (lf 8855139800492854706200) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841239) (lf 8855392017465150701620) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321423) (lf 7674611221371986198536) (lf 15101321423) (lf 15101321423)) (node (lf 3547567) (lf 8781442903887011250214) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 53330676293657) (lf 7822230220953321111580) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630279) (lf 1053962166686400576) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8781587004781436207116) (lf 1908841) (lf 1908841))) (node (node (lf 95118293082253) (lf 10201686040) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637880999) (lf 8855491083462813499420) (lf 15637880999) (lf 15637880999)) (node (lf 12396716473473078771728) (lf 9150621008329054142554) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203907735727) (lf 7453178242589612261398) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013756563) (lf 125353386082368) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 8486529189186280128556) (lf 1450033) (lf 1450033)) (node (lf 1549304248956297240) (lf 6493929528659879837704) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2040055) (lf 8560054946807259938842) (lf 2040055) (lf 2040055))) (node (node (lf 88520954912905) (lf 7822230218754297856024) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614280857) (lf 8634103146174271488052) (lf 136901614280857) (lf 136901614280857)) (node (lf 1585320401457315920) (lf 7305793433487435923464) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260687) (lf 7969930285327948841008) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 4630683653) (lf 4630683653)) (node (lf 11208532131) (lf 10469507100) (lf 11208532131) (lf 11208532131)) (node (lf 15772246211) (lf 1117019159478976576) (lf 15772246211) (lf 15772246211)) (node (lf 1925227) (lf 5903651739295679725588) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590002182) (lf 1144000075715018763) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1044936280432230536) (lf 9150395803058917769260) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14295916739) (lf 9150639029324633423974) (lf 14295916739) (lf 14295916739)) (node (lf 62129856716849) (lf 6494001593950499291158) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86321931657349) (lf 15435874315) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691405347) (lf 100067638165556) (lf 3691405347) (lf 3691405347)) (node (lf 1558297154224209946) (lf 7674539163777948139528) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1121531563521933496) (lf 8781587012478017601562) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537361555) (lf 1035911484024553496) (lf 10537361555) (lf 10537361555)) (node (lf 368669) (lf 1035927976698970166) (lf 368669) (lf 368669)) (node (lf 7181475939) (lf 6272559594774731063308) (lf 7181475939) (lf 7181475939)) (node (lf 3277083) (lf 1044957171689521246) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (node (lf 15369281699) (lf 131951865233436) (lf 15369281699) (lf 15369281699)) (node (lf 1062970472298791108) (lf 126458467762266) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16175177963) (lf 7453205263087864905748) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187857) (lf 1026915282369413164) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 1026915279751872556) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307415701) (lf 5460866824533992112136) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085497268139327664) (lf 1071957876451164182) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 30238650343447) (lf 1080983764853276683) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973625493) (lf 1116991671687970868) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843421) (lf 7674584199774221926408) (lf 1843421) (lf 1843421)) (node (lf 140204243271870) (lf 8191237162221244547104) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88521223348365) (lf 8855392002071987912728) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592305) (lf 8412697182392592056374) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727339044) (lf 6051225687487578062860) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3326251)))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 14966579351) (lf 94568469331996) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021443) (lf 17046683712) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805324288199) (lf 7674611223571009454092) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 614411) (lf 3383707) (lf 614411) (lf 614411)) (node (lf 12282290339) (lf 8634085118581622439964) (lf 12282290339) (lf 12282290339)) (node (lf 13893198023) (lf 139654083887216) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324271) (lf 7674755343157132083220) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1204243) (lf 1116991672963498036) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 9150539918246993887276) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568621060294) (lf 828743704423596040) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2007269) (lf 7231871359099246788634) (lf 2007269) (lf 2007269))) (node (node (lf 48929945329673) (lf 94568200896536) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925158) (lf 8412697181293080428596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967070927) (lf 7231916385199915925512) (lf 14967070927) (lf 14967070927)) (node (lf 3227913) (lf 7674638261661448142890) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 123705863954585) (lf 8486313007608072929308) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736546106338197510) (lf 1026943867054456896) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642341) (lf 8781695091172493295628) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10537246853) (lf 810733704162213916) (lf 10537246853) (lf 10537246853)) (node (lf 15637815461) (lf 9372026939125384740892) (lf 15637815461) (lf 15637815461)) (node (lf 16175079633) (lf 9372026973210245202010) (lf 16175079633) (lf 16175079633)) (node (lf 140203773485263) (lf 8781343815899115896854) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 29139004497941) (lf 136347495432199) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 9371972904725949218860) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711950553) (lf 7453160220494521352200) (lf 16711950553) (lf 16711950553)) (node (lf 17114783927) (lf 7453277323980437848090) (lf 17114783927) (lf 17114783927))) (node (node (lf 119309428007061) (lf 8633886957998994522136) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819259547) (lf 8855473082258443518004) (lf 12819259547) (lf 12819259547)) (node (lf 123710025212065) (lf 7674755336560062316552) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227925) (lf 936853188446388286) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 1026906483658850332) (lf 11476983971) (lf 11476983971)) (node (lf 14832771275) (lf 1144042956669141056) (lf 14832771275) (lf 14832771275)) (node (lf 1630363545429098538) (lf 6493947549655459119124) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433745) (lf 810742500255236140) (lf 1433745) (lf 1433745)) (node (lf 90068884478223274941366282) (lf 7822239236948668891180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728659) (lf 9372063008604333998182) (lf 1728659) (lf 1728659)) (node (lf 1657386792259289136) (lf 6494019608349008805910) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 99516339626117) (lf 16107266160) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 8412535051706494795828) (lf 12148170915) (lf 12148170915)) (node (lf 122610245001371) (lf 6493974564656153624584) (lf 122610245001371) (lf 122610245001371)) (node (lf 2007261) (lf 7969741125347505913888) (lf 2007261) (lf 2007261))) (node (node (lf 8043492070650799079562) (lf 1143997876692058136) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956087) (lf 116560447045686) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789635) (lf 7674512144379207122956) (lf 15369789635) (lf 15369789635)) (node (lf 3178789) (lf 8191291225207982391364) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 11611185285) (lf 8265096193911231774748) (lf 11611185285) (lf 11611185285)) (node (lf 1062970471896088716) (lf 125359358771296) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175177957) (lf 7969732111551181389844) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957261) (lf 1116987274916986924) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 1116987273641459756) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 6051162634893771505672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811091) (lf 7674755344256643710998) (lf 811091) (lf 811091))) (node (node (lf 10256632915856606773254) (lf 1117018061242564708) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1098977826827436180) (lf 123157382692916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810589) (lf 6494001586253917896712) (lf 1810589) (lf 1810589)) (node (lf 3162371) (lf 8781587015776552484896) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489084556) (lf 8855446045267516456984) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 8634085132875273601078) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 7231817308207136849932) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473717)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 53328528793629) (lf 8486276978811053899804) (lf 53328528793629) (lf 53328528793629)) (node (lf 14295802051) (lf 1035944469373550656) (lf 14295802051) (lf 14295802051)) (node (lf 135805726941383) (lf 891813890684928012) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1663115) (lf 3506559) (lf 1663115) (lf 1663115)) (node (lf 8486322024707295297670) (lf 8486529180390187106332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 8855473099850629562452) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090855) (lf 8781587009179482718228) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5570256915) (lf 1105984) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 8634058105779951190060) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568620961942) (lf 7969660047360073564168) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 8523817079) (lf 7969741122048971030554) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573015638421438472) (lf 8412490000317058220056) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076653868811560468630) (lf 9150566944242804670516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587343) (lf 7969786148149640167432) (lf 17114587343) (lf 17114587343)) (node (lf 3178765) (lf 7969885246033140170794) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 725166411895472272) (lf 9371756723147742019612) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1663051) (lf 1117015860944044096) (lf 1663051) (lf 1663051)) (node (lf 15638257893) (lf 6272568606372032331796) (lf 15638257893) (lf 15638257893))) (node (node (lf 139275) (lf 10470121500) (lf 139275) (lf 139275)) (node (lf 12416589961) (lf 98967589650476) (lf 12416589961) (lf 12416589961)) (node (lf 1080987069898670224) (lf 9371999954911015813216) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9372026984762366017710) (lf 7969714098252183502870) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46732801187861) (lf 14228185172) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686383) (lf 9371981911925203976236) (lf 16174686383) (lf 16174686383)) (node (lf 123709622493337) (lf 8781325793804024987656) (lf 123709622493337) (lf 123709622493337)) (node (lf 2039929) (lf 8781442897289941483546) (lf 2039929) (lf 2039929))) (node (node (lf 119309428007049) (lf 8412535036313332006936) (lf 119309428007049) (lf 119309428007049)) (node (lf 12752142490) (lf 9371999930721760002100) (lf 12752142490) (lf 12752142490)) (node (lf 123709622460577) (lf 8191291192222633558024) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227927) (lf 1044943977549987910) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 1116978477548437532) (lf 1351717) (lf 1351717)) (node (lf 15906463885) (lf 123159530176596) (lf 15906463885) (lf 15906463885)) (node (lf 131407546245291) (lf 7674539170375017906196) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695883) (lf 11543830572) (lf 1695883) (lf 1695883)) (node (lf 11611234467) (lf 8486322023603420708908) (lf 11611234467) (lf 11611234467)) (node (lf 48933972369429) (lf 9372063014101892137072) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192074449) (lf 7305703369191469744150) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6641530511650192507012) (lf 981901273039798283) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 12080119860) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253801626) (lf 7453205256490795139080) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 69826438225983) (lf 936849888300892192) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214830107) (lf 126454038577176) (lf 2214830107) (lf 2214830107)) (node (lf 69823216672799) (lf 131953610063926) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007331) (lf 6124994649384040972300) (lf 15504007331) (lf 15504007331)) (lf 3227943))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 8855392004271011168284) (lf 15369281669) (lf 15369281669)) (node (lf 5436465223) (lf 136354475212896) (lf 5436465223) (lf 5436465223)) (node (lf 15906676909) (lf 6494019607249497178132) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 12080734260) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 123156845821996) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564352151) (lf 7305541231908302716936) (lf 14564352151) (lf 14564352151)) (node (lf 2023669) (lf 8781695096670051434518) (lf 2023669) (lf 2023669))) (node (node (lf 12282175639) (lf 1144046255204073483) (lf 12282175639) (lf 12282175639)) (node (lf 65424633159703) (lf 131953475846196) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690034719) (lf 7674593206973476683784) (lf 53332690034719) (lf 53332690034719)) (node (lf 3252619) (lf 7453277329477995986980) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 8634112137980363456536) (lf 2214846487) (lf 2214846487)) (node (lf 97322144410151951708749891) (lf 8855491097756464660534) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892455) (lf 7969687071156861091852) (lf 1892455) (lf 1892455)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 53328528777241) (lf 9371720694350722990108) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295801989) (lf 1144030862041055296) (lf 14295801989) (lf 14295801989)) (node (lf 8781695141208057757862) (lf 7453376395475658784780) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9887652990688889487364) (lf 810731504870522904) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416589991) (lf 9371972895929856196636) (lf 12416589991) (lf 12416589991)) (node (lf 62128917192783) (lf 9371999948313946046548) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735783) (lf 6051225692985136201750) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161191059) (lf 116557292929088) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 8412724198492798189612) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332377) (lf 5903633718300100444168) (lf 53332287332377) (lf 53332287332377)) (node (lf 8523800631) (lf 7231889373497756303386) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715631349911) (lf 9371720692151699734552) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416639129) (lf 8855446060660679245876) (lf 12416639129) (lf 12416639129)) (node (lf 53332690018385) (lf 936849886690279432) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293453) (lf 1071957878195994672) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837687255184) (lf 8486322014807327686684) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13893198019) (lf 1080989262411497536) (lf 13893198019) (lf 13893198019)) (node (lf 16175145189) (lf 7453160227091591118868) (lf 16175145189) (lf 16175145189))) (node (node (lf 385031) (lf 981870486713761803) (lf 385031) (lf 385031)) (node (lf 828759099600830600) (lf 8412526040109193527340) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6107586627) (lf 9371981942711529554020) (lf 6107586627) (lf 6107586627)) (node (lf 9372022478413690945710) (lf 6125057705276382412822) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516071190675) (lf 15301927012) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686353) (lf 9150666019036560490540) (lf 16174686353) (lf 16174686353)) (node (lf 52232909905995) (lf 6493947543058389352456) (lf 52232909905995) (lf 52232909905995)) (node (lf 206716307046488) (lf 7674755346455666966554) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10404368996933625331722) (lf 954846689523925016) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 532525) (lf 12214337590) (lf 532525) (lf 532525)) (node (lf 1013431976446263456) (lf 8781695088973470040072) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490073) (lf 1071971072872398928) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773132750418740527108) (lf 123155772080156) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14832771213) (lf 131955623329876) (lf 14832771213) (lf 14832771213)) (node (lf 1071986469458690218) (lf 6125039689778361270292) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433759) (lf 981879282806915079) (lf 1433759) (lf 1433759)) (node (lf 15772016811) (lf 11543248940) (lf 15772016811) (lf 15772016811)) (node (lf 1531270608053633044) (lf 134704671424600) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1085498367919587536) (lf 8781442895090918227990) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7822230220957683957892) (lf 1080980466318344203) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557072917) (lf 1026919677798383668) (lf 3557072917) (lf 3557072917)) (node (lf 14832853205) (lf 6272631650169745866760) (lf 14832853205) (lf 14832853205)) (node (lf 1720444884026638398) (lf 1071957877122252832) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 88521223397525) (lf 139648178307096) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325167) (lf 8486457137089800208438) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 7453160222693544607756) (lf 1876069) (lf 1876069)) (lf 3195179))) (node (node (node (lf 9731907717) (lf 3449251) (lf 9731907717) (lf 9731907717)) (node (lf 125906229436549) (lf 8412697168098940895260) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989323) (lf 139653278580836) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574827) (lf 8781415872393642328084) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805715085) (lf 1008905279020367883) (lf 10805715085) (lf 10805715085)) (node (lf 1062944631225090188) (lf 131952938975276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16577667271) (lf 8190984947447971807240) (lf 16577667271) (lf 16577667271)) (node (lf 2023651) (lf 6272631660065350516762) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 85772107743256) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 8265096207105371308084) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321435) (lf 6494019600652427411464) (lf 15101321435) (lf 15101321435)) (node (lf 3326211) (lf 8781695104366632828964) (lf 3326211) (lf 3326211))) (node (node (lf 10805829787) (lf 9150638986443679940632) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 14227767360) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365607) (lf 7305631306099873546252) (lf 61029808365607) (lf 61029808365607)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 286725) (lf 286725)) (node (lf 12819095707) (lf 6641602571436743295004) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 15704342592) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643271) (lf 7453232280287582666764) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 106507) (lf 3219847) (lf 106507) (lf 106507)) (node (lf 10847144912192639614982) (lf 9371927859933582409756) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027448519) (lf 131957099724906) (lf 14027448519) (lf 14027448519)) (node (lf 61030076833871) (lf 7969786154746709934100) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14027071633) (lf 1080962874132037639) (lf 14027071633) (lf 14027071633)) (node (lf 4228259887) (lf 8412670155297269645356) (lf 4228259887) (lf 4228259887)) (node (lf 14161600663) (lf 6124985639985762959368) (lf 14161600663) (lf 14161600663)) (node (lf 1728691) (lf 8781388854094412939290) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233367) (lf 9371648634557661675544) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642742935) (lf 9150539922645040398388) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114603743) (lf 7969759126551875895304) (lf 17114603743) (lf 17114603743)) (node (lf 3383707) (lf 972878685722574886) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3342681) (lf 1335435) (lf 1335435)) (node (lf 87046200935750735069642768) (lf 8043591149838238384156) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1468216364241534982) (lf 1080983764853276736) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 62129454243941) (lf 8560262104693537964044) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10537279629) (lf 954846693215076376) (lf 10537279629) (lf 10537279629)) (node (lf 15637733513) (lf 9150638988642703196188) (lf 15637733513) (lf 15637733513)) (node (lf 15101206735) (lf 9371981937213971415130) (lf 15101206735) (lf 15101206735)) (node (lf 140203773485287) (lf 7674539171474529533974) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161240211) (lf 125353654517824) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622125) (lf 8634103141776224976940) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101272277) (lf 828744803935240200) (lf 15101272277) (lf 15101272277)) (node (lf 16712130743) (lf 8781415875692177211418) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715631349909) (lf 8043591147639215128600) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622809) (lf 8855464075059188760628) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401457315872) (lf 7453376393276635529224) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293455) (lf 8781587024572645507120) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 4630814725) (lf 4630814725)) (node (lf 11476967587) (lf 954848888547180572) (lf 11476967587) (lf 11476967587)) (node (lf 15772377291) (lf 1144040757645852736) (lf 15772377291) (lf 15772377291)) (node (lf 61030076801067) (lf 6051225691885624573972) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187979) (lf 810742494416699399) (lf 1187979) (lf 1187979)) (node (lf 1044936280432214152) (lf 9371756731943835041836) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14295916691) (lf 9371999958209550696550) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 7674593214670058078230) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339658901) (lf 15436177510) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691405331) (lf 7822239241346715402292) (lf 3691405331) (lf 3691405331)) (node (lf 1558295504352788506) (lf 7969687068957837836296) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1121531563521802424) (lf 8560289133987883630618) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14698127515) (lf 1053925882802470936) (lf 14698127515) (lf 14698127515)) (node (lf 1564735) (lf 1053942375476887606) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 6493920523659648335884) (lf 7181492323) (lf 7181492323)) (node (lf 3293467) (lf 1071978769453793374) (lf 3293467) (lf 3293467)))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 125905692565667) (lf 136349911810076) (lf 125905692565667) (lf 125905692565667)) (node (lf 990906280788394124) (lf 128657491050586) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 15906726117) (lf 7674566191972782178324) (lf 15906726117) (lf 15906726117))) (node (node (lf 1140957193) (lf 1035922481624170540) (lf 1140957193) (lf 1140957193)) (node (lf 3288703019) (lf 1035922479140831276) (lf 3288703019) (lf 3288703019)) (node (lf 121510330671253) (lf 5534653800828964536328) (lf 121510330671253) (lf 121510330671253)) (node (lf 974947) (lf 7453367393773962166294) (lf 974947) (lf 974947))) (node (node (lf 30238650327059) (lf 1117012563684425818) (lf 30238650327059) (lf 30238650327059)) (node (lf 1098979476296319140) (lf 1144013269854847028) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101304989) (lf 7969732104954111623176) (lf 15101304989) (lf 15101304989)) (node (lf 140204243140798) (lf 7969885240535582031904) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 121506840682637) (lf 8634058094784834912280) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356162593) (lf 8486484158687564480566) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 6125012663782550487052) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178801)))) (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 14966841503) (lf 7822194192156302082076) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021381) (lf 981901273039798336) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143526599) (lf 8781415867995595816972) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 3408255) (lf 1155211) (lf 1155211)) (node (lf 15503515811) (lf 8855446047466539712540) (lf 15503515811) (lf 15503515811)) (node (lf 14966972619) (lf 139654620758136) (lf 14966972619) (lf 14966972619)) (node (lf 110620845065368920025317422) (lf 7969903248337021779988) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 1144013269854748683) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 9371900847131911159852) (lf 7449468967) (lf 7449468967)) (node (lf 999917878626533526) (lf 7305577260705321746440) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2007253) (lf 7305658335394219212826) (lf 2007253) (lf 2007253))) (node (node (lf 48930482233353) (lf 7822194189957278826520) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651925142) (lf 8486484157588052852788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587355) (lf 7305703361494888349704) (lf 17114587355) (lf 17114587355)) (node (lf 3260681) (lf 7969786166841337839658) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3473755) (lf 1597603) (lf 1597603)) (node (lf 88521223381137) (lf 8633886960198017777692) (lf 88521223381137) (lf 88521223381137)) (node (lf 15503777987) (lf 1035951066443415616) (lf 15503777987) (lf 15503777987)) (node (lf 13282196226605860044900) (lf 5682272796012252938260) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11610988677) (lf 85770967187484) (lf 11610988677) (lf 11610988677)) (node (lf 12416491657) (lf 9372062967922403770396) (lf 12416491657) (lf 12416491657)) (node (lf 15101206673) (lf 8855464099248444571744) (lf 15101206673) (lf 15101206673)) (node (lf 140203773485231) (lf 6125039690877872898070) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190542357) (lf 136348502523968) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914795126800) (lf 8634112148975479734316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101272217) (lf 7674521149379438624776) (lf 15101272217) (lf 15101272217)) (node (lf 2023655) (lf 7674638252865355120666) (lf 2023655) (lf 2023655))) (node (node (lf 101715631349897) (lf 8855247886883911794712) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819194011) (lf 9371981916323250487348) (lf 12819194011) (lf 12819194011)) (node (lf 123710025179297) (lf 7969903241739952013320) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277077) (lf 972881985465417790) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3359083) (lf 13221568645) (lf 13221568645)) (node (lf 12013887651) (lf 1035913683047809052) (lf 12013887651) (lf 12013887651)) (node (lf 14027415693) (lf 1117024657037197376) (lf 14027415693) (lf 14027415693)) (node (lf 1630363545428901930) (lf 7231817312605183361044) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695889) (lf 819749699241558060) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616842) (lf 8043600165833586163756) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14698569923) (lf 9150666053121420951658) (lf 14698569923) (lf 14698569923)) (node (lf 132507192107241) (lf 7674611229068567592982) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108525670533) (lf 16644104312) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 8633895980591412068404) (lf 12148170899) (lf 12148170899)) (node (lf 120410684874907) (lf 828750301493461000) (lf 120410684874907) (lf 120410684874907)) (node (lf 1941725) (lf 7969786161343779700768) (lf 1941725) (lf 1941725))) (node (node (lf 1286173) (lf 116558433779736) (lf 1286173) (lf 1286173)) (node (lf 69823350956079) (lf 125356540198966) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789603) (lf 7969660049559096819724) (lf 15369789603) (lf 15369789603)) (node (lf 3227941) (lf 8191327254005001420868) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 15369347237) (lf 8412670146501176623132) (lf 15369347237) (lf 15369347237)) (node (lf 1062970472298741900) (lf 126458870415456) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1974509) (lf 6494001592850987663380) (lf 1974509) (lf 1974509))) (node (node (lf 2214731785) (lf 98965106720820) (lf 2214731785) (lf 2214731785)) (node (lf 3288703013) (lf 1144008871808335916) (lf 3288703013) (lf 3288703013)) (node (lf 9003002018649834291348) (lf 6124949611188743929864) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 811059) (lf 7969903249436533407766) (lf 811059) (lf 811059))) (node (node (lf 100615582834835) (lf 1117019160754192486) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098979476296204436) (lf 125356405981236) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1826911) (lf 828753600028393480) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 8560262115688654241824) (lf 3187075) (lf 3187075))) (node (node (lf 990878240020267148) (lf 9371954879332323426328) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033730115) (lf 8634103147273783115830) (lf 5033730115) (lf 5033730115)) (node (lf 9003056068993060733092) (lf 7305604284502109274124) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 35736342749209) (lf 8633850931400998748188) (lf 35736342749209) (lf 35736342749209)) (node (lf 15369543875) (lf 1053958868151468096) (lf 15369543875) (lf 15369543875)) (node (lf 131407143297191) (lf 972878683977744396) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 1105931) (lf 1155085) (lf 1155085)) (node (lf 11879637157) (lf 8634103132980131954716) (lf 11879637157) (lf 11879637157)) (node (lf 16040845519) (lf 9150621005030519259220) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735787) (lf 8781623037976501747732) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10134659219) (lf 524299) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 8855419034664868462636) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568218308758) (lf 8191020976244990836744) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 8121147495) (lf 8560036932408750424090) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520954929301) (lf 8633850929201975492632) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639157) (lf 9371927873127721943092) (lf 12416639157) (lf 12416639157)) (node (lf 17114587295) (lf 8781442887394336833544) (lf 17114587295) (lf 17114587295)) (node (lf 3195149) (lf 7969930282029413957674) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 1008894837821505688) (lf 819740898383806492) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 58829979639883) (lf 1144037459110920256) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803303) (lf 6493929535256949604372) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 253969) (lf 954848888546885639) (lf 253969) (lf 253969)) (node (lf 15637881009) (lf 7822230229749414133804) (lf 15637881009) (lf 15637881009)) (node (lf 1728595) (lf 8634112179761805312100) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 8191075027137100775446) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83417800140907063963435012) (lf 14228217940) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686289) (lf 8855491092258906521644) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930329) (lf 6051225685288554807304) (lf 136904298930329) (lf 136904298930329)) (node (lf 1693419988264484952) (lf 8781532969282489057306) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6789122479188201341064) (lf 8633895965198249279512) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12752076954) (lf 9150666023434607001652) (lf 12752076954) (lf 12752076954)) (node (lf 1013431976714764496) (lf 8560226073697495678984) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277079) (lf 1044946176573243466) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3506539) (lf 11074183301) (lf 11074183301)) (node (lf 55528357404707) (lf 1144000075715313692) (lf 55528357404707) (lf 55528357404707)) (node (lf 14832771269) (lf 125358553464916) (lf 14832771269) (lf 14832771269)) (node (lf 131407411962027) (lf 7969687075554907602964) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302663) (lf 11543863340) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 8633895976193365557292) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933972254741) (lf 1103466580496564236) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074417) (lf 7453277321781414592534) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7822122132367603810436) (lf 1008922871206674443) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466531) (lf 954862082686713908) (lf 1466531) (lf 1466531)) (node (lf 990912328639266970) (lf 7969714090555602108424) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1720444884563640414) (lf 972878685319921696) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 15944730714125) (lf 128653061865496) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292335) (lf 136351656640566) (lf 12819292335) (lf 12819292335)) (node (lf 15772442819) (lf 6272568601973985820684) (lf 15772442819) (lf 15772442819)) (lf 3309863))) (node (node (node (lf 1188959098322862084) (lf 3375481) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 99517413499013) (lf 9150539909450900865052) (lf 99517413499013) (lf 99517413499013)) (node (lf 6376005711) (lf 126459138850916) (lf 6376005711) (lf 6376005711)) (node (lf 1941677) (lf 7305676346494193844244) (lf 1941677) (lf 1941677))) (node (node (lf 5436088337) (lf 954862082686615563) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 125355869110316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14967054535) (lf 7453115184498247565320) (lf 14967054535) (lf 14967054535)) (node (lf 2007267) (lf 7305631313796454940698) (lf 2007267) (lf 2007267))) (node (node (lf 12282159251) (lf 1144050653250650123) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578662) (lf 136351522422836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701903) (lf 7969741112153366380552) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260675) (lf 972878685588357156) (lf 3260675) (lf 3260675))) (node (node (lf 2080595991) (lf 8855473066865280729112) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 9150639002936354357302) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 8191048000041778364428) (lf 61029942616135) (lf 61029942616135)) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 53328528777233) (lf 6715425576528734748700) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369543813) (lf 1008926169741606976) (lf 15369543813) (lf 15369543813)) (node (lf 9076843046387410583718) (lf 8781541968785162420236) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9887652997286160605194) (lf 810731505138958360) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879637129) (lf 8855473069064303984668) (lf 11879637129) (lf 11879637129)) (node (lf 62128917192721) (lf 9372026969911710318676) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058063) (lf 6125012669280108625942) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403111059) (lf 116553870213131) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 8634085127377715462188) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 6051207670890045292552) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798647) (lf 7453250302382673575962) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307817394327) (lf 6715425574329711493144) (lf 119307817394327) (lf 119307817394327)) (node (lf 16711622839) (lf 9150593965840568942644) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018337) (lf 972878683709308936) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162383) (lf 7674728336952530599984) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 2617548835) (lf 8633895967397272535068) (lf 2617548835) (lf 2617548835)) (node (lf 14698537163) (lf 1117018059967332416) (lf 14698537163) (lf 14698537163)) (node (lf 16712016101) (lf 7674521155976508391444) (lf 16712016101) (lf 16712016101))) (node (node (lf 385055) (lf 1008892084880637963) (lf 385055) (lf 385055)) (node (lf 1044936280432230564) (lf 8486313016404165951532) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 6107586579) (lf 8855491123045232099428) (lf 6107586579) (lf 6107586579)) (node (lf 1974385) (lf 7453223278585886048278) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 15301959780) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080961229026328720) (lf 9372026947921477763116) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232909840411) (lf 7231817306008113594376) (lf 52232909840411) (lf 52232909840411)) (node (lf 136905775456473) (lf 7969903251635556663322) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404368998033136959498) (lf 981868287690801176) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 532509) (lf 954863182198341686) (lf 532509) (lf 532509)) (node (lf 1013430876934635680) (lf 5534689831825006821388) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162395) (lf 999917876880851032) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (node (lf 10773348923200854310916) (lf 125354795368476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906513037) (lf 136353669906516) (lf 15906513037) (lf 15906513037)) (node (lf 1071986469458493610) (lf 6493974571253223391252) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695903) (lf 981879285827190828) (lf 1695903) (lf 1695903)) (node (lf 15771984035) (lf 954857684640202796) (lf 15771984035) (lf 15771984035)) (node (lf 1531272257522401300) (lf 134705745166440) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1085498367919587504) (lf 936849887629803542) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7822230220957885309060) (lf 1117009264881107028) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1387137825643986964) (lf 1035926877187342388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1810651) (lf 6493992579054663139336) (lf 1810651) (lf 1810651)) (node (lf 140204310388927) (lf 8191210140623480274976) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88521223397517) (lf 8043735262827291246616) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325151) (lf 8634031089679745056822) (lf 17114325151) (lf 17114325151)) (node (lf 55531981545509) (lf 7674521151578461880332) (lf 55531981545509) (lf 55531981545509)) (lf 3244331))) (node (node (node (lf 10268778629) (lf 3473785) (lf 10268778629) (lf 10268778629)) (node (lf 8412526040113556504708) (lf 8486484144393913319452) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731147) (lf 128658296356966) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929871) (lf 828759098391920660) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456909) (lf 1026919677798285323) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693858444) (lf 136350985551916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564253847) (lf 8781280757807751200776) (lf 14564253847) (lf 14564253847)) (node (lf 2023635) (lf 6493992588950267789338) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768341) (lf 8043483061248158040088) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091735) (lf 8412670159695316156468) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195727) (lf 7231889363602151653384) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 7305676356389798494246) (lf 3350935) (lf 3350935))) (node (node (lf 10805829783) (lf 9371999915328597213208) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 14630469696) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 7453205258689818394636) (lf 61029808136231) (lf 61029808136231)) (lf 3195205))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 14966579355) (lf 6715389547731715719196) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 16107044928) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726957799) (lf 7674593209172499939340) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 221195) (lf 3416479) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 8412724189696705167388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 139653681234026) (lf 14966989007) (lf 14966989007)) (node (lf 61030076833839) (lf 8781442893991406600212) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14027202705) (lf 1080962874132037643) (lf 14027202705) (lf 14027202705)) (node (lf 7449485359) (lf 8634031084182186917932) (lf 7449485359) (lf 7449485359)) (node (lf 16577716423) (lf 6272559592575707807752) (lf 16577716423) (lf 16577716423)) (node (lf 1108019663920054450) (lf 6272640667264605274138) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 48929945346057) (lf 6641602569237720039448) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322647) (lf 9371900851529957670964) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321375) (lf 8191120055436793167880) (lf 15101321375) (lf 15101321375)) (node (lf 3178761) (lf 1044936279760633894) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 88521357631641) (lf 8264952078723155656732) (lf 88521357631641) (lf 88521357631641)) (node (lf 12027736546106338197510) (lf 1117012562409111616) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755045) (lf 8781623033578455236620) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11611021453) (lf 810733703893778460) (lf 11611021453) (lf 11611021453)) (node (lf 12416589989) (lf 9371999917527620468764) (lf 12416589989) (lf 12416589989)) (node (lf 16174948559) (lf 8855491117547673960538) (lf 16174948559) (lf 16174948559)) (node (lf 131407411994831) (lf 7969687076654419230742) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7748434236364146507923) (lf 126453166161984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446959) (lf 8855464070661142249516) (lf 62126769446959) (lf 62126769446959)) (node (lf 16711885013) (lf 7231799291609604079624) (lf 16711885013) (lf 16711885013)) (node (lf 17114783975) (lf 7231916395095520575514) (lf 17114783975) (lf 17114783975))) (node (node (lf 119307817394325) (lf 8264952076524132401176) (lf 119307817394325) (lf 119307817394325)) (node (lf 1116994424628740248) (lf 9150611980239078457396) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1585320401457250336) (lf 7969885227341442498568) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326223) (lf 8781623053369664536624) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3506533) (lf 9463472261) (lf 9463472261)) (node (lf 12013838499) (lf 981870486714056732) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478159274122) (lf 1080992560946430016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076604459) (lf 6125012668180596998164) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 810742499986800684) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 819749694476828716) (lf 1400875) (lf 1400875)) (node (lf 1794259) (lf 9150666050922397696102) (lf 1794259) (lf 1794259)) (node (lf 1657386792662138960) (lf 7969741119849947774998) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 117108525703317) (lf 15704580202) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282405043) (lf 8043600170231632674868) (lf 12282405043) (lf 12282405043)) (node (lf 122610379350227) (lf 8781343808202534502408) (lf 122610379350227) (lf 122610379350227)) (node (lf 9187586568371679461560) (lf 8781695098869074690074) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14698143899) (lf 1080947480969347096) (lf 14698143899) (lf 14698143899)) (node (lf 35738356211759) (lf 1080963973643763766) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504023779) (lf 7305577262904345001996) (lf 15504023779) (lf 15504023779)) (node (lf 3326235) (lf 1071984267011932264) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 125906229436579) (lf 139648446742556) (lf 125906229436579) (lf 125906229436579)) (node (lf 1062963874826322060) (lf 131956025983066) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1941739) (lf 7969714097152671875092) (lf 1941739) (lf 1941739))) (node (node (lf 2214731789) (lf 1053936880133685292) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131661) (lf 1053936877918748716) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406084) (lf 5682227753418909384712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974931) (lf 8781532967083465801750) (lf 974931) (lf 974931))) (node (node (lf 84022336846697872777953286) (lf 1144034160575987723) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098979476296319124) (lf 116560312827956) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810645) (lf 8191093033839028895752) (lf 1810645) (lf 1810645)) (node (lf 140203706269886) (lf 7969903254934091546656) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 720662262378037388) (lf 8486511163792654336024) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187619047604256) (lf 8855419040162426601526) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1603338648727093284) (lf 6272586616372495335436) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3211569)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 8264916049926136627228) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459212463387459588) (lf 1008922871206674496) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407143526567) (lf 7674638245168773726220) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269899) (lf 3441023) (lf 1269899) (lf 1269899)) (node (lf 12282355879) (lf 9150593952646429409308) (lf 12282355879) (lf 12282355879)) (node (lf 16040714443) (lf 8855446078252865290324) (lf 16040714443) (lf 16040714443)) (node (lf 110621361578709332567638062) (lf 8781559987581718446100) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1812111379) (lf 12214919222) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 8265123224305089069100) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568621060246) (lf 7453151213295266594824) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2007221) (lf 7453232287984164061210) (lf 2007221) (lf 2007221))) (node (node (lf 10330573015638421454868) (lf 8043555118842196099096) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076626847213796245654) (lf 8634058110177997701172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967070879) (lf 7453277314084833198088) (lf 14967070879) (lf 14967070879)) (node (lf 3293449) (lf 972878685991010346) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863938201) (lf 8855247889082935050268) (lf 123705863938201) (lf 123705863938201)) (node (lf 15503843527) (lf 1053965465221333056) (lf 15503843527) (lf 15503843527)) (node (lf 132506789404901) (lf 6051207677487115059220) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11611119757) (lf 85771235622940) (lf 11611119757) (lf 11611119757)) (node (lf 15637880997) (lf 6715425585324827770924) (lf 15637880997) (lf 15637880997)) (node (lf 16174948497) (lf 9150612004428334268512) (lf 16174948497) (lf 16174948497)) (node (lf 140203773452495) (lf 828750302432985110) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46730922074117) (lf 136347495432203) (lf 46730922074117) (lf 46730922074117)) (node (lf 11879702701) (lf 8855473077860397006892) (lf 11879702701) (lf 11879702701)) (node (lf 16711884953) (lf 7969669054559328321544) (lf 16711884953) (lf 16711884953)) (node (lf 16577781943) (lf 8191147086930162090010) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307817394313) (lf 819738699360550936) (lf 119307817394313) (lf 119307817394313)) (node (lf 12013887643) (lf 8855491096656953032756) (lf 12013887643) (lf 12013887643)) (node (lf 123710025113761) (lf 8191264170624869285896) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162391) (lf 1071961177267748926) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3391851) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 1053928081825726492) (lf 15235113123) (lf 15235113123)) (node (lf 14832722117) (lf 1144046255204073536) (lf 14832722117) (lf 14832722117)) (node (lf 1630361895557480490) (lf 7305604288900155785236) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302667) (lf 819749699509993516) (lf 1302667) (lf 1302667)) (node (lf 10994736874783047434250) (lf 8264961094718503436332) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698569875) (lf 9372026982006338224234) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107217) (lf 7969759134248457289750) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117110136348821) (lf 16644137080) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499315) (lf 8855256909476329340980) (lf 1499315) (lf 1499315)) (node (lf 999920078253867210) (lf 7010483398720960593928) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 16376496348) (lf 855785095008075808) (lf 16376496348) (lf 16376496348))) (node (node (lf 18143888236565) (lf 123155503644696) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956063) (lf 126456051843126) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772475619) (lf 8781316788803793485836) (lf 15772475619) (lf 15772475619)) (node (lf 3309861) (lf 8560262136579375169606) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3473779) (lf 1122313) (lf 1122313)) (node (lf 12148056197) (lf 8486457122796149047324) (lf 12148056197) (lf 12148056197)) (node (lf 1695823) (lf 128657893703776) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 7453232284685629177876) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473609) (lf 98965375156276) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 116559775957036) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967054547) (lf 6272523563778688778248) (lf 14967054547) (lf 14967054547)) (node (lf 679987) (lf 8781559988681230073878) (lf 679987) (lf 679987))) (node (node (lf 10268893331) (lf 1117021358502264843) (lf 10268893331) (lf 10268893331)) (node (lf 1499191) (lf 126455917625396) (lf 1499191) (lf 1499191)) (node (lf 53332690034767) (lf 7305658325498614562824) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195139) (lf 8781695102167609573408) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489035404) (lf 8855464059666025971736) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033746499) (lf 8634112154473037873206) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 7453178237092054122508) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 53328528793625) (lf 8855211860285916020764) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377182403) (lf 1080980466318344256) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394310) (lf 1044936278015803404) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 80999653353768227677749252) (lf 702645114081869848) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416508069) (lf 8855464061865049227292) (lf 12416508069) (lf 12416508069)) (node (lf 8781650092566125297862) (lf 8855491114249139077204) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 8781695095570539806740) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403094675) (lf 1138752) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 9150566939844758159404) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 8781316786604770230280) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 8781397861293667696666) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094462613) (lf 8855211858086892765208) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 8412724202890844700724) (lf 101717107974297) (lf 101717107974297)) (node (lf 9371954918371161129118) (lf 891813890416492552) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244301) (lf 8781623050071129653290) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 1008894837821505680) (lf 100066027552796) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12175256455500754599946) (lf 1035953265466703936) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175145191) (lf 828744804740546580) (lf 16175145191) (lf 16175145191))) (node (node (lf 385035) (lf 954848888546885643) (lf 385035) (lf 385035)) (node (lf 15637815433) (lf 8043591158634331406380) (lf 15637815433) (lf 15637815433)) (node (lf 6107603027) (lf 8855473108646722584676) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762365821102) (lf 8560009908611962896406) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 83418980732527781374738436) (lf 14630838362) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686381) (lf 9150638997438796218412) (lf 16174686381) (lf 16174686381)) (node (lf 1117015867454554264) (lf 6125012661583527231496) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 206716307161192) (lf 8560181047596826542106) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1269787) (lf 9150404799263056248856) (lf 1269787) (lf 1269787)) (node (lf 11946770586) (lf 9372026952319524274228) (lf 11946770586) (lf 11946770586)) (node (lf 1013431976714764448) (lf 8781587002582412951560) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293463) (lf 999913478834339920) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 116558702215196) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906513093) (lf 126458065109076) (lf 15906513093) (lf 15906513093)) (node (lf 131407411765419) (lf 8781343814799604269076) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433735) (lf 954857684640038919) (lf 1433735) (lf 1433735)) (node (lf 15772000427) (lf 8855256905078282829868) (lf 15772000427) (lf 15772000427)) (node (lf 1531272257522516036) (lf 1103500667102363686) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 132507057856721) (lf 7674638250666331865110) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7822230220957885309074) (lf 1026937269984591883) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466515) (lf 981883680853590068) (lf 1466515) (lf 1466515)) (node (lf 999919527894007962) (lf 8191075019440519381000) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1720444884563640382) (lf 999900283084193824) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1946378261) (lf 131951596797976) (lf 1946378261) (lf 1946378261)) (node (lf 12819292319) (lf 139650191573046) (lf 12819292319) (lf 12819292319)) (node (lf 15772442787) (lf 6493929530858903093260) (lf 15772442787) (lf 15772442787)) (lf 3326247))) (node (node (node (lf 1188963496369373188) (lf 3408249) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 125906229502117) (lf 9371900838335818137628) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449747535) (lf 131956697071716) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 7674611227969055965204) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 954862086377865268) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907620) (lf 126455380754476) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16577716441) (lf 7674476113383164837896) (lf 16577716441) (lf 16577716441)) (node (lf 2007251) (lf 8781370839695903424538) (lf 2007251) (lf 2007251))) (node (node (lf 12282224791) (lf 6346382606463792283672) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578646) (lf 139650057355316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451407) (lf 8191102041038283653128) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293443) (lf 1071957877390688292) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 9150620972045170425880) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 9371999931821271629878) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 8559982881516640485388) (lf 61029942616103) (lf 61029942616103)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 53330676293661) (lf 810733699129049116) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 1026940568519524416) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266164902) (lf 7674755338759085572108) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887652997285959254020) (lf 83571943931928) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15637815463) (lf 9150620974244193681436) (lf 15637815463) (lf 15637815463)) (node (lf 1513262256791076880) (lf 8634112174264247173210) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 132507192058031) (lf 6272586621870053474326) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 119852807749639) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 8855446056262632734764) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 6124994647185017716744) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114800375) (lf 7674611231267590848538) (lf 17114800375) (lf 17114800375))) (node (node (lf 119307280507017) (lf 810731500105793560) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622745) (lf 9371954894725486215220) (lf 12416622745) (lf 12416622745)) (node (lf 53332689952801) (lf 1044936277747367944) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211535) (lf 7674755358550294872112) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 4630618117) (lf 4630618117)) (node (lf 2885984291) (lf 8855256896282189807644) (lf 2885984291) (lf 2885984291)) (node (lf 15772278987) (lf 1144039658134208576) (lf 15772278987) (lf 15772278987)) (node (lf 16712081641) (lf 7969669061156398088212) (lf 16712081641) (lf 16712081641))) (node (node (lf 647199) (lf 1053928081825431563) (lf 647199) (lf 647199)) (node (lf 1044931881714614408) (lf 8633886968994110799916) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1745107) (lf 9371999957110039068772) (lf 1745107) (lf 1745107)) (node (lf 62129856913489) (lf 7969732112650693017622) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108525670547) (lf 15435874311) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 9372062976718496792620) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275530) (lf 7305604282303086018568) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 136904835801273) (lf 8781559990880253329434) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671595675) (lf 1008889885857677336) (lf 10671595675) (lf 10671595675)) (node (lf 434221) (lf 981884780365217846) (lf 434221) (lf 434221)) (node (lf 1859683) (lf 5682263784414951669772) (lf 1859683) (lf 1859683)) (node (lf 3195163) (lf 1044953873154637912) (lf 3195163) (lf 3195163)))) (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (node (lf 11611185315) (lf 126454307012636) (lf 11611185315) (lf 11611185315)) (node (lf 14832672909) (lf 139652204838996) (lf 14832672909) (lf 14832672909)) (node (lf 1062978719843958954) (lf 828750302298767380) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695919) (lf 981879282806915083) (lf 1695919) (lf 1695919)) (node (lf 8633859947400709554314) (lf 981879282807078956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307530389) (lf 1103500669518282826) (lf 119311307530389) (lf 119311307530389)) (node (lf 1085498367919390896) (lf 972878684648833046) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1237015) (lf 1144030862041055243) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 1053941275965259828) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832853149) (lf 7305649318299359805448) (lf 14832853149) (lf 14832853149)) (node (lf 140203773386943) (lf 7674728328156437577760) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 86322065875085) (lf 8486457120597125791768) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551833759) (lf 8855392018564662329398) (lf 140200551833759) (lf 140200551833759)) (node (lf 57731139018789) (lf 7969669056758351577100) (lf 57731139018789) (lf 57731139018789)) (lf 3260715))) (node (node (node (lf 10268844169) (lf 3506553) (lf 10268844169) (lf 10268844169)) (node (lf 1368103) (lf 8634058096983858167836) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 131956831289446) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929839) (lf 7305703368091958116372) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10805715081) (lf 1035926879670681652) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 139649520484396) (lf 1433647) (lf 1433647)) (node (lf 16577667223) (lf 5534689829625983565832) (lf 16577667223) (lf 16577667223)) (node (lf 2023603) (lf 7453223280784909303834) (lf 2023603) (lf 2023603))) (node (node (lf 13745439023113) (lf 8486204919017992585240) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505339063) (lf 8486457135990288580660) (lf 135802505339063) (lf 135802505339063)) (node (lf 140202833862875) (lf 7305676339897124077576) (lf 140202833862875) (lf 140202833862875)) (node (lf 3482023) (lf 7453250308979743342630) (lf 3482023) (lf 3482023))) (node (node (lf 12819112095) (lf 9150666008041444212760) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 15033172032) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 7453223273088327909388) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162439))))) (node (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 12819095703) (lf 774704902110019612) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 16643981376) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 6494019602851450667020) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 352267) (lf 3359103) (lf 352267) (lf 352267)) (node (lf 11745419427) (lf 8486511165991677591580) (lf 11745419427) (lf 11745419427)) (node (lf 16040730831) (lf 136355548954736) (lf 16040730831) (lf 16040730831)) (node (lf 69826438324303) (lf 1044936278552674324) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7674638256168252833928) (lf 1116991671687872523) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 8855392013067104190508) (lf 3154468903) (lf 3154468903)) (node (lf 14966907031) (lf 6493920521460625080328) (lf 14966907031) (lf 14966907031)) (node (lf 2040053) (lf 6494001596149522546714) (lf 2040053) (lf 2040053))) (node (node (lf 18143619751945) (lf 774702703086764056) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 8265123228703135580212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202833862863) (lf 8781415865796572561416) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211529) (lf 8560262118987189125158) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 123705863954589) (lf 8412526031313100505116) (lf 123705863954589) (lf 123705863954589)) (node (lf 1468229558850871302) (lf 1144034160575987776) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 66528037642343) (lf 8781650055176219508748) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293049477) (lf 810733698323546123) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879620745) (lf 9150666010240467468316) (lf 11879620745) (lf 11879620745)) (node (lf 132506252353743) (lf 9371999951612480929882) (lf 132506252353743) (lf 132506252353743)) (node (lf 131407411994799) (lf 8559982887014198624278) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1220629) (lf 128652189450304) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 9150611975841031946284) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564368537) (lf 7305586267904576503816) (lf 14564368537) (lf 14564368537)) (node (lf 2089207) (lf 7305703371390492999706) (lf 2089207) (lf 2089207))) (node (node (lf 119307280490633) (lf 8486313005409049673752) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819259563) (lf 9371972909123995729972) (lf 12819259563) (lf 12819259563)) (node (lf 1585320401054597152) (lf 8781541966586139164680) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195157) (lf 8781695110963702595632) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 1008892084880932892) (lf 15235063971) (lf 15235063971)) (node (lf 14027415749) (lf 1117021358502264896) (lf 14027415749) (lf 14027415749)) (node (lf 1630363545429098570) (lf 6272586620770541846548) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302673) (lf 810742494416699403) (lf 1302673) (lf 1302673)) (node (lf 10994466657705893576714) (lf 100067101294636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1728707) (lf 9372026979807314968678) (lf 1728707) (lf 1728707)) (node (lf 1657386792662138928) (lf 8781397859094644441110) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 99516071190661) (lf 16107233392) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482931) (lf 8264961099116549947444) (lf 1482931) (lf 1482931)) (node (lf 122610379350219) (lf 6125039683181291503624) (lf 122610379350219) (lf 122610379350219)) (node (lf 2007277) (lf 828753601639006240) (lf 2007277) (lf 2007277))) (node (node (lf 14698111123) (lf 1116976278525181976) (lf 14698111123) (lf 14698111123)) (node (lf 35738356211743) (lf 1144014369366474806) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772459235) (lf 7453151215494289850380) (lf 15772459235) (lf 15772459235)) (node (lf 3244321) (lf 8781695118660283990078) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 12148121765) (lf 8043735265026314502172) (lf 12148121765) (lf 12148121765)) (node (lf 1062970472298791052) (lf 139652607492186) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 15906726061) (lf 8191075026037589147668) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473613) (lf 1116987274648551468) (lf 3288473613) (lf 3288473613)) (node (lf 3020251173) (lf 1080958476085624876) (lf 3020251173) (lf 3020251173)) (node (lf 9003002018649834406036) (lf 5903588682303826657288) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974899) (lf 7969885235038023893014) (lf 974899) (lf 974899))) (node (node (lf 10256524826167014998022) (lf 1053965465221333003) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9002839869819446395028) (lf 119858847760436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832803997) (lf 6272640657369000624136) (lf 14832803997) (lf 14832803997)) (node (lf 1148553160883421374) (lf 7969930276531855818784) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 990879889489084564) (lf 8634085116382599184408) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1597507) (lf 9371927874227233570870) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 6493947545257412608012) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391797)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 8412490002516081475612) (lf 1318945) (lf 1318945)) (node (lf 1459221259480481796) (lf 1026937269984591936) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 127008828350631) (lf 7969786150348663422988) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 3473791) (lf 1400971) (lf 1400971)) (node (lf 15503646887) (lf 9371954881531346681884) (lf 15503646887) (lf 15503646887)) (node (lf 14966972615) (lf 8634112170965712289876) (lf 14966972615) (lf 14966972615)) (node (lf 110621361574202983892762670) (lf 8191291198819703324692) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1812127763) (lf 524295) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 8412697176895033917484) (lf 11879702695) (lf 11879702695)) (node (lf 1108004269683425430) (lf 7674512142180183867400) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2023543) (lf 7674593216869081333786) (lf 2023543) (lf 2023543))) (node (node (lf 10330573015638421454856) (lf 8264916047727113371672) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653869361651826838) (lf 8855419039062914973748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202699612367) (lf 7674638242969750470664) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326217) (lf 1044936280029069354) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3211615) (lf 1089541) (lf 1089541)) (node (lf 123705863938193) (lf 9150395794262824747036) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035941177349128326) (lf 1080987063388209216) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835916005) (lf 6124994653782087483412) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 6346382602072256233604) (lf 10470088732) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15637717129) (lf 810742495222071340) (lf 15637717129) (lf 15637717129)) (node (lf 132506252353681) (lf 9150639026026098540640) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762366017742) (lf 7305631311597431685142) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46732801155093) (lf 136348770959424) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 9150620983040286703660) (lf 132503030849709) (lf 132503030849709)) (node (lf 136904298930389) (lf 8191029983444245594120) (lf 136904298930389) (lf 136904298930389)) (node (lf 2023607) (lf 8560081968405024210970) (lf 2023607) (lf 2023607))) (node (node (lf 119309428072601) (lf 100065759117336) (lf 119309428072601) (lf 119309428072601)) (node (lf 12752142506) (lf 9150639001836842729524) (lf 12752142506) (lf 12752142506)) (node (lf 123709890961617) (lf 8781559980984648679432) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211543) (lf 972886383511928902) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3441003) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 1080949679992602652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14832722061) (lf 1144050653250650176) (lf 14832722061) (lf 14832722061)) (node (lf 13355938164155175485482) (lf 7453178241490100633620) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433739) (lf 94567328645164) (lf 1433739) (lf 1433739)) (node (lf 11745468587) (lf 8412535047308448284716) (lf 11745468587) (lf 11745468587)) (node (lf 1744981) (lf 9372063010803357253738) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 8781415873493153955862) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136283269) (lf 17046757502) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388643) (lf 9371765743541136310324) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867162) (lf 7305631303900850290696) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2089087) (lf 891813892027105312) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236557) (lf 125354526933016) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216672815) (lf 128655075131446) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007363) (lf 5682272791614206427148) (lf 15504007363) (lf 15504007363)) (node (lf 3162407) (lf 8781695132953935151192) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 3539315) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369412773) (lf 8634031075386093895708) (lf 15369412773) (lf 15369412773)) (node (lf 5436465227) (lf 131956428636256) (lf 5436465227) (lf 5436465227)) (node (lf 1941733) (lf 7969741118750436147220) (lf 1941733) (lf 1941733))) (node (node (lf 5435957257) (lf 12080701492) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 119858310889516) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564352199) (lf 6493884492663606050824) (lf 14564352199) (lf 14564352199)) (node (lf 1666396739890462770) (lf 8781623039076013375510) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 100615985504407) (lf 1144042956669141003) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 128654940913716) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 7453232278088559411208) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227907) (lf 7674611236765148987428) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 9150611964845915668504) (lf 2214846491) (lf 2214846491)) (node (lf 5570650179) (lf 9371981917422762115126) (lf 5570650179) (lf 5570650179)) (node (lf 9003074085041038983332) (lf 7674539165976971395084) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 35736342732825) (lf 9150359765465805717532) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369674949) (lf 1117009263874179136) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266394278) (lf 1071957875780075532) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887580933094851559428) (lf 774702708119928856) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15637733541) (lf 9150611967044938924060) (lf 15637733541) (lf 15637733541)) (node (lf 1712209) (lf 9150639019429028773972) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 5903651740395191353366) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013707411) (lf 116553870213127) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 9371927868729675431980) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 5682272789415183171592) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800679) (lf 6494019610548032061466) (lf 8523800679) (lf 8523800679))) (node (node (lf 119307280507029) (lf 9150359763266782461976) (lf 119307280507029) (lf 119307280507029)) (node (lf 136901614297269) (lf 8634085131775761973300) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843297) (lf 909828288926007304) (lf 1843297) (lf 1843297)) (node (lf 3260685) (lf 8781695107665167712298) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821472912) (lf 8412535038512355262492) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12175328513094792527882) (lf 1053967664244621376) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712016103) (lf 7231799298206673846292) (lf 16712016103) (lf 16712016103))) (node (node (lf 647179) (lf 954848892238331932) (lf 647179) (lf 647179)) (node (lf 15637880969) (lf 8264952087519248678956) (lf 15637880969) (lf 15637880969)) (node (lf 5704933395) (lf 9150621013826612281444) (lf 5704933395) (lf 5704933395)) (node (lf 9372026984762097385646) (lf 8781370837496880168982) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 86321931657363) (lf 15033491552) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030833297) (lf 9371999926323713490988) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 6272586614173472079880) (lf 1794139) (lf 1794139)) (node (lf 206716307161176) (lf 8781541976481743814682) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10404098780955983101962) (lf 10201071640) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 532533) (lf 9372062981116543303732) (lf 532533) (lf 532533)) (node (lf 1013431976714698912) (lf 8781623031379431981064) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326231) (lf 1044949475108126800) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (node (lf 55528357404677) (lf 119857237147676) (lf 55528357404677) (lf 55528357404677)) (node (lf 14027366541) (lf 128657088397396) (lf 14027366541) (lf 14027366541)) (node (lf 1071986469458690250) (lf 6051252713483388846100) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695879) (lf 954857688062918700) (lf 1695879) (lf 1695879)) (node (lf 11745452195) (lf 9150404810258172526636) (lf 11745452195) (lf 11745452195)) (node (lf 1531272257522515988) (lf 1103500667773452336) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507057660081) (lf 7969786155846221561878) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7822230218758660702340) (lf 1053958868151468043) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 1008905279020466228) (lf 1482805) (lf 1482805)) (node (lf 15101305051) (lf 8560009900915381501960) (lf 15101305051) (lf 15101305051)) (node (lf 1720444884563509310) (lf 1044936279357980704) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143888187405) (lf 136349643374616) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325175) (lf 8412670160794827784246) (lf 17114325175) (lf 17114325175)) (node (lf 8634112179769926238370) (lf 7305586270103599759372) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162411))) (node (node (node (lf 1188963496839159814) (lf 3424633) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 125905692565637) (lf 8265123215508996046876) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 136354743648356) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929895) (lf 7969759133148945661972) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9731940489) (lf 981883680853491723) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907596) (lf 128654404042796) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14967054487) (lf 7969624018563054534664) (lf 14967054487) (lf 14967054487)) (node (lf 2007219) (lf 6125057707475405668378) (lf 2007219) (lf 2007219))) (node (node (lf 6715326495144419672198) (lf 702645109048705048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 8043735278220454035508) (lf 101717107957911) (lf 101717107957911)) (node (lf 12913288357382577569822) (lf 8781397851398063046664) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3318163) (lf 8560262117887677497380) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 9371981900930087698456) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 9150666024534118629430) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 8781343810401557757964) (lf 57731273252903) (lf 57731273252903)) (lf 3457347)))) (node (node (node (node (lf 1597575) (lf 3227993) (lf 1597575) (lf 1597575)) (node (lf 53328528744465) (lf 98966515908636) (lf 53328528744465) (lf 53328528744465)) (node (lf 1026937276495052932) (lf 1035947767908483136) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870067985174806694) (lf 8781559983183671934988) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731940485) (lf 10201653272) (lf 9731940485) (lf 9731940485)) (node (lf 12416508041) (lf 9371981903129110954012) (lf 12416508041) (lf 12416508041)) (node (lf 1513271052884099088) (lf 8855473103149164445786) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140203907735759) (lf 6493947550754970746902) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161207443) (lf 119852807749643) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 9150593961442522431532) (lf 16040583343) (lf 16040583343)) (node (lf 1549291054346960920) (lf 6272568599774962565128) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 16712130791) (lf 7969759136447480545306) (lf 16712130791) (lf 16712130791))) (node (node (lf 119309428007063) (lf 98966247473176) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711622837) (lf 8486529193584326639668) (lf 16711622837) (lf 16711622837)) (node (lf 53332287299617) (lf 1071957875511640072) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244303) (lf 7969903263730184568880) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 9150404801462079504412) (lf 2886000675) (lf 2886000675)) (node (lf 14698504387) (lf 1080990361923141696) (lf 14698504387) (lf 14698504387)) (node (lf 1117024664621465828) (lf 8781325800401094754324) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 647215) (lf 1080949681804935196) (lf 647215) (lf 647215)) (node (lf 1044936279761125512) (lf 8855247897879028072492) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14698586323) (lf 9372026978707803340900) (lf 14698586323) (lf 14698586323)) (node (lf 62129856913457) (lf 6272640665065582018582) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283283) (lf 15436144742) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 819754092523339828) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275482) (lf 7453178234893030866952) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1121531563521933528) (lf 8560226083593100328986) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 120407194837147) (lf 1026904284635594776) (lf 120407194837147) (lf 120407194837147)) (node (lf 434205) (lf 1026920777310011446) (lf 434205) (lf 434205)) (node (lf 6913040483) (lf 5903624713299868942348) (lf 6913040483) (lf 6913040483)) (node (lf 3244315) (lf 1071975470918910040) (lf 3244315) (lf 3244315)))) (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (node (lf 12148056227) (lf 128653330300956) (lf 12148056227) (lf 12148056227)) (node (lf 15906414733) (lf 125358956118106) (lf 15906414733) (lf 15906414733)) (node (lf 1071985919098699946) (lf 7305631310497920057364) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7600842271574581133446) (lf 1026915282100977708) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1417261) (lf 1008900880973955116) (lf 1417261) (lf 1417261)) (node (lf 121510599237829) (lf 1103509466550960216) (lf 121510599237829) (lf 121510599237829)) (node (lf 1085498367650955440) (lf 1044936278686892054) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 30238247673875) (lf 1053962166686400523) (lf 30238247673875) (lf 30238247673875)) (node (lf 99517816152213) (lf 1080962874132135988) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305045) (lf 7453223270889304653832) (lf 15101305045) (lf 15101305045)) (node (lf 140204243271902) (lf 7969876233336327274528) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 121506572230805) (lf 8634031073187070640152) (lf 121506572230805) (lf 121506572230805)) (node (lf 1144019320927797406) (lf 9371900852629469298742) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1603338648727339076) (lf 8781325796003048243212) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3309867))) (node (node (node (lf 684626317392527492) (lf 3539321) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540203047) (lf 8855419025868775440412) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731143) (lf 136354877866086) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574823) (lf 7453277320681902964756) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14026940553) (lf 1053941275965161483) (lf 14026940553) (lf 14026940553)) (node (lf 3288719403) (lf 8043735273822407524396) (lf 3288719403) (lf 3288719403)) (node (lf 14967005383) (lf 5682263782215928414216) (lf 14967005383) (lf 14967005383)) (node (lf 1859795) (lf 7674584209669826576410) (lf 1859795) (lf 1859795))) (node (node (lf 48929945346069) (lf 8633778871607937433624) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642841255) (lf 8634031088580233429044) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025195679) (lf 7453250292487068925960) (lf 123710025195679) (lf 123710025195679)) (node (lf 3514795) (lf 7674638259462424887334) (lf 3514795) (lf 3514795))) (node (node (lf 14966595743) (lf 9372026936926361485336) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 15301640256) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798886) (lf 6272640659568023879692) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p28512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2142423c865108d210e43288428ef322243bc484b9112212a3f8c7f110b9208e3f8882290271fc440948319062216a3e6c8310f99208642c88208edb220c3b647fb91061fea377c86f0ddd1fde43686ee8ef3219c37743f18fee0fc2006c77900191dce3b9800c8edf1dbc006476d8eda00323b4c769001940d62b39034a09b1c8482644bb811e12ea18ac08f06290d7e029835e8bd31c242f443678e1a0d9a1b4c70d06d10a46034829085bb023c16e473f8e0e1cfa273c70b09cd10be035842e82ef019c0bb40af811602ba2f3c7090bcd17be38485ee8bd71c242f545ed8e1217b2275c70b09d5139638584e489d31c2c27443658e1a0d921b5c70d06d50d8e38683628e831c1c3a047458e0e1d123a1c7070e853f760468fdc839302340e45097832a425a319c71f0c65403e386900ea003012c8004fd180d23f4285cc45b0e99420e18f9082a0c7019c0fd819902ed064e0fd80670326418a839c5d30059398607690729bfb19cc17a47e58fca073c0e68dc68fcb37ec0e98e608fb30b941708dfc81ef1f943ec4045808a019407b50b78b2a42d62628552a11b199c17b47c1a11a1f02406c7f1101942ce3c887bb91021eea3d0c3190d710a06030828080ff019403f40c18f42030284dc00d21360252858c1050906037a857c105090a037a84dd09b0f2942b619880de8f5721643d550ab8b56143a3fec7fd0f0942a63de87fea14f19dc654479d8182202c3ce50a58ffe202e441880a8f370174060879b11021e14039800311090cde19b80de8ed717ec3b54801839e22523cfc0c10f361e7c44088710f0a20048528422888b024422250a5800a01ca84ed09d0889428e0188098a1431e243ed480f901e127a84fc05d084d1dde01882e50eee025284ec01f01bd1dd602e8035047a1dd4166509b90e21dba84cc0c10f3622043c280728ed71dac21350598f360302442d059050121a644288690ddd01be02e806e80ef017403b406f806a01ba832c00d018241943b647df90621f7a84bc1132101201e3f888068eef1ddc06050958f3a0302833c0c120ce06da849c3130db1424602e80e3012a01c4847c7890f290b1e04382c6a11b21643ee47cf8fbe20c43cc42f1811603ec17887ce93bf277c4d48b7f025628aa4efc9df025204bc53749df93be04c44bf47758fbe00344188774a09712d428d904a8eff1dfc40e508ba03a168a844c7110e69421e4458827910a209a43bc87910ed1e8e3d180c0902f221440b50858c4a3fb2443c889110e41023d3c7a711061e1a841c48701bd4206033820706f605da3ebc8810fad1f4643887d0a0ff1f1c3c4c8710f1141ce0309072a0fb1b0463e45b1820616c411b507b87ea11aa83cc7d90fca0caa839c03300dd1e4e44187928fc71f8c19547d39fbe20f23e7c04f015d1e9644187d88ef7018483947778f3622043c8476b900e03043bd87a4884b1f3c3e9876b0eee1e144028424a0ef1e7c0604425884a01ca83ac871100141ce11f8280a0e30fb421441a1808e0682837c095065241b63c987e591061f923d8c8710f61109600284248f5b22043d6505580de030482a8784a0d721643e0506991021f3a3dec8830f791ff644087fca0cf1ef4832c8830f391dc6060879f0ee21ec40b35063822605da830c7ad11021e1282fc8830f4d402e048900aa0bb1ddc3e9505b91162136442884ca0b31f4c06087770f45415e19487e381821f8c82ac8810f35218e27081568efb1df443140f781ee01fa829c7110eaa41467f08732a09f125c2304fe58e223f923f7c6990ec11e063c087eea09b1c2c2928742a097135c824c81d0e6e1dfe3bf887c8f071e0c44350478432168a822c1710719410e051846aa0831c443ab503f90ea1f9e44287e6a07b1c3481e47838f0621cc39b503d868a0d92319c7070c6540ee3888736a073206426b50358e0e12f42929034a06f1c643ab43a182860e8281ac14d09cd1fae44487ea87431c1c1a383a106c940ce3768374a0631c2c25e85270ace0514273502f8ab61d32435c86b0ddd206643c8818a05b1c743b047b98efe1ee2815c815104b22244125029904a222443946338c661cfa813c6ef105221e4435502587620ecc1a982dca047009c01485d68ff315a4051822f03d112ee126831905b90c5618a82dc881b12d425d840d001a1fe44408768a0431d4c36288871112217a80fc5a1203b21dc43c8836a0370ec41da9019811e090c18b82dca02f1584119435f86be045c0a85015812212241fd8444a027031c06585950e4e143a808c06b0e5610ba0d0c06501fa068403f480390061ece42c87b28c1310bc30186090e09403e1a38362a01b023c1da424781a2035c0164245848a091c382500b89161112804c7210e7d401e24980dea00b158423350038df21bfc28645a58ade1692800c0fd00ca06b403f4fff8226054a11cc56108d508ce11c80c704653ff6339874c8a230c4c35b450b8a221bec2854ffb8e1a09bc2f74ff989063fde03583f3085d3fd60ff85ad090a1652132c27904ca00b27f9c7150a3a1cda7f8c6730dea3fbe2b4874c9fdb1cd42f08feb90ea20fe442883e9fd31bd43398fe78ac21d327f2c7351fc71d547f0c8731fbf22244434fdd824607227edc7150e6d3f6660a83b9160d3f5e1dd83c115cd3f5652783b914293f4e26084c300593f4612483150521) (ReplayFast.packedGroup 6 0x3ca28e6c23d05d20b1a82acd071c663a046e18e851ce2392402e8083006211d418481f320a9472e0d58347239139ee28a8179030a39ec68382ab231a47261d28721056e1cfa8e3c5cf0e5a1c128d3cdd51c663a7c87fc1d321fd0ca605282f681ef0bfc19480f7058d41b633785ec85930bfc11e82e105910cae176809920da0caa244c489234d0e5e39183970e85471632483c3058a0eba8e1c82d112220ac42886790c8e1b8c3a945758aea1a1c3a951c18ad202b40f651bf8b7e1782299c5330ac616d28dec39f06c946ee0a18364a373099c1b151b782860e741b251b58abe13928d9c7112095056e262854e82ab056c0098154a36319e43aa51af872e0e2a8d6c31707bd46ae38390eca35319843a651a787f610ba8d2c7210e85468e338874ca343177c8cfc841109d467638085eca33715948c051998ade168a8cbc3470769465640b883f0bbe1ba426a51938e121d328c8c27506d1463e13a918d868e0da28adc0ad22b5462e2ad80ad038607aa8c4c171230f1cbc28951858e5e0e2a8c1c8510c99460625e84e6a2ff105c2f6517d8e5e05c41c5517b8e1a3f9a8bcc70d0e9945de16a83b4a2eb19e432551738b8e195a8b8c6f70e9945be2ad84430a9945b639781710a4e14328b5c5cb005915062b78540a2d30214044912f096a40e681c8828a2cf21d439b51658aba458e0e1854ea2c3052c274515f8b961724016515d8a2e135c26a8127080e456e0f6846b041e125c2d34337897e1532197c32f066d4566378874ca2af1a8434f80df22a612bc2db51558d42037a8a9c22f044e037a8a8c8771fb5453e0a68368a29b0c7c359514b84de0d8a8a4c2d50cb1451e0d481e6a28b0b541d75143868e0eba8a0c319227f090c16e513d8e6644ee43b884ea27320a489bc8770e6d44d624284af01bd44ce2e0864ca2630534273512f896a150a41dc08908f620ea896c08b01f2037a895c55b0aa508e622283f5047144a60bc8070a1e3040c878512781de038c0768e0ca24b0fb4401c4290ffb1ff4039416980be11e44018168a247173432b51218ac607b270fc7fd00e1386670f85fb1c3137ee8908d5101c637ea890c0eb01ca33ca88fc589098a153288ec67308d14366100819502ed4356183823f21b1405e0768307047e405a6d7c4c50aae15e42a644a18fb61f8483a8813084e12842f885fb0d7643546d75009860e08fc80450e18cc6438270ec0f501ce3872848c7930f4a4242860c2e1047a43022d7c5af0e9941ce2ea90728c23182c3088704a237159488cc70b0e993a2e745817d03123baa745ce39030a3a2a88bc5670e99439e0fa90e6a22b0c4419d51138b0616ca1fec3ff07fa1c12888c56108c1443e0e587c08907120c217510d897a13920f0c1fd03c1442e34f875ea21301ac06f51078bf610943bd510588ea387a881c067040e037a880c7270b061d8a87fc03100e2423e8478096a1fb1e3c40984a0841308240bb50ef862643ba87dc6650cb943e63e48258a1ef171c2f350f58cc243ce349865a8daf1b5c3a650f18b5a08d2877c33b21db19ac3a650af8622082c85750eb8cd63fba803c20b200d0fa61f48422a1d31a5406f50e788fa12e2841c20700ce420a872c5f1085d438e1fb841e8fef124c86a468b860217d435f868a87e30fc43fb5007863e401a870c5c70cb9437e2e6861aa1bb198432e507fa0fe088a86ac75d21a94036174900ca1b70b9480450c580e21e143d690c48dab1b543a650d99cc21e143eb90d0a1af1c1c3a6480f9076203a86ac31f0d6d434e09d825f005942c6236847308e211d46d68da31b5e082c03590b0a1a30b8c16450cf826a1eac3b950cd8cba171c2ea827a8fb30b943ec82ab19e507860f081a30461371e0768e6100e200c46e3501785ca00c480b47c1836e1f0416650a38f1201ca444c0ed1111416607682ff05c24162024c04900fd00fe11f82ff05c200fc16487db0f96428a865c7270ebd432610390c7822605da862c1f3021e059a861c5bf1fd9430617f9079059142fe332874ca17b1d7418f83dea17719943358c82823b009c08e836504f542c618f80dea1470d6412c5091812a000c16450718f1201c2837c3f3083d416611e8035202f0b248508070a01b00ec11e9009812a3f5e3e782c89fab1ec40b343f787f20fdc38248898d8211d424f4885a10204741da48838e4e160c3af48818f961f6a43cc8390b4121c60ab856703d121be073803b05da21ba1c7c72f07110e1e1c386fd071d21be041906e89730184442440d89721032304c06b0c111dd60438774884b018c212447988f241c2436c083212121ae383900890cf15a480b4865811a403242ec06b2161216e04190a280e70174039407580ba01d2038c05d00e106de04281b68133020c04c409d81060272164c087059106ee04281ba812b020c04a4437811210da211c063084510a60318428884f018c213428380c20a0a142c061050905a602f816882cf017c0b3416580be059221ac0890869025e04180968137020c04d42cd810e0b32165c087059506e604281b890b33f5c7ea485590f221aa420c87910811dbe438876e909321c4424481f90e2207a3e5c8710f951ea643887a89077220482c476991021da2404c88110a91fd644088088fe71fd43f94839907620e2416c83b1059207641d881c87e321941f8485190ca)) (q (ReplayFast.packedGroup 6 0xc441ec804f07f600bc028807507e20dc43a643f199fe34dc6a18d351a7634cc085823f09a60b8416387db0f52207c1f5c135039608d42cb851e86e301ac247912d05fa05e407684511d12165c2d6837100e21e143c5878f0fae208440983eb047e0b1c1708eff11123c0a1f5ce471e3e3c64269851e86e33c1478a8f0d1dee191482c407580d6123c89682fd0116017c78b8d391e0e39247928087047e042c03a87850fae1da416683eb0c82390c794404180be33fc69f8d371a8634d469d810b011208fc02084d307d6433a0b1c0ed00be0dc47258e551c8e393c722803707d6021c11f80710f0a20ec0b1876886e303b4085803307e239843c3905f06e23c6409a84d31e3d0dc6076810b07e239843c2803300be021c11f90d506e21da479e83eb1e650fc60198f111e12134c377807086e3021c019810b00be190c3228f0d1e7639841b8823f0f0a1e1c3b4905f026a134c26883f08e3737946f38dbd19ca37dc6f1905521a917e61b681fd217a1c041ef80df0b060e9c1a383a9012208d432f81cb0bf2042c0878dbc8bf302447ea8de51bee24046f6403f86da07f438181af0dfa066428690bd0f5a143c035848f03461c0401f81110bf2377c6ea831101be0e9c1a38dcc8bf31eb437e8703035e0664287806b0a1a123c0d581fd225a0c4469085f901de091476a46ef8f4e04d2122c1fd03c61bdc85c404f809e1bdc38186fd048a022c0fe835507f517e60cc81ab0dfa1c0c0d7850f00d607f4286848f225a0c446908033062e3b2418d8ec105fa05e41d48e9f0a8f04341f741e38b52078c11a43ef810e08fc03080710f0a41a43b4877b07ce4392088c1fd1c6636ec188912c807f0db40fe8703035e1bf40cc850d217a1eb4287806b091e068c0d581790dee0cf41e18e0705fa0c6c18b803f1c5e36ec7188cfd1c7e03b41f782350b520ea408843ef86da07f485e8e3f091e1bdc19e83c303b6078c088ce2b02220fbc3a6411180e204443c343ef806e117c71b4111810e08fc03080710f0a41a43bd85f10e3617e41ba87ed10d204443b683e7085d00fe1b687ad007d02ce019805d1cc208fc3c287870fae41a482f877b0e360dd43c090d1010e19042e190150166191475486ef021a0fbc3b440b39d423bac377810d09a204d201fc1a303321c0c0d786fd0a1a143c247806b1c0e0c5c18d82fd019e07f485e81ab02f20ea41aa8353007e0f642a380b301ea03b46958d1f1a2e34748788e8d021a08fc8874e0783fa42f438083a7068e381a01fc35306aa0ea41a383a70dfa1c0c0d781990a1e01ac286848f034606ac0bc870103fa381c06782fd06360f642a383fb005e00fc7678d1f1d3a3afc0868ebb1cc208d42ca8785039614dc3dd81b89d77165c2d68ecb0d8211d487e8070807f1c0c37e850d0a1e0fec0bc8e8d007d0fee035848f0dee00b41fd8e89045a16a47fe80ae807f00bc0278ebb0fb61e240388d1d007e346a75dc2cd059208fc75c4e8d8dfa1c0c287850d091e05e437b86411c863a2411685ad0b521d34273808708be19cc33580af005e013c74686451a623b1c7548ee500ba398411f810d07d61db43c34e8d9dda3bac75d8ee91dc60b8436084d3160d3a2611a81e3216d390e03583fb202a00b42bc80a90469151e6718ddf1ba63744730823f0f0a1f5c16686410c8a376480a85470af207ac11a4e0783fa44b406f8ddf1b9b374c048865f1bb224063228927076e24023d6c703035e1bf40cc850d0a1e068c0d5817903fa0db406480e1020603e408083df0e9e162c3ae83a707520d4c70387ad1b9a36ec6e98ce31bb6377c17f90b30d8211d43c288090d1a190432290151bb137366e68e431a3e43fc74e4e4380720bfc1728e4305961f6c3ef87890f3201c404a81d31a2d390e1728641202a390c69886451a51390e01c885b80e21e1c3c9885a9b9b38c467e82ff05ca00c403887850fae47341638e2d047e0a5471747ad8f5a37040418e431cea394474882ff05ca07cc08781670ee21ebc23d87a51b9a3a22721c0831c86391c73c81f3021e0c147054e4381060bfc1728e8d19fe00c403887850f1e1f5c40991cd234e390c14a8e449d1b07cc08781670ee21ebc23a846f0f4a3a346e6c2cb0c8240526e0cdc11b9a36f46e4808705fe07cc0878e0b88ea1dc23d6c10b0f5a41e47058e091bca0c1423a808503e61dc283cc10b010e0bfc83c81f302ce1dc43d9878b216633d423a8cfaa16700cc038507985fe33946f78df7006601c436084750f0a202434690558c82191480a8dec8f5b1eb482a91d11a6e351417f82e50d8241e4850d1cd058e34cc11f82951a691dc602f8770a0ab00e40858d8120aa35023d6c0bb0f5941560e981f305ca06dc85980948f5b47447a08f1d0f5a0c14172823f1cc2428416347ad9e1e3d0478e82a1052a0b9436f8f3f05e61afc57c40bb8072042c03887850f1e1f5c3d6881302ce02ec0f991a720aa0a544448f03239a3c8a8d3c8891e460b94833c23f058d41564448f149c0f41547038d3919de363c6908d931af202140e9810d03e6017c23a830920cd381e01980710f0a1eec8d38e071e2e3b240e9810d03e606da8e8c10b03a63f560f98fd50f7e06da8d3c0bd234d473e02b802c817b20243d687d70216059c05d80bd03e63cc48e782cd0d1e08fc2f882911e0d473e3208645202a) (ReplayFast.packedGroup 6 0x1c0c0fe836d0126013c0da8001074e0d1c44283a50a52143439f850f091e42f42bc85ad0b5218dc2fc842f07e6118a000c36d007e013c04c86fd0e0607f411b823301860314070810103960e9c1a3835506a60e9483180bb005e00046908d89033200f48358797012d000607082e505fe026c00082c7239a1e4411f87bb0332346c14a8d1c805f030c06280e1039602ec09a802f00ae025c3c887d70f7606646908d1b05fe47320ccc1f3021e06da09ac0c3018a0db41d281b5012600b41f9850f0a4a055c1f540bb9a3e35e40f9810f036e41ac3cb809b012e0b7c176802f007200f46ac802d04f634146bd841502ad000607080c501861f743ef906b0f3202540178001007200f401681b9036e14dc0f981f519fa3494697815707e61494809404f809e02660fe80fd239608dc29483470749013e02781fd046e08cc070810103960e9c1d48d371a720b9417f809b0f9e4282027c6fd0e0607f41d38347075234dc44283a50a52143439f90bd0b5a0acc1568d451a8234e4699830901d21b0401d832a807f1c0437e870303fa0db40d581af03460664286850f091e01ac3d690bd0752190c01f8093048a17e402780bb1a7e33fc69b8d4500720c2432281e306360c4469a8d39047e039c1728fd7013102ee0bc81ab035e068c0cc87030dfa143428787ad06da07f485e83a9007e024c1228701091e01ac32185f9009e04d40fe848f00d6190c1b690bd0176474468640bba3a207cc08781670f5e202c3d28d051a2a0c24322847b017504d60fe848f00d6190c6948d2d19fa34c468f8d17007204340e983090c8a11ec1b88d2b1fea1d3c09a8097013a039c1748d21054a346a09ac7950f221ea440481350d1e134c2f88ff91a490dc623d8645061203a404b87910fae1fd405dc43700160b32027c6fd0e0606bc0cc836d03fa143485e87ad034600fc0bc803101c602ec1b8804f00e21e3c40987870f26038c01880970396074c11a8e3f0b2e11d424e40bd876e2322027c1fd0f5a1c0c0d786fd033214341b6850f075200fc0d18093048a02ec1b880bd01c600c41b681fd217a123c03586430332068c0d78179067a0f0c17e831b0622013c7198ec10a8e3b22027c17907e2013c87843fb9d9e38fc0598ec687e338ec7658ec303a602ca027c0e3006205e40e5804f20e21e52027c0e300620254172804f1d950dc638086fd0e0606bc0cc850f03fa143485e848f00d6190c0d183a9012609142fc817907e206640fe8703035e1bf428683a9217a3aa404980e3006244a43c781e310260c444448e9e817700fc071803103fa1bf438181af0332143c28687ad06da068c0bc83fb017611bc03887870f1e1e4c4098097039608d42cb849c83c7068c38181af0dfa066428681fd075202f61ef858307d608d205dc1e301c600c438081fd217a123c03586430752024c12285f91c9e3c6c79e830900e21e143c787d7102613441ef874f06a60dc405d82a50179134618888891e510fee1b68179035e068c38186fd0332143428787ad007e078c38081fd217a123c03586430752024c12285f907e30fc40fe90bd046a43c42c18f391e3a3d041ef864506360c4478790171e550fc604981a307d715a40f543719e36473477e424583fa0dc20f1c03101c64312027c0e3006243c40e58096807f07f437e8703035e0664287850d091e01ac3d6864306da0ea485e81a3035605e401f81e3010a07cc08781670f5e1ef41f8912d05fa06ec29b868b009e1bbc1f583fb01da1dc423d82451d210fee03581fd091e44b418882451d010fae0bc806b03fa123c89682fd0dde0c440b387b30f161edc41187b520ba1ebc82f83fb1cc21c6c2688fa107d63e6a377c0ef08de1dc2268c3f300d607f4247912d06220bf432182451f1243943bd43fb806601ac0fe848f225a0c4418d82fd02f2059c3d8805f217a0fec7c0847b20ee03bc1228f7e87f7059c3d9878b09a10fae01984d307d5013e34586fd0e0606bc0cc850f06da07f4286848f00d61eb432181e3007e07cc087817902ce1ebc3de81bb0a6e068c0d583a907e21c040fe90bd091e01ac32185f9225a0c440458179021e07cc0b387b30f160d541a983d9009e0fec7fa802f09a23dc47ce80ef00dd1a2e1b681fd0e0606bc37e81990a1a42f4287848f00d61eb4321870103c600fc0f9810f02f2059c3d787bd037614dc2fc81a303560ea41f8912d06220c6c17e87b510621e943d8868b1b1a35fc6b7823f07b20b1c02782e11abd1a2e03581fd091e44b4188831b05fa07cc042805f0c860db485e81ab0d1635a46bc8d93047e1914166468b80d607f4247912d06360bf432190bd03561bbc83b80f50e3635c46c08db50c8a0b243458d61055a36ca38dc06b03fa123c89683d91fe91bbe0fe90bd08f611bc1228db48c87023c18b80de87e305e408781f3010a0fc40e58fd48bf3405428fc6650cb11346076807087e3059c3d9878b03fa42f411a90f10b060f7c17e831107e2370c7068cef006603bc03843f182ce1ecc3c583f119f633d407a8e0a87e3449c8598dc083c700fc0fe8703035e1bf40cc850d0f5a143c035848f034606ac0bc81e3063644b42fc41e3874e0db40fe83a9217a01ac247817903c60dc438d83110bf10dc62bc82350aba07aa0f1c35306aa0e9c0fe83a9217a01ac24781790dee022c89681e305fa))) (q (q (ReplayFast.packedGroup 6 0x33ec6d38d771a2a039c01c82e507da08fc085909a82c735fc6d490b10fb2368c6b78e1d0942419a059c095016634346d5817f1a5102ce04a80c1016634143228d14816705fc05940c19a3e191469840959d1602540be81891dde19147664095812a061471886451c7d025673b86451d25001605d800502c600c40198dcb030a36ea002c005016605fc6718d1f00720252002c0c11a1633846828d151a1e340c002847101ce0b942fd842921221ffa0ccc2ab06d247220b1c1ab02c606140cc41ab82fa06240d540bb93f6278c4d99037210e14fa01fc721046e14a43a190630462158c05d85b309fe00fa0d5cddd012a3b320cccdbb012a38c20b1cdcb012a39da09ac5210223208c3c740e182fa062476b409581ce0b9404a87cf059503066708d051a06039c11f90da817708dc39085290e7e16b428684c70c6e10ba059ccf71ae636dc6c18dab01ce00e417286452011026e1ec85830ebe16cc2858487221101d60fe82370a521c841188563011e0c5c1ef85830ebe16cc8418075012f01ac28540758e4207f411b86430a52160c285804f89221d7a020c4710ffa109a01fc7210e0e1c14287873f07fe1822000c1fd06da0f0c381833d0dfa1c0401f83a7068e0ea41aa83a520c6013c000804100ea08c411b81cb0ac614a4286850f0e7e123c85e85830af216b42fc82ad054218dc1ef842f05fa005c1f383f3236a055c0f58093012e02cc08781991faa026c3e181851cee39bc73487df047e0b8416340b381da16b40598e3b1c6238fc7168e390d82191486040b3810a04340598e8b03123b347778ebd0c8a1dd2059c03301da017403883fb1d761e140598769047a3ae204bc06b012e03bc05d8ec902223b0476b8033021a06241f740bb821e3f5404d81851d05025e76a809b1d0101d6042805d0e061bf41a383a506aa418c027835307520e9c04c870103fa0324070810301f20f7c0b18135017642f42c1858b0466072c03a8ed51efe3e8c7c481f3021e0664183823f0f7e41ac06087c10fa21a0c3bd40758356043c0cc8fd501361efc835818520ea1e5c03a84f31c1e00c404b40758a1e149439e82bd00ea3a1473e8e6b08ea17ec84f41ab9d9237547608ed900620c1c23a83711da617e48838ed082c70f7c37e870305220a8439f81630a26184c3af41638e021bf485e84f30c2904d61d281fd01920f7c3a780f902060384831804f02c642f42c1858b0466072c09a81ab03e606da0d5cec31bb63b2c18081aa83470b940d141b780ba043c0cc8fd5013641ac0c28797037200c40db41b983321efc3e8906b021e02147108e051c12078411f877b01821a0c3e041b7812a0b941768f931cea3dbc2928074826b072c09a81cb00ba0fac0dc81f3036e17e428785250e7a01d415e41b9837207840429077212a1f443de81991ba637446ef81b70ef617e42fd8dd6837311c423a81b90bf2386a0f0c2ff060237fa0dcc46f220906de6e98dd11bbe376417f823f08ea1b0432282cd0d1a1fc43f0409b821a026a0b1c3a501f2418c02780bb8a1a14a4292873d04660af403a83ea813705f47ea407580a6055a020c00106da1c0c37e803f068e0e941aa9063009e0d4c1d483a70e0207f4020823704660324070810301f2072c1ef80750a1a144c3af873d013602ec0b181351bc5058e02e8301036e058c7a18df51d4e3c840fb847301061dda0dbc3011bde3c740d5c03105ca08fc0d1c0950f9e0b1a0b1c30100ba1b0c09a8dcf1bca37cc04381f708e6203a09ac031211e01ca05dc05d1bce3cac78b8e9f1e5a3c1c041803103ee11cc18390988137184c148407587be42f42c580750e7a13cc36f86150522026c7958f071e4e3cc479785fb0d7a31f204dc09b01763cdc7a08f450bee1b0c63e40bb81763cd479f85fb20f902ee35f85f518f9026e78a8f0f1e163c4c36085f318f901d6287873f0bf20ab4150809b00ea379c7948f171e0e3cc477d83070c8a403203ac07505fe0c047824075817637947918f1d1df200c403a40bb826a00c405d41359bee37c46f68de10c8a061482c40bb85ca02543ca87910f121f5c03891cd030a3c0204dcdcf1d523a7474f8ea31d3200c418480758d820caa020c00106da1c0c37e803f068e0e941aa9063009e0d4c1d483a701321c0419e81fd078614a4286850f0e7e123c85e85830af216a415086370bf20f7c21780c905fa005c1f98231236a072c0ab81eb00823a947158e9d1d3e3a6c0c480b2808310840208e531c9206140b14041884205f4019816300e900061b687030dfa00fc1a383a506aa418c02783a9074e026438086f703fa00040178ce51a2e03e40f08231046e33fc0e585630a521d346a1850d0a1e1cfc22f817f217a15e415085f90081013e0fe8101062208dc1ef85290b06143201ec0c9046d00be04280990e021bf438181fd074e0d1c1aa802f046e08cc070810301f2072c6718cef19da33d402f81f303320bfc83580c108e611d467c90bd19f500be1d281fd0a52143439f850f091e42f42c185790b5a0ab431b85f90cbe0f7c21780c9002e0f9c1f98231236a072c0ab802f007a347c6928d2d1a6234a467e84d30c8a315a01ec10f1faa06643e187c50fbe203401e817f1a0a34546868d0f08ea191421b403d9b6e358c6c18dab0c8a0b22017cd211b22341c087817f1fa9000601f87010dfa) (ReplayFast.packedGroup 6 0xc0425c4281884a0a02404c6ff0e06093a3ffc34d07611ff61858280893b127485188108feb091c2174491892210ba32fc5cd0cbd1fc639487608fdf3fbc05747ed8a7606ea0d1c2ff03451fa607c81db015d1f8626384030e090a1618382848fb7156c21d911e8edb1c347fe460ba25a08e21c0c5831106440429186bf09a21db42d98193070212f4385850909ca3fe430587048fb312ac3ebd1530f591f4611c90048f9f21d441f85de8f871a643e0c7250ebd1efe38987328f7b12f43ddc72f0e091ed639187b387361d0a3d7c5c10bbd1bae0b8872f0dd51eb62b185b68f530e5481e46eb898a153424485128dcf18a437388430bc21b8c3758735207e0d6a373c7e910f60d6c37387348f4f07f432147a58ade1e9437486e50c8e416c3a947a58ade470c3c747a38e221cca3ccc44308d11e5e39785088f2719e42e091a10c8d1e461a5813f06d11e3e2b7853c8f1719dc2e186468f1319cc05682f68f0b0c8436347818116023c338827505f11dee133836a8eef03440678091011e1be438f871d0ead1dd639287ee8ee314a48d2468d8ac21a323b6c4bd0b061c9c28645478cc2151a3b4c56908cd1d5e32e865f0cc21ada38dc6750ea91a36335868c8ddf09ac17946cb8e960bda35fc55f0a464602346c091011612a4233468b8b821782341c5190ca312d426b45f9812202342ac85f88c27184c328889b0262228a328c12b025223d2309c895115204bc45b460981160084008808d10e207922fcc4bf0aa516b61d191a48b5719b417b45a988ee44922a3c091011e43ca290c26705f1141638a83750e6e1e0443f44d18b0616d2250c56f0a7d11ee048808d2169117e018885a886f1a4c36e424b8496093438244278e0a09341da43ff904e20d42d14087810e0bfc3d1406180c208ec3b443118bf6109a0ffc55b02b503c607380f119cd06de0a3836a82c7058c2cc859f1ec1058e7e5859d1ebd04d638b8754813307f406f4005820207fc06f4001800207f411b8231000a026409a90cb03fa0e941a383c307be033c06a831b06220c5c1da81d903b607041b4906304a20aac136825f04ce09bc01681b702c619ac36d43f1877230da0b1c16307e20ffa210c62918f910161dc8b2087ff30041dc8af487e31c4c1f783f10e6a21d441f91bf16520ee461e43fb989a0ee459d43f18e261cd47f288750cfe20fc8df8b25077230e21f7c6270c4a31d20b1c16307d731041dc8b2e836f1cac2e7861682c706dc0b18c770c46321a0b1c1630cfe0f9e62583a987722ce20b1cfa71d2a38a47788db91f2e0b940be8996826b0e9406083470e1a07f42b183c30ad615e42c185ad0b560f7c3a680cf01aa0c4418b86df076a06d40ec81c106d2418c128826d04be099c137802d098e044428786f90e1e1cac09a816286e3221c439432b9f9e3e1c2fd8fcc85fb2cd4166c3b9188d0b2e25a853e826b04d4164cc0703330ee457d4135826a10c4202840703320784122cbff03c70ee457941e18c5217940dccfeb0e69066685d8c7518fa170c84241358332146c4e789d5026a27420dbcb3d03570ee46274093812630920ccc73710ea21cc4138fdf225e1d5c61383b9162d05fe58483b9182d058e62d8c5518b2314c09ac62721850446263850507fe1c1204bc067012d02660fe8231046e00041d280c10131038626291628183158c29180bb897a44c204cc1fd000a00041d28347046208dc2b1870d0e9a19ac04c40b38b82178a04cc1fd063e0f7c39385630e1a1d3485e80b30ce2198c137833b01320da404d81d903421ab41da8fd1057902ce2b181fd063e0f7c393870d0e9a42f4332867321de026404d848d090e1ab405983b520363f441b481a1057902ce38681d903b60da4231805721c5026e32180df011a0ed204cc06700d201ac06b85130d661bfc30d400580020e941a381fd04621c3411b8563055a0da484b81d9076a0c5c1ef87270b061d7c3a68651000a1ab430386430a2600747f882dc800b1b2c002409598260ee4582409387722c5203bd13b0c9101d6363803f8efa21ea019c875102e135a017c819109d0016337863e800307f411882370ac61c84294873f0e8601d400287030e0200041a383a906aa221415986370a1a143c244848f217a197c217801707e646d40ab81eb012600cc0178095007100be1d48099005e350c68b817f19fd00e65a583b7178500ce4d683b71335001603a872103fa08dc11885630e0e1d3429487430e7e1cc42cb83b5011a06d40ec81db03860704831809b07be037418d8311063e00fc287850b09661bfc26385ad0c3e19942228199000a00cc6c58d211af235a46c98d071b2236342fd817f0c8a27c2019c50b0ad60f0c8938039017601dc01980b31f4a3e2c3228f9e81671484088807080ef39fc74286451ce100e60708e331cf63a0a002c1fd046e16b42b583df063e0c4418d82fd01ba165c11881cb078600140598039224e01dc0608f7d1cda06ac70140c18182371c11f87850fae41a4163877b05ca386203bc731026a191403b8e250062058a03bc521022201da0d5c03302c70b944364135818237fc7bd803107da11dc70f842281831cc40608e73026a3e42060c73101823e5473c8135826a3982060c5fb13ee19e431e89f2807302cc0b180c10072361c6b38d811afa1b042fd866b13e500e602f80890c8a)) (q (ReplayFast.packedGroup 6 0x1c743b1459f8dba1b8418c862d0d7109a62cf854b0ab610ec21f8091038e0b443a68df11bbe00b46fc810504d20bea6fcc46b00ae37ce19982fa9be31bc4033806b0a25167e2ad843f0156167a6f6c3bf1511377e16781c501bd167e0e3859e91570efc1db88aa8b3f167c3a64d31876e0efc526459f81220b44698802c89a728b48ba8a3082c714546ef85990b3e058c2698e669bbf377c7e4859b1eb9379e3888715169d37963d18fdb169d378e28b8b729bc32d845ae8b5916c61e8c2e0913b0c99377e2698e8f0b36398a452c8a5077623aa24ec0ef0939355e13690d2823b044c08e47cf8c4a1f3a0d1c0e7034505a60fb81688fdb199c6ab47a58cf21e923dec1f50fd91e662ad87988a671c2c3de447f845a14ca188c47f0621108631284209bbb043c7ea447980c611e26eac55d1ba9360e2ac8d828a9308142a44d3b840a34ea3cec5690f390e06393838081e303b40784ddb8c4646fa6ecc3c9206d03862ae80e09baf046c86c47a98cc645ca329c1430f5112ee32984ba9bab070c2a84dd3838637462a78dcf8e060ed26e6c6fd075d372e43b87349b07070c6c14389869a0e226e3c6370ff5370e39387609b83044c00980292336107a6ddc3fd090536de89d87369b6b1c0430d4db38b8e198c2f44db18d9200fc39c400381da000a32ac34707610a0624683190caa1aca001c00305010a1611f82849b57014c0ac4d999f663f143228f8e9b27157c2734d919b12320433b8c849b1319fc33c8c7a9b0f171430a4c7793ae189c4e84c738c4618a463f43ef98ee0fbc6394d83897e153a6c0c70507ee35ee2e8802c9ae31c4482887528c0f181c24843158b02454a124c2490629152624585490b29358e33285d30882195a6b0c56313591ac639586148483090414846af8d5e03743584d5785aa0bd26aac051015d3536042810f03e641923e7c7130b7e1f3c39a47fd8bf61ff24f8c0d701aa19ac4f84d478ad207b26a2c66f1a871c247f34d41896a13523c1c7830ea5348e1598d229a7715240e44d3180d6019c3efc6f50de2144a043c2c70fbe021a695c8390b4d34962b085ba82cf11343a6410b8216059a480c5671201348e15285e89a37156c233407183e203ac0384d158ac243b2689c5e71a1b1bfc274445988b21b52682c51319fb1bf41d84cfb80d601a4395861a99f315a42744071830241fc0384cf790f61ce2673c06b00ce1bfc37c8512988319fc1e4813493ef1bf428949e386e242224d6c66d0e99266e38e873e801f007c007870b0e12107a438c72910e1256e384866f1fdd240625e84e891eb1ccc3bcc77910e522762e285e891271bfc37c850e9113006c007815702a622163868fee8e7b256c30ec72b165d186639e842883af187437c861883a7075c77981d31bf1075e0eb81cd1bd520ce22e874c903f1c443a948038886195a3cec673015a11aa3c3c72511091dae3ce84348e7b429421a473b87da10d22d6c7030a250c2e15986dc825b1c9c597400d801a201c214405b9072168a020c5ad135a16b4020873b0e7a01a4033805b069a0e3202dc0d3018a05e411b85ad00821cf440f806b00d2019c032805b112622544868f4f1e8e352c7568f5508e20dbc07781611e9a42f47ac830b0ed501062d68515103e034c062806b00d2019c3c38179046e1c84292800b121a24dc44a89310b4620d441988171fbe200c07788890e8227dc2c589350d0605f40968eb51d5e3aac2fb80409113253c4cd9036900705e444a89371222034c062823700d601a4033806513c6355c6a38d4f1a3217dc1b78889127d002e1cd88f48007002c0018802911331046a6478792020e8c3c389008ff71c743a04787913a0e7c444440f8cd2179a01bc03700e2103c3fd878693f7156c8bc415f82c2057c832483b825e136a2d6c5ad1076034c062806700ca006c007889f234a0e7c11b88951d62354c0be87211cca2cbc0ab483b8b5a1c844fd481f90760e8c40f4c7580d601946db85fb1b49207e390881f0e7e035c06980c5046e18f425889fb112a3d9a4fdc89f165e27ea620d0bd0c392ce6034806700ca35cc76281811e912cbe0358067097a143a4fdc9310a3224da4f8c6650d65278e06980c500ca05e411082371aa920ee40f91a49063366c0c18d22903f20ec4d68831103d22de0bd8d2290cf219c0c081871c69219e72e817d1d5920c606b80d30b2a13d438389f110621cf42ad874d01aa19ac0628673067601a4032839f116e0af2418c70701ae03143a088310962156c36a481f8a4a26b40bc87070e42278c3a0881f1f6a031406b84b110ce1b5240fc9ad0e42278c3a080d7018a207c41849e3935a05e4032870701ae031400d800f13e227dc6d889e3096243ac0a949f782f2006c00789fb136627da4fdc067112a3aca4fbc17d0302399a4f1c06700ca34bc4f18d5493e305e406980c5046d278e0bd8d1293670e7c0ab49ad8a5a227a4cdc94f07922442480c7210e8123d63918740916f003c00e866f0ce609ea41dc83b073e228e4888899876e23ba44ac937113e08844884889876e2262443c181030e38ea442c06b00d21a6430e487180d2019c1eb834d072120ee296883a90db19c413a885ba33a0d8a41dc71d0e82035c06980c50c7a12c444f82371063019c0328edb1b3206047a8482380d601a4410c5c50c35207e31e84b0884b) (ReplayFast.packedGroup 6 0x2a1475291750e2236da53fc6f1077e2a0454b8aab096a45d442788190a12145426b83591c3d28c624686b489a70efc55341d594f23fa454981d5170a2e045c18ed316f507567f48ccd03aa28bc5138a3114fe134a0eacfe903aa37b45ba91750cf21c444298851105a223c8978ec30ea937b65c48a850dc907565c88bb7096a07548ba4ccd971e28b45d184b50b8219340eac84f10a62064416912f03aa2a1426b4a9397622ebc5d08bad171a28ac5bf87110c5212d4542873310ea205c4138ed6950b14542844a799d422a4c53c83bf15073a7c5344a7994f20efc5478a8d150a3b4c5454a7f8e2218a46e54a7994fe0efc550851714f21e947678a9894f32a0c53c91750e2218a489e4aa195021e945554a7f877e2aa453f8a9495273a746f68aa1077e29f45528aa31cce2a4a550cccd194a2a846658ed19d2212d428b90389d433b447508b771d273a4c5c24ea19d422e545ce8b9b17323b4e31491750e22372e6e5884e9d433b4c76a85171db21b947508a309db32e243d28ba68dcb1704314864d109e214c43b8819105a1e8c3998b930dca3b5e89781d509ad3b565c887a5176d3b4e5c78bb5174639c67388e909da32ec45d78ba1175a2e345cb8b7f1ccf1c4428b86291ccd3b3e2e086290c9a213c43b87389d9b21d439c402f805e135a706c7e108891e9e8658e0d1d5637fc1ed82c5086212343ad84451d96100420183f5014a1e9c3a4846b020a0bec12883bf076e387c5244ecb888a007c3214ec9880e1362763cea51c713b0e1e18ec1836a0ec2317c62f0b8a3aba75fc2690b3e1c1c0e884310e9a15847424e258c76389275ec3b718253aee42a833d07613ae61df8a8e9d272e043d28b7894ff170432683bf10a63a4c53f4eb587762d52759c3d507153abe38f86149d0b3a14755cd3116dd3a167428e3516ea2d441dd8ea09d4f0efc1db8a4e95432a840988c949d4b0efc1db8a529d4719e43408c7c9d43288c3d28a2c9d3f299c53a87a514e13a761df8a6e9d3719e43408c909d3319e43408ba88b3f1c1c38e875f091a111420084030b3d074674581d09ccf1ccc25a8e669d2720b4748c4b50f1d3a3e01683551d1b13243824e8b891a1294744c3350db939fe5c68b97175e2ec425a85170f1e40ac26a4e7da2b2442a67ec4c902e6461a3d0c057083d074619a81d08b3f1c743d341d19cfa09a422283f5080610040e887090bce17b4177860508921b742cf87a70dfa1d6c1d846058daa11aa0e8c269088a39f41fa84030802007c80a80910c0a0bbc0e881fb095a11ac3a486dd0dc218d43d087270f4f1c141d3876283f70b3c0fd80de83a30bbc3d38e8501220b3c222801f01be33f40e88b6e99fb112436e86e10c6a1e841ed8cfd0ec5074621882c501220b3c222801f01be37e4014801702b2341474181d09a0b0f6c71847a7895a041c15786e08c0b09a42228e7d0802007c167901501220bec05280df0c0a07ee3d381fb1a0918162188269088a007c1fa8029002e056473e860505f6112c2278091059e029406f8e6f041a0f6c1ea88ab1a620edc73f833f14430efc51948ab858a22ac0e88e8b0776288c5178a31143628840b1c163096a3f6c733d0290f1d083616283b10ffe38c4106833d02ba399c69883b71cff38dc70283bf148a29445298a49096a1c442e090270f1d399e74081d11cce38d41dd81631441399e74485c10c9a0eec4278a2f22a2286a0e8cb55143a2d5c5b18e7f0ade07440ea8e669d032e345158b5d172e2d2c7408bb09cdf16dc3a687a71cdd3a2e1dd8a249d132e9c5d28b490792141273ec33504d239f42d2c5a51d0b0edc739c3bf1481181631e90d708921b822d2c445005207240fc83ab075a06d41fa840308020b1421885a50c0a112473987090daa179a741c3bb143d3a062b7821d07923d6a302c3ad08d61d2436e86e10e0a181439387a09cff39d45a945a59bf21114014801702b20fd4201840108622dfc5c68a2b16ba2e5c8978829104e21dc41a85a49bf312a411c45a5843a16943a484490dba1b8438281630c42181438787330f4237e45d745a588d638c424b85a5176139f61348445005207240fc83ab036a0fd420182c508620bbc225844f20da39dc71885b71a6239ee1df83b71c6e29145298a491ce2150273cd12f20521cd273bc2c5115639ce7028e750776288c7398a269ceb2d545ac8e73a25e39c62e09183105539be37b83b09cdb129424686dc8fb30c5c3ec86429cd7412426d4e698a2e136a730c5c10c523fb272ad01d0e71394e1b887368c9f170c340864e84d309a47254d899b12320a727c6310bd1392e2ad8e498a9e1bd43a64e478cf2414a722c05708d5390e51683bb16bd38fe44787549c773f847ed4e3994620eec5b14277883609dc2f64df190ee42226efc67f0269152e0fc80de8203152c2ad843b087e02440e382d10e9a37c46ef802d095602942db846b0202015c17d4e37877e0edc5234e35944a0eec5ab4e338c7217a2718d1590ec538be1db8c2c9c5b09ac2f64e2584d617ba710d19f0bc1387e2e0864d109e21042f08e1d94c6386e3148a609c33145c707c3b7180d383650f83bb16a1382e40b884d09aa1ba43264e0996b2381e1dd8a269c0b38141df83b71485381651083bb16a522ae51583bb16b9229645588a49c0718e42f74dff8eca1d8c39282809bf3)))) (q (q (q (ReplayFast.packedGroup 6 0x2e0e5c183b718312e0e2188a8512070edc32685c11879083e2b490d71706083c1db8c16841f3ae42188a85120644cc2b490d7086232dc1078d871959083e25a856f1d2220a44138819106a38641074b83876e313a546c2cf1d72387c5c18b8b151a0edc6054a8d8e222a341628431076e306c60e85170b8236dc3264b8b876e309a5c1c56921ae2d1e1db8c2493f309a40e882cf0ad202b475a828114fa3af426aceb91c3e02b42b49015086212d44fc8df9095210e43ce85b3080e145426a841f102a015441281eb036a44ba4fcc4b50ad202b421889f9168e1c446668e9e968f02b465885171cce3f6c5fa87370e721c4c3108ebb198527e625a856921ae10c46578ccf0ade1e3c414882d104e311c40c8891106a37645f989f9041f168c26b820f024e47024fcc5150a3237744fc4a7d85020edc61049a9890212ac53e42819c3e0a0242ace750f3a12043c9c445080638b2140c2cf058a10c442a828113522d1c5c58b91109a2a144308b7b17022e145c186290f252e4632685c1174e45d45d14b8b97122e445c78b9316ff18a48ba87931097212c42f4b478ad2435a542c4b5015a15a40488431109e214c40c882d225e06d40f5812709b2101c3ce8481088a007c014801715091e4e33c87930d8a101c24b879c95071c641e48754935302b42b4843117422e345bf8bad1762435c5d78a830e2218a44d481b51cf126a60f581e9024e08b48d989a88503215416284310b3e0a045a58211171629bc5a38b7b17022e0c5c38b42968f02b45b984b5168e2d2473f8b94968f15a42e0864d109e214c43b8819107245745cc8b470c521c5439a4b8b97122e445c78b45170f170431487151b9619325a5c2cf015a15a4048848d088a007c014801707ea1e7454283ab1bfd2a160f581e902ae040c53dc22501bd0a0642a859f015a2e845c68b7f175a2ebc25a8629050208445a587150e6a399c53d4281971a12d45d680ad0ad240542188675091a0a04222872508020fd4542879d092e1b1474e886090ab0b3c0568569202a0b1421890d71d6a2dbc75c885516f62ddc5c28b830b8219345a9884f10a62144420882d111e2e1c5bc84a90f3a1b6420386210f5d2e1e2b78541208237640da83c30ffe2d0a42ac56921ae10c442a84a90f3a1b642d984070c4214547058b7510ea1e8c5b948558ad2435c0568431170e12d45c58b9b0e222e5c5ca85c10c9a213c429881910aa20b419e912f036a07ac0f483b1024e07f426b91b307be14546ee89a4973715a45d38b9d0b8219344278853103238fa5c5cba5176e39c45cd4b878ad2435c2188b8917222e1c5c985c10a2e193442788770f463f6c3108625168a2e2c75dc28f03ad3ae6056856901221234222801f07ea1e7425680df0e9a06f437b81e903fa0ec275ace311cfa34141d584451d9607ac0f48029002e3a8611581569d3f1cdc43a8e9d902e209c26b912f024e06d40f54e9381ae1112541cb8d15062dfa73fc5171cce3f6a108c3d70421399e2b48e669ceb15a404884130836111401680cb01b607040f581e9026e08da733c87510fa205c71fc83922b9387e2b491929b0f12a431a86d8972f12d42b48e911052209c40c883522b92a96203879c951b12a47444a83975e2ec42b48b971cfe145c7488ed1080e209c093883522b529f60de80de94f72e5c537cfe70de21d7a269c4970d890846394876683ab1c9430f41d184d240541628431059e074475f81d50e12141451882111fce134c1df8a8314dd134e5bb8e9316fd0846384821109a62a3453e8fe7077e3a948ba884f10ee29ec3d28a5894f729dc28b8bb50f4629ec310872b1b0d1e2e3898db70f1529f61df8aa514fa2ecc7f38a8897671c4428b91391d212a363848b6f1fce2a325adca2907762d6a550ceb514452a365ba8b670f4a2da2269c4d3077e2a8c5508fe71519134e5d78ed51fce2e6a108c70909a63a9c5d68a2d1fce0842269c4d3176537c66f8888c9bdb145c75c4ddd82e2142a666c51718d92ed631387be954f145c6374a938dfe1be428449038e2e1a04327821b10a20f0c71f421b896a170c38b864f109e214c42a882d067a3b048974211976a2e645c789030e22145c2b78e91105a209c4488835103e15d42d185a10d12084410d880e95030e2c325c20102360722282c70908623f9c7558a93077e0edc71b8e0514a229143258765096a145c1e183d714660cfc38a85050e6e21d440b882709ae2a04897464b8a2e0b142188675091a0a0432584450b8a213c1fa88770bce188439c4a978dda135a549ceab145e38143848fe7202a0b142188e43152e289428b8727202a0b142188aa70ece0f5c50d8fdb10ea21343c5864d152628a2553c709058a10c433a848d0502192c22285c5109e100443b87051fb60d3450d4a9787762d5c5aa8517152e1e2c325864d16b619d4549c5bd15252a5e25a884f10a620644168ed695271c943188614950304bc6ee41d59d7e0744134901508621e9c0ea4a279d5629ac5138a73077e0edc7528ed3149129ce1df83b714a1289e7028e3922ea19e44278851109a223c4308a2f0e221d541e18a7307760f845138a758c521b1a539cb5916aa39d42e084b5036a3aea517ca2f07762d82535cea71c8507561628a790ac23fa43a686f70de207546988ea714fe0efc5398a751da629aa53fc6f114fe) (ReplayFast.packedGroup 6 0xec2091c1c31c9104062ad80071ba600da05bc48d0d7100de00380b72326001c01b80b7889e02da058c6fd0769020e6e68762806f001c0418ba1012202c425485b70e9a058c37b83af12da00da058ce050246020c68290d708620404058416383f207f41d94101876e040471b40b18106048c06d84450052005c0ac8401000e40540588203040e27dc1da40b19a0a036c22283f521ae10c41d783b3067a1bdc1a68bad01623a0471a81630b8228bc5508e390e2212d48138e9082c72e245d28ba702c62d22091c007024645c41da4123800e020c80a81c900520d5422283af01ba39f467e83de82030efc7528a511766291205bc33505ed02c622586d705ed00de1978037063e1b72041c091000e10fc21d855b1ba207140e388a50105021605582f681070cbc17a82f7015609740164037865e0ca406f4007800e387c01b8269000e0b14218828110a6240c4f6821110a900de1349015000e02b42b481d1058a10c416782811d6a3ae401b8a8d041e2e0c5cd854112a900de4af84d512ad001e1628431000e158486b8037010a020c25487a7144d02166a180068107001c01b90150ac2435c0e88431010602c43d38fe70dea0212058c007006e2e842b08e8b1cde029411c4083800e00dc80a856121ae0b440e884311722048c04187a7010b158486b82c51fce16cc28a808501623a9c53f83bf116902c648388f3114e241437288fa810b34c447f4083800e00dc5d08561059e16dc74581f90c1500de0808e4a800f0744218826903f6176438480b7088e1124240844b088a00a400b840302b217b42f382af0c0a1414177820d0162001c04280831bd236f46728037025e04a445a420d8e121124223844b0902111420185e70c0a2e5c25840b783f61c241349015059e074404280830862086c106850505de167c5188df70b4a22f43a680b70cf225744b98ded0899169604180851bee37ac31789410be618ec6fa459f83f61c24227874c8a0b07ec134859f0a0911364b288c1026245a210dc1fb04d20b3c0e884310756083435e844f089a37fc51882ef1c4a22f42d283ab058a086c4a085c51c59048e2008123048e111210dc083043619dc1df8e27117622e42b788c08d7b464c0fd45a592b2254c4a887a512b90bbe47b88ff11f224143d2890a843725c410d8960841b25b4106844d04d21e4c0fd420d83f609a4745844508060fd417741fb83a2021404181fb0892112c1068cd30e99083613481fb08920eac4b78481088a00a40e4844b0b4907ee0fd82cf04d229e42cf8a310e0e259c80a81d1010a020c3a6844f016e37bc6fb86bd1bea18dc6c841fb92ce09a480a81d10d7602dc74581fb088a029483d40b78162001c05b80850106113c6f58def093e204483a842283f7259c1348ba1059e074404282c5012210c474590d7088a037c014801707ea34140ac81fb03fa0f544558e7b1d5507ee2228029002e05645d08091059e037c1fa90d70862083422284011742405404881fa92cf09a4218896714f2167c7424a7984d20b1421887a714f125be16284310e9a37fc3838a7892cf09a44b38029088a25b62468e8892cf259c22782690392169619a80db0b49259e13483ab03a20214162843121ae38c473b8e7b117b259c4af896f117a255c4b681311da12e5e0638b96995f1c9c3824cad890212c2655c72b0c3d313e3148b7094e729cc5174c17888a12042354bf581b60f7a5f9c21d12fd0bbe2f682ef08d52eb60fc8235172f0724065802908892e4600980170392036c2224b878aca10648b04b7f909e21043d74b4b8052005c0ab4b47896a2a160568a7d8a2e399c39c47ff8f7e2eaa0e8c1d104d20a043ff89ed14df0edc5fc485594fa0edc6078b7f183108464f6890310a60a04162843116960844537885514fa0edc6078b87177529f61db8c1493db240c4298281059e15a41628b97232602b45d08431168e2a1489989ed22ea2fd24f6c431226615a45f98a7d0e222e2c5c889ed0a2a08b45d64b47968e0edc6138b7f18392e5e481885305020b3c0568569058a10c45a58a6f10aa2e5c54291330c9a1b8c5c8851718d12e5e5a38b97109e21dc1db8c1d183618a428b8738972f44cc1db8c1c968f0edc6114a7d99562e5c65f4903850215a448183b721ae305a481c9030e123f9c42a490390a60a0416782c5086229f45a38a85120645d41db913318712fd61db8c3c97e70edc6264b47876e2fea53ec2cf058a10c42cf8b47150a19342e083b7187526a619f835a90a70a0475e856923260a0442982cf015a15a45d08091086229f45f98bf51c5e2e743888b8b188e08b40f489a90f59311e1db89c297eb2e5c5ce4bf394fa12d41408853015a2d2c1088a6f1c5e145c7338bf30e7218a47ed8bea97e73f6c5f84bb78e222e2a5d6c569012207a44d485b890ab0b4405688551743007c7494853850215a486b8852973b0edc62449f9898e00b2429c3b7188d1ffe13481d105020b3c0568569202a0b142188e1f1d6a3ae44fc8a8d041e2e0c5cd85410f1f0edc6074541815a15a416285c10c9a0edc427885310a22104416888f0a823034254879d0db2101c31085de8a8315bc3c78541103e410425981b50d020f0c0f581e918221ffc39581930a252e6e38880ad08622a145cb91330ad22e4428a8c69172712a42d94b91896a3a7a5c5c12f2095)) (q (ReplayFast.packedGroup 6 0x19e438c87529bff0f7c8124df98cf20c9c53c4df7858a19226fac171171937be1cc90449bdb17142f5420d8cd208326f5c6690bdd37a638a90491a81378e80f873689772e34501872907ae0d340fc87f10976378628087048097012c15e44a1896a12826eec63904e217ba6e9c58b01c131c663889d680ef01dc39a47d98fd21f62107c447041e2d4a638c51918e1374633c8fe49b9b055c6234bab8e262eaa6e5cb691bc62d926dec0cd145536de5cf83ae996f32dc5d248eb811a008c4b248c5918a0ee44754bef8e221c543898bee9b0f172c13085ec9ae3070480d4d438a3a267a698c347029a09bc1b44d058b8619dc3244cd387722d42666c3b91559330e33c8719204132de06a82dc99632afc1dc8b5e988f03e41d88c1783fa079a5d9c6791ae11ffe3d187fe97630ec41d9808f173d2ebe046808f07652eb625e8cae974f030c06682370c112e965cf802d174307044b24b9f86a60d540164b9d811a022c0f54b9b846e07a207cc1e703d603e411b4b97982e11a25c9c30d05b92e4618c8760971b0d341eb872904920e425c1c43f00592d8633c881e96b71c241a985cb0e092ade14a8740826b170c34091c502692a86396828f151b1714318861694ff172c2e287f494f301d48444a31897a14942724a2f8cd2464a515c0d904164092513c3b715d528961de83b715bd150e0da8542940f0d341eb83b094070d341eb83ae93ef19bc88d42ef876e0bba4f6c7cf193925ce33a86da92e30cc415c496f8ade37624b6c72d0ba21c124b3c04d01f602ba3d0c56f04421e82124c249075d23064608ab892cb0ed41d8831705b925661de8ad8800f001c4a9c66b2235240e1a6853291ef145488647ef8e020eba3d0d08b0e6d18b627284070371187e7f587328c17172c13085e88a8319a42e2862d0bcd1416395870489030f4c1d744058a2a139a194cec3208104061ef83ae800f04041db80070cd60ef447b8ada837306e43d742698cea220a080c00716a60404107c3b91565040633688f6800f0ca400381010f4a0bbc1948101000e0edc3d241018202083c25483290cd6158400385b70c3e15843358e7c841f09a40808669041d09a6194866b000e09a43838fef006f150401b426984d204041948007080a2e84222802b07ea120435082dd0a0a15061db83bf0a8114163358fef0ad2020c37b8d05013612b447d4481888a00ac305426982020ca424085c1000e19ac3e18ba1012210c4282844500560fd43d086750d42191c16e8269109e020c43b83db01be12b447d8a2f144a145c3f748fb8ad2410a3f7ca2f04362d6a3d0c101088a00ac19480070c1719ac5d080910eca1d7c1ec83db0dfa1bc406f82dd1fde2e5c1da45058652001c335910b0de23fbc01bc2690a09001e33581011742024401b80071a0a39f4197448183f21f0c2188b95174a2e7c5a485170b861c9c3af86751fb621d44268646880b1c9c88543298cd60ca2201c3b715b90ca620184050e0e23ec2408fef065112062028707006e1d32202c40312a6040424087a1080a1fbc30548a7825e135a3f7c7110f4a2e2c25487a51d561eb41168c468f4b1e9455e4481973a2ec2202cb11077a2e32201c4050202100c22490d68807405431e86d90dc2229c24686b9088a1c7c20187410532186a01bc569006d1016080820f0202254c25488fb0f4210142b085b70b66187c28a848d0db224143f4862108621c443d18875076e1504116863517f62e2c24089c08fd30edc4ac44058f42254c08090150862158425485b70b66145430f848d080a1f664798ac0880b240c202890a8c3f2e8404884450472005c07c87ef0fd202bc37b83b50762089c3ec44058e221b6431087a310ea1d34413884d09021bdc37886f3225e06d41da82c504923784899861f08091e864a9810109523a242468239015a00da327c3f50f4112062e184b5104e2134434912f0902193a4b0c1b512bf0b141da495192a22d5a4aec33f10d2459a4abc5c10f4621d441f884d0bc20b9c899495391ee0404218890712ae254a4acc3bd15d1254e485895316c22ecc5ab495792ae0edc1de8adf17662ba24abc3b712ab0ef456e495392a22ecc1dc8ac092a30ee455b490b96aa0ee455a4907920624161db83bd15d5240e56183b916c5001e01b80070f1123de01b8007066a1e22240c2c511ed083e1078481088923ee1df88fa91ff1c8438240b7914e02da47dc1cb006e09a247cc561172523de0da833d07690406335810091e70ee45b048c187722d6245ec3d50c8522ee0e283db0a9e1bec3b148b98b7e1c4c84248ab8bde17a420d916a9093212483b48a7a1261b82452c6390dc12156396838c90a714b443547a7898a1e5a3c9c3bd16c1182e59a83bd175d04063d387930c16156c08081230a811f2e1de8ae08f4f0edc3c947a587722d723c9c60b0ab6048c50f46e587722ac236bc3b915711af605181e91d4207aa305c101077e09a2302c4a90db1169619c90ac8b3f1c743af4541877a281a282ca03077228720fdc71303f513562ae8dd289031204246844f8c721b62226c7cb04b109a61dd8268888f0edc200c3bd15b50ca651583bd14250bbe1de8ae4850316f4382426987822aba12ec32105e9086e31287be84230edc512420f88060fd431c85e6841b171431685e883f7189439a41f987ae1ca43b141d18e06) (ReplayFast.packedGroup 6 0x26ec26b815f2065302e430803d15f5218601e8ea486eb0dd410742e79c42218441f884d0d160b9c0204401877210025bfc447156523565bf804086eb3be4393803d1de60dd2206cee50e710dd61a38dd30e4e0dd432a9143036a0b142068b0515fe2b6c56491b7131608847f9851d10ea21f442686c1107244cc29c85a2881b3bfc7408dd30e4e0ee41a3871522860b1432a81b50e1a246c48b8c0b10ee21d436090eb182a3984314825704a610340dc48779fe63bf2360c827109a14fc020856b0cea1d9a1bac3470e1a374c1e18e711df62c1446a8adb1592170438a91b7131608847f9851d10ee21cc43e887f0fd620e43f985a70b460f942b680f50d821bb41ba837302c214e4326823f010d1b0638a8adb0b8223541108ff30a3a21dc43a887d10fe21a441c87f30682169c2d183e50ae215b407a808700821b048758fd8810f0bfc0434f0181ea1b04182c3050fc53bfe1dc8bba9dfb46dc4dc4efb87722fe277cc03d02fd3bce1eb8eef872609224aec71512b91de63bc8fda9dd71ccc772cfeb0d151d4e1dc875316362c742e0862920960e847f64ee38c521ccc43a8ec3907e205c34583a109ad30c601e8c309d830ee456b4e61982a39846094ad387722b4a73ec3b915912c664dc83b9131521de42788771fe605fa1c4cb19077230a2124c34d04920e2201ec03d1cf1311e1dc8bfc9743009c5d04b5d824e06d407c4a25944a2d5a55cc0a91a8d25465128950937b024484e49918aba11ec4b0c55d038610fc3a18b9e90bf08dc75e4753937a0ee44c743ff836a079a1fdc2210a32168a1d0c12704a20da201ec95b07f600f436b41078f962ae201ec3fb12b615a4083803d206a2ffc77589f107420d1c760856f07721d4c4c843fb8ad246ac1ff83fb074e15a48d58dcc87f7041c01e856923560ffc1fd8e7d0ade0d1c1d0903510be26545738753160d217e1dc8569235630141ffc3ff1da2217a1ffc85f1d8615a401e8347074240d44aa856f07722bb41ff89930ea7088428c85a3106a205c41386830942049c0da8c4687ff15a4761885f206a00f41d089550ade0ee457683470e42170433c875307fe3bcc36383e10eb2222c413884d0942258432443ff8e421c1c28a8eef131206d411083ff059525561dc8aee90bf3b0c01e8ee50742255456c852d07421c845ae856f0cf20ef47718e2110be1d4c7ef834d0e322cfa772cad91dca3bda5aec3bd16b93bde1de8b509dcb2b646018ec3007a2fec2b783470cf21d4c3908ee51c423bce310839f0e8938862e086c705c60bac71080409dcb3b0c33c803d0ad240d45fd856f17f212d41a387210e0e145477781b51dc93bbe47580f9076a109c09382c5096600be017804096c70ef45b14ee38c420e8c3a24ec3820e39d2760c3b9165137361db8cb0874f0e9c5af4959877a2d52482c90516c521e61a386d681f3079c07c80d903fa4092020c5c10c9100f62ae81c3020e1c1c390847b01c213142c6856b2256010421f8427069a2e7c0548dff0e8600f40f44427884e25923a1c141015207aa228c55d038623ac70f8225145611422cfc55d03860d1c32a88eb1c3e28ac0fe84518aa211440f444ed970e10445cf43f9876e0e9a083c10707423b6a0b1c3b712b1041e08383b702c50e9e1de8ae682c72564083c163206a041a157c8410d15041e6e9810702c71b945a8410782c606f40da808d0e0e3fbc38e895b068e3b8c1d3839f06c60d943fd874304a20abc0ec81dd0c420aa431b851507f2167c2b584ed0b22010438280df0b7a041c24b88790b420ee441a883f104e17841658b0e90f321e42f089f187722c0a43cc87910890e9e771834702c606f40da808d0e0e3fbc38e895b17f20e9c1cf836306ca1fec3a18251055e07640ee8621055218dc1fc859f0ad613b42c880410e0a037c2de8107092e168441a883f104e17841658c1c87f319ac2b48ee913e21acc6ab84871d420fe423143a78a3226da0b1c5691d8237341aa8ebd074e058c07c823702ae0134065801700aa11140818462874f0d4c1d38ec28b1f163c21d85509b9b37344b24eed983a3bae1dc8b0e9dd312347064ee58a7e20a440c84d7024e46f2771c3d9205a0c648a147cb876e1f2a76dced11dad1b5e76d83b70dad3b6e3e58b588f4b0bbc3d24ed987461fea76bc95916a13b561dc8b229da70edc55a495592aa2d52768c3b70dc93b3e0e18c46880310045a94ecb873e1fea761d02d06320b72760c34720360e7c8074ebf8a1a143c24785949d7b079c0f4804d02ad3aee7f187369d73101c8274eb587860b148a14ea58772301a750c4c7195d3a7e38a812720953a761a391b69d2724ac1dc88e69d230d1c1cf914a9d1709bc2f54e89898e1c12446c56f0e22145c89b8829111a128482081b507861952742c40708c130c658f83b918613a061dc8c129cff0ee45764e7d98460ee45894e7b904a14fa606cb010772303273ccbfd1cef0ee45784e7598120ee457e4c49868e23ac0168cb701aa0f7c8a14b3798920ee459b4e7198160ee457f4e6f829209e41b44e4b95de0ee45fd4e49873e1d02661cb0b19862b2271fc05103d538c61d187409c5f327c5f18c1f1c5b19e45414e2787361d12712c6fd0e81387e1da91ad0761386619386c69b9b00540138dcc9c1706bc8a3475390c2217c4268fdf0ea61d6437191c48e33))) (q (q (ReplayFast.packedGroup 6 0x6f412883650ace1c345d0849b0e6e21d441f825f04da0e4c62484c109d2101c1fb80b30e5627b212bc14d06ca0da40d58567174223ac1c98257128a126459b425784a2095c25e918109d2145420380b3108621ec39b8715158d095e12884bd230213a428a84070166210c43d87370772095a24dc515230106ae0d5874f029a0da480d81bd06ca159c5d0825f04da0e4c62484c1082213a20d5c14d06d2159c5d088eb007a06ac59e88e7093106ae0a68369007a159c5d088eb093612640d5449b877224aa24cc26d04be1c3423d8fd309d21c9c1fb447b84be09b401641078a2e041c4468e4a820f1c440e183b120360f0c1b481270e6e21d443988171fbe135c08390408813406c0ec8364843f02542048215078e087c329847b0a3a2c6223dc71108f63bac128837c88f7194c388862508f60ee457f87a1131511ee38688eb123230441c9836306ca0e246ab421f843e147477e83b9236e262a10fc5c10e2239c42b7840b043e1ccc4ab8bb31fb221d443e8431107e20e42ef85a10ad219ac75c440b95b62b2471d8dd8843f46dc7388eff0ade18a438883b910ee246c48b89b910e621f47ef8839208215d42d185a1079e0f4410f440980c2070c80d900f01c236f41c98e1e878f018473a42cd87be0c7c18d81d6842b256c01e821504350abe01e8b72842b00f410a82cd055d0e862ae81c300c21c0c1a6835522ca154c23d858d1bfe0354064896110bd0b3601e821505990d0e3978dee859b1fa44794215842a30c2165c66b08d5085677c834711d600f403082cb0ca6085459e8ae9132e14641108343162a15bc2d188350ad2205c413868316ba128210ac03d068606ac16683b904290e2626391c6842b194c01e892d125230944e3856f0a320e2432a9143036a0b14250882b104e214441a821500810e2601e8c250ca6271c28c856f125224b41e18389036a12844168827112220d43ac82158b46168433c86890d0e085410fc21f101d0e261a3901b06fb0e4c8074343868e1c340e186552036403c1be84c5084d0b2e1a38ef900c200f41658861167a2c545748ad70ade0f246ec8343111606d440b901b06d2049c0a18683132d0d0e2b784a1210e40da165c34711d6070c70f8a2b01c1041e2b584b322c90186030810704a7256c1c4410784a601844ad83750742041c4ad8343068e145c5678fdb10ea205c4138dd3161e12d426b81270e4e0d941b4901b036a0b2c2b5840b0ad6237c1e343a184a6256c030837507420ee4204440d876e2d22204c3bd16b10e861dc895b06860d1c28b8bbf0e2a374c60e913710520e8480d81b5059615ac39384090817450c8a0876688130d1c28b8bbf0e2a12d489b88290742406c0da82cb0ad6248439b8875102e135c0938365078f0e741a38ba111d61c34840825f04da2e9426383fd0a250e861a38369024e050c82589be86eb27c4607434387ae1ca4777425380c2256c01e821b964e0ee461d406180c22544030870d0686086c25d8acc8437086c030834315be2c6c2e08dd3161a0d1c386825306ea43ac58e43758e2a1aec3148fed04a20da40a1875286870184623425380c2303210dcc3100c3374c0e5837500c2094c1d083430e4e086c1db85170e4e2b9456e8341096a37d45038a03130e06d41628b8b0d821c4c43a8ae30e721dd43148ae68437145c55a8abd096a0f1c5568a07140606d416286c110ea086c39c8abb0c521dd455f43c78b821c547ed887510d20cf41d883af036a0b1436043438a2e0f0c1eb8133076e0d065728add158a170425a895c8267145c55a8abd118e230c5578aad096a170438a8fdb10ea21f443f881710d220e43f98d4109ae0d041a1840908161dbc3b988110f5604cc11083e50b46169c2b8856d01ea127c1929076878b18a417343a187720ef41ba806116a10bae1dc895884a700f41ba806104a60abe3f48ac084a700f41ba806107721e4a0afc6990f861b6c85786d880c3374c605815f055e01841758b1116661dd4595862504a50bae6e98c0b02be450c32a82af00c20b140da85170e1a1c9c17584b504a61b0431288751fb63bbc56a877515a10bae8758b1280c3374c8a182c50a2e0d1c314825315ba2c440308df5171a26340ae82210e7221d443e883f0f721a2c1d0818c80c3170446c88dd15ba18a428b8acb00c21c547ed83c5078e0f8443a81b91b622134204849b09321dac32642af8772302c0af82af0e1a374c17582530c4a19ec3ba8c04855f0ee431482531ba60abc61042538caa06d48a18517096a094c128824305ba0c643b2856b059620a442091370dc61782157c6290caa06d417386750eca15ac20684b50596094c4148251055d10366e98bfa82bf057c206870d21d62be2206c3d70786374c3148af700c3145c03084b504a609442064373908633da030c51706ae2b2c46e87151fb63bac43981b904a21fac204840b04a61bb425b837300c208ec87c415f8772057a175d0eb1845057e0af870d05d519ee8758c3e85d743ac602402f868e406c1da8369058a049c017415f87ae374c0af83b91805057e31483c30a2e0ee40af84b504a6094477582578e2a2ee2129c517068e0da409380330e71057e3148517068e0ee4173867d0cf6247c48e8bbd0e2a1ccc775887510f621cc128825704a60bac40b91950efa1fac80783690d920e7420481270936) (ReplayFast.packedGroup 6 0x83a030c095000213b420087a5095613b4205806111d6007c2e085390ada12d41dc83f112ba232c25b43f187e2007a2b6c01f0772236c25b45398956018429c834186822aba29cc40b00c223ac00f83bd07e323141f84401812a102c475801f0802235c25b4401812a13b420043f1a1d619ac37883a107e113b638690ea896f160c39382ee878b100c5b14095812a3b4404a8ed6874f37341d340958002116c04a83c5096d12ee23d8362896f12dc25d8af9077212da25dc4ed0c520ee425d84b51dc61c4457e44bb89762c5a25bcc05180612dc5758add0e2212d477144b7880630221e2c3c5096e13b61dc8af6896f300c1e2c4ab012a0f1457c8ac70e2a3b8c25a8aee878b007c1e280f98772301204ac09501f212da25fc67900ea1e8a25bc4b7160e2b6c5858629097719e472383e114f112de1dc847f982a100c60c40f988fe12ac205801f0e1a23ac58388d7159218a438a8fdb037221d4203884d0b06220c39382af0cea3ba402080f912bd114622881e88957007c24cc3d7220111fe00f847f078b09a41e2447f8772305222dc02f003d0b9e2c187c280030b9c00044518ac61d3422d87ac888f14ac11684d082af00440ab8b9c85cf0d1c76d41338b0611fc8804111868e083a017c57901c1000601780010591024e33c82e68003007c3b8839b000205fc3d24001812604cc00f87210a521cfc2b1877121ae1c1c5d0817f000216d42dd856b0956116c70f8d47036a049c6eb81110966111c26b88151cf62bba223c1270c42135c40d881510862094345853f04aa2d9a000c7210a521cfc31087710ac646ac383822d045e089c00090631c3e0ebc31b81db058a12ec2c08ff51c1a118c20388d50f5e20f44228fdf103a35042288681214d024e04a801f0ee20e6c0bf8133003e1c84294873f0c421dc42b190d723561c1c5d08447096e0ec41d781b5058a12642da85bb0ad6024a24cc1b50e4214a439f86210ee2158c8d5870720c6076c31b84bb0ad616047fa8e0d08c6101c7fb850f11aa12cc74d8499161512ee39085290e0e16cc6dd850a896f007c2b190d72356111c39085290e7e18843b8870708fe15ac2558e1f07be06d406482fd0b76024e24b845b1a8e375c08884b30932024a088c7050a1e04443018482893314fc41488410d16126412a84b716a50bf6116800082ff007c1cf87708127330c583402f803e160c88081f908fe0bf400f8583220207e423f817f0fb2374c00f8583220207e423f840b11d60abc4418675012612d401784bb0f5a3a4c05944bb845a08bc0ec800106c911fe2b185290ee211fc2da822f000112de29f882d1122376473e44ab837a36f2091c66b003e070c091801d12c9048e2b181c302460ec41da87f90af615fc321449984a209545c2839f06c511467178ca2887723ac00f81c312ca1fe400e80df087615ec6ea44479ce22e8400f85630386167c2288e1f044e3af2205c3db037a0ec21f8c4a905de161c06f80a30fa10e861ec86a10ec10bbe2b191570ebd0abe1ec83af06321d9212bc8d104a70ee4488421587b22e441d740f98ac602cc23181db01461eb42c380de816712ac25180de80c3007c4758563038615f41d8896511760f6400e87f90b1e037a01ec70309d9007e01e8253007a256c00f83f11645007e01e895b10f200f44ad86d7016605341b28393016605341b484bd0ace13a402b88eb206203e40de91810a2a0d9425f870b17420184605803d12b612dc00f83f709761c3c39b887510e63bb44268fdf042a0ee4567896f1651085661e8135186902ce0308c0b007a256c059813383861314083825712ca0ed4397870d049502ce36b80b31dda0ee4581888d165102ce6078c3d111a3072030c06112b600f443c406192b600f43e5803d12b623045d088eb00c200f44ad814d06d205342b38939093100f6059834712a200f4177803d01660d1c5b7403d807a02cc157813302c60d341a382150742242c6698aaf15862ab41e483c78ade0dca1d0c4cf0b820d341a3833d07422abc55a88c711862ab41e38fdb0e2a088443a887d10fe213443488390fe6168c2d3856b0ae215b429c86470cea1d941e18f0107c908568188d42826702cc157803d069a0d1c03081330d060854513856f0816145c223440b876e0d042054683877a04ce03080b3055e00f41a6834703961a0c561813315651a0e05983a1868e334a157c3470d060e8201ec2af007a1fa2157c0b3068e0aba341c34720622e9c2b3834d06aa0d4c3818d830386154c6e9858d01f237fc0a580d5170519f639587050cf7173c6bd44bf9b06162c38584bf0386109c39781068cab130425b45e383860ec212bc257020d02ce0598e788aeb18a46f88b6089771cac6c040b382c602ca24dc3b715b1100e33c83c4865321d443988271fbe0ca429f43c7956640c44c240b381662ac40598cd286e71c447294133955e04cc1e48aac85d70dcc2f042579742070c070855d076225942c6858907a6005400e86bd0135087e8e3896d1749041e0e1810701c10856175840283570f5c3948248820f163470f40b3816608541e38107043d02ce0d5814d06d2406c0de81b504a20d942b38ba104ae1d3c38880b30ade126c25bc25f04da0e4c624449b898213a427384070a2a1cdc43a883f104e178c374853e816706ac12b87110e9e05341b4901b0386)) (q (ReplayFast.packedGroup 6 0x19623bcc72b1d191dce06180cd17351d4604887508edf16542a4876b84160ec23b3c1c1027607aa3b2c34f098a1eea3acd0b70aa11d4e1e28796861b0c34189865884030d1c1b2411b8402046c0bb475187ea00b22cdc6ed1cca34440c08e3c8b33166c3a885991ed11bb63768d2d030e3ac2376c17b02fa354a08fc067023e27e2360c31f0d711af6247842e8d13145428546838906124436f454f9f563eec3a88fbe837f06fc2a7426584ca15c434146878e5a0d3c382468382760d9232ac3f30ae1191e1c6811f0e0910e621c8fb48c5b1cbc74646038bd21c041b1459f8bd21c042e485cb06d2163e09d802c8af72bc428b8aec8ae30d241a5802c88ff105423f434f869e15c227ec0db085d13c627e84f10e0915c61a8802c8adb1ae436f45398a72272c28e8c508a73146c28b89cc8a5f1c4475d44a3876e2dd224dc7110f0511fe0a6843a88b731c462d443b8f220da41a4802c88733ee43a88fa888131cbc26483510e09100e397904487f302b43b443f182e20e1a1f0c14306d50f168c4853486a7301c5fc851717f90ca611685b8822f045c08c8704862b08ac53d42af83d206940f542278ad2447210fc73521122eaa107c26b05f107666f8881e82ff0f2482941238e12199c7f740938ac61d32030c40906c500760008515003e158c049834d11d605fc030866b095216ec2d9820f03b60ed44b282d7003a0c52030c0010a2a024c030870b069a23ac00f85630d7e12f43978533029613942138b2f043e10440ec40618002024c397806102462c14113851b1326194c3d242278a2a1ecc59a41238002024c03081230f4a3a0428d86530772270a030c093000214540308123044e0abc28d835306520fe455f43298a2a018456c8329120d0d4e3298995130e2664194c6790c5229e418cc3e11fc90abe5bf86530901089e28a8061044e0abc29c83b907890abe28d851500c2194c1f8851b07720aba113c3b900c211fa091c0010126048c39787d90a2a1eca0bfc34d003e070c0bf87f9076a25941d884a3003a22f20bfc1c3076a259419482d70875048e28a839715f614541cb8ea480c30d34475801f14060f5c3f8840b06320182049c0010a2a007c2b180930cd612a487585bb0b661bdc113812302fe387c0ed820f88ce08e421c900a82ff007c87586f70246089c11786f1095219ac1d08587137a0d4c0ed90048127000400f809302fe100c1078afd15ee1c4429785150ac6126a107c0010a2a024c0bf8403041e116c1de8b6e88b7007c22d8711077a158c6278515093712f4316445b82fe241a201c093000205fc22d84030f4a241c24d8aaf157e2ab41e486291ba1100e22d80930002100c3d24539877a2dc2201c17f120e100c1de8cb088b70d1c8db845b01260004240caed0a36262222dc347012600048db819288a3315c28d89d283273bec28d819287e30ee44e242af880627220bfc01f0ac60e040bf8515003e158c2c1910109a2025c1ed83d9045a0fc40abc02102ad05fe28a801f0ac60d1c475840b0b06444c15780970165024e0bf80930fb10ca600f8dbd044e16e2049c09302fe126c5584093865205fc00087a50a2a1c8439f8621077a241c0498cb0880319dc621432982fe0ca43ec43538762259420083b4865304cc00f417f82fe2bec0bf8ea484971cac30b4193877226da01ec3b911a100061948001003e158c0c9873104961c0c1a9834d0a72139c272814502960e9413d84511ee6095422d88d10079116e1db88ce88a30ca412583530002007c2b187030a72139c0a5827b03261cc41a68145074a13947b9845108b5082628782090a11116e477803c88a3023c04588c91f1a0ba4709424b80021c2c875845a83b3175c0de81d904961204228445b88b6064c2b8801f0002064c29c83290ac61e942b687388ae30ef4297445b8a72064c19480010ae2116c3d2801f0ac646042e08ba111d61c2c00f8563029612f439784e5165e101c6c0857b0c4a18a45d4457b8bbe3fac3ff445b90e2116a2b8c3290f4a14e40c983290002007c2b18c4f11de116c6f2856d90ea20fc3d784072219116e475801f0816116c1ec83f08a730004291801e8a5f18a457c44b7858a12da22ac1c30aa5064e19481930fb1114605985ba88030074321433d844e076470f4193867a000400f856321ae100438186fd06a60d541a684e709ca2e1c39f841108aa091c2dd86371fee064c2874401867a1ed400f856321ae0cf420080010e16114435f8a3103b211542dd44b788621932255c63f0579129e06480c707bd087e475821e88a3007c2b18e1f1b7a089c228445b803e158c475840b075e018416b83190ec21bec2728b87082232da030c06107e1100600f8563070200021f8c563016616cc2dd858722a50d0625384af01350cf61948001003e14bc3ec432982220002107c347029a0da480d801f037a0d945d086551b250446060801e812b2fbc3994061803a0b72000c061068e1e9403086f721d60254030834d068e0cf4000811108b60edc2e083b9156a2ab425a87150ef1044604a8061069a0d1c19e8001003e00bc1a08959096a0ef42e08b5f167e18a438a88f4812b0444030c061012a000410783f10802007c27681231da6158c25489070e221cdc33584b510ea0ca440b856b1a82001c742440187720fc656c809509da3bda107c09509da) (ReplayFast.packedGroup 6 0x1fec4a6400d811e02348cb400982f625340d187070c42060c39285f10116023c04680e7001a018c14a829905e600243ae8eaf0dfe1c04213400980120234078823d1a6603a46b240f1811e023469b8d8501d311e485487bc81cf18844cd806305320e8c072c0cd0116039467780f101ea16c467a40e581ce03a40728d8f0b623522031c72506f10036310808f0346084c0468d3702d2022c67683ed08ee1c942f88063019a00841bc82951ab20e8c01d8177001a347a1bcc6210d7105a62f8836d06f20dec0eb8d1f0eba043c0b48d848427068c1f684770c42266c28a81830e4a17c410986b885db1c04432421380c603340458021011e02341bc829507460a640bb82f3042634e46778d5b1a4200ec006c10f001a3532109c08b04260b941708ce88427033401081770186225c46788cd11c2021c000821302c208c468c41a38c42266c28a8183019a030c048808b011e33cc6bf82ed0eee0a546af83a3053200ec11e82e905e6363444b88cf11c2068c10b8001046235423bbc08f012235fc0468d3f0be202043108d6f03ae0c1c11f875d21ce36b2176c091011633cc06680e91bf636a40d785b084ab33b46ac82ed1af1060e39285cd131105ee310818302f609546ca46cb8eba2eba12ac72b0116023c4328701068e186c14a82991aba0bcc12a417b8c421c7c3a0871f011e35f4045862107461ae414c829502f6362c1798d5d05c2225a35cc08d011e186c2fac701076905ee066802107360e8c0bb8d27073e023c6be80c30116188414c82951b160bcc6ae82e111c217746d0852902f608dc6a74183819a030c0108943129a17d435c86cb07460e7c1cd81771a4e22840bd8d4f0d1a08da0bdc021002205ec0c18d0b10c63692365c93b0c46252235cc08b0122004404780231b4224ec2ee8d5d073e0a9413d86cb223917d631087fb0e82034406780230eee1c8c35c82911b4e17d46b648ab8cde22aa53dc4890906119a53cc66f0bcd29be13383e09497159420b8d0d0f31187e30f87ae947719cc7f74a318ce2464a515c08f01224382513c26705e91d263a4852b0b7503f607e804893e31d2485b808d01bd27b628d899e93d70ef424049d394de2d92114c749045216142da45798de61d1c2bc454d800e15324e6c5912215272e28d89d50c52273a4e4cc530c5231624dcc5170a3627a2350c6a10db5266637b8864800b001436c4997885a142a4cac72d0721264e248851280ef170c33b862700ed0976162825c931f0c84180498d8e16445a4c4c6a30c29260e13586710bd125be2b2841709c918b6316802c800b124c002486f888637523b5c7270b261d8a227c669089d0816102876a87c71c94351861680bf017402f80631a4d0c0e1f1830310dd25b625e89698e5e05c4287481f8ade207a4b0c5570ac607224aec4bd22d9256628b8de892af1afc2af852300aa13924a8c6790c91048633382d507660ebc38081211a7619723c1c5cd0f0524b633785ee925712a488849298d22448a2f2c5e51401248635786b309261d8a48ec91d1b89247e35a90df0d6d247672f81cf1c9900fe01f86c884ab25a44748255121120c618f86b4831720c40c581811db924662af9118921738ac0c08cfe91eb08f417080f691e72a1c4be8221149523ae4758c331392086452948eb91d62a3c10b89ea91d7088410e898291cf171472748df808a0ae246ec4432255236e38990c291b310ac1a7840291af15c4016813906c910ae2e7842b0c3523560a6903c91971c0c37e850c90a321444c78517131521e65848b1f0a32265a428c51d0a362c02421c5cd0c2d1f4e2b291788bcb377c3e98dda89b303d4239905686031704421885110f21782001c301000502fe41f88170bca0d6426c40b987621bdc1d9808f1fde19943399024816b0b64167801e801b02fc05c80b500190fa623883e8884711dc1f6842291931a4c36d48c78d261962462c56b0b4521c61e188709187173442f41d18386074245dc8bb072109fe13f85fe918337644a748bd8aba3b3a45dc3c306e522de06b80d50cce19b435948918e4e01ac03384c50b16144a01fc03f0e6922366b585fb1b2903ae07680eb07c900ce019873290f301041288877858a0bd2438c06b00d2019c39687b50e020e42433c6711a1a17b2430c85f05aa1fba42fc667229114a639085288f0719843c14227815a089a22ac55d08a909de33982768f3319bc8bf44658cca1e620adc55702b5098e338826288c711943a58462908b024c00f45298a521cfa420c26705f520f6133900e906b09442f2482d877628ea415c6691c651a7e34f9154904b28ec1dd8bc2800b0c4c00243818abe0e021b8c3710f4520762b790369037014402a81e48ee70234045877288d3022c0488468902b12242418460902305cc28786bd0a19203e0b9838c87170e2c14a83908c5b0d3c316416b82d60e323ffc669083637723f8c3310d2e1b7a3f5c70921d505b65cf802d026e0704264816c8fd3172420a85e68fa330043408c028f9724241db892e8f771c0437c838a8513172c1308289049d1ed6396861a8f67372c1db835288ff107423f47ab8ace2e740a28ba684c7172c13185e88f4300b40e08bb082db05b40924797869a100a13cc72f1d11099613c8264861b1a5c18686dc8af31a5c32c415b8af2056a3c9c8671a9622dc68447838d22))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc38241cf84820b0a0c2cf531a96061475641bf877628320ddc85110f1068e1a79184831305d4397850c830f15740df417b8ad211820bbc587221505a6071845e82b301540ac402180420be20a8c6911085043e1da8203075d04364be8a6d025e28a2074c3b907762822073c4bd0a09002600480e880db0534073400980da0022078c28f058103a6469800d077a23c2073c567173903960a18b9c804719bc01140c3896a04ac26b4091872640f2043c08b011e19b429040638116023c29040238aca105c23440099292003447880090c4218a4313893b128617144c183bd11a5008600880230041017e07a88f480430cd413d40098012253200cc0d1019a02440468758801300240088025004600843fa86210e3e1d0404380c30032004406686210e3e38c411b808b011a0794010886b0a4a26ca00cc71f0c4238c438f86210032149439f40198032002404380cf019a039402f863309e61f0c031405f819a00840bb80c3046a1c7c068862109623924008802102a6030c03f808b011a184c073805f1b92394473188871001017e48a88f11292228445886c300bd039e045808d19fe34046708d071a1e073c36188be81cb030c00480cf019a022c0478621175e0f7c3fd899b054a13cc3e1833b0ce60be2043c6210a5224bc00680e681030244047865e80130034004406d866a022c04785aa801300244a6808101d203941d18087019a00840bb80c3002202340a88231114201b4078817d030e3a5a078c90b1c81039631087fb017902063108853010102f606780cd011e023400c83df0765020604080878c12188406680c30a5208da040c0cd018608c401080cd0c42020430980bd02ee149404340bd8a4a01b445081890dd9021e3918e268103004401081510122022c046808701021f9405e83bf113502f648a80cf0116008c10b8dbf1cba038c018839b0b5217c42fb82911cb1021e45483b71159017e10b81291cb5002600c80090c42017c04385c51306033c061833b041a0a4c0b44087975e002431080c3019e039402f833b0cd203341ef8087054a02f2043c00900be021c0678023052218843fd896b1ad617dc6ca40e5801219c4045808f041d021e045808f010e19c41074087856200343108086817b0bb42f44087811e02341da8e250425017e5d7805f0c42003406780cd018600441ef810d0f9502060e9891c80bf068c00680e7001203c405e817b0346033c01182911456033404880810042023c046862113363b640bb80e5021e238c0dd805f1b1636346bc8d391ad2348423b8307047e07cc25c405f80be002451585d901220204047808d06460b9419380871a6e35fc68f862b03e611dc42441bb8122022c040808f011a33b46798cf119ca33bc6758ce3047e11dc0f98424821f022c0dd810f19e217dc67541bb9b1617dc6b4410f80be034406780910102023c04680870be617dc6b38d6f1a6a34746bb82e505fe11dc0f986b30d761f8a043c05f0122023c0468da31afa34f46b68d27060e08fc17281f3021e239416380870fba10cc83581ba8347002400688ed01e20ef4467417b975e033c06683de817b002431080bd02d203c4006817b03ea068c109c909077a23a20fac92f119e1fec14a81f482d3023c0468169076905ee047808d053e0ed4712892e817b00242e28baf019e033431083df0e4a186c07880bd053e1fec0bd40bd80122ebc06780cd07be18842e287250c3603c400687d90ff60a5405e81f58116023c12a81f519d20b8467741f585ca0ba46ad41a394560344067862f034619a435a41a38b8a1c7c30d8ab7113905ee1dc88e881e3022c04786ee80130024078894c82d31bf46da410d933604343fd40f18e4218843a080f101860044086c1b100fd03c631080c300221d141d1807e801300244a680e98c42002a00cc34d10c90026004817b019e033400c806387be2eba00cc0cf00460a44048808f0e9e03a40788d671ade00646bb847707da17cc184868f00c6215a078c5f7128503a607485f712d617dc31087fb073e24941db88fc81d3033c0118291011a34d4066802101d234740bb80f1021a340c0ca8d6a81e3033c0118291011a34d40488d6f175e1d746ba853b03ea03c2074c0cf00460a443a780e90d9635d2078c0911ade0fb423b808d1a6a06ec3e2880d086903a60468d3503e602446b783ed08ee14ec2bb882f101610d2058c0d1019e024404787568033359c3228d768013023c04680b1001203a4078815d0b5a2192004c091011e02340048dcf0aa900260048baf02d2188406880cf019a00640618091011a42dc4f885450e56023c04685f5019a186c382837f059905a6048808f011a155c6e7855281e317c40bd809101e205a469480e90a6e0fb423b861881d3002431080e8830712f4291850e82d30024310850102d203a6074894c82d30244046912a81e32ebc0048091011e023431080f11a6e35fc68f8d850a76060a078c0f10c4200245d780cd02d20b34048837b1b2d060e06682cd01220234396837b07061ed437f85550e82258a0b4c17b07da11dc5d780090be2186431083ed08ee17c4066808d0852201482e82cd06da0e0c1428d350a7635d2078c5f102f602440468d171a5e34a429d847d07da1862074c0d1019a14a42ca40e7876e2422004c08f011a00241d94063a0ea10a2004c0090c42) (ReplayFast.packedGroup 6 0x1e6c7fd8ed0801f04b44408231001e227a118c6391271003e00781fb8cd624c448c888101a603140358069126e225411b851d1e923d8c2fb8f6a801f101c0fd800f1a2907ee28d888101a603140338065126e08dc3768e68825b0cac25588a30bbe251c01e8393122207ec4398fdf121a2a0c4a7812d1102034c062806700ca24c428d866b110a2224118859a8bbf00f40fd832b095621cc7ef83930cea1c4c488890d128e1f4c498851b0bbe225c0be904b012e24d42b5889111811f4e33587d28957220444f432b83f621d441f85d90e6217c403480650d76376c128832b064212aa44bc06900ca31d46b945df80d601a403385df1d890cae35d81fb10f61df431285d90e6217c44408a750cea19fc44f863f0656253c28d812d1261221e389867700e9220601e839d11450fe605683f890f30d1c2f1486b877622ba01ec9111132244480783b711de099c01e48638c521c5403a48578cda45e2195c06b00d20caa429c6770d89188e03580690b9a1a8c0ea45df8bf63b9a0ecc06b00d233ec655862103b116fe2df86230bbd214638184cb05b60ed2424c0551c7d210e2308fc6906b19bc20b85651a2513ae2b384ea905f1c245ad8e8e8fcb0d443f243dd87ba1daa00dc029003602446ab837c8a9702342a5462d883e16ce337889c8a1f1cbc28788930e0609e613c862c899b1c14265c4cd099600b204cc7630b6a02642d941599b5605642f6480d8c76002a3e7c7130cee07ec03b88db00ea21ec47a877d01ea1b12163c6770e26170431487cf058e01de3898076858f3fb403a8043047a0c9412c8881058d202e1bc848d10bd201e1db8b7083e70efc5d141ef83e63adc0f78ea883e707cc0f88ef490070b548464125838e133409248019fb63f8454147c5976a44ec682473b800e0cda350c7c520051a3e262850c82630fb44c081311355130e5cf8e1e853f3efc7b98faf053e3e0a230c6a10d1d108e39d90a5084503ee2b084a90dc2119c07d846089831c0c26084c308f6453a3fec6fd0e02185a230c4671aaa11823fdc0ad0ce62e5a3fac42f0a25013e39383f3009e10ba3f2c171073246123f1c5170ca11f7631a811c8fb309ac19a87d59bd61e3422b82fa8f9705cc09247c58d7a224a1d1c3a313b604c44d147bd897a46d23d5cc4f16e51bbe3778c2d1512085c4f3479f93d2271410e89808f3709ac70147959c362a52027c591009d1e4e1db8b6e820703445cf4099820602621d6c61907591e3633488a481cf1c2c073477780da1eaa00ec5d9003900062ec8000823b04743ba473b88ee1cea3b7c67313f51d661ce8a6e8eaf19ac49543e38b9a0f8a114c52b04511d16293896c88571cac21547438cc2231a19bc559066d1d0633190f68e471c9c4e646478cc224a2245c4bd12ad11d6245876e85fb0d44323422f88ea3c020afc22f05f901861a38060820f374c083411d8f0e057a009c01302390c36330830c8e3f15a43a1471b8b9229fa0e7c1cf05810a7e11d829e8df7052c09e867a8ddf1bbc10c822114991bbe5f989c28b43147472a90468a7b168429e8497086205ea371c5651ff91b2619084970d911b3e336898c875b28ec00f40858ce60eb40428b9e8d97049c8c541d98cea0762361c729140e0d341eb8a8080eb01d439a444d889a1e5235cc22d0f590266243809888f3098423c46ad863a0b0218dc31b1fa20eba350c6a1198a1a0466546a18cf219fc660468f9992334433b8cce8b1b1cac28741878b1a061a002c0050dc1197e2b284e48b2b13842ca465d8a1e044c104465585b6093a322c1c312c918be33485e886370c6c14843df84060f7a315c251117118663328fee85cb198c17246138b1613148b746098b7a1b8c38d86588beb41cc86e45f38c52322a2d8c94b1fca253a111c1f1044516b6367874c8b0f1c942c386ad0ebd16ae1e083bb15bd16a603586548b2b01545a5841e8aff005401381528aef009c01588ab083d15560a4813b0cf504a602a90e2821b0434094812b0262269a094c9dd02522df2020c6790081151639287628a7707a402681e68a6f04644fc44f9873213e2294c39f237114968af827506fd148608a81c88a0323ac1198f5289f30a3c3cb44ef8d26370a25cc57f030d1216332880288fb18a47f243e1873a0f8223cd15f0bd511be33382d505f109ce0a4827288bf05248c6445b8d261d8221ac3310d4105be0b7834d1d6510ce34888c2872b1a5c8744367868a0e540a3836688530d141ca917c884b12a4370442184ce0df21fcc67305f509ce139918c87df157c2dd43ed87da04ac0978a2c87db29c40948b808747062c533812916ed062e095812f144506160c58184873712f44b74383869604ec8c8437f8ce217b21bdc6fd0df6053467c8369080e20d21bcc66705aa1972193c465082200b42ea82db0647110c87d431184e6053c1b443098cca19cc00f43078ce60fe217fc67104d6239a04cc31f01310bb60bc81550f250ba61f7842118e6321a0b2c08b01521e82037c16520c201ba02ec05d0f3d01ce11d803500e6096c3e6878c85cb171c2f642e18cca448a166c75f0df2195a14fc7fd0faa201c188428587ee473a039c0ef00e50226044846f0f35095685585128483037c34f910b090a1b72109c72907ae1d843498248841f14e422d41f58cda0cd451341e59852145c60741d389f2)) (q (ReplayFast.packedGroup 6 0x59430e816501d204ac019416580661c1c0b283ac836b0edc5b44195868e04ac00f817f000600341cf900f1aae08020bfc5d31d41059601981338b0607e4099412b868e14a2019c1650066290407483bf16a204ac2108bb8825705940198a41077e2d441a3853d180a0c241a984ff180e1c9c38a873310ea21f441f8817104e1ee441c812b02fe300c32f868b096612d41288bfb201e0da42c58195035214320bfca41077e2d441a380e90e4e184c16a917717f6192c08781b5096a14fc7ee81c90ad600a43af817f132504ae5fe83530a6a26dc10c812b031a030c823815d17f615ac34741658066180c01986ed006603a41db83bb143e05942108a3482cb00cc18483bb14b2145c1db8a1f068e1c34074853d0c521c9c38a8fdb10ea205c0b2855b14ae12d43f1865f024e0b548bb918d021e09447ee828105d514f65ff80330af912361a3839d23710c260198561061229041df80e90eda2d42184c56102cb00cc07483b7077619cc8bc8a1e806715a42468dd306121e1c31b8c05180e13fc1a98bfd17f612d40198b51150a058a019cdd30e4e1fbc00183470e1a374c5fd84b500661c4c38a8c0117720e241eb8a0305b6059453e40339ba62fec25a8733006644dc43a8127105220dc41f9195231a101c128853d1bb615ac0bf8c008c6f123418486370f0e1234184879b0fa51fbe3e0801c8fa70edc4428b708f831c341a3827321c6089c3f087fa8f370edc31483091ba61e245b48b67168e3b423c4c30911091e1e246830917fe0edc4428b6a8ec73b0c766473d84ea217a25cc2670eb210848c689cf1d3e2f2a246c00322020f6c1ec8583110612e42fb899901661f5c24686a9060e007225cc4b917fd1bb61dd8a608cbf18a439988751d86300c31ec3bb14bd18de1db888516e503a60748a4107822b62319c61d1482188e1df8b508c3b0edc741461b980e180e1dd8a628bef3ff430c801c8afb0eec52d44b9876e2dac3868ffd03c50bbe2be84c50e4e12e417745f5858a0c843c445df828647022a1c63d1d9507ae056822703d610c42a1444990ae1c34335869303f60cd436e8459108107ee349866b03f6112436c45b1876e2daa2cdc4a90cd602b418383351cda10dc11c458f8ce602b417c458d8efa263c363451997a218a45e944ff980a18a460341058f3a089c1fc810519590b36349888283f7000c33086930db207ec2a382cd0cae42bc37c845a89a7160c00187250f82161c3b18675063e134c3eb446589fe05fa04fc00311ba071c8b784430cc20eac2fa865b200e12b404f8d1a88330b543f78378864f000c193841908c907460e8845489770e74807432386460eac46e44ab892642da191c66508860c8c32d85cd0fed0cae8b786ff065511e6093918c88ef0ee457c432b8ab6110c19183ab0aa10c963828275800641ca12bc139046d094e35188c2830709cc0c14237800612ea118c00304be11ec2e984cc83f7198446441d9800611e20c1c00309aa459416884ca82ff1a8c3e0412d8822197a037c0ed00dd035e00181490b1d0356159900e81a709d43388602818b09d417d40978cca45ea035c25111b501a626c86c480cf46a400f40658cee386201ec325001f189c4434003922221ac01e88a3073e1c34007893f000601a403380651102345429a4067800600f4007893f114601a41cf894b0a2a24441c9890d1fb621cc7ef887b0efa1c3444089471882189c4a780650a6a158c441874d0cea22dc70c88d080cb01ac033818300c901a601e839f129614544888393121a3f6c4398fdf00d2251c6208727129d01a64a5851512223f6c43a883f0e1a2204393894f0fd6200449c86810c4a2514330809306f614d2032c94b0a2a1c4c39b887d107222040358067126e225425e88c50a25003e01e800f0259016e133914e801f17c40018515007a244402d86210c6a0acc11889470e7221ec3be800f0c46019433a8e19128a24e446886730601019602d800f00061454310873910fa20e4440806b00d232ac4418ce7126e15ac44a85a2801f016c31a894700d601a44a7800f0cea19e465585cd1289003e007805b80061454035806903ae19d402d878719f6339c2b5849b129d016e11b8725104624e428a888100ca251c4a78cfb0c52339c39c856b0b0621f449b889500b5003e310873100061454488806900ce253c2d8817f078624341a689948007003c0fd893f000618dc4a54003807a003c0fd82b31102035c06a80d3018a01ac0338731127e163404b81d9098a253c3118583137a000c44f41d980d6019c04b88930ad60762118c631127d07ee0fd806b00d2019c11882370e4a224c30d423781aa01ac03481d701ae1cac48f4231801e24fa0fdc00f046207ec3c3893e846318d449f41fb801e07ec4a7800f1102252c44f893f00ca146c30e893080cb01a403581d70cea2444400852f10e22432001c0d31102031411b8937001e244411080030a3a146439e400380d6019459c8d531ec63d947a58477000507ee319893e801f003c01e812d9222252c1cf8898801f04b40078947127208c40fd826b04ad07ee313806900ca36cc15e81fb128908c601e82b3055a24e438986270e6a094c468867110ea213417a82c51a0a1fb44a241fb8642221a007c713001e21d439a86210e6e220444f851b03f5003e0968911102e003c49c82310cd2) (ReplayFast.packedGroup 6 0x3fb460085bd0e561c1426384c908f50c660938143209626da16cd08910e63f7c43a883f006202f4541867505b2319462c82e1231a09443458c8308ee0d1c139831885c3049c0a191b313a90b664398fdf150619d41e48715188246c416c8c6118c6230c4aa42d98e2a0f244398fdf23623104541867510ea209c01880bd103a0d1c38683b909722bb45788af515ee158c2e6872b0e0a131c33282e10cb210c421e82d905b644bc22380d707fd12e61a38273063231b463d85630e561f0218cd17703821cf2177cbff0b620dec03a8bff079200c405e84b90ace053418c8c5f09d20bbc1b944e98ade030463444b9868e2ffc62984b9020e317a25cc3b909722bca1bdc0750e2a00c463c8c89072e30241bd84a30ace322405e8347029a453c12881e1080e1304274437b9812128c62e837b10f621d460480bd068e17cc0838c668be70ee457e8273015a19cc2f986750c8215a43b3873d1909190625a8347107e1a2c76182510a3646340a189d88be71df453a858d0642200c6424519877628d218cc347020d060e0e1834710f2060c1058e1e80eb00c45ea8bd1179614643888bb907722b1c2f9831900e917ce33a867f0cf22f344618bce884b19ac21245318a461ef2275c4a91a4902ee2b380ba80db053403684c11b25115e2b0876c88232f2428d89ae83d7049c2b481ea880b272c4e44397806231e42f98c8886f71cd4844871517a90b1e35286a701bd01c601a807083f307e41cb84f7058d00ce57983c114b500c6018895300650c765b683bd15e9019e367870b0ace019a177c4c108090a9e34986d8854b24843b04231897a19f204cc0990ebd00c601880330e161b8c07441ed846209220ccc32d0666037a0a2c0c9063a01fc15e41338b22037a018c0330e160eb40998030820b05142b3822d0a6207b42dd845709d500c601990310062041423b8c04820b00cc018819917fe301c4db84ff15b20ef45a8838117fa14740824199806600c42b3870b05de007c3bb81990a2a1c9c25e919b09ca2e1c09e841104ea134c38241998066078c0cc86291da2041639c8875107e1c2c1a3837b229e094417585bd097a1c12018c1cb00660a9c5ff8c07136e13fc1c08bfd0a3a1ce443a883f015a0414601846f10060a9401842a7876e1bc2071c6c90f3900c616f864108de200c12982d5054e0a4c174863f1f1e36747c28e150062038c80446f180661d441c0805b16e6267c3d58b690a3a1ce443a883f015a04145b7846f04a60944378475180662dac02dc34700b51d0e14588088e3b13f486346ad86261ab2378cb7311722db22a1d001008a4482101c203182d0bbe1c0803282ef15fc1b4406b96d60efc52d403380662fe40358280823b0cd41fc406b80662fe41dd83b914aa05dc576403385de1c1c035811d00662d441d68e7280670bbc2a1803285df04743788b511ce600cc03582ee8df7007c01b46f1823a01ac1a98c0700661c3433583ad0e9a156c5fd8a4101d2123421089b717723f6c3bf80c2823b1bc408e806b0e0e0eb430e46f18066150c08e4003800621422a5c0030a95143e001850e899b000c26644cb8006132a04cc003013109e600182788d3f000c41744c180061302261c0030985040e00181028d1f000c37d400580060012042c0030109169600185a48a4b000c2924577800615da29bc0030a6d1a1e00187d68cf7000c33d467d800619f22aac0030aa9197e00188d8872b000c1ca428580060a120d1c0030345090600182408c97000c34346438006457a31bc0031b6d188e00188d68c27000c34f460380061e820b6c00302d90c5600183148b3f000c2cf459b80061d422b8c0030ec9099600182648a7f000c2b8447f800611fa059c00301650d0600183408877000c21d434f80060d3a29ec003132111ee001847a89a7000c5cf445b800622aa224c0030c85026e001809a865f000c19744478006454a222c00322690fd60018d5681bf000c06f402d800600b2184c0031fa5047608e803300d61874177c0030cd61c9c1d08723075a374c2b486f70de6219420580df095a028c47d846707ea111420f845b0e860eac424411d80d6047438682ef075a180a177c70d075a145c0abc3bb14b10476386806b075a180c019806b0e1a0eb4074870d075a15f416f83bb0e1a19ac3a6855b075a00341a38a5702ae12d43b186210c4a047452e4177800600cc1a3840b0e460034197866d0e4e0e8406f80a11081055e33588851412112452f406b806601ac5ff8157148204ac3114157922a05da035c06b02ad0aa615486dc832b094425d406b80d6158c223406b80d6055e0ca861c80d700cc0358563032a055c0bbc00305de34542cd86f70de21bcc00e840b074205dc22d874301be0eac3fc42ef80060bba0cac03302571c3468a406b8afa00cc2d8856310ae078a019c03317f204ac0b2806b05021c1c0ca406b98a601ac74e828080d7316462d8629041e1ce443a883f07722bb4056810518ae094c237806b18a904163d7868b080e0944082412b806604ac5fc816587762952095c03317f20594140812b1cfd0b1e1a3871d07ae46ba0b2c03317f20594140c3b716c90596019856318a61c343a68c5b17f231641dc8aed0cce315c1dc8aed06ae18a4499842117921c54163873518aa21ec3be84d2806700cc14081651482188c09580e88503))) (q (q (ReplayFast.packedGroup 6 0x6343aa837307ca0ee407581f70ae60c120b7c0070c4a31ac1a6816f0a2e3154397870b12ba1d141fe86bc82df40ec4398fdf069a0e6438880070c4a31ac0f9873100121884397879722fa05bc14683c30eaa0dcc33a856b0ade257463084c50dd61d4c3a5837710ba1b620c3c4c5030d062634d842d0c2903c633086910db103b61e983d501bd02260a78446802727b45b2400783e613e4310828f0e5a05442f88731001203c40098b510672267c1738b690442062433a86990d362dd481d852f093621f41e183cd079615ac3dc8839069a001c4ca839102ba05d427f853509d2063c2d285a719aa335c66e80ed011106260f9801301e20b9c5b484f9133e0ce45a886210e5a0a3c0a880090ffa075c0c483910a022dd433587dc872308843e18b75207621f441c873b23322d9a0c4c28f0c42075c3fe801301e20ce439681890a02092e0188b74831307cc27c82e70e6214d400980f1051e18840eb842d04961bfc4cf8b5116d2088419c80090f8606241fa85a520761b7c43e84971a550b9e19c80f103e6004c147800905ce2dd4388903b10e63f7c1c886750d361d541e1834d0a0626540ba85a4872318840f9872d051e075c21687fd002603c41738b750672109427d839107aa07cc00486210b4a1b7c25783d301bd1096310872d051e075c3fe850111f10ce600980f109f20ce46a18b68867314540f980058c42002400240f183e613e4310800901e214541db89b70a3a2ff4002c66b095223e400284ea81e307cc07883d70ee903c60f983570c420edc0788339070f19ac302433986ae0edc07881f309f226dc60487110c420a3c215872d001219d424d856b06722fec5c58bf90e1612f424585230f7a0d3c33e8dc10a190ce634e869b0aae056c25485b7084a0ce42a540f1981207cc27c86210e5a0a3c0a8873117fa03c43fe81d70a020e1c29a84fb07220f0c1b9856f0e762fea1c3c72d051e07cc31080f10ffa075c280842d04961bfc5fe8151001206242d286df092e139c1c38bfa89cf1c442b78de2870f0ddc37f854c86ef1d2c36d40f197fa07cc27c903b10e63f7c38887310cea1d5424d881f078615ac5fd80f1070e14d2078c4c50d361884147842b0d3a1cb4004850d0312169406f84e7069e0ddc07845038c421092280c56b0a0e22ea27fc6ff0a061ed2274c6110ea5139e26287a70c221d1c26ac4ad0dc10e1e310828f0e5a054439d404b80ae012a078c69d0d360a3c0048621070e05d406f85a500f203c21facb7507ea0e4c28041f38e6207cc17444c18c52390c3148ea689730efc52741f3897207cc39887ab00270e4c00944b9877e07cc39884c107ea12e43d544c183e618a43ca44b983e618a423bc3b718090e5e1dd8c2e83e72ffc1dd873103e60ba204cc583013107ce39881f308ee0e5c52d89cf051e1c441fa8b6b097227245c5802f18bd12e6310842b00121c2c25e86bf09161a3c325447789f20ba2223c13f00590d9e1b38a48880b0edc704416b86a205aa1ffc78f16f50fd6004862101220df4147842b07e907ce0f9837b068a1c3400483258122006c210837d02920fd439784c7064a007a1e7c13d00590dee2d88bfe83e70dec54a81f308420f0459241f386f607ca0f6c72907ae07b4361437b94b6189c1b383930842004c1e08b2086cf0eec1df8b588027403c13684210e1a0d3400486210e5a0a3c1c68013046e19ec1fe87b4863309b41b341f383e62a52183cbb9076e2d02177c51917710b8625483f9060e193c3ce42d98a6e14120f5c47b03c3131c33e404190e63f7c43a884d00823ad48d841d184da406c100814d822a054a073ca5d07822bd205fca5d077e2db202fc05f0d8901d6552919480d315a42fb4003800618cc00180750e2a01a405f8bff09fe3014074908910ea21340f583c322860b1416a8041180502fe001857d017e0eec70e40bf80ea000c03486ed07923f9433a867f0cf20ee41dd8a0914ba230c52f4069800600c453283bb1811000e17780e703c2000c07382ef06f601d438a814d180a244c4878b51077a2b640f583d1079e01a405f8c0280d30ef4844887b0efa19e42ba806910c502fe333898c8007039c177837b00ea00c405f81d1139218a427f8003207600bc55341d183861c548448875109a000c6028b51077a2b640f583c303a20ecc21882c505aa44cc60141eba11221cc7ef8fe51bbe46c433a8c011186300a001c8731fbe21d442681c30aba02f46ec856b22ca13546ea8703058a10c42f18e1f226607f429d80030f2502fe05f81e18f560edc27f40bf8e2a422443a8827029a30145fd8bf916a212d419f83bd017e21a456c84070bb607ac373414d900e42244398fdf150619d41e48715188246c41db86e516da230c5b740e7868e041c1a382ef006202f416c8567029a453c0f082e90982099c27385150002173407341e1868e0b648a78251029a0bbc01880bd00ea1c5417081e118090b861bd834705b2453c128814d05de00c405e80750e2a0b8463281e183c2101c2608cf885c342244398fdf0792207417080c118dd0b86128814d0e2a0784203890085b30d1c177837b00ea0b6431082e9139218a427f91b718ca101417088010402463433a829504ce1cac30b85cd00010b661a3870d05de0dec01880bd00ea1c548448875107e0b646028bfb17f20c648c682511bb6) (ReplayFast.packedGroup 6 0x146c39b80fb10ea177440b883a860b08a41828731041e1454003800500050c16114837b000e1cc4182800307fe0f1419a866d0c420f1c1cd8b58878f0edc1df8711137e29245c58c1d078e00bc61443c5800e0cd433687110e6218845a489b117ae04bc07d825107170bec02283a505850c16114837b13a6001c182873100060cd43368621073640ec43a88170e2226dc5a8812f01f6177441d4305800e0c1a114c30506f60e2c28a80070e62000c11483b7000a372a114c0070e62000c19a866d001218845a88353077e1b6c3708a410d361a742578d610452037a1c5c0070e62000c1c5837b078a1884336833507360dec19a866d071600243108c0f16a20efc52483c718523584295822d0ac608a43a485b50db61a7422243c7a0761c441fc80ad04a2399c07d84b5024e462c60e43c5800e09821c5c37b000e1cc431080030cda0cd4183838b073725cc400438b800e40ec43a871117f22d4460183bf067e17045208869096612d45fd810788aa14f4083437b86f60e2c0c9c19309010e2e76d80070e620e2c00183c515c20e6c0fb43c587720e6c1e08a48873704ac00f439188f646321c5c00101d10dee00483391db50dde5df83b9159d0ce61ce870d068e403c100825f04da04e433d82d8802727ac00943138dae000401b4261881a2efa0ebc62715f1058e63b89d4828b032c19d413d882629e200dc11702a5001e0eb813d000e006c14982f08037001c004813d003612f40a2841d082a0d3c2998643043a137c51881628037006c24c8145000e04f41ab81d706720c4c135826086271cc429a800708260c4c1b9c4c904390ce6003833904d6058a19cc1d7027a0d5c003801b0c420ce43388260867305c41cc85e907ae1eea189c66f0671075e0eb801a828b0514003867102c5051600386210bde179c38085c90012051400d872902e60f5c1c542398c4e300209ec0070e1217142048621051e10ac33782388097160c2db401b827a006c003829300960bc65b8862716d9062618484e4827b0bc431381890036001c0258417000e12f400483bf027a2972178c189000e105c00d8189097a001c00483bf14c204f667c813d0296190c48141898036001c025818905e2189c003829316d90bc6003801b03120a4c5b84189800e006c02581890c4e0c92138c6710125062600382710312006c1db89d505e2146c60a42f18036001c138818905e2012c1ab83bd0626275438986210e6e21d4439884d1fbe0dcc64d8c95069a04d21b9c7130e6e21cc7ef8875109a205c097883b01f6101c12885ef0bd619c43808b3b026a2cca189c70906262cb42ab91a2868726e4646851d13c10c4e5d48c91198e327c5db89f285e3001c13881890036012c39880090c4214d417886ff0b9208740a2845a85e3001c00d804b0c42260c178826f04c10bc600386211306006c025837d04c109c63978709001218843318db30e820d0c305834d0509062600d8007031209ac137804b04c30e9c313831c8313001c337839902e2001c31085e90f760f0c00d804b051a14ac28a8261031231bc64483c718c909860038709205d06263138d910a5e3202025c72f0e12002431085c5051e2a84410842b085a10240c48239028a198c02586b4828b09c4130802c80970c4c6f6804b028908e6004862111ce182c138802c83131884397828f104210b4550800907320fc432f883104e236ca07dc73710ea205c3f38a9706b5031633880c4816f17242e580888037001c33486210fb2006a02bc7eb006d006e003801b0fd6015c31087090ac246a405b40578a82104c10686210cd212a437082f101e2150402b872f0b8a062438480090ae208e407d435f81ae02421a1c7090b8e1022149c26f06f90876397881083e723cc10b821d13c9006e0f9801b000e19a400486210c161ffc1498173005a190c209840e85271ffc31086690c161c24004828d0a1e103c1f982928673002431085ef0826116a0f9c1f300361cc400387eb0cd2002431085150a6a1fa420b8565106a1cbc49685e7102a014c1af85cb0c8602240b98cfd0ad60e2c1e18373060b128c60441f3800e07cc173c527073507ce003801b02e219a438480090c4207cc146840f0826106c30582930a1d0a362e486a083e7001c00d872f0e6219a4004862103e6104c20d834f0c160d0c1cc802d051a45f42648293078a082c0f1844f09261b042e3869e85273fe424886d883e705c4397801b000e19a439880090c4224b42f387410dfe1c042e4834307160a341498683078a082c0f186df09261b020f1c4ad094a037a075c0cb01b608d200dc0070a82083402b800908260d3c02b85c50e1200241308278800f0b9c0f980eb000e148c0024007800e2ffc1bd842103c5001e0038625190231540758009060a0ce45b68393068a194c048801b13a2049c11b91b318c210fc6d74339800e1894192c3b718010c16003862518020eec52e40b7870e19ac25480b701f503ae07582e783e6075e310866b086a00241ee87230b4a135406f416fa0461022075c0eb001205bc17381d70b610b9e0b780eb076e381c21081f787760ee450741d7869a1c34192418f8ba609e20b7cbff01d7001c312894103e61aec6008c6b190224f4388816f13a2147411083bb20762974439887d10fe0d347ef87b910721fcc8cc8c61117a178c09383c30322)) (q (ReplayFast.packedGroup 6 0xd6c1828251114e101c37481d880bf1c54035816102ba00c402f83350cda1ccc43d85270601017e38a873310e63f7c43a884d10f619cc0c8805f080216320c8cc3f05e231320b0c71500d61cc43998875107e1a2c12881610716116a0b0c06b0e2a1ccc43a883f0d160944398854d02c206361d2854a82c31c54399887b017e19cc29284b881df1544189815d01de15445fc40ef98aa103c297405d844206340c885a70b460584077847300ba18042fe836f045e0f922a8c3130aa203a42a881108aa72aa42078a9a8aa315943b645278fa23022189c31300d60f142938e048a9b1c543998875109a0b62099c59302650e2e19a866d0c6a0e2a2a5c3350cda02da25cc4b916bd14f66208c98857718e415d42998f0219c414c450f86d621b409384071cd50a662f487010a1d02767bb83f9013a0a6411d8f868a7721cc7ef8875109a00c453282f114b914be0188c5c8a4f3f6c43a884d107e12441ff430f876e333216cceeb0b820b6430f4291861e0a42292c6770b19096612c87cd100901964ee89e100ca01dc007898b058a0c841338dfc8a330eec1dc8a0a8a1f39bc2cf40f785c603da286c70d0125141e31c8dea8a0b0eec1dc8a048a070edc1dd8a1a87f70eec1dc897484ff170c342827e879f213441f83fb1691052e338826b0ace0dfc4338d870b92052c1e7450188b63014135827c89ff01dc2fa800e816f0bd417d8fd111bd008e3cc8023016e292a27dca4f04422a2a179c0bf04fb170c03b8677001e0b142ff832105e609f446f43118f2212dc1bf87010621095e1a38256879b18e41e6428d8b8a0a3222dc731000502663938098827b04f422d44e9806231e209ec5c902790c9e2fc832689cf15ec57d44b78f021492132cbaf0c6d08e61328238892317041fdc7af06731a2c16cc40704a20762113c3bd158907662c784b7044d057619c81d902ba007c1fd41d982ba07641fd80c1032507ae5fc851b136d07660ae870d00d600341a3849107f600040ec826d203607040f541d9868e0034395870d231a117c093855502761ce438282d910ea12cc40b84d706ea18c42bb81d889cb11dc1be43fb82ba03a2106c6311bd905761338731041a115c107873100d6139422b82670e7221d443e87b910720fec40b820d231a049c1a3872b0e1a2fe432884d709661c1452084e702ba1dbc4dd415d8e62168410c815c89cf1dbc60d43fb8776205c133820d09ca463409383470e561c340b2865109ae12cc38284e707f61dbc4bd43fb87f608840aec56b031a057422644e789ca1dbc53b44e584ce46341a3800d0e1a09cc1f8c55502760fc2106c347001a0c4410644df92ee0f044c344d594660f0456244bd8b56291a1cdc631073512be56d83c11485128e2518ae507822932251c3b90776284a249c673014a37ca226c5352005093e145824e87e30b641f8867c8203043c080409d85be072c0568e230076113404e44918e1a12f435f848b027e19f2240c00d068e080409f823088ff173c7504477868a1cb41c9828f071a1c340b9838908f5113e2278ac88673003419c4129868e1c34871812904da4632227cbbb1bf22f7a02fc7150e6621ec3be8875109a3bac2e08679097e017c4a8444787b60f6404d41d183a2403a222c3db040a1512013c39d0a7e009a1cbc2c5049d0d0e21a839706864124734443594e20eec60a442d876e2d32204c28b08110e5e1cb8a8a885719e440040278c46009c11b4425997632d465f840f8d02200212bc39d04ae0802204c2d1049d0fd6880914d11050fc6168874287c3164c86543df8992144a0e2c1c507be1544381820487bf07142a943cb840a387a1e3c76b0c26370a0b1c3db0ed503ee07d816286ab2f041dd8a38824b0d5409242f1868e04d20ebc23904da097c0eb424580021b5a104c7030696082211cc36306d6052429f41d781ae14fc1b241778416081c28540fb877603ea0b1ca5307822baa07dc3b9143103e61a3900f01f20f7c80d40f9868e403c89f83ae81a70d240bb406b8e62002431080fb00d60bc417483c70e2a03e4338826301a6260c7fd839d0e02172420381632322049c04482450a3639aa07cc0fb05e208e431380f903ad08e657a8c7d077208e2178c06b0e1a03ec17883cb0cd621121e5c06b01f60bc407443258cd209bc2cf862f0e0239ba178c0070c420aee33681f504ce0cd47e882fb057a0aec1ce804480d703ec03582f1064a189c23b432581f60c92035c0fb00d60f2c5b686250fd62daa1e5c7eb01f60c9431283b717fd01ae76d866d01f6188405f8625066a0f2c03543dd8e1228ea1e6c66d0fb10f2e13587d4878f001c5e6862717a1091662a862718b108363c8823081f70f1c07d80070e62083400180e91db609bc004862108fe37b2106c245041a09bc02b82458796091428a8004848b03a400082448797007c07443c781f60f16339911a86f7171439584bd0a46122c3de84150d3d0d6613783e084631c2c11840fb81f60bfc1bd80fb04de0d621cdc26f0b650ca62b5849706510dee07d895b006d0d6607d86210b650c161ac8e6a84532f1c1db8b4e81f700c411480fb0e1a0dec39580070e62002431080030cda0d1c133833503ea463417d82d1009a011429b82d9057a183c306865d0dbe16bc29a422986f6123407dc229060a31745ba89d918f2001c5ea8715025e) (ReplayFast.packedGroup 6 0x12c04a8875102e21340208267053219c4060900f05660bd4162807517ba34145ec404180d6012c04a8bef10ea205c060802f231a049c04e865117ca2f840208be6813b2f745eb804117bd021e0608161177501de01a812b00b7007c02d809d0069016e01a805b003d00d601e8035007f0c3c01f406597ca19dc5f1405f880e1ebc36b403f844e2cfa01ac03500ca1c24138403580d600f402f803f0e7221d416f8731074a01dc04385d904d619c417f80b70a6a0c847de8f73056a0a746cd8f83006a08ec12d87c920d20a0c007842c810f213441f806b0922103203bcba700ca105c0a5406580d600f402f82610e7221d42e083b7079d00fe3988077007e103202fc03d177100fe2e0873105d609441c5818c807b00fc02f803d0c7900fe02f803d010e01ac38a873310e63f7c43a8817007e01940ae811101aa09bc00f804b022603bc8c6802f024e19446538c41193903be03587150e6621d440b815a81ab01ac38a873310e63f7c43d877d003e00045918cbb025e09a470c406581aa00fe02f803d010e01ac38a873310e63f7c43a88170e6203dc032815d04ce00fc077811300eb0e0c1398220807f0194133815d01ee017c01e808700d61c5439988731fbe21d440b809d0096044c09783f90642056c01f849700e9056e8c6802f024e1944652412f997632cc6208cbc8227325429e8c8e813b01ac398826707f20d5c80782b30a6a027207bc05b00c903d68118cae810f00f404384a301ea1c3404380f70cd2211207bc03d010e03dc0008ed481ef021c01e84a301ea00f4043892701ee18e419240f7800230da07ac08701ab00f43d24087807a017c31e833500ba019602f803d0f25017e01e8c0280bb099c1fc403d8e2a01ac02f81f5045e057413782390e6621d443d8817108e00f402e80650a322164073918d0b861e2c33b81270bfa19442114065807a01ac38a82390e6621ec3be8847045e05740fa871510b2039c429800f0cee03d4043405d80be08bc028c26f004500f6035871504721ccc02f822f0ce203dc43a823d00c621340ae81f5077600f402889831ff61c042039191024e01547358643086a08fc53640518ce209bc0ae80d510da0dfc15985bd144e0b1432486751106154c2158d05153d00f61dd867105be1c54399887f0fe621f441c87b910f61df4423805113063fec2de8701080e464409383431cd6019453688b5116629a401e805c80a319c4031873310ea205c13787310a6a2954287805105660dfc0628701051a4644089804d0c8503de11e805f0ce208bc031806b0e2a08e439988731fbe21ec3be884710ea213440b815d03ea082407b89831ff61c042039191024e01547358643048a10d207bc67105be09bc0ae806b01aa21b41bf82b30b7a1c040628a27232201341628127096e192408a867502b6220c07b81910ca204ba06ac67104de1c243a6845d01aa0312104c67100c61ccc43a88170e6208244c18ffb0e02101c8c8812700aa39ac1a18643048b304411fc11512be1f12104c26f17f214d4028886d06fe0acc37f87010df20a3406291910cba0134089871a80a319c4031840709b6049c3bd919105661bf410480c500a216a211ec05f0ce208bc031826f0622107420a843b09c645e211cc71503ea08bc02f826f0a0e101c415870102ba0aec11f8239047a146211fc1f5045e017c1378507080e20ac380815d057608e438a84af047b0da40938e6a847309bc41586390cd2182c38085c906d20034044422f83ea00dc117806b0e2a1ccc43d884703ea08e402f413182620fb44f042398e6209ac17f818d074a0eec1db80bf04fa28b2117c1f5006e01ac0fa805f0e6209ac17f818d0e2a1ccc43d8847074a0bcc25c4221896e101c23c84da83eb256c02f4161868e463401781270ca2307c09a8c268097158c880888307ea121c025815f201d04be6828c1e81ef1c5460c8c15122e246c60884bf1c8e2d841e8827f09b2214a077c67100c609bc14c8d310e121c9c049853501de0acc42d823906c60fcc10440ef84de0fe2043c5c30f8a17fc11f80f680ef18e413582ff0532063202fc05f010e00cc035871500ee1ccc43d877d108e21d441f808700be17043d7868b01de0edc1dd806b006e0ee442c815d00862842077c06b00ee021c02f803702ba039c3e78858810f017c03b80ef010e09140ae803102c1021e5708c39048a057461a87c505c6003a03bc07700be01ac01b815d006e1c54018873310e63f7c43a884d01ce0bc407d407780be1c54035807702ba021c077873310ea21cc4268fdf025e05861dc8b21081e2ca2097cc3505e230f2077c05f0001021e3918001010e007c88088830b06143418f86cd0d0e0ee447040878e46248c00f91011106160c286831f0d9a1a1a03bc24500bf017c03b80ef02ba021c018842508560eec65c84ff1531021e077826702ba01dc02f8335010e0fe41dd8a91081e2a62043c0ef04ce021c0fa872309260f1c0b1844881df01dc02f840501de116c19a8731074a133c17090eb018714d466c407780be3f6c03583bb018605742a6853a8087010c33b807710a617f411e825907d1030e1db83bb0a9a287a02fc0ef00d61c5402f873310ea205c0978161149226fc061876f183905860ae8c3504ce13fc08e8c38825f01ac38a873310ea213440b87e7137e2d641b3833f025e)))) (q (q (q (ReplayFast.packedGroup 6 0x38c388852b00ae08a2043c0410042003c246805d803e016a021c0430a060edc5a18107168e2d12021cb3f17760efc5198107168e2ef2020c3070043010401084a3026a010401087a4808303840108eab001e1d6402080210f2501060108715001e01ac0218c452062304c02e822d018247045b781270e6a0cfc43a887b0fce205c3be810706b6308412884b51d92010202ec02100d6010c622800f2062304c61685170e2a1ccc43a887b0efa19cc0568e670dd2012c1ee8c36809720fc8ca805d0bc1010e00780950042003c8188c130cda249c38a806b185a145c3998875107e02b43f58e67186e1ba425a8c21030e1f6c19783f904a21782010c00f013202ec0108087006d0086007809906b2010c2b4800f0a5608b4268808700961c54010806b01ed010e00780990086021e0078099025e18cc04c800f010e03560a1918e810f0084007809905ce012c083806b1a8a0edc5b283b701aa13fc04340d58ce62e645a38b8e8133012c22d40578ac219cc7f389990131012e08f800f009602ec02b404b801e047c3f5802100d6012a047c08f01160be2025c48d028e1c5439a887507761c2468a884d00960edc28b88a901aa288c4ac84070a8202fc2e1840f02223b1a0a3c48d05ce381208fc021001e047c0358147006e07dc38a814a828f025400f411f801e1234035800f0042187438a83b701c6025481885690cd6041c8bc8b7b172a2d1c5c44021823e003c05d8020823f051c08f80330e2a003c010806b02971cd443a883f032a1a2a0a3c021026b3a74007412f8f02463c0a38139096e104c013411f801e123401041118e4e1c8c0b183a10221038e39a8875109a20fc08f405d880e0172010c12f006e04d46a281350ad2003c295822d09a20084097871500d61cd40a580e31209052e00e8c38826b1bec097c6330ad228c4010845a823f170419c81b8820f13140834021804200dc010800f012a1bea010c3cd0041044e1df8a44822319ac197824103c61b7405286751bee0bda06ac55b145d0086035800f0c661c548188095004219ac39a887501aa30a460e8b47181d0356426873106a60b6204ac52b012900860c380210fb60cbc1fc82510e2a1cd443a883f0fce205c426868b03ca2d641ff86cb01a903de39a88731fbe241c71683a6804319b4047808b00420bda077c11f0a15038e4398fdf10f61df433c871906521b12070c48d001d035633689231352135c328825109661ba460e818701c211542c48431065e21dc32640c1845a177a05dc26f097502de380834b069217b404ec413083600b204ac22d09d5021e17f8b6c80db169436e40658e020c6a02fc3b5021e148202ec2510081010e1ac86fa807b0d64007c03d001e114401e805d1386003c28a8043077625fa02ec05f007a18f402e405f807a003c28d8c57001e00f428a80bb16de0edc02ec03d1805010e05d8792807b010c01e82ee8087003c01e8411001e145401e80bb060d00f601e80430326003a021c043007a003c02e83fb0a2a02ec1dc83b71309017601e8043130e003c28a83bd133a02ec26f4043807a1c54007851500d61474021805d0e6a21cc7ef8e77076e03a41c0806d0fd623c45ba837b00c90176021800f0a3a00f438a806b17fa14c41c0848b082a2b6448a8c090e6a21d4439884d1fbe0ef45a8837b0a7e0252021c00f007a1c5428a806b0e6a21d441f805d0176017c007851500ba02ec021851d007a0ee40df405d8e2a01ac021873510ea20fc02e8531080e1ebc2d8405d807a1bea021c00f0a3a00f438a851500d61cd443a883f0086017405d805f8a62101c3d7803280bb1c5439a8875107e017c2984043944a02ec25e403d808600f44db83bb12f1010e021800f0a3600f40b2804303d6003a021c0870abe017438691a30085025609a8c008087021c2af804300b9021e007851d007a055c007851d17f9017601e863280970eec108403d8096115c01e404b801e1454025803c80871c34021404b817614e201ec03d0096017203bc9a10a2e269202ec3b7133d012e007803d0096146c140404b801e00f4025870b0ce2024c02e40659d322a0a02ec51d0369012e2b3870b008726b422d403d936e003c0f5800f0a3a1cc41d2871500d600f413582ff031a1cd443d88470a02300201ec70b17fa358422d40398c22144a017c21709f5003e01e800f178620b401e800f007201ac5e1873910ea205c017815d17da010c5698d3117b609bc03a404397e201ac39c887b0efa21d441f8beb1bb616fc128840715a6010607183f8807300f40078bc315a600f40078bc3105a0cd402e802f807a00e4007c03d001e00bc02d400f80d600f4025804102ba099c021867100ca00bc1aa83bb147a1f1412e800e80cb2f045e28bb50cee1f1443d82c50efa1e1417a4043807a012c020815d005e01ac1ab82df00862efc5e08bc5176a19dc43d86730b19016e28284d480871ce443a887b107e211c3be83bb06aa28dc51e87130b8616fc0218dda809701040ae803d005e01ac15d8bb90e720eec29d4041807a00bc01ac50314422cfa017c03d00d600d40ae805b018201dc020809d04de012c04a887510f621cc40b884d0efa3f7c06a80c1005e46340438127016e19445f280651c3103562278bdc816f2b243288aca813b00f4020800106ed010603b803500b6057401e806b04ce) (ReplayFast.packedGroup 6 0x840a683b1076a0f0c16280231bbe222c4268d050259008e01083bb1539003e001826f00460124010803f073e054c0a58347000609bc1ce80d30636003c02683c9028d003e01f839d000609bc069918d068e01243868e8b1ff61bfc37c8671084e0534023800e809b000c137918d007e0e7402d8049073e054c0a5834701321884159818106fe031437f86f9009a05340b24181804211840b08ddf111e1df470c8afa82c300841f541538736000a0a5c049004200fc1cf8c06819707843164049807e0e7c08f815307ce054c001826f231a049c024803f073a2fbc60280cb13fe05840a58d311952412c64d416187762aa2065c00301fe09bc8c685c7068e032c0a9804917de36cc3108735180a21cc7ef811f0772015456a8a83077619d450a87a90276166a0a9c153077200fc1cf8003009203fc08f826f231a171c1a380cb1b6618840b08afa82a700fc1cf8003009203fc1378db30c42047c8c685c7068e032c0b08ae90302104c0a94181878229420b0c16100aa28ac0c0813b01f5058602a8347145605847f283c3076204540c0c4130059058602a86750cfe1ea42cd813b01cd056e133834702020cb46fe4153868e003401f8361029204ec06b82750195052e1a381c3079621ba08fc34704ce0b540ad87ec8197195416d8287020100ce43a88590066047c07340998236387c10383b0812f1744204400f857a2e4c00783ae80e3003406b85cd0295010e52883c115d1003e2539114800700fc1ce839f02a618fc1748003012e003c3578461068e01c48c68e9504a20aac133901b008605846dc407182a600fc1cf8097068e000c00784610d5e072c174863f0196165c1ce836102920cf40a18f791eda3bc40388db9008a0ac403f8e291f4e129c181809882fb008430d4161823605f47784097812e032a0adc32d0201055e332911a82a7054c133918d007e000c0a9826702920d74386800d07e1054e01f839f08b60b220a5c28b0ca9051e1dd8a3e825b0eec5514107942e0eec5744003807e0e7c00140f9801a02241c840cb807e0e7c38683ad000503260a78230812b053c0c4404984de18c46d9403f825a04ac01f4043808626d450083c9138d00fe0a38347201e080401f91bb028604b419e826f2372032c07c80c900921dc431f82e9020e0252065c347007e403c00681d7028e46ec096826f23721dc431f8d630196051e01f870d001a0d1c807820103ae09b409d81e081bb03745fa4145898e23fa06ac3750ca23bb2065c0cb00920352096c789007d0396072877281ff09bc17240cb8192032c35b40d58d5a1adc0a281ce807f00fc24680e8818f3204645862509d102be1dd8aaa813318fc174884280f309b40db405385860a4415f404b85521b62021c9fd13ea17944f7403f80a601240638079013200fc0298043009203fc1f780530092031c03c804b01330d1c100814d1c3d014e01f8771068e08040a1900f04da003401f8099015e054c02d81151c3e0ec410281fd00a616e2057c201001a403c12f809904da0c2409680888007000c30d4099868e0804807826d04de097c8dc800d007e1c340258153022a406c70f80d51a2a03640a5863f039d014e38688cb2006142c11b87790905012e291803f801a20f4025803f068e074201fc04b046602641a3820101f2050c0648053007e06140ab403f840204fc1a380f901b2051c2ac900f04da032405780530662097c386803f09c20c6c16086d5059502660258347201e080407c825f04da04fc04480c901b2037418480af028e12c409684e1087e118a01fc72b007d012e41e900f02c209b4025825f0e1a1c840ad80990a7e00b41b280d5099204540b2ce1f01b608143fa409984da02620b0d00f04da012c29a825f0e1a026429f802d06ca035408a83b1098613f40bb415b868e01020abc3fb09bd012e02586612235012e807825f04da012c014834702b6012402280c702ad056e807825f04de09b41a3820109021c34184804b0ba61c14390863f063600a416089670296055e193814682970364063833a828f072470f4143823643241d8413583e62702058c0b104f104be22090fa823f20fc6ed41119942194464941079b3a3d5c0c08ede8093012403f804706d5009e2e986ff004e09d429a821c81fb144c0cb850881ef17a444e80c081c716ec2dc858512c10386441848707e903562e6877903c200b2060c6ff0e021be42e4828d06d21c7432e4087a35215b2021c0fd010d00f6021803c809714fc02540998052054c100409588b6275a043c1a106d5006e02a801a80bb015420f405b8052005c0a940578e1a00341a384cc808736440214053809201fc0a7836a807f1c340068347040200fc38085cf0ba2012e044836480873a8c644404186c60d940298ffe807f1374382403d9b123212010c03d00422094007c021007a003c01f8bc300820304569403f8042017401f800f01aa00f4010803f0cde2fa4007903100d6010a01fc021007a2fa4007903117b600fc5f88beb00ba145c03586730e722a1443a887b0dd21df4025403f89da010201ec021007a016c070803e807b00f401fc021007e008401a80570ce21c240498086807b00f402bc00f0042021c02b8099001e00840438057012a123402d4099977e0eec1dc8a3701822b3a04ac0c10039015e035800f0042021c1308035007e)) (q (ReplayFast.packedGroup 6 0x8e3108db300d5007e13a866508d1006e515800a801f03bc284400d887a037a005c6ab0d52037a001c661086d0006000800d09ca0004001800b073e371a005c003068e0034000870d08fe003c005801b04ce025c06b918c80371c340008347000611fc006800f0016102c00d918d00e2155406b801f049e0b5c2c1858701661a1a00dc00d03ae0d1c000847b009235c2007c0030b1607fc001801b0e1a0d1c2628caf0b160004392800d0236071c007802301921132005c70d00020d1c001801b08fe00340058143004e099c04b80890066017c1678535092604cc2a28997088a026a019c457004f0d1c386800108fe006c392800d008e173435181170e0a08dc23281d505421ac2011c7251106160c01c401b80021c941a3800d0e1a0e742468257236e01e480782010056173c02680570085003e8c6826d04be003400080570b9e00ca005d18d04ce008a000c70d00020e7c3b8800b0ad203940eb8347028a14a4020400b80021c841cf870d001a0d1c807820104be09b429b801b0016095c29680d48017000400d81f90e420e7c807800f0015006e0008e9100b5002e005803e801f00041cf904c80170a5c005400180360a4c21080010e1a003c30c8026801f000400d8421001d006e1a3800d0e1a000c00d90eb0cd6254c3a6855b0e4e058c39183a10b4a078c0368e0d01be1e3402a81290392118c1da80a5227e403c1ce80508037006c02dc031000501461a3870d231a034c02d806300c1009e00e821a8037000c1a3800d0e1a09bc05d866f00a2351403a900f0a6a1c9c07b80c105660a842f68caf0836006c29b83f90caa009a03ac26f0cde02dc1b4406d8cd61a4c2a381e300d9018e26285d7195d01062e9801e807f00fc1a280410719011e0238bad00c315fc0214055899203d2025c3e10b4900ce8c6812508f5009e00f91010b0603840af87ac8047003c000c0230002108401086670006099c38688570d260cd40fd86dd08b20bea011c0010842116c00084210042199c031826701fe36cc209841b0a7e46e415980c508ba28c2000c00105260004137870d0006008451580ff1b66171c209841b0a7e403c8c682a10caa00b408c8cae8003015400080230c6a0574348866101021f7401f872d051e0542011c04b0e5e0154100900f068a009c80d8115001a09b412f802d0e1a1f840008023008609241e182850426001c0198559066e23dc05740238e5e09241e98345201e097c011820120360454109800d0e1a018400f81df0682038c3d684f70b020e342d28297010d00ce013804b00aa1cbc12483c30402403c1a2901b022a0034136825f005a1c341fe85370002084c003814d12d203f428a80ae804f055c000812b001a01d4136825f0066012c1a287310e1a009c0584091872a1962019c00100960154109400180960d1401980910096015401988d5000214541a2872f207a0df412f80cb01ce010c2ac809481cf00942eb853281970154025803306fa097c81e813f068a14cc2e980f8812b04fc0a7870d005a0fdc04a403380960d1402a870d00661cb4147815d0b9a0bf41c4800d046d00ce000804b000e0d1402a87310e1a00cc06586af01ce1cbc006900f049205bc11b90190fc218fc6cc845081cf00cc000851500960d1402a870d0ca60c64006900f0402095c12f804309961cbc06ac3fd12d1032e019804b00aa06aa019c0010a2a012c1a280550e1a0034807820104be09b401880b10a6e174c10e82748003012c1a28001006602460ae85cd0a6500ce02a8001201e094402588d5000e00ca03ac37d00950006025834500aa0d8c000800d08ed0006025834500aa01d41b1825f01220524093813b0e1a00341af80e7000e03a40008645019621d440b80d481d309d413c40e782fe06aa065c7a30f7e32e203ac04b068a015403a80cb051e010442a40cb8096001c02a900f04a200ce019871301cd01d602a804b06320804807825f001a095c1a2870d00ea063c021407580960c640068055201e097c2658201027201d412b8007068a1c34397842902e20ff41e19187015f15ac1b880fa806700cc3994075a01e00341a2870d03d901561c9804b8042116c02a800309de0f6c00683d90d26198480781e300950156001845b09de0f6c1ec800d0e1a46a4330869303f6078c185404d8ba61c9435183fd03aa0a5c30a4049855a0a541f1400380920134133811d00050136024803f073e047c0be404981d213b4001404780be0934021c9650a42008e06c82dd021d003e08383b90085000e0a9803f073e01240108003189633445fb8ccb08c2331454185c3111621341d48df702b5000e0248021007e0e7c6458049004200fc1cf800f00461184001826f08be00348c6813b0c8634c409383470e1a41b4026867102b6060c0238d23058a035c06283f307ee07743878e1f07620f0c0bb87550a2a222c40b884d00ea04446828c96809b00fc1cf800304de0124006814b001e117c8c6813b0c86008c836802108c20584026826f08be00348c6813b0c860d1c010813d0e2e1d54447877d11162134137839f0c420a8470c8b35082634141cb80d6809b0f247604023800609bc8c6813b1a62117c1a3800d0e1a18c4065820c801f052c0248021007e0e7c057814b000609bc8c68347009200fc1ce839f02a6003c02a84170045011e168815a8047) (ReplayFast.packedGroup 6 0x367c0b48e16806f22340b48e110bf6380201ac2b3053a0a7a00fcc7f19a2333c230801e806705e447981f3043230aa017c4fb043200bc6174015813a0052018c48f0d7a4044546402b8cde3f9a012c4171259005600a85ec803f1b1c4258d04801b1cbc0064019869e0102002c3510009005e337811702b1005602c8642802700c4604400d86a2203a005c175034500261a69144800b13243e540038016000c056808300420cd440140038106000c25684a9001615a40108001000a0024312831d0b9a1e0c323805f016a112c0de81e903fa02e2002c0010106000c25480210cca002c002898d00a1001600580150002020c00185690e6200141d2800d19b601a2006c4a90daa254c0614005801602f40418003095a12942b48021001a001434b8395062a43ac0de8cdb228e337a002c00b0042020c00180bd0952004c25684a51ac610bc00b8005006e1bfc38086f90baa11d40b68a930a26066c02d40178cca15a432b865b016a0c5401f805b04e9003625684a90ad21b4436a86f3000b0014112800c802b020c00184ad094a008400590eb09de1bdc22340138b9a1e0c3488647000a02d421e8314800b15a4036400381060084332800b00061a3400986210c4a00141c387f1054e03c428a86750d2a1a1c2b5849b16620ef403c40138006008433289190e62002c0108003002a00041d286650026336c049401380020054398800b0042020c00183a50bb20b3400986650c6a024c37b86f319b20c340808fd105b6006400b8b4b1ac6110413d86d30eae150c15c40198cca024c37b80990dea15a48ac8019015201dc53d82548033199404986f30dea15a48ac868d083e00d447d80dd0031005600180830042002c2ec86b9045a041434686650ad2024c01f805b00ba1bdc3798039014600ca001c0830006019c005401180023b6a001c00300020154398800100060e9429a8cd9001615a485f80208007000c00080508007002c0108083003e089411586650bb200441ca86d9010618d4010800b003e08ac11285d90cca005400883951ac6000c2b4802b01521c7c3b48a7b0a922a4c00640118ad2023401280cf01a2004423440158016008400f8225045615a40d28b9d002a173402f40158042020c0058003035a06bc0d2822b044a19942b48b9d072a00ac00a80a901021da421e80df12e20194006402b8042020c1ca8d63001615a42ec841f0596076c261401f8056020c0108665001615a42ec805b003e107c83780251ac6110426384672352456405186f70a1200ce10283948057020c005856900421764001802b0012189401f805b04ea00e433a869100e22f344008c008057020c0bc86bb0016072c0158033034e06c40ce8f571f6e3a1c76f80f303e2042c3db87b110261f1c111859d1f8213cc7d88471093d00ce01580830042199400585690bb2016c00f841f004a358c220869108ce015c051804b1c15007e00580210106000c332856908d2007a015c0210106000c31a802b00fa01ec0d3819d0106002c2b480210bb2079c5ce8033083e358c025c1bd072900ce0108665001615a40bd84890a921f7c85f402b801615a4015808d01160aba015c00b00b6020c31a80210006000433285690bb2007c20f906f0056358c2208063098e09ec36984671fa2456403480a305721bdc1ca82050065007e005805b01060084332856902f623ec220803f006a134c0b682db003e01d4080400380061a4c39185470095015e0008057057e014c7e885d521b902062b480a91c8901763328569200a11ac890844100b901de2b4846b0b2a448202bc27b04864332008c011083d00de02b86ff006d01b602d803f007101866ce81691c2900fe0e0803e8073358c01c851e80bf0b1c006405b82822ae202bc44308a9015639881bb077a01dc28d851d16f10036332851f0cae02d400640378ad2110c242886f03860714255403580c2180a00cc56300ea037c881820304162d2c3fa400b8002002c2608021003210cc01b40198016189405f400b8042006401b8253001618ac05f400b8cca0b5423780ab014a018c04584d304ca043c223800b087a196a00cc021003200d476387150e6a21ec3be803714d60b54031805508fa1b1c1e18321228a017c1d94055806e19d433f88c3017d0066010803700320b5402d90f507b60f6421e806c803300dc042801900ae0edc01b80850032015402b8e3700421c2c2b2808107863b1c4f1856f0225020616a806310c245141d985ad00bd015e6f3873510e63f7c7638e351d0600845aa8057167d015600c8085006e00842198bef0e6a21d443e883901023b1c5f7873510e63f7c1db80210226021c2b7881f00aa278a040c827102e38e47418b5716a62d540408a1c810f0efc5234019804200dc00c8085804200dc2b082d5135a15e437b810080c30b6c13240198ab6006403040838bb2116a030c44306f2106437f80608103145c3f184a1039a466203cc00116d901d633080d9062e0242038c731018d00a6014837280c7174c0974061813e0c8c195405f811a021202dc2d50242020a02bc81d103e01561e1867510c101463988dcb077a139a026c6f902d6190a024c72f02e6132475f401180220c5440d40478e621eca021c4db1a82062c1d1897a80831cbc6f09184807f04dc0f3403985b600b2019c19f0a25009e62e851b13b1))) (q (q (ReplayFast.packedGroup 5 0x156c229845d027a0be4005807f001a203400a400d80020554119831b00a60e9400b800f02620034017879e802f0554119810d001a00cc09a400f801e101c39f8515058a3414427881900863812007c1550466277c377800d9cae398c72c80731a01002e338826b000a24b4384874d08ba003c047841b13061be416f800d1c62002a006c1791b66008c0108399009a0a6c030400b80020f74539400587ba001431d861a800b006433887090e9a156c135808f092627dc6a2800b0b92172c2e386f90e0218ec1ee83cd05fe0004010800d05ea0bec0558643002e00143f280158a6a00a2002c02102e604241b686af01da0f5407583ab0092001429a81a905da00f477081ef1b3e3dd40378f98801b19c4135808f00020f7415a82b3053a0034201802d02aa02ac00a40198016171c37c8701079a0bfc10a82a507ae008200bc2b7008a0a8c0b58020801709ac338870906fe002c007c74d08ba0bea005c26b06fe104c3cc82770c7600041ee86710e120ad415983330072003c00580d101b6351411a80190a6a1d3422984d309e2074c0d9849509ea005a00cc7090ce209ac1bf883307ba0f3431d80390016034406d8d45066608d4236801b001e1ea414e82b3056a0c84209879904ee188417f874d05f2114c1628019009e00c40158021003e118421c854f1c2e367c7ba8fc31f5a166401d849c80570d3c1c7401981a21ea4159826b056a18ec17f82df0e12125400c802a801709ac338803f05fe09ac1bf8413085e006c01c800f0f520a7415982b50f3209dc31d867105be1c246a2874d08ba002c010802b18fe014429a400b819a002a015c29d0566008463f8035006e05e4107401b8072003c3d4829d056609ac1bf82b508261e6431d82ff0ce21c2400d842f0082081c10583d5004231fc015804a80a305e401b404b85be1a2414f853502f21d3422e80368083006c1358671007f023c0cc401b801e00e414e82b304d60dfc209827705fe19c43848103003600fc397838c8037003c01c829d056609ac1bf82ff0ce21c2400d803f81ba013c3a684530b22125200dc27704d60dfc20981030e120e1417e824705a20a22007c3cd05fe003c288880b0d5d003e135837f0826181c19982b3056a1e6413b863b00020f743388709007e1d6c3ae800f0036036c0818fe70e0a08d429a84c909e205640d9401b84d60dfc209860700720ccc1968277079a0bfc3598a2b21c2440c16983df0059003e199832d079a0bfc00786b302ee006a007c75d0eb609ac1bf82770ce21c24068874d08ba0be4168800e807f0ccc19683cd05fe1dac00d8727124100e6135837f0ce21c240b34037806e) (ReplayFast.packedGroup 3 0x241a680ed22ee202c0e082748027000400b80051db6048c009400580020014319401384960edc009400580160014010801510ea213441f806b003217043d7868b080e09440ec801c803300045b783b71805001600680010032001437d40199a8a0032005ce0f0015000e001800c802f00043194015802a00041e28eda802b001c39c80150002011a00ac499002a1c4c00390890032310c1db80168033001c39c908909f2009a00bc0070002087a00ac0070e69003e034895b001b2ffc00085b0801700045b940058e1219c41358005125a106c4c186f90e0200946d9826307ba0f3417f82df0bb21d346a28493011e)) (q (ReplayFast.packedGroup 1 0x3f7c43a883f0022004c3a78017000a002c05e82d502460034001800900320f0c237860904a2001c2f04003802e001400881230006002a00cc0a1014e) (ReplayFast.packedGroup 0 0x40018707001e18ca001c0050002000c3338eda8007002c001801510e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28512 : (runProg 6 (evenMask 217) (s28512,get4 s28512 0) p28512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h84 h93 h96 h100 h102 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28512 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z4903,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z5593 u36 36) u96 96) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2637,(R Z6961 u28 28),Z2637,Z2637⟩⟩,⟨⟨Z194,Z3866,Z194,Z194⟩,⟨(R Z940 u20 20),Z5034,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2007 71),(R (R Z5701 u36 36) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2836,Z7123,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z368 71),Z4300,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),Z5270,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2228 107),Z6733,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z2962 121),Z7316,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z551,Z4748,Z551,Z551⟩,⟨Z1379,Z5379,Z1379,Z1379⟩,⟨(R u107 Z2432 107),Z6824,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3339,Z7587,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z777,Z4942,Z777,Z777⟩,⟨Z1765,(R Z5628 u96 96),Z1765,Z1765⟩,⟨Z2666,Z7030,Z2666,Z2666⟩⟩,⟨⟨Z287,(R (R Z4004 u36 36) u100 100),Z287,Z287⟩,⟨(R u84 Z1005 84),Z5051,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2055 u36 36),Z5830,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2860,Z7182,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z430 65),(R Z4446 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,Z5298,Z1182,Z1182⟩,⟨(R (R Z2267 u36 36) u43 43),Z6753,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7341,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z583,Z4789,Z583,Z583⟩,⟨Z1436,Z5404,Z1436,Z1436⟩,⟨(R (R Z2475 u46 46) u64 64),Z6856,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3386,Z7723,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4979 u36 36) u96 96) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1903 102),(R Z5645 u96 96),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2719,Z7053,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z317 7),Z4119,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1021 84),Z5206,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u121 Z2117 121),Z5864,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2888,Z7216,Z2888,Z2888⟩⟩,⟨⟨Z477,(R (R Z4495 u36 36) u100 100),Z477,Z477⟩,⟨(R u57 Z1250 57),(R (R Z5315 u36 36) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6774,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R Z3119 u128 128),Z7391,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4833 u96 96),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5438 u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2512 57),Z6889,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3446,(R Z7766 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z894 84),(R (R Z4999 u36 36) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1971 102),(R (R Z5682 u36 36) u100 100),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u126 Z2800 126),Z7076,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z334,Z4232,Z334,Z334⟩,⟨Z1077,(R Z5241 u96 96),Z1077,Z1077⟩,⟨Z2177,Z6713,Z2177,Z2177⟩,⟨(R Z2930 u128 128),(R Z7256 u28 28),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z499,Z4639,Z499,Z499⟩,⟨Z1328,(R Z5350 u96 96),Z1328,Z1328⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6801,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7465,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z689,Z4865,Z689,Z689⟩,⟨(R u30 Z1608 30),Z5482,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6918,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z749 71),(R (R Z4925 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1720,(R (R (R Z5597 u36 36) u96 96) u100 100),Z1720,Z1720⟩,⟨Z2647,Z6977,Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z945 84),Z5038,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2016 71),(R (R Z5706 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2840,Z7158,Z2840,Z2840⟩⟩,⟨⟨Z387,Z4308,Z387,Z387⟩,⟨(R u7 Z1145 7),Z5275,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2236 107),(R Z6738 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7324,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z561,(R (R Z4772 u36 36) u100 100),Z561,Z561⟩,⟨Z1389,Z5391,Z1389,Z1389⟩,⟨(R u107 Z2438 107),Z6831,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3353,Z7638,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z791,Z4947,Z791,Z791⟩,⟨(R Z1791 u43 43),(R Z5632 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2677,Z7036,Z2677,Z2677⟩⟩,⟨⟨(R u102 Z291 102),Z4060,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z1009 84),Z5055,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u102 Z2070 102),Z5836,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2865,Z7187,Z2865,Z2865⟩⟩,⟨⟨Z452,(R Z4461 u96 96),Z452,Z452⟩,⟨(R Z1203 u20 20),Z5302,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2274 107),Z6758,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u121 Z3057 121),Z7347,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z588,Z4795,Z588,Z588⟩,⟨(R u93 Z1485 93),Z5409,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2484,Z6869,Z2484,Z2484⟩,⟨Z3415,(R Z7736 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),(R Z4985 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1952 102),(R Z5649 u96 96),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7057,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4192,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1046,Z5212,Z1046,Z1046⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5868,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7227,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4504 u36 36) u100 100),Z483,Z483⟩,⟨(R u121 Z1270 121),Z5321,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2336,Z6782,Z2336,Z2336⟩,⟨(R u126 Z3205 126),Z7419,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z647,(R Z4837 u96 96),Z647,Z647⟩,⟨Z1560,(R (R Z5444 u36 36) u100 100),Z1560,Z1560⟩,⟨(R u121 Z2541 121),Z6896,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3488,Z7809,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z902 84),Z5014,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1975 102),(R (R Z5687 u36 36) u100 100),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u126 Z2809 126),Z7091,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4248,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,(R Z5245 u96 96),Z1082,Z1082⟩,⟨Z2187,Z6717,Z2187,Z2187⟩,⟨(R u57 Z2945 57),Z7278,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4688,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1339 u94 94),(R (R Z5356 u36 36) u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6807,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3317,Z7482,Z3317,Z3317⟩⟩,⟨⟨(R Z702 u94 94),Z4886,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1663 1),Z5490,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,Z6924,Z2608,Z2608⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z762,Z4932,Z762,Z762⟩,⟨(R u102 Z1743 102),(R Z5612 u96 96),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2656,(R Z6994 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3885,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,Z5042,Z969,Z969⟩,⟨(R u71 Z2022 71),Z5780,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2852,Z7166,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4422 u36 36) u96 96) u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1163 71),Z5288,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2240 107),Z6744,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u57 Z3019 57),Z7328,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4778,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1393,Z5395,Z1393,Z1393⟩,⟨(R u107 Z2444 107),Z6835,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3372,Z7669,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z805 u96 96),Z4951,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1871,(R Z5636 u96 96),Z1871,Z1871⟩,⟨(R u84 Z2696 84),Z7041,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4076 u36 36) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1013 84),(R (R Z5196 u36 36) u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2081 u100 100),Z5849,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2873,Z7198,Z2873,Z2873⟩⟩,⟨⟨Z459,(R (R Z4474 u36 36) u100 100),Z459,Z459⟩,⟨(R u84 Z1215 84),Z5306,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2281,Z6763,Z2281,Z2281⟩,⟨Z3071,Z7352,Z3071,Z3071⟩⟩,⟨⟨Z592,Z4807,Z592,Z592⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5414,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2498,Z6875,Z2498,Z2498⟩,⟨Z3425,(R Z7752 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,(R Z4989 u96 96),Z864,Z864⟩,⟨(R u102 Z1960 102),(R (R Z5665 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2749,Z7063,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4206 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1054 93),Z5217,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2140,Z5872,Z2140,Z2140⟩,⟨Z2910,Z7241,Z2910,Z2910⟩⟩,⟨⟨Z487,Z4559,Z487,Z487⟩,⟨(R u121 Z1277 121),(R (R (R Z5340 u36 36) u96 96) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u125 125),Z6787,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3231,(R Z7448 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4844 u36 36) u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1572,(R (R Z5451 u36 36) u100 100),Z1572,Z1572⟩,⟨(R u121 Z2548 121),Z6904,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3501⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3854,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z906 84),Z5018,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1984 7),(R (R Z5691 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2816 126),Z7107,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4268 u36 36) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1114,(R (R Z5251 u36 36) u100 100),Z1114,Z1114⟩,⟨(R u107 Z2219 107),Z6724,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z2949 121),Z7292,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4727,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1361,(R (R Z5360 u36 36) u100 100),Z1361,Z1361⟩,⟨Z2405,Z6813,Z2405,Z2405⟩,⟨Z3322,Z7516,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),Z4894,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1680,Z5503,Z1680,Z1680⟩,⟨Z2613,Z6928,Z2613,Z2613⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z771,Z4936,Z771,Z771⟩,⟨(R u102 Z1756 102),(R Z5616 u96 96),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2662,Z7016,Z2662,Z2662⟩⟩,⟨⟨(R Z270 u38 38),Z3986,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1001 84),Z5046,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2038,Z5785,Z2038,Z2038⟩,⟨Z2856,Z7174,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z422 65),(R Z4430 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),Z5292,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2255,Z6749,Z2255,Z2255⟩,⟨(R u57 Z3031 57),Z7335,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z578,Z4783,Z578,Z578⟩,⟨(R u84 Z1428 84),Z5400,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2459,(R Z6843 u28 28),Z2459,Z2459⟩,⟨Z3378,(R Z7696 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z810 u96 96),Z4961,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u102 Z1898 102),(R Z5640 u96 96),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u84 Z2705 84),Z7047,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u7 Z312 7),Z4091,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1017 84),Z5202,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u57 Z2100 57),Z5856,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2877,Z7202,Z2877,Z2877⟩⟩,⟨⟨Z469,(R (R Z4490 u36 36) u100 100),Z469,Z469⟩,⟨(R u84 Z1227 84),Z5310,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2306,Z6768,Z2306,Z2306⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7383,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z624 u29 29),(R Z4828 u96 96),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R Z5431 u36 36) u96 96) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2505 u128 128),Z6883,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3437,(R Z7762 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨(R Z885 u20 20),(R (R Z4995 u36 36) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1965 102),(R (R Z5669 u36 36) u100 100),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2767 u125 125),Z7069,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4221,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1064 93),(R (R (R Z5235 u36 36) u96 96) u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6554 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z2925 u128 128),Z7247,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z491,Z4579,Z491,Z491⟩,⟨(R u30 Z1305 30),(R Z5346 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2380 126),Z6794,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7452 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z679,(R (R Z4848 u36 36) u100 100),Z679,Z679⟩,⟨(R u93 Z1594 93),Z5468,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2560,Z6911,Z2560,Z2560⟩,Z3519⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3861,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z910,Z5030,Z910,Z910⟩,⟨(R u7 Z1992 7),(R (R Z5697 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2827,Z7117,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z362 71),Z4287,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u94 94),(R (R Z5255 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2223 107),Z6728,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z2955 121),Z7308,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z546,(R (R Z4739 u36 36) u100 100),Z546,Z546⟩,⟨Z1372,Z5375,Z1372,Z1372⟩,⟨(R u107 Z2428 107),Z6818,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3327,Z7566,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z733 71),Z4899,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z5588 u36 36) u96 96) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2626,Z6939,Z2626,Z2626⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),Z4921,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5594 u36 36) u96 96) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2642,Z6965,Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z941 u20 20),Z5035,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2010 71),(R (R Z5702 u36 36) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2837,Z7124,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z369 71),Z4301,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),Z5271,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2230 107),Z6735,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z2963 121),Z7319,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z553,Z4750,Z553,Z553⟩,⟨Z1384,Z5380,Z1384,Z1384⟩,⟨(R u107 Z2433 107),Z6825,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3341,(R Z7593 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z780,Z4944,Z780,Z780⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z5629 u96 96),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2667,Z7032,Z2667,Z2667⟩⟩,⟨⟨(R u102 Z288 102),Z4012,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z1006 84),Z5052,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u102 Z2058 102),Z5831,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2862,Z7183,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z431 65),(R Z4448 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1184,Z5299,Z1184,Z1184⟩,⟨(R u107 Z2269 107),(R Z6754 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u121 Z3048 121),Z7342,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z584,Z4791,Z584,Z584⟩,⟨(R u84 Z1440 84),Z5405,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6863,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3388,Z7726,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z843 65),(R Z4981 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1905 102),(R Z5646 u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2732,Z7054,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z318 71),Z4189,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1022 84),Z5207,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u121 Z2119 121),Z5865,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2897,Z7222,Z2897,Z2897⟩⟩,⟨⟨Z478,(R (R Z4496 u36 36) u100 100),Z478,Z478⟩,⟨(R u57 Z1251 57),Z5317,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6775,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3120 u128 128),Z7395,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4834 u96 96),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1553,(R Z5439 u96 96),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6890,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3447,(R Z7767 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,(R (R Z5000 u36 36) u100 100),Z897,Z897⟩,⟨(R u102 Z1972 102),(R (R Z5683 u36 36) u100 100),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u126 Z2803 126),Z7077,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4236,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1078 30),(R Z5242 u96 96),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2180,Z6714,Z2180,Z2180⟩,⟨(R u57 Z2939 57),Z7266,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z505,Z4644,Z505,Z505⟩,⟨(R Z1336 u94 94),(R Z5351 u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2390 126),Z6802,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7470,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z693,Z4879,Z693,Z693⟩,⟨Z1614,Z5483,Z1614,Z1614⟩,⟨(R (R Z2585 u54 54) u58 58),Z6919,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),Z4927,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1732,(R Z5609 u96 96),Z1732,Z1732⟩,⟨Z2651,Z6981,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z947 84),Z5039,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2018 71),(R (R Z5707 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2848,Z7159,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z389 1),Z4311,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),Z5276,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2237 107),Z6741,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7325,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z564,Z4774,Z564,Z564⟩,⟨Z1390,Z5392,Z1390,Z1390⟩,⟨(R u107 Z2439 107),Z6832,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3355,Z7639,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z795,Z4948,Z795,Z795⟩,⟨(R u107 Z1805 107),(R Z5633 u96 96),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2688 u20 20),Z7037,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4070 u96 96),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1010 84),Z5056,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z2071 102),Z5840,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2866,Z7189,Z2866,Z2866⟩⟩,⟨⟨Z453,(R Z4462 u96 96),Z453,Z453⟩,⟨(R Z1205 u20 20),Z5303,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2275 107),Z6759,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7348,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z589,Z4796,Z589,Z589⟩,⟨(R u93 Z1487 93),Z5411,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2487,Z6870,Z2487,Z2487⟩,⟨Z3417,(R Z7737 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R Z4986 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1954 102),(R Z5650 u96 96),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7060,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4194,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1047 u29 29),Z5214,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u121 Z2126 121),Z5869,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2905,Z7233,Z2905,Z2905⟩⟩,⟨⟨Z484,(R (R Z4506 u36 36) u100 100),Z484,Z484⟩,⟨(R u121 Z1271 121),Z5323,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2339,(R Z6783 u28 28),Z2339,Z2339⟩,⟨(R u126 Z3207 126),Z7440,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z652,(R (R Z4839 u36 36) u100 100),Z652,Z652⟩,⟨Z1562,(R (R Z5448 u36 36) u100 100),Z1562,Z1562⟩,⟨(R u121 Z2542 121),Z6897,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3491,Z7812,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z903 84),Z5015,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1976 102),(R (R Z5688 u36 36) u100 100),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7096,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4262 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 Z1087 30),(R Z5246 u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2188,Z6718,Z2188,Z2188⟩,⟨(R u57 Z2946 57),Z7279,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z522,Z4704,Z522,Z522⟩,⟨(R Z1340 u94 94),(R (R Z5357 u36 36) u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2401,(R Z6808 u28 28),Z2401,Z2401⟩,⟨Z3318,Z7484,Z3318,Z3318⟩⟩,⟨⟨(R Z703 u94 94),Z4888,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1666 1),Z5495,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2610,Z6925,Z2610,Z2610⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z764,Z4933,Z764,Z764⟩,⟨(R u102 Z1744 102),(R Z5613 u96 96),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2658,(R Z6997 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z247,(R (R Z3927 u36 36) u100 100),Z247,Z247⟩,⟨(R u84 Z997 84),Z5043,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2023 71),Z5781,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2853,Z7169,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4423 u36 36) u96 96) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z5289,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2241 107),Z6745,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u57 Z3020 57),Z7330,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z573,Z4780,Z573,Z573⟩,⟨(R u84 Z1422 84),Z5396,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2446 107),Z6838,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3373,Z7678,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z807 u96 96),(R Z4953 u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1885,(R Z5637 u96 96),Z1885,Z1885⟩,⟨Z2697,Z7042,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z304 7),Z4081,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1014 84),Z5198,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2083,Z5853,Z2083,Z2083⟩,⟨Z2874,Z7199,Z2874,Z2874⟩⟩,⟨⟨Z461,(R (R Z4476 u36 36) u100 100),Z461,Z461⟩,⟨(R u84 Z1220 84),Z5307,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2287,Z6765,Z2287,Z2287⟩,⟨(R (R Z3092 u58 58) u64 64),Z7376,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z593,Z4809,Z593,Z593⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5415,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2501 u128 128),Z6876,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3427,(R Z7757 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3808,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z871,(R Z4990 u96 96),Z871,Z871⟩,⟨(R u102 Z1961 102),(R (R Z5666 u36 36) u100 100),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2758,Z7064,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4208 u36 36) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1056,Z5218,Z1056,Z1056⟩,⟨Z2151,Z6038,Z2151,Z2151⟩,⟨Z2911,Z7242,Z2911,Z2911⟩⟩,⟨⟨Z488,Z4563,Z488,Z488⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5342 u96 96),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2346 u125 125),Z6789,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7449 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4845 u36 36) u100 100),Z657,Z657⟩,⟨(R u93 Z1590 93),(R (R Z5452 u36 36) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2550 121),Z6905,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3858,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z907,Z5019,Z907,Z907⟩,⟨(R u7 Z1986 7),(R (R Z5693 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7111,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4275,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),(R (R Z5252 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2220 107),Z6725,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z2951 121),Z7300,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4731,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1363 u28 28),(R (R Z5361 u36 36) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2409,Z6814,Z2409,Z2409⟩,⟨Z3323,(R Z7527 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z716 7),Z4895,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5504,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z6929,Z2619,Z2619⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z773,Z4937,Z773,Z773⟩,⟨(R u102 Z1757 102),(R Z5625 u96 96),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2663,Z7021,Z2663,Z2663⟩⟩,⟨⟨(R Z271 u38 38),Z3988,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z1002 84),Z5048,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2050,Z5787,Z2050,Z2050⟩,⟨Z2857,Z7175,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z424 65),(R Z4431 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),Z5294,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,Z6750,Z2258,Z2258⟩,⟨(R u57 Z3033 57),Z7337,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z579,Z4784,Z579,Z579⟩,⟨(R u84 Z1429 84),Z5401,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2461,(R Z6844 u28 28),Z2461,Z2461⟩,⟨Z3382,Z7707,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),Z4962,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1899 102),(R Z5641 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u84 Z2707 84),Z7048,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z314 7),Z4095,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1018 84),Z5203,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u57 Z2102 57),Z5857,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2878,Z7209,Z2878,Z2878⟩⟩,⟨⟨Z472,(R (R Z4492 u36 36) u100 100),Z472,Z472⟩,⟨(R Z1232 u96 96),Z5311,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2310,Z6771,Z2310,Z2310⟩,⟨Z3105,Z7384,Z3105,Z3105⟩⟩,⟨⟨(R Z625 u29 29),(R Z4830 u96 96),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5433 u96 96),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2506 u128 128),Z6884,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3441,(R Z7763 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,⟨(R Z887 u20 20),(R (R Z4996 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1966 102),(R (R Z5670 u36 36) u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2769 u125 125),Z7071,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4222,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1067 93),(R Z5237 u96 96),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6562 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z2926 u128 128),(R Z7252 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z492,Z4582,Z492,Z492⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5347 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6795,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3255,Z7458,Z3255,Z3255⟩⟩,⟨⟨Z680,Z4860,Z680,Z680⟩,⟨(R u93 Z1595 93),Z5469,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2570,Z6912,Z2570,Z2570⟩,Z3521⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3862,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z915,Z5031,Z915,Z915⟩,⟨(R u7 Z1993 7),(R (R Z5698 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2828,(R Z7118 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z363 71),Z4291,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u94 94),(R (R Z5256 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2224 107),Z6730,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z2956 121),Z7309,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z547,Z4743,Z547,Z547⟩,⟨Z1373,Z5376,Z1373,Z1373⟩,⟨Z2429,Z6821,Z2429,Z2429⟩,⟨Z3328,Z7571,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z736 71),Z4900,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5590 u36 36) u96 96) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z6940,Z2632,Z2632⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z746 71),Z4922,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,(R (R (R Z5595 u36 36) u96 96) u100 100),Z1706,Z1706⟩,⟨Z2644,Z6966,Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z5036,Z943,Z943⟩,⟨(R u71 Z2012 71),(R (R Z5704 u36 36) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2838,Z7127,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z370 71),Z4303,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),Z5273,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2232 107),Z6736,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7320,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z555,Z4768,Z555,Z555⟩,⟨Z1386,Z5381,Z1386,Z1386⟩,⟨(R u107 Z2434 107),Z6826,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3351,(R Z7595 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z785,Z4945,Z785,Z785⟩,⟨(R Z1788 u36 36),(R Z5630 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2668,Z7033,Z2668,Z2668⟩⟩,⟨⟨(R u102 Z289 102),Z4058,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1007 84),Z5053,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z2059 102),Z5832,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2863,Z7184,Z2863,Z2863⟩⟩,⟨⟨Z436,(R Z4452 u96 96),Z436,Z436⟩,⟨Z1191,Z5300,Z1191,Z1191⟩,⟨(R u107 Z2271 107),Z6756,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u121 Z3055 121),Z7345,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z585,Z4792,Z585,Z585⟩,⟨(R Z1443 u96 96),Z5406,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6865,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3390,Z7729,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),(R Z4983 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1923,(R Z5647 u96 96),Z1923,Z1923⟩,⟨Z2735,Z7055,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),Z4190,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1023,(R Z5209 u96 96),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5866,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7223,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z479,(R (R Z4498 u36 36) u100 100),Z479,Z479⟩,⟨(R u121 Z1265 121),Z5319,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2322,Z6778,Z2322,Z2322⟩,⟨Z3121,Z7397,Z3121,Z3121⟩⟩,⟨⟨(R u93 Z641 93),(R Z4835 u96 96),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1558,(R Z5440 u96 96),Z1558,Z1558⟩,⟨(R u121 Z2535 121),Z6894,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3449,(R Z7768 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,(R (R Z5001 u36 36) u100 100),Z899,Z899⟩,⟨(R u102 Z1973 102),(R (R Z5684 u36 36) u100 100),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7078,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4240,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1079,(R Z5243 u96 96),Z1079,Z1079⟩,⟨Z2183,Z6715,Z2183,Z2183⟩,⟨(R u57 Z2940 57),Z7271,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z514,Z4647,Z514,Z514⟩,⟨(R Z1337 u94 94),(R (R Z5353 u36 36) u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6803,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7475,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4884,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5485,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6920,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z754,Z4930,Z754,Z754⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5610 u96 96),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2652,Z6987,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3883,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z948 84),Z5040,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2019 71),Z5771,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2849,Z7162,Z2849,Z2849⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4322 u36 36) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z5285,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2238 107),Z6742,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7326,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4776,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1391,Z5393,Z1391,Z1391⟩,⟨(R u107 Z2440 107),Z6833,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3357,(R Z7648 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z797,Z4949,Z797,Z797⟩,⟨(R u107 Z1808 107),(R Z5634 u96 96),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2693,Z7039,Z2693,Z2693⟩⟩,⟨⟨(R u102 Z293 102),(R Z4072 u96 96),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z1011 84),Z5193,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u102 Z2072 102),Z5841,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2868,(R Z7192 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z455,(R Z4463 u96 96),Z455,Z455⟩,⟨(R u84 Z1209 84),Z5304,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2278 107),Z6760,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u121 Z3059 121),Z7350,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z590,(R Z4800 u96 96),Z590,Z590⟩,⟨(R u93 Z1490 93),Z5412,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2489,Z6871,Z2489,Z2489⟩,⟨Z3422,(R Z7740 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R Z4987 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1955 102),(R Z5651 u96 96),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7061,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4196,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1049 u29 29),Z5215,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2128 121),Z5870,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2907,Z7234,Z2907,Z2907⟩⟩,⟨⟨Z485,(R (R Z4508 u36 36) u100 100),Z485,Z485⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5324,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2342 u125 125),Z6784,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7444 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z653,(R (R Z4842 u36 36) u100 100),Z653,Z653⟩,⟨Z1563,(R (R Z5449 u36 36) u100 100),Z1563,Z1563⟩,⟨(R u121 Z2544 121),Z6900,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3495,Z7828,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3839,Z141,Z141⟩,⟨(R u84 Z904 84),Z5016,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1977,(R (R Z5689 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u126 Z2813 126),Z7101,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4264 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,(R (R Z5248 u36 36) u100 100),Z1088,Z1088⟩,⟨(R u107 Z2216 107),Z6719,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z2947 57),Z7282,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 Z523 107),Z4715,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1341,(R (R Z5358 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2403,Z6811,Z2403,Z2403⟩,⟨Z3319,Z7488,Z3319,Z3319⟩⟩,⟨⟨(R Z704 u94 94),Z4891,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1672 1),Z5499,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,Z6926,Z2611,Z2611⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z765,Z4934,Z765,Z765⟩,⟨Z1746,(R Z5614 u96 96),Z1746,Z1746⟩,⟨Z2660,(R Z6999 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z268,Z3976,Z268,Z268⟩,⟨(R u84 Z998 84),Z5044,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2024,Z5783,Z2024,Z2024⟩,⟨Z2854,Z7172,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4424 u36 36) u96 96) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z5290,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,Z6747,Z2242,Z2242⟩,⟨(R u57 Z3022 57),Z7331,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z575,Z4781,Z575,Z575⟩,⟨Z1423,Z5397,Z1423,Z1423⟩,⟨Z2451,(R Z6841 u28 28),Z2451,Z2451⟩,⟨Z3375,Z7684,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z808 u96 96),(R (R Z4954 u36 36) u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1893 u38 38),(R Z5638 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u84 Z2699 84),(R Z7043 u28 28),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z309 7),Z4083,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1015 84),Z5200,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u57 Z2089 57),Z5854,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2875,Z7200,Z2875,Z2875⟩⟩,⟨⟨Z462,(R (R Z4482 u36 36) u100 100),Z462,Z462⟩,⟨(R u84 Z1221 84),Z5308,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2294 u100 100),Z6766,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7381,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z599,Z4811,Z599,Z599⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5416,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2503 u128 128),Z6877,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3428,(R Z7760 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,(R (R Z4992 u36 36) u100 100),Z882,Z882⟩,⟨(R u102 Z1962 102),(R (R Z5667 u36 36) u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2761,Z7067,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z328 71),Z4213,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1058 93),Z5219,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6434,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2916,Z7243,Z2916,Z2916⟩⟩,⟨⟨Z489,Z4567,Z489,Z489⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5344 u96 96),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2347 u125 125),Z6790,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7450 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4846 u36 36) u100 100),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u93 Z1591 93),(R (R Z5453 u36 36) u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2551 121),Z6906,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3859,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z908,Z5020,Z908,Z908⟩,⟨(R u7 Z1987 7),(R (R Z5695 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,Z7113,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),Z4276,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1124 u94 94),(R (R Z5253 u36 36) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 Z2221 107),Z6726,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z2952 121),Z7306,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4734,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1364 u28 28),(R (R Z5362 u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2415,Z6815,Z2415,Z2415⟩,⟨Z3325,(R Z7530 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),Z4896,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z5505,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z6930,Z2620,Z2620⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z774,(R Z4939 u96 96),Z774,Z774⟩,⟨Z1758,(R Z5626 u96 96),Z1758,Z1758⟩,⟨Z2664,Z7022,Z2664,Z2664⟩⟩,⟨⟨(R Z272 u38 38),(R Z3998 u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u84 Z1003 84),Z5049,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5828,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2858,Z7176,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z427 65),(R Z4437 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),Z5295,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2261,Z6751,Z2261,Z2261⟩,⟨(R u121 Z3045 121),Z7338,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z581,(R Z4786 u96 96),Z581,Z581⟩,⟨(R u84 Z1434 84),Z5402,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2463,(R Z6846 u28 28),Z2463,Z2463⟩,⟨Z3384,Z7718,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z817 1),Z4963,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1900 102),(R Z5642 u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u84 Z2710 84),Z7049,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z315 7),Z4107,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1019 84),Z5204,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5859,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2884,Z7211,Z2884,Z2884⟩⟩,⟨⟨Z473,(R (R Z4493 u36 36) u100 100),Z473,Z473⟩,⟨Z1235,Z5312,Z1235,Z1235⟩,⟨(R (R Z2316 u46 46) u61 61),Z6772,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3117,Z7387,Z3117,Z3117⟩⟩,⟨⟨(R u93 Z628 93),(R Z4831 u96 96),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5435 u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2507,Z6885,Z2507,Z2507⟩,⟨Z3443,(R Z7764 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z4997 u36 36) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1968 102),(R (R Z5671 u36 36) u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2770 u125 125),(R Z7072 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4223,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1072,(R Z5239 u96 96),Z1072,Z1072⟩,⟨Z2166,Z6658,Z2166,Z2166⟩,⟨(R Z2928 u128 128),(R Z7253 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z493,Z4587,Z493,Z493⟩,⟨Z1317,(R Z5348 u96 96),Z1317,Z1317⟩,⟨(R u126 Z2384 126),Z6799,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3257,Z7463,Z3257,Z3257⟩⟩,⟨⟨Z683,Z4863,Z683,Z683⟩,⟨Z1598,Z5470,Z1598,Z1598⟩,⟨Z2576,Z6913,Z2576,Z2576⟩,Z3522⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3863,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z917,Z5032,Z917,Z917⟩,⟨(R u7 Z1995 7),(R (R Z5699 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2829,Z7121,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z365 71),Z4296,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1129,(R (R Z5257 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u107 Z2225 107),Z6731,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z2957 121),Z7314,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z548,Z4746,Z548,Z548⟩,⟨Z1374,Z5377,Z1374,Z1374⟩,⟨Z2430,Z6822,Z2430,Z2430⟩,⟨Z3335,Z7572,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z739 71),Z4901,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5591 u36 36) u96 96) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z6953,Z2634,Z2634⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z748 71),(R Z4924 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R (R (R Z5596 u36 36) u96 96) u100 100),Z1712,Z1712⟩,⟨Z2645,Z6971,Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z944 84),Z5037,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2013 71),(R (R Z5705 u36 36) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2839,(R Z7135 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z386,Z4307,Z386,Z386⟩,⟨(R u7 Z1141 7),Z5274,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2233 107),Z6737,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7321,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z557,(R Z4771 u96 96),Z557,Z557⟩,⟨Z1388,Z5390,Z1388,Z1388⟩,⟨Z2435,Z6828,Z2435,Z2435⟩,⟨Z3352,Z7628,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z788,Z4946,Z788,Z788⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z5631 u96 96),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2671,Z7035,Z2671,Z2671⟩⟩,⟨⟨Z290,Z4059,Z290,Z290⟩,⟨(R u84 Z1008 84),Z5054,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2064,Z5834,Z2064,Z2064⟩,⟨Z2864,Z7186,Z2864,Z2864⟩⟩,⟨⟨Z440,(R Z4456 u96 96),Z440,Z440⟩,⟨Z1197,Z5301,Z1197,Z1197⟩,⟨(R u107 Z2272 107),Z6757,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7346,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z587,Z4794,Z587,Z587⟩,⟨(R u93 Z1484 93),Z5407,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6868,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3413,Z7732,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),(R Z4984 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1951 102),(R Z5648 u96 96),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7056,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4191,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1044 u29 29),(R (R Z5210 u36 36) u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5867,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7226,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z480,(R (R Z4502 u36 36) u100 100),Z480,Z480⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5320,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2323,Z6780,Z2323,Z2323⟩,⟨(R u126 Z3204 126),(R Z7413 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4836 u96 96),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1559,(R Z5442 u96 96),Z1559,Z1559⟩,⟨(R u121 Z2538 121),Z6895,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3471,Z7796,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z901 84),Z5013,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1974 102),(R (R Z5686 u36 36) u100 100),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u126 Z2807 126),Z7079,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4246,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1081 30),(R Z5244 u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2185,Z6716,Z2185,Z2185⟩,⟨(R u57 Z2941 57),Z7274,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4659,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1338,(R (R Z5355 u36 36) u100 100),Z1338,Z1338⟩,⟨(R u126 Z2393 126),Z6806,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R Z3263 u125 125),Z7479,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z701 u94 94),Z4885,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1659,Z5487,Z1659,Z1659⟩,⟨Z2607,Z6921,Z2607,Z2607⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,Z4931,Z758,Z758⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5611 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2655,Z6988,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3884,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z952 84),Z5041,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2021 71),Z5779,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2851,Z7164,Z2851,Z2851⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4421 u36 36) u96 96) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z5286,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2239 107),Z6743,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3018,Z7327,Z3018,Z3018⟩⟩,⟨⟨(R Z571 u28 28),Z4777,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1392,Z5394,Z1392,Z1392⟩,⟨Z2441,Z6834,Z2441,Z2441⟩,⟨Z3359,(R Z7650 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3752,Z35,Z35⟩,⟨Z799,Z4950,Z799,Z799⟩,⟨(R Z1814 u100 100),(R Z5635 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2694,Z7040,Z2694,Z2694⟩⟩,⟨⟨Z294,(R (R Z4074 u36 36) u100 100),Z294,Z294⟩,⟨(R u84 Z1012 84),(R Z5195 u96 96),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2076,Z5848,Z2076,Z2076⟩,⟨Z2872,Z7195,Z2872,Z2872⟩⟩,⟨⟨Z456,(R Z4464 u96 96),Z456,Z456⟩,⟨Z1212,Z5305,Z1212,Z1212⟩,⟨Z2280,Z6761,Z2280,Z2280⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7351,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z591,(R (R Z4801 u36 36) u100 100),Z591,Z591⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5413,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2491,Z6873,Z2491,Z2491⟩,⟨Z3424,(R Z7750 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,(R Z4988 u96 96),Z859,Z859⟩,⟨(R u102 Z1959 102),(R Z5652 u96 96),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2745 u61 61),Z7062,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4204 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u93 Z1051 93),Z5216,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2136,Z5871,Z2136,Z2136⟩,⟨Z2908,Z7237,Z2908,Z2908⟩⟩,⟨⟨Z486,(R (R Z4510 u36 36) u100 100),Z486,Z486⟩,⟨(R u121 Z1276 121),Z5326,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u125 125),Z6786,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3211,(R Z7446 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z654,(R (R Z4843 u36 36) u100 100),Z654,Z654⟩,⟨Z1571,(R (R Z5450 u36 36) u100 100),Z1571,Z1571⟩,⟨(R u121 Z2547 121),Z6901,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3498,Z7851,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3841,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z905 84),Z5017,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1981 7),(R (R Z5690 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7103,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4266 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,(R (R Z5250 u36 36) u100 100),Z1108,Z1108⟩,⟨(R u107 Z2217 107),Z6720,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7289,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z525,Z4719,Z525,Z525⟩,⟨Z1358,(R (R Z5359 u36 36) u100 100),Z1358,Z1358⟩,⟨Z2404,Z6812,Z2404,Z2404⟩,⟨Z3321,Z7507,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),Z4892,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1677 1),Z5502,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2612,Z6927,Z2612,Z2612⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z770,Z4935,Z770,Z770⟩,⟨(R u102 Z1755 102),(R Z5615 u96 96),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2661,(R Z7000 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R Z269 u38 38),Z3984,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1000 84),Z5045,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2030,Z5784,Z2030,Z2030⟩,⟨Z2855,Z7173,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z421 65),(R Z4429 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),Z5291,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,Z6748,Z2254,Z2254⟩,⟨(R u57 Z3029 57),Z7332,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z576,Z4782,Z576,Z576⟩,⟨Z1424,Z5399,Z1424,Z1424⟩,⟨Z2454,(R Z6842 u28 28),Z2454,Z2454⟩,⟨Z3376,Z7687,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z809 u96 96),Z4960,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1894 u38 38),(R Z5639 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u84 Z2701 84),Z7045,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z310 7),Z4084,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1016 84),Z5201,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u57 Z2093 57),Z5855,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2876,Z7201,Z2876,Z2876⟩⟩,⟨⟨Z467,(R (R Z4486 u36 36) u100 100),Z467,Z467⟩,⟨Z1224,Z5309,Z1224,Z1224⟩,⟨Z2295,Z6767,Z2295,Z2295⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7382,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4826 u36 36) u96 96) u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5417,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2504 u128 128),Z6880,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3430,(R Z7761 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,(R (R Z4994 u36 36) u100 100),Z883,Z883⟩,⟨(R u102 Z1963 102),(R (R Z5668 u36 36) u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2766 u125 125),Z7068,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4214,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1060 93),Z5220,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6518,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2920,Z7244,Z2920,Z2920⟩⟩,⟨⟨Z490,Z4575,Z490,Z490⟩,⟨Z1288,(R Z5345 u96 96),Z1288,Z1288⟩,⟨(R u126 Z2377 126),Z6791,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7451 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4847 u36 36) u100 100),Z663,Z663⟩,⟨(R u93 Z1592 93),Z5467,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2556,Z6910,Z2556,Z2556⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3860,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z909,Z5029,Z909,Z909⟩,⟨(R u7 Z1990 7),(R (R Z5696 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2826,Z7114,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z361 71),Z4283,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u94 94),(R (R Z5254 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2222 107),Z6727,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z2953 121),Z7307,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z540,(R Z4738 u96 96),Z540,Z540⟩,⟨Z1370,Z5374,Z1370,Z1370⟩,⟨(R Z2427 u43 43),Z6817,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3326,Z7562,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),Z4897,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z5506,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6931,Z2623,Z2623⟩,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3727,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,(R (R Z4940 u36 36) u100 100),Z776,Z776⟩,⟨(R Z1762 u100 100),(R Z5627 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2665,Z7026,Z2665,Z2665⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4002 u36 36) u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z1004 84),Z5050,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5829,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2859,Z7177,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z428 65),(R Z4439 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),Z5296,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6752,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨(R u121 Z3046 121),Z7339,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z582,(R (R Z4787 u36 36) u100 100),Z582,Z582⟩,⟨(R u84 Z1435 84),Z5403,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2472,(R Z6847 u28 28),Z2472,Z2472⟩,⟨Z3385,Z7719,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),Z4964,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1902 102),(R Z5644 u96 96),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2713 u100 100),Z7052,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u7 Z316 7),Z4112,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1020 84),Z5205,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u121 Z2115 121),Z5861,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2885,Z7215,Z2885,Z2885⟩⟩,⟨⟨Z476,(R (R Z4494 u36 36) u100 100),Z476,Z476⟩,⟨(R u57 Z1239 57),(R Z5314 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6773,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R Z3118 u128 128),Z7390,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z629,(R Z4832 u96 96),Z629,Z629⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5437 u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2509 57),Z6886,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3445,(R Z7765 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z892 84),(R (R Z4998 u36 36) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1969 102),(R (R Z5681 u36 36) u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2771 u125 125),Z7075,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4230,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1076,(R Z5240 u96 96),Z1076,Z1076⟩,⟨Z2173,Z6694,Z2173,Z2173⟩,⟨(R Z2929 u128 128),(R Z7255 u28 28),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z496,Z4635,Z496,Z496⟩,⟨Z1322,(R Z5349 u96 96),Z1322,Z1322⟩,⟨(R u126 Z2386 126),Z6800,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7464,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z685,Z4864,Z685,Z685⟩,⟨(R Z1604 u96 96),Z5472,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6916,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3524⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3864,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z935,Z5033,Z935,Z935⟩,⟨(R u7 Z1996 7),(R (R Z5700 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2830,Z7122,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z367 71),Z4299,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),Z5269,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2226 107),Z6732,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z2961 121),Z7315,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z550,Z4747,Z550,Z550⟩,⟨Z1378,Z5378,Z1378,Z1378⟩,⟨Z2431,Z6823,Z2431,Z2431⟩,⟨Z3337,Z7583,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z740 71),Z4902,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5592 u36 36) u96 96) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2635,Z6959,Z2635,Z2635⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28512 ok28512)

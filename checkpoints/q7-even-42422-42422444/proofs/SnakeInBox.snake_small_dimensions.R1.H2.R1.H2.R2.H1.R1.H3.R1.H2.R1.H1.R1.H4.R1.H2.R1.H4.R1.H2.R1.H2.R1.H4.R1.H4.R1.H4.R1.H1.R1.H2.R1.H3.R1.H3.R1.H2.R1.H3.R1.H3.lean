import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s32535 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855193843688383250456) (lf 90117) (lf 90117)) (node (lf 1026915284316078212) (lf 1026915281094344748) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 5436448843) (lf 1130500272620437512) (lf 5436448843) (lf 5436448843)) (node (lf 1974385) (lf 7231916398394055458848) (lf 1974385) (lf 1974385))) (node (node (lf 918828892453707908) (lf 83570937643032) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719399) (lf 9371954894725486215220) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 1130500273828397082) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2105533)) (node (node (lf 10256777044238822162438) (lf 8043555127638289121320) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 991287) (lf 954865383637680186) (lf 991287) (lf 991287)) (node (lf 15101304989) (lf 1130514569895690302) (lf 15101304989) (lf 15101304989)) (lf 3178785)) (node (node (lf 18143888236557) (lf 8855446054063609479208) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 981902373625217110) (lf 55531042086981) (lf 55531042086981)) (node (lf 134155788370116) (lf 7231790286609372577804) (lf 134155788370116) (lf 134155788370116)) (lf 3375457))) (node (node (node (lf 1597603) (lf 8043591147639215128600) (lf 1597603) (lf 1597603)) (node (lf 100066833784994) (lf 8412535051706494795828) (lf 100066833784994) (lf 100066833784994)) (node (lf 990906280989720716) (lf 1103469879031496716) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1666396739890462770) (lf 8191327243009885143088) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436219409) (lf 6862999529118679597084) (lf 5436219409) (lf 5436219409)) (node (lf 7583703081) (lf 7822257256844736544822) (lf 7583703081) (lf 7583703081)) (node (lf 122609976533143) (lf 1130512368859136032) (lf 122609976533143) (lf 122609976533143)) (lf 9408965512754617893054)) (node (node (lf 18143619768329) (lf 8855247895680004816936) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 8855473085556978401338) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913288357932669026382) (lf 138001997692998) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3326257)) (node (node (lf 1564833) (lf 6715425585324827770924) (lf 1564833) (lf 1564833)) (node (lf 125907840311429) (lf 1080981566367072342) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 7969849200743446724620) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3309935))) (node (node (node (lf 13221666949) (lf 918817894920978456) (lf 13221666949) (lf 13221666949)) (node (lf 11879653543) (lf 8486421107193269551156) (lf 11879653543) (lf 11879653543)) (node (lf 16174948557) (lf 1103503963892465676) (lf 16174948557) (lf 16174948557)) (node (lf 9224480056518695862450) (lf 972891875701358672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46731190542357) (lf 7822257242551085383708) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 954863184614424630) (lf 12148170899) (lf 12148170899)) (node (lf 66526426865689) (lf 1103490771497566246) (lf 66526426865689) (lf 66526426865689)) (lf 3227913)) (node (node (lf 88520954929289) (lf 837761896781660200) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228309039) (lf 8855464088253328293964) (lf 4228309039) (lf 4228309039)) (node (lf 53332689952801) (lf 138003205652568) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 10805813401) (lf 837764096744439852) (lf 10805813401) (lf 10805813401)) (node (lf 14564253893) (lf 9372026973210245202010) (lf 14564253893) (lf 14564253893)) (node (lf 13282196226605860044840) (lf 7674755343157132083220) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3359103))) (node (node (node (lf 106507) (lf 8265123213309972791320) (lf 106507) (lf 106507)) (node (lf 11544125602) (lf 8486466143189543338036) (lf 11544125602) (lf 11544125602)) (node (lf 14698569923) (lf 1130488178931875862) (lf 14698569923) (lf 14698569923)) (lf 17114783927)) (node (node (lf 117110136316053) (lf 1026906484061798428) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307581975) (lf 8855464076158700388406) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 1103492970789290026) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195157)) (node (node (lf 10404224881745549475850) (lf 954855488033030184) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 175926021586976) (lf 1008922871877861460) (lf 175926021586976) (lf 175926021586976)) (node (lf 9445746397715736690848) (lf 720650714149552136) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3342673)) (node (node (lf 15369314467) (lf 8265105209906579554348) (lf 15369314467) (lf 15369314467)) (node (lf 58829040083011) (lf 1144039658134257764) (lf 58829040083011) (lf 58829040083011)) (node (lf 1957999) (lf 855766399552307222) (lf 1957999) (lf 1957999)) (lf 6198808653873847435288)))) (node (node (node (node (lf 155659) (lf 7527046284777389129752) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 1035922480349102124) (lf 1368103) (lf 1368103)) (node (lf 5436448837) (lf 1130514566271811592) (lf 5436448837) (lf 5436448837)) (node (lf 62129856716849) (lf 8191210140623480274976) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647179) (lf 6641584557038233780252) (lf 647179) (lf 647179)) (node (lf 4228243499) (lf 1026919679140855860) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 1130514567479771162) (lf 1761367) (lf 1761367)) (lf 1153058959936684220)) (node (node (lf 12282175639) (lf 774711502937882664) (lf 12282175639) (lf 12282175639)) (node (lf 8120606761) (lf 8265123232001670463546) (lf 8120606761) (lf 8120606761)) (node (lf 8265136760400524181660) (lf 138001460822078) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162407)) (node (node (lf 1279039888305635340) (lf 8855464068462118993960) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15369543875) (lf 1008923971389489238) (lf 15369543875) (lf 15369543875)) (node (lf 57731273252903) (lf 7969660049559096819724) (lf 57731273252903) (lf 57731273252903)) (lf 3514795))) (node (node (node (lf 1409359877) (lf 810731502924365848) (lf 1409359877) (lf 1409359877)) (node (lf 126456052375714) (lf 9371765743541136310324) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449747535) (lf 1103475376589717516) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 7969930293024530235454) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 8412526031313100505116) (lf 1812127763) (lf 1812127763)) (node (lf 11879678120) (lf 8412553067204515938358) (lf 11879678120) (lf 11879678120)) (node (lf 9076770979996205891734) (lf 1130517866417356832) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304291786976)) (node (node (lf 48929945346057) (lf 7527091329569755938856) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224218816401005428890) (lf 1144016568390074426) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101321435) (lf 1130517869235929162) (lf 15101321435) (lf 15101321435)) (lf 3506485)) (node (node (lf 1826971) (lf 810742498040643628) (lf 1826971) (lf 1826971)) (node (lf 56630687883331) (lf 9371954915616207143002) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243941) (lf 8781623033578455236620) (lf 62129454243941) (lf 62129454243941)) (lf 3424627))) (node (node (node (lf 319495) (lf 8412670144302153367576) (lf 319495) (lf 319495)) (node (lf 96768366002312) (lf 7896161325630509187124) (lf 96768366002312) (lf 96768366002312)) (node (lf 1728595) (lf 1130534357749841932) (lf 1728595) (lf 1728595)) (lf 2023543)) (node (node (lf 83417800140907063963435012) (lf 8043735265026314502172) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 963870383869182006) (lf 12550824099) (lf 12550824099)) (node (lf 14564384981) (lf 1130517866820010022) (lf 14564384981) (lf 14564384981)) (lf 3178765)) (node (node (lf 119307280490633) (lf 8043699242826365239336) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823216705583) (lf 112158239965260) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457250336) (lf 134706147213416) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211591)) (node (node (lf 123156108116120) (lf 8486421102795223040044) (lf 123156108116120) (lf 123156108116120)) (node (lf 14564253833) (lf 8855464099248444571744) (lf 14564253833) (lf 14564253833)) (node (lf 61030076604459) (lf 8191327227616722354196) (lf 61030076604459) (lf 61030076604459)) (lf 3473791))) (node (node (node (lf 1155085) (lf 8412724187497681911832) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 9371909858729212428340) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 1130500273559961622) (lf 46734814781461) (lf 46734814781461)) (lf 1144050110474928310)) (node (node (lf 117110136283269) (lf 1035913684256079900) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 1035927977907241014) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245001371) (lf 1130525563669954602) (lf 122610245001371) (lf 122610245001371)) (lf 3277079)) (node (node (lf 10537361555) (lf 8412679160297501147176) (lf 10537361555) (lf 10537361555)) (node (lf 5033746499) (lf 1026937270387376212) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 7969786148149640167432) (lf 6913024067) (lf 6913024067)) (lf 3490133)) (node (node (lf 12148121769) (lf 963864886311043116) (lf 12148121769) (lf 12148121769)) (node (lf 99739700883462732043010058) (lf 1080990361923174502) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929839) (lf 8191327228716233981974) (lf 62129856929839) (lf 62129856929839)) (lf 8486204919017992585240)))) (node (node (node (node (lf 548883) (lf 8486276976612030644248) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 1144008871808679980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082829) (lf 137997836943368) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419117745) (lf 972865487422292000) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214731789) (lf 756690507358601244) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 1035926878395613236) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 137999044902938) (lf 52232641372183) (lf 52232641372183)) (lf 1720444884563640382)) (node (node (lf 118209782145171) (lf 7527082322370501181480) (lf 118209782145171) (lf 118209782145171)) (node (lf 991257) (lf 1008908579166224442) (lf 991257) (lf 991257)) (node (lf 69825498701915) (lf 1130517868833275972) (lf 69825498701915) (lf 69825498701915)) (lf 3309863)) (node (node (lf 6936696433977169445004) (lf 8855473075661373751336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14295867589) (lf 8486529212276024311894) (lf 14295867589) (lf 14295867589)) (node (lf 131407143526567) (lf 675616916899020812) (lf 131407143526567) (lf 131407143526567)) (lf 3228009))) (node (node (node (lf 9463472261) (lf 6863008534118911098904) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 8412553066105004310580) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989319) (lf 1130507969470382092) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 8191327255104513048646) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 810733702887145500) (lf 14161191059) (lf 14161191059)) (node (lf 131953275011240) (lf 9371783759039157452854) (lf 131953275011240) (lf 131953275011240)) (node (lf 53332287348821) (lf 1103512761327796256) (lf 53332287348821) (lf 53332287348821)) (lf 3219847)) (node (node (lf 1677893641) (lf 8412535045109425029160) (lf 1677893641) (lf 1677893641)) (node (lf 12685107357) (lf 954875279242330188) (lf 12685107357) (lf 12685107357)) (node (lf 140202699612375) (lf 134703731245130) (lf 140202699612375) (lf 140202699612375)) (lf 3506491)) (node (node (lf 999903581619568790) (lf 8412535047308448284716) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 12027736550504854511622) (lf 1026940569861783642) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129454243881) (lf 7010456383720266088468) (lf 62129454243881) (lf 62129454243881)) (lf 3375481))) (node (node (node (lf 9739988966106397196292) (lf 954846691940007960) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 8486457135990288580660) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839151123) (lf 1130494775867523092) (lf 5839151123) (lf 5839151123)) (lf 8523800679)) (node (node (lf 99516339626131) (lf 8043744272225569259548) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347856916) (lf 8486484158687564480566) (lf 169328347856916) (lf 169328347856916)) (node (lf 14564384921) (lf 137999850209318) (lf 14564384921) (lf 14564384921)) (lf 3293453)) (node (node (lf 972865490711134356) (lf 8855355982071061905448) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 140200551866551) (lf 8265105231896812109908) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025179297) (lf 5903624711100845686792) (lf 123710025179297) (lf 123710025179297)) (lf 3342663)) (node (node (lf 1400995) (lf 9371864818334892130348) (lf 1400995) (lf 1400995)) (node (lf 14564335753) (lf 123153356243040) (lf 14564335753) (lf 14564335753)) (node (lf 876621) (lf 5903651740395191353366) (lf 876621) (lf 876621)) (lf 98963160465415))) (node (node (node (lf 81000834017446539126980612) (lf 9371954879332323426328) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 981883681927544884) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 1130517865746268182) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2089211)) (node (node (lf 7822230218758660702340) (lf 1144000075715657756) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161174) (lf 1144014369366818870) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224362949183415074970) (lf 1130512369932877872) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195163)) (node (node (lf 120407060603027) (lf 9371909852132142661672) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 8855473099850629562452) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 8781623031379431981064) (lf 15369789603) (lf 15369789603)) (lf 3342681)) (node (node (lf 15369412777) (lf 8855419034664868462636) (lf 15369412777) (lf 15369412777)) (node (lf 120410282221763) (lf 139646433427562) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324303) (lf 7969714100451206758426) (lf 69826438324303) (lf 69826438324303)) (lf 6715371531134182948888)))) (node (node (node (node (lf 1335429) (lf 6862999526919656341528) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 7527091336166825705524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990906280989769924) (lf 1103464381473275916) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140753663295664) (lf 972868785957175334) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 3288473609) (lf 8486276978811053899804) (lf 3288473609) (lf 3288473609)) (node (lf 26941055115281) (lf 1144013269855191092) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610110881991) (lf 1130496975696117792) (lf 122610110881991) (lf 122610110881991)) (lf 9445881521099734106334)) (node (node (lf 18143619768341) (lf 8264952085320225423400) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814629402) (lf 8855464078357723643962) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451415) (lf 1130514570432561222) (lf 69825364451415) (lf 69825364451415)) (lf 3260715)) (node (node (lf 8117414155484147122316) (lf 92367030665256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14295801989) (lf 9371972927815693402198) (lf 14295801989) (lf 14295801989)) (node (lf 131407143297191) (lf 7010483400919983849484) (lf 131407143297191) (lf 131407143297191)) (lf 3506539))) (node (node (node (lf 10000375941) (lf 8412553050711841521688) (lf 10000375941) (lf 10000375941)) (node (lf 3288670217) (lf 9371783757939645825076) (lf 3288670217) (lf 3288670217)) (node (lf 12396644407632502292496) (lf 1130514566540247052) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056371) (lf 8191327257303536304202) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 819740901202378780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840803) (lf 918834387595395126) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348761) (lf 1130500274633703462) (lf 53332287348761) (lf 53332287348761)) (lf 3350935)) (node (node (lf 5972959257) (lf 9371765736944066543656) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 1008918473831350348) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479638) (lf 1130522267685158992) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3350935)) (node (node (lf 6509830173) (lf 8043618180232095678508) (lf 6509830173) (lf 6509830173)) (node (lf 15503909063) (lf 1080983764853407834) (lf 15503909063) (lf 15503909063)) (node (lf 66527500738601) (lf 7969714097152671875092) (lf 66527500738601) (lf 66527500738601)) (lf 3506553))) (node (node (node (lf 10268778629) (lf 963853890255241240) (lf 10268778629) (lf 10268778629)) (node (lf 90068884532267570048622602) (lf 9371900851529957670964) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916691) (lf 1103496267847827476) (lf 14295916691) (lf 14295916691)) (lf 7986798647)) (node (node (lf 99516339658901) (lf 9371927859933582409756) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 1008906379203444790) (lf 1499191) (lf 1499191)) (node (lf 15101272217) (lf 1130507971483648042) (lf 15101272217) (lf 15101272217)) (lf 3244303)) (node (node (lf 1269787) (lf 8412670153098246389800) (lf 1269787) (lf 1269787)) (node (lf 516145) (lf 963886876543598676) (lf 516145) (lf 516145)) (node (lf 9445746397716005191888) (lf 7969669054559328321544) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3293515)) (node (node (lf 12013854883) (lf 954857686116761644) (lf 12013854883) (lf 12013854883)) (node (lf 118760544960648) (lf 1035953266674679908) (lf 118760544960648) (lf 118760544960648)) (node (lf 925741) (lf 7969714098252183502870) (lf 925741) (lf 925741)) (lf 1008923970718318603))) (node (node (node (lf 94568470126724) (lf 1026904285978066968) (lf 94568470126724) (lf 94568470126724)) (node (lf 11879686285) (lf 8412724202890844700724) (lf 11879686285) (lf 11879686285)) (node (lf 117112149942421) (lf 1130534358420930582) (lf 117112149942421) (lf 117112149942421)) (lf 2056413)) (node (node (lf 10256632912558071889926) (lf 6715389554328785485864) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 450613) (lf 8043699252721969889338) (lf 450613) (lf 450613)) (node (lf 14832853197) (lf 138000521297968) (lf 14832853197) (lf 14832853197)) (lf 3375389)) (node (node (lf 120409073868947) (lf 981877085797302312) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 116556286476372) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 6124985642184786214924) (lf 1876069) (lf 1876069)) (lf 3490139)) (node (node (lf 15369347205) (lf 8855446056262632734764) (lf 15369347205) (lf 15369347205)) (node (lf 119860459299010) (lf 1130488177992351752) (lf 119860459299010) (lf 119860459299010)) (node (lf 16108085478) (lf 891797395594592282) (lf 16108085478) (lf 16108085478)) (lf 8264898033328603856920))))) (node (node (node (node (node (lf 155653) (lf 756688308335345688) (lf 155653) (lf 155653)) (node (lf 1026919682362589316) (lf 9371972904725949218860) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 44535388921869) (lf 1103486371437723656) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211025) (lf 7453277327278972731424) (lf 7584211025) (lf 7584211025))) (node (node (lf 385041) (lf 1143997876692402200) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 8486529193584326639668) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 1130507970409906202) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2007261)) (node (node (lf 10268893331) (lf 8412490009113151242280) (lf 10268893331) (lf 10268893331)) (node (lf 434217) (lf 8043744288718243676218) (lf 434217) (lf 434217)) (node (lf 14832804045) (lf 1130517868430622782) (lf 14832804045) (lf 14832804045)) (lf 3211553)) (node (node (lf 15944730714125) (lf 1008898683561574440) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940561512599404548) (lf 981902374564741206) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 7305577262904345001996) (lf 1892455) (lf 1892455)) (lf 3408225))) (node (node (node (lf 106663500726404) (lf 8264952076524132401176) (lf 106663500726404) (lf 106663500726404)) (node (lf 126455112851618) (lf 819754095341912116) (lf 126455112851618) (lf 126455112851618)) (node (lf 5436465227) (lf 1130491476795719692) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 972874283515314224) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 7822230220953321111580) (lf 1204243) (lf 1204243)) (node (lf 62125695639569) (lf 7896044233139708969014) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798002144061571270) (lf 1103492970118201376) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249067249)) (node (node (lf 2214797335) (lf 810740299956912168) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029098) (lf 9371981919621785370682) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12913288357932668993614) (lf 1103512763877933126) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3375413)) (node (node (lf 1826977) (lf 7527082324569524437036) (lf 1826977) (lf 1826977)) (node (lf 125908377182341) (lf 1144031961552978006) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 891789699013197836) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342703))) (node (node (node (lf 1613957) (lf 7896161310237346398232) (lf 1613957) (lf 1613957)) (node (lf 11342766217) (lf 918833287144243252) (lf 11342766217) (lf 11342766217)) (node (lf 132506252353741) (lf 1130525561656688652) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007269) (lf 999917871512141912) (lf 2007269) (lf 2007269))) (node (node (lf 46732801155093) (lf 8043618171436002656284) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 8043744286519220420662) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769369) (lf 1130512369261789222) (lf 66526963769369) (lf 66526963769369)) (lf 3260681)) (node (node (lf 119307817394327) (lf 837761897721184296) (lf 119307817394327) (lf 119307817394327)) (node (lf 8523341879) (lf 1026932873280389196) (lf 8523341879) (lf 8523341879)) (node (lf 53332287299617) (lf 1130534362850115672) (lf 53332287299617) (lf 53332287299617)) (lf 3178821)) (node (node (lf 15100813469) (lf 7822338316140471222316) (lf 15100813469) (lf 15100813469)) (node (lf 13356277897) (lf 1144034160576233562) (lf 13356277897) (lf 13356277897)) (node (lf 7449960523) (lf 7969903248337021779988) (lf 7449960523) (lf 7449960523)) (lf 3383707))) (node (node (node (lf 221195) (lf 981868288764755992) (lf 221195) (lf 221195)) (node (lf 12483657899) (lf 963869283418030132) (lf 12483657899) (lf 12483657899)) (node (lf 14698569875) (lf 1130491477466808342) (lf 14698569875) (lf 14698569875)) (lf 16577781975)) (node (node (lf 99516339626117) (lf 8855464061865049227292) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841255) (lf 1026920778652483638) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275482) (lf 1130514568553513002) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162391)) (node (node (lf 10404368996933625331722) (lf 9371900844932887904296) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1597507) (lf 8855446078252865290324) (lf 1597507) (lf 1597507)) (node (lf 9445746396616225063072) (lf 6494001586253917896712) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3375445)) (node (node (lf 12148121763) (lf 8412679162496524402732) (lf 12148121763) (lf 12148121763)) (node (lf 58829979623499) (lf 1080989262948466788) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929895) (lf 891795196571336726) (lf 62129856929895) (lf 62129856929895)) (lf 6641530511643681980440)))) (node (node (node (node (lf 286731) (lf 7822194189957278826520) (lf 286731) (lf 286731)) (node (lf 30239321546787) (lf 9371981911925203976236) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388872717) (lf 1130517864806744072) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161873) (lf 891800694129475616) (lf 7584161873) (lf 7584161873))) (node (node (lf 647215) (lf 8264898035527627112476) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 9371972909123995729972) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 1130517866014703642) (lf 52232775721031) (lf 52232775721031)) (lf 2089087)) (node (node (lf 14429659287) (lf 9371720700947792756776) (lf 14429659287) (lf 14429659287)) (node (lf 8120606745) (lf 981886980462428218) (lf 8120606745) (lf 8120606745)) (node (lf 1826911) (lf 1130534361105285182) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 1279038238836817932) (lf 1026913082071089192) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289283) (lf 8855446079352376918102) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 8191020978444014092300) (lf 61029808136231) (lf 61029808136231)) (lf 3391845))) (node (node (node (lf 4630585349) (lf 8855247886883911794712) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 7822257255745224917044) (lf 1384489) (lf 1384489)) (node (lf 5302214727) (lf 1130496974353940492) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 936853183077679166) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 8486313007608072929308) (lf 10134659219) (lf 10134659219)) (node (lf 131953275011240) (lf 8486340043499488362550) (lf 131953275011240) (lf 131953275011240)) (node (lf 9076798002144061472918) (lf 1130522264463933472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162371)) (node (node (lf 5972893719) (lf 7896026211044618059816) (lf 5972893719) (lf 5972893719)) (node (lf 9224227823600260169882) (lf 1080966173204283450) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202833862871) (lf 1130522267282505802) (lf 140202833862871) (lf 140202833862871)) (lf 3359035)) (node (node (lf 1564823) (lf 8855247897879028072492) (lf 1564823) (lf 1564823)) (node (lf 12027664488512300269574) (lf 8486529214475047567450) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500755045) (lf 5903633724897170210836) (lf 66527500755045) (lf 66527500755045)) (lf 3506547))) (node (node (node (lf 581639) (lf 8486457120597125791768) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 8043735278220454035508) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 1130485979774369812) (lf 5839167571) (lf 5839167571)) (lf 8523817079)) (node (node (lf 86321931657363) (lf 8412670146501176623132) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550824083) (lf 9371909859828724056118) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764505) (lf 1103500667102363686) (lf 119311441764505) (lf 119311441764505)) (lf 3195149)) (node (node (lf 119307817394313) (lf 8412634124301227360296) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823216672815) (lf 1144026463994724428) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401054597152) (lf 138004682096744) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227975)) (node (node (lf 1335331) (lf 918828889097732140) (lf 1335331) (lf 1335331)) (node (lf 14564335813) (lf 1026943868396666976) (lf 14564335813) (lf 14564335813)) (node (lf 13355938164155175485482) (lf 972858890352525332) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3506559))) (node (node (node (lf 42334217805837) (lf 8486511163792654336024) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 8265123228703135580212) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522516036) (lf 1130507970141470742) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8121147497)) (node (node (lf 6641530511650192507012) (lf 9371981903129110954012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 9371981917422762115126) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675210) (lf 138000118644778) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293463)) (node (node (lf 12550643867) (lf 8486466136592473571368) (lf 12550643867) (lf 12550643867)) (node (lf 13356277955) (lf 8855464092651374805076) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 792708308187611144) (lf 6913024035) (lf 6913024035)) (lf 3359063)) (node (node (lf 11611218053) (lf 9371909854331165917228) (lf 11611218053) (lf 11611218053)) (node (lf 99740291179273090748661770) (lf 1080990362460094566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574823) (lf 972859989864153110) (lf 69826572574823) (lf 69826572574823)) (lf 702645111867277336)))) (node (node (node (node (lf 548899) (lf 8855211858086892765208) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1080958476622889004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 1130534357481406472) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753663541456) (lf 7969786164642314584102) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3288473613) (lf 7895981168451274506268) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 9371981916323250487348) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 1130534358689366042) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1720444884563509310)) (node (node (lf 14429905047) (lf 7822230227550390878248) (lf 14429905047) (lf 14429905047)) (node (lf 8120508441) (lf 9371954898024021098554) (lf 8120508441) (lf 8120508441)) (node (lf 69825498701911) (lf 134703328591940) (lf 69825498701911) (lf 69825498701911)) (lf 3326247)) (node (node (lf 8117288054694580748428) (lf 1035920281325846568) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369609413) (lf 1026938369899003990) (lf 15369609413) (lf 15369609413)) (node (lf 127008828350631) (lf 7010456379322219577356) (lf 127008828350631) (lf 127008828350631)) (lf 3309929))) (node (node (node (lf 10000343173) (lf 819738703118647320) (lf 10000343173) (lf 10000343173)) (node (lf 2751782921) (lf 8486340042399976734772) (lf 2751782921) (lf 2751782921)) (node (lf 7449731143) (lf 1103489670241091596) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 972886378143219782) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 6863008536317934354460) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 8043699250522946633782) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 1130534359092019232) (lf 66526426882133) (lf 66526426882133)) (lf 3252619)) (node (node (lf 5972893717) (lf 819747498272145448) (lf 5972893717) (lf 5972893717)) (node (lf 12685058221) (lf 963882478497087564) (lf 12685058221) (lf 12685058221)) (node (lf 14967070935) (lf 138002266128458) (lf 14967070935) (lf 14967070935)) (lf 3522875)) (node (node (lf 1318945) (lf 819749697295401004) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 1035947768177016922) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 7969687075554907602964) (lf 66527500754985) (lf 66527500754985)) (lf 3408249))) (node (node (node (lf 9740061023700435124228) (lf 8043744270026546003992) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827831894059) (lf 954862084163272756) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430150867) (lf 1130496974890811412) (lf 14430150867) (lf 14430150867)) (lf 8523800663)) (node (node (lf 117108525670547) (lf 963856089278496796) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170901) (lf 981884781439172662) (lf 12148170901) (lf 12148170901)) (node (lf 15101272277) (lf 1103512761730449446) (lf 15101272277) (lf 15101272277)) (lf 3326221)) (node (node (lf 972861642219094152) (lf 918826691014000680) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114325179) (lf 8412679184486756958292) (lf 17114325179) (lf 17114325179)) (node (lf 123709890961569) (lf 7969660047360073564168) (lf 123709890961569) (lf 123709890961569)) (lf 3195211)) (node (node (lf 1466531) (lf 7896161321232462676012) (lf 1466531) (lf 1466531)) (node (lf 118761216065732) (lf 1080987063925211232) (lf 118761216065732) (lf 118761216065732)) (node (lf 876589) (lf 7969687076654419230742) (lf 876589) (lf 876589)) (lf 1144014369366392843))) (node (node (node (lf 112710479093893) (lf 8486529178191163850776) (lf 112710479093893) (lf 112710479093893)) (node (lf 12684992683) (lf 8855419039062914973748) (lf 12684992683) (lf 12684992683)) (node (lf 121510599237843) (lf 1130522263792844822) (lf 121510599237843) (lf 121510599237843)) (lf 2056411)) (node (node (lf 7822230220957683957892) (lf 1080949680529866780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107986125593821334) (lf 1080963974181027894) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956382669815962) (lf 1130514568956166192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244315)) (node (node (lf 120409073885339) (lf 8412697174696010661928) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 1035944470581657684) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 5534689831825006821388) (lf 15504007363) (lf 15504007363)) (lf 3359067)) (node (node (lf 15369314437) (lf 8412724198492798189612) (lf 15369314437) (lf 15369314437)) (node (lf 119860459299010) (lf 1144046255204139120) (lf 119860459299010) (lf 119860459299010)) (node (lf 110620845065368920025317422) (lf 8191075029336124031002) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 7527028270378879615000)))) (node (node (node (node (lf 1597573) (lf 7527082313574408159256) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 7822239241346715402292) (lf 100616656707747) (lf 100616656707747)) (node (lf 936861435992506508) (lf 1130485979237498892) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974931) (lf 8191327239711350259754) (lf 974931) (lf 974931))) (node (node (lf 5435957257) (lf 8855211860285916020764) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672361) (lf 1080962874669400116) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415303) (lf 1130500274231050272) (lf 135804250415303) (lf 135804250415303)) (lf 9445881521099734106302)) (node (node (lf 13745439023113) (lf 8412526037910170271784) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814563866) (lf 1026922977675739194) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364451407) (lf 1130517868967493702) (lf 69825364451407) (lf 69825364451407)) (lf 3326251)) (node (node (lf 8117414157133615890572) (lf 1144006672785424424) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15369543813) (lf 1035945570093285462) (lf 15369543813) (lf 15369543813)) (node (lf 135805189808295) (lf 7969714092754625363980) (lf 135805189808295) (lf 135805189808295)) (lf 3211631))) (node (node (node (lf 1155205) (lf 837753101628162072) (lf 1155205) (lf 1155205)) (node (lf 7046832169) (lf 7822338320538517733428) (lf 7046832169) (lf 7046832169)) (node (lf 12396716465226540220432) (lf 1103496267310956556) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1859795) (lf 972888577166475338) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 819740902141902876) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 9371864823832450269238) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882073) (lf 1130507971215212582) (lf 66526426882073) (lf 66526426882073)) (lf 3514795)) (node (node (lf 5972893705) (lf 8043618178033072422952) (lf 5972893705) (lf 5972893705)) (node (lf 4228341815) (lf 1008918474770874444) (lf 4228341815) (lf 4228341815)) (node (lf 1843297) (lf 1130525566220091472) (lf 1843297) (lf 1843297)) (lf 3408193)) (node (node (lf 6509830169) (lf 8412553061706957799468) (lf 6509830169) (lf 6509830169)) (node (lf 127008023044291) (lf 119854821359706) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642281) (lf 720657311219318804) (lf 66528037642281) (lf 66528037642281)) (lf 3187075))) (node (node (node (lf 11342520453) (lf 8855401009271242670104) (lf 11342520453) (lf 11342520453)) (node (lf 90068884532267569981440010) (lf 8043744285419708792884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698602707) (lf 1130525562193559572) (lf 14698602707) (lf 14698602707)) (lf 7986667575)) (node (node (lf 117108525703317) (lf 8412724189696705167388) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228309031) (lf 1008906380142968886) (lf 4228309031) (lf 4228309031)) (node (lf 1008925627905638552) (lf 1103489672254357546) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3260687)) (node (node (lf 50029725442067) (lf 8486457129393218813992) (lf 50029725442067) (lf 50029725442067)) (node (lf 516129) (lf 981901275053113428) (lf 516129) (lf 516129)) (node (lf 8302034753247350751392) (lf 675614717875765256) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178833)) (node (node (lf 15235080355) (lf 8855392013067104190508) (lf 15235080355) (lf 15235080355)) (node (lf 118761216065672) (lf 9371981942711529554020) (lf 118761216065672) (lf 118761216065672)) (node (lf 827469) (lf 720658410730946582) (lf 827469) (lf 827469)) (lf 119853881704455))) (node (node (node (lf 112160656171140) (lf 9371972893730832941080) (lf 112160656171140) (lf 112160656171140)) (node (lf 12684992653) (lf 8486511179185817124916) (lf 12684992653) (lf 12684992653)) (node (lf 121510599237781) (lf 1130491477735243802) (lf 121510599237781) (lf 121510599237781)) (lf 2056381)) (node (node (lf 10256777027746147745798) (lf 7527046293573482151976) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120623157) (lf 918836586618650682) (lf 8120623157) (lf 8120623157)) (node (lf 14832853149) (lf 1130534360165761072) (lf 14832853149) (lf 14832853149)) (lf 3391773)) (node (node (lf 981886983818403986) (lf 8412724196293774934056) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15235375299) (lf 1080980466855444564) (lf 15235375299) (lf 15235375299)) (node (lf 7047258181) (lf 6272559594774731063308) (lf 7047258181) (lf 7047258181)) (lf 3277151)) (node (node (lf 15369412741) (lf 1008900882584829996) (lf 15369412741) (lf 15369412741)) (node (lf 14631395522) (lf 1130491476527284232) (lf 14631395522) (lf 14631395522)) (node (lf 17047617775) (lf 8191327230915257237530) (lf 17047617775) (lf 17047617775)) (lf 8412471985918548705304))))) (node (node (node (node (node (lf 286725) (lf 9371702677753190219800) (lf 286725) (lf 286725)) (node (lf 1026919682631024772) (lf 1035922479409578028) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 5167996997) (lf 1130507969201946632) (lf 5167996997) (lf 5167996997)) (node (lf 62129856913489) (lf 7969786161343779700768) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 647185) (lf 1080947481506611224) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 1026919678201331764) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 1103489671180615706) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007229)) (node (node (lf 100615582834835) (lf 774711501998358568) (lf 100615582834835) (lf 100615582834835)) (node (lf 434201) (lf 8265105217603160948794) (lf 434201) (lf 434201)) (node (lf 14832803997) (lf 1130522266477199422) (lf 14832803997) (lf 14832803997)) (lf 3244321)) (node (node (lf 18143888187405) (lf 8486529186987256873000) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931139) (lf 9371927891819419615318) (lf 13758931139) (lf 13758931139)) (node (lf 61029942616135) (lf 7453151215494289850380) (lf 61029942616135) (lf 61029942616135)) (lf 3440993))) (node (node (node (lf 1089541) (lf 8412526029114077249560) (lf 1089541) (lf 1089541)) (node (lf 1035927981128999074) (lf 8855256909476329340980) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5436465223) (lf 1103473177566429196) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 891817186803892286) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 8043591149838238384156) (lf 1543675923) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 8043618185729653817398) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8191327264458147414166) (lf 1130514567882424352) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249067233)) (node (node (lf 48930482233367) (lf 9371756729744811786280) (lf 48930482233367) (lf 48930482233367)) (node (lf 9224227824150620029082) (lf 1080966172667363386) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12913288357382577635406) (lf 1130534361642156102) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3391797)) (node (node (lf 1269911) (lf 7896017206044386557996) (lf 1269911) (lf 1269911)) (node (lf 8412670172895966150788) (lf 1008926170412744794) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720617126) (lf 909804097522712588) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3482023))) (node (node (node (lf 73735) (lf 8043735262827291246616) (lf 73735) (lf 73735)) (node (lf 97318121824393) (lf 8855355988668131672116) (lf 97318121824393) (lf 97318121824393)) (node (lf 16175079633) (lf 134699570495500) (lf 16175079633) (lf 16175079633)) (node (lf 2007253) (lf 8781650096957661364312) (lf 2007253) (lf 2007253))) (node (node (lf 46732801187861) (lf 837755299711893532) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 8265105215404137693238) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987498008) (lf 1103492970520854566) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3293449)) (node (node (lf 119307280507017) (lf 9371783751342576058408) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576148527) (lf 1035940072535146572) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457315920) (lf 138003608305758) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195205)) (node (node (lf 15100813465) (lf 8265060173910305767468) (lf 15100813465) (lf 15100813465)) (node (lf 14564335815) (lf 8486529217773582450784) (lf 14564335815) (lf 14564335815)) (node (lf 7449960491) (lf 909808495569223700) (lf 7449960491) (lf 7449960491)) (lf 3408255))) (node (node (node (lf 352267) (lf 981868289704280088) (lf 352267) (lf 352267)) (node (lf 102266125508770) (lf 8855401024664405458996) (lf 102266125508770) (lf 102266125508770)) (node (lf 8043744303020015894674) (lf 1130494776001740822) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577781943)) (node (node (lf 117108525670533) (lf 1026906485001322524) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 9371972910223507357750) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224209946) (lf 1130517867088445482) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211543)) (node (node (lf 10404369013426366930954) (lf 8043744278822639026216) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4765294659) (lf 1008922872817385556) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 7969741112153366380552) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 15369347235) (lf 8486466138791496826924) (lf 15369347235) (lf 15369347235)) (node (lf 58829979639883) (lf 9372026978707803340900) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574827) (lf 909809595080851478) (lf 69826572574827) (lf 69826572574827)) (lf 6862891440528599253016)))) (node (node (node (node (lf 548875) (lf 7895981166252251250712) (lf 548875) (lf 548875)) (node (lf 56628003282983) (lf 1080958476085968940) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724082885) (lf 1130522262853320712) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419363537) (lf 909815092638990368) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9961593105863934033926) (lf 8412471988117571960860) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 4228243495) (lf 1035926877456089140) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 1130522264061280282) (lf 52232775720983) (lf 52232775720983)) (lf 69826438225983)) (node (node (lf 118209782161559) (lf 6715425583125804515368) (lf 118209782161559) (lf 118209782161559)) (node (lf 335897) (lf 981886981401952314) (lf 335897) (lf 335897)) (node (lf 53332690034775) (lf 1130512371275055172) (lf 53332690034775) (lf 53332690034775)) (lf 3227943)) (node (node (lf 1279039888305586188) (lf 9371972902526925963304) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907840311491) (lf 1008923972329013334) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 666609717644263436) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457383))) (node (node (node (lf 1409392645) (lf 810731503863889944) (lf 1409392645) (lf 1409392645)) (node (lf 3288670247) (lf 8043618184630142189620) (lf 3288670247) (lf 3288670247)) (node (lf 6375989323) (lf 1130500272888872972) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 909835983359918150) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 810733701947621404) (lf 10403094675) (lf 10403094675)) (node (lf 16107577516) (lf 837769593363054646) (lf 16107577516) (lf 16107577516)) (node (lf 9076798001593970114710) (lf 1130525562998865952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075)) (node (node (lf 18143619751945) (lf 8043600163634562908200) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107381) (lf 1144016568390189114) (lf 12685107381) (lf 12685107381)) (node (lf 15101321431) (lf 1103503968053215306) (lf 15101321431) (lf 15101321431)) (lf 3391803)) (node (node (lf 1826967) (lf 810742498980167724) (lf 1826967) (lf 1826967)) (node (lf 12027736546106338197510) (lf 1026940568922259546) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273498665) (lf 7969669061156398088212) (lf 57731273498665) (lf 57731273498665)) (lf 3539315))) (node (node (node (lf 1122313) (lf 954846691000483864) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 8265096207105371308084) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107603027) (lf 1130488178797658132) (lf 6107603027) (lf 6107603027)) (lf 8121147495)) (node (node (lf 99516071190675) (lf 954848890023739420) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 8265123229802647207990) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 1130525563401519142) (lf 15101272279) (lf 15101272279)) (lf 3244301)) (node (node (lf 720660063086346376) (lf 8486421100596199784488) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11732696719070832541742) (lf 1080976068808933452) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 123710025179345) (lf 5460866824533992112136) (lf 123710025179345) (lf 123710025179345)) (lf 3260743)) (node (node (lf 2886000675) (lf 8855355984270085161004) (lf 2886000675) (lf 2886000675)) (node (lf 14027366537) (lf 8855473106447699329120) (lf 14027366537) (lf 14027366537)) (node (lf 925803) (lf 8781623037976501747732) (lf 925803) (lf 925803)) (lf 3539327))) (node (node (node (lf 80999653353768227677749252) (lf 1008889886529028120) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703019) (lf 8412697181293080428596) (lf 3288703019) (lf 3288703019)) (node (lf 1531272257522515988) (lf 1130512368188047382) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8121032793)) (node (node (lf 7822122132367603810436) (lf 1080949679992946716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855784546461073558) (lf 1080963973644107830) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029675162) (lf 1130534359763107882) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326231)) (node (node (lf 14698127515) (lf 963862686348263464) (lf 14698127515) (lf 14698127515)) (node (lf 13624713411) (lf 1026937271326900308) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 8191327221019652587528) (lf 15504023779) (lf 15504023779)) (lf 3424599)) (node (node (lf 15369347241) (lf 8412697176895033917484) (lf 15369347241) (lf 15369347241)) (node (lf 99740291233317385855918090) (lf 1144040757646000230) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324327) (lf 8781623039076013375510) (lf 69826438324327) (lf 69826438324327)) (lf 702645112806801432)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774702706844860440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1144008871808794668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793849485) (lf 1103463281961631756) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753663541424) (lf 792724800862027814) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 5435957261) (lf 8043555121041219354652) (lf 5435957261) (lf 5435957261)) (node (lf 3288719401) (lf 1080962874132480052) (lf 3288719401) (lf 3288719401)) (node (lf 103367511432038939215151126) (lf 1130494776672829472) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304358953199)) (node (node (lf 963870386017198226) (lf 7896017203845363302440) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1531963) (lf 8486529196882861523002) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 1103512763743715396) (lf 69825498701903) (lf 69825498701903)) (lf 3195179)) (node (node (lf 8117414157133615939732) (lf 9371981909726180720680) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13758931077) (lf 8855464093750886432854) (lf 13758931077) (lf 13758931077)) (node (lf 135805726941383) (lf 7969687071156861091852) (lf 135805726941383) (lf 135805726941383)) (lf 3441003))) (node (node (node (lf 1122437) (lf 9371765728147973521432) (lf 1122437) (lf 1122437)) (node (lf 7046766631) (lf 837768493851426868) (lf 7046766631) (lf 7046766631)) (node (lf 7449862223) (lf 1130512367516958732) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 999907975907491910) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 7527091322972686172188) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 8486421108292781178934) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603545) (lf 1103475378334548006) (lf 48934106603545) (lf 48934106603545)) (lf 3285391)) (node (node (lf 2214797321) (lf 8855256902879259574312) (lf 2214797321) (lf 2214797321)) (node (lf 12685058205) (lf 981896877006602316) (lf 12685058205) (lf 12685058205)) (node (lf 17114587355) (lf 1103512764146368586) (lf 17114587355) (lf 17114587355)) (lf 3244351)) (node (node (lf 2214830105) (lf 819749698234925100) (lf 2214830105) (lf 2214830105)) (node (lf 14430036163) (lf 8855473103149164445786) (lf 14430036163) (lf 14430036163)) (node (lf 66528037642341) (lf 693635713455046676) (lf 66528037642341) (lf 66528037642341)) (lf 3424633))) (node (node (node (lf 9740061028098481635332) (lf 8265105198911463276568) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 90067113590792198824411146) (lf 8855392017465150701620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 1130507970007253012) (lf 14698586323) (lf 14698586323)) (lf 8523800631)) (node (node (lf 117110136283283) (lf 8486484144393913319452) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058197) (lf 981884782378696758) (lf 12685058197) (lf 12685058197)) (node (lf 123709622493337) (lf 1130534359494672422) (lf 123709622493337) (lf 123709622493337)) (lf 3162383)) (node (node (lf 972865490711134344) (lf 7896161319033439420456) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17114325175) (lf 963886875604074580) (lf 17114325175) (lf 17114325175)) (node (lf 141302345441489) (lf 5903633718300100444168) (lf 141302345441489) (lf 141302345441489)) (lf 3244363)) (node (node (lf 1859747) (lf 8412670155297269645356) (lf 1859747) (lf 1859747)) (node (lf 972891882010476680) (lf 1144037459111116896) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 925797) (lf 693636812966674454) (lf 925797) (lf 925797)) (lf 1008908577555300359))) (node (node (node (lf 112711552835717) (lf 1026904285038542872) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611234445) (lf 981883682867068980) (lf 11611234445) (lf 11611234445)) (node (lf 119311307530437) (lf 1130525562327777302) (lf 119311307530437) (lf 119311307530437)) (lf 2056379)) (node (node (lf 7822230220957885309060) (lf 1144000075715772444) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974220062870) (lf 9372026953419035902006) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305051) (lf 1130517867491098672) (lf 15101305051) (lf 15101305051)) (lf 3277083)) (node (node (lf 12550627475) (lf 8486484150990983086120) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 9371981933915436531796) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 5682263784414951669772) (lf 15504007331) (lf 15504007331)) (lf 3391835)) (node (node (lf 12148121733) (lf 8486511174787770613804) (lf 12148121733) (lf 12148121733)) (node (lf 13691871426) (lf 1130480481410842632) (lf 13691871426) (lf 13691871426)) (node (lf 110621361578709332299202606) (lf 720660609754202138) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 7822176175558769311768)))) (node (node (node (node (lf 1335443) (lf 7822230218754297856024) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 8043600170231632674868) (lf 127005875314855) (lf 127005875314855)) (node (lf 990906280989769868) (lf 1103466580496564236) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974899) (lf 8781623050071129653290) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 774704905868115996) (lf 3288604689) (lf 3288604689)) (node (lf 7583703085) (lf 1144013269855305780) (lf 7583703085) (lf 7583703085)) (node (lf 119311441649815) (lf 1130507970812559392) (lf 119311441649815) (lf 119311441649815)) (lf 9445881521099733975230)) (node (node (lf 1677910037) (lf 8486313014205142695976) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559979) (lf 9371972912422530613306) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913153249393756520526) (lf 1130522267014070342) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3178801)) (node (node (lf 1319067) (lf 1080956277599633448) (lf 1319067) (lf 1319067)) (node (lf 125908377247941) (lf 9371981935014948159574) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 8191075021639542636556) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3244399))) (node (node (node (lf 13221601413) (lf 9371783742546483036184) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 8265060178308352278580) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396716473473078771728) (lf 1130517865075179532) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1859763) (lf 8781623067663315697738) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122323) (lf 9371765730346996776988) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550840499) (lf 8412670160794827784246) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769429) (lf 1103489671985922086) (lf 66526963769429) (lf 66526963769429)) (lf 3178761)) (node (node (lf 84122774184073) (lf 8412553059507934543912) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341807) (lf 8486529206778466173004) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018385) (lf 138002668781648) (lf 53332690018385) (lf 53332690018385)) (lf 3506497)) (node (node (lf 6509830161) (lf 837764095804915756) (lf 6509830161) (lf 6509830161)) (node (lf 126458200121538) (lf 1144034160576118874) (lf 126458200121538) (lf 126458200121538)) (node (lf 13282160193960349040680) (lf 7969849205141493235732) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3219847))) (node (node (node (lf 11342651529) (lf 963853891194765336) (lf 11342651529) (lf 11342651529)) (node (lf 102815948431523) (lf 8265105214304626065460) (lf 102815948431523) (lf 102815948431523)) (node (lf 14430134467) (lf 137998642249748) (lf 14430134467) (lf 14430134467)) (lf 17114783975)) (node (node (lf 99516071190661) (lf 1008892085552283676) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228309015) (lf 9371954895824997842998) (lf 4228309015) (lf 4228309015)) (node (lf 1794139) (lf 1130511270018580522) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 50031738724379) (lf 954855487093506088) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228259873) (lf 8412724220483030745172) (lf 4228259873) (lf 4228259873)) (node (lf 9445746397716005191840) (lf 7010483398720960593928) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211601)) (node (node (lf 11611218083) (lf 954857687056285740) (lf 11611218083) (lf 11611218083)) (node (lf 118761216049288) (lf 1080989262411546724) (lf 118761216049288) (lf 118761216049288)) (node (lf 827437) (lf 765694407004733462) (lf 827437) (lf 827437)) (lf 125352379449351))) (node (node (node (lf 112161729912964) (lf 8855473066865280729112) (lf 112161729912964) (lf 112161729912964)) (node (lf 846773498580123788) (lf 1008905279691817012) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119311307415701) (lf 1130494776270176282) (lf 119311307415701) (lf 119311307415701)) (lf 2105589)) (node (node (lf 84023517546404981246148614) (lf 7822194198753371848744) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 450601) (lf 8412670162993851039802) (lf 450601) (lf 450601)) (node (lf 15101305045) (lf 1130511271360757822) (lf 15101305045) (lf 15101305045)) (lf 3440925)) (node (node (lf 1286173) (lf 8486511172588747358248) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 1144030862041350228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603338648727339076) (lf 6493920523659648335884) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3318163)) (node (node (lf 810742502202294404) (lf 1026915280154820652) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 1679437) (lf 1130494775062216712) (lf 1679437) (lf 1679437)) (node (lf 139654084813030) (lf 972862188887408666) (lf 139654084813030) (lf 139654084813030)) (lf 8486258962213521129496))))) (node (node (node (node (node (lf 548869) (lf 6641602569237720039448) (lf 548869) (lf 548869)) (node (lf 1026919682631073924) (lf 8855473077860397006892) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 42336231399437) (lf 1130512367248523272) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913457) (lf 7969849211738563002400) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 385035) (lf 1143997876692516888) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 8855464075059188760628) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 1130512368456482842) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1810621)) (node (node (lf 118207768879251) (lf 8855211866882985787432) (lf 118207768879251) (lf 118207768879251)) (node (lf 991285) (lf 9371909862027747311674) (lf 991285) (lf 991285)) (node (lf 14832738461) (lf 1130525565012131902) (lf 14832738461) (lf 14832738461)) (lf 3277089)) (node (node (lf 1279039888305635348) (lf 1026913081131565096) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14295802051) (lf 8412724221582542372950) (lf 14295802051) (lf 14295802051)) (node (lf 61029942616103) (lf 7674512144379207122956) (lf 61029942616103) (lf 61029942616103)) (lf 3490145))) (node (node (node (lf 872488965) (lf 8486313005409049673752) (lf 872488965) (lf 872488965)) (node (lf 126456052383911) (lf 819754096281436212) (lf 126456052383911) (lf 126456052383911)) (node (lf 6376005711) (lf 1130494775330652172) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 7969903271426765963326) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 8264952078723155656732) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833321) (lf 8264979114614571089974) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571222) (lf 1103496268653133856) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17248952545)) (node (node (lf 1677910025) (lf 6863008542915004121128) (lf 1677910025) (lf 1677910025)) (node (lf 9224227824150619963546) (lf 102262635315258) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025195735) (lf 1103496271471706186) (lf 123710025195735) (lf 123710025195735)) (lf 3424565)) (node (node (lf 1564827) (lf 8412526040109193527340) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 1008926171352268890) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 8191327223218675843084) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391859))) (node (node (node (lf 188423) (lf 8265096191712208519192) (lf 188423) (lf 188423)) (node (lf 11879653513) (lf 918833288083767348) (lf 11879653513) (lf 11879653513)) (node (lf 131956429430988) (lf 1103512759985618956) (lf 131956429430988) (lf 131956429430988)) (node (lf 2007221) (lf 1071975465952804952) (lf 2007221) (lf 2007221))) (node (node (lf 46732801122309) (lf 918820093944234012) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388627) (lf 963870382929657910) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509781) (lf 1130514568285077542) (lf 123709622509781) (lf 123709622509781)) (lf 3326217)) (node (node (lf 88520954912905) (lf 7822338313941447966760) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705591) (lf 1080976068272013388) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315872) (lf 1130534363252768862) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162439)) (node (node (lf 123705863938201) (lf 8412634126500250615852) (lf 123705863938201) (lf 123705863938201)) (node (lf 14027382921) (lf 1026943867457142880) (lf 14027382921) (lf 14027382921)) (node (lf 7181262891) (lf 936830093333495828) (lf 7181262891) (lf 7181262891)) (lf 3441023))) (node (node (node (lf 614411) (lf 9371927857734559154200) (lf 614411) (lf 614411)) (node (lf 12483649698) (lf 963869284357554228) (lf 12483649698) (lf 12483649698)) (node (lf 1744981) (lf 1130496975025029142) (lf 1744981) (lf 1744981)) (lf 16577650871)) (node (node (lf 117110136348821) (lf 9371972895929856196636) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 1035927976967716918) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 1130522265135022122) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227927)) (node (node (lf 10404369013426299748362) (lf 8265105207707556298792) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 5033730115) (lf 8486529211176512684116) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 747672311913824264) (lf 7181492323) (lf 7181492323)) (lf 3424597)) (node (node (lf 15369412771) (lf 963864885371519020) (lf 15369412771) (lf 15369412771)) (node (lf 58829979607107) (lf 1144039658134372452) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929871) (lf 936831192845123606) (lf 62129856929871) (lf 62129856929871)) (lf 8412417942723020161048)))) (node (node (node (node (lf 286739) (lf 8412490000317058220056) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 94566053920812) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301387) (lf 1130525561388253192) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507191877809) (lf 936836690403262496) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1140957193) (lf 8486258964412544385052) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 8855473082258443518004) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 1130525562596212762) (lf 48934106488855) (lf 48934106488855)) (lf 1720444884563640414)) (node (node (lf 12282159251) (lf 6862999535715749363752) (lf 12282159251) (lf 12282159251)) (node (lf 991273) (lf 9371927876426256826426) (lf 991273) (lf 991273)) (node (lf 53332690034767) (lf 1103496271069052996) (lf 53332690034767) (lf 53332690034767)) (lf 3260711)) (node (node (lf 86322065875085) (lf 1035920280386322472) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 9371954913417183887446) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 8781316788803793485836) (lf 131407143526599) (lf 131407143526599)) (lf 3178857))) (node (node (node (lf 4630618117) (lf 9371756720948718764056) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 8264979113515059462196) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 1103486371706159116) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 936857581124190278) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 8855247889082935050268) (lf 12013707411) (lf 12013707411)) (node (lf 16107577512) (lf 837769594302578742) (lf 16107577512) (lf 16107577512)) (node (lf 1777753) (lf 137999447556128) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 2214797333) (lf 8264961092519480180776) (lf 2214797333) (lf 2214797333)) (node (lf 12685107373) (lf 954875278302806092) (lf 12685107373) (lf 12685107373)) (node (lf 17114603743) (lf 1130525565817438282) (lf 17114603743) (lf 17114603743)) (lf 3440955)) (node (node (lf 1827007) (lf 7527091331768779194412) (lf 1827007) (lf 1827007)) (node (lf 12027736550504384708614) (lf 8855464095949909688410) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642343) (lf 675621314945531924) (lf 66528037642343) (lf 66528037642343)) (lf 3252619))) (node (node (node (lf 79790579942186610048679940) (lf 8855392002071987912728) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827026571307) (lf 8412670159695316156468) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107619411) (lf 1130491477332590612) (lf 6107619411) (lf 6107619411)) (lf 8121147479)) (node (node (lf 117108257235091) (lf 954848890963263516) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187605) (lf 8412697182392592056374) (lf 3557187605) (lf 3557187605)) (node (lf 123709622509721) (lf 134701315325990) (lf 123709622509721) (lf 123709622509721)) (lf 3260685)) (node (node (lf 7969714099905612644488) (lf 918826690074476584) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819325111) (lf 1144026463994839116) (lf 12819325111) (lf 12819325111)) (node (lf 141302345490649) (lf 5534689829625983565832) (lf 141302345490649) (lf 141302345490649)) (lf 3293511)) (node (node (lf 1368227) (lf 918828890037256236) (lf 1368227) (lf 1368227)) (node (lf 14564237449) (lf 9371981940512506298464) (lf 14564237449) (lf 14564237449)) (node (lf 876645) (lf 8781650059574266019860) (lf 876645) (lf 876645)) (lf 981879282806915079))) (node (node (node (lf 81000833945388945089052676) (lf 1008889887468552216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686315) (lf 8486484157588052852788) (lf 11879686315) (lf 11879686315)) (node (lf 1531270608053633044) (lf 1130514567211335702) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1693419988264484952)) (node (node (lf 7822230220957885309074) (lf 85769960898588) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107989974220161190) (lf 100063612059702) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029609626) (lf 1130507971886301232) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162395)) (node (node (lf 102814874558611) (lf 963862687287787560) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 9371972926716181774420) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 972852293282758664) (lf 15369789635) (lf 15369789635)) (lf 3490135)) (node (node (lf 12148088965) (lf 981879283881033772) (lf 12148088965) (lf 12148088965)) (node (lf 99740291233317385788735498) (lf 131949449314410) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833871) (lf 7010483408616565243930) (lf 61030076833871) (lf 61030076833871)) (lf 6641584554839210524696)))) (node (node (node (node (lf 1204357) (lf 6715425574329711493144) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 6863008549512073887796) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724033677) (lf 1130484879725854732) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124760752) (lf 8191327237512327004198) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 2214731785) (lf 8412490002516081475612) (lf 2214731785) (lf 2214731785)) (node (lf 3288703017) (lf 98964100431924) (lf 3288703017) (lf 3288703017)) (node (lf 119311441748167) (lf 1103475377931894816) (lf 119311441748167) (lf 119311441748167)) (lf 141304358887615)) (node (node (lf 1253401) (lf 8043591156435308150824) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 1026922976736215098) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 1130534361507938372) (lf 52232909938767) (lf 52232909938767)) (lf 3244331)) (node (node (lf 8117414157133615939724) (lf 1080956277062713384) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15369674949) (lf 1026938370838528086) (lf 15369674949) (lf 15369674949)) (node (lf 135805726941351) (lf 6493974566855176880140) (lf 135805726941351) (lf 135805726941351)) (lf 3457387))) (node (node (node (lf 13221568645) (lf 7822257240352062128152) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 837768494790950964) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 1103492968776024076) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 936859780147445834) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 8486322014807327686684) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 918834386655871030) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 1130496976098770982) (lf 66526963769431) (lf 66526963769431)) (lf 3318163)) (node (node (lf 48930482233353) (lf 819747499211669544) (lf 48930482233353) (lf 48930482233353)) (node (lf 12684992669) (lf 9371927886321861476428) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 1130534361910591562) (lf 17114587351) (lf 17114587351)) (lf 3277119)) (node (node (lf 53328528777241) (lf 9371765739143089799212) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503777987) (lf 9371981937213971415130) (lf 15503777987) (lf 15503777987)) (node (lf 62129454227497) (lf 7010483405318030360596) (lf 62129454227497) (lf 62129454227497)) (lf 3449251))) (node (node (node (lf 9740061028098951421958) (lf 8412679151501408124952) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 90068884478223274941366282) (lf 954862085102796852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 1103489670777962516) (lf 14295916739) (lf 14295916739)) (lf 7986798679)) (node (node (lf 86321931657349) (lf 981870487788011548) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098981675319574676) (lf 9371927874227233570870) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14564368537) (lf 1130500274902138922) (lf 14564368537) (lf 14564368537)) (lf 3211535)) (node (node (lf 972865490711117960) (lf 8265096200508301541416) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 139650796044470) (lf 8855401042256591503444) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709622460577) (lf 7010438362724686807048) (lf 123709622460577) (lf 123709622460577)) (lf 3260747)) (node (node (lf 11476983971) (lf 8486457131592242069548) (lf 11476983971) (lf 11476983971)) (node (lf 114362498449544) (lf 8855473108646722584676) (lf 114362498449544) (lf 114362498449544)) (node (lf 925773) (lf 7010483406417541988374) (lf 925773) (lf 925773)) (lf 102261695397895))) (node (node (node (lf 112711552966797) (lf 8855464059666025971736) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460059277) (lf 9371927873127721943092) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307530389) (lf 137998776467478) (lf 119311307530389) (lf 119311307530389)) (lf 2105595)) (node (node (lf 1237015) (lf 6641602578033813061672) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1144014369366933558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 1130525564072607792) (lf 14832853205) (lf 14832853205)) (lf 3293467)) (node (node (lf 14698373275) (lf 981877084857778216) (lf 14698373275) (lf 14698373275)) (node (lf 15235342531) (lf 1080980466318524500) (lf 15235342531) (lf 15235342531)) (node (lf 1035953273856082082) (lf 5903624713299868942348) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3440987)) (node (node (lf 15369412781) (lf 1008900881645305900) (lf 15369412781) (lf 15369412781)) (node (lf 14631403723) (lf 1130485978969063432) (lf 14631403723) (lf 14631403723)) (node (lf 140203907735783) (lf 7969849208440028119066) (lf 140203907735783) (lf 140203907735783)) (lf 7895963151853741735960)))) (node (node (node (node (lf 1597587) (lf 7896017195049270280216) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 8264961099116549947444) (lf 127005875298467) (lf 127005875298467)) (node (lf 990904631520952460) (lf 1130488178260787212) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 679987) (lf 7969849220534656024624) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 6715425576528734748700) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 7527109351664846848054) (lf 62125695672337) (lf 62125695672337)) (node (lf 118211661586583) (lf 1103489671583268896) (lf 118211661586583) (lf 118211661586583)) (lf 9445881521099197104318)) (node (node (lf 48929945346069) (lf 810740299017388072) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911276715) (lf 1035930175990972474) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913288357932669026390) (lf 1130525565549002822) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3244337)) (node (node (lf 1319063) (lf 1144006672785539112) (lf 1319063) (lf 1319063)) (node (lf 117111747289221) (lf 117655798104150) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 720652913172807692) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3285391))) (node (node (node (lf 1220741) (lf 8412634115505134338072) (lf 1220741) (lf 1220741)) (node (lf 7046766601) (lf 8412634130898297126964) (lf 7046766601) (lf 7046766601)) (node (lf 15101206733) (lf 1130522263121756172) (lf 15101206733) (lf 15101206733)) (node (lf 1728691) (lf 8191327260602071187536) (lf 1728691) (lf 1728691))) (node (node (lf 29139004497941) (lf 7527109337371195686940) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170915) (lf 954863183674900534) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332377) (lf 1130511269750145062) (lf 53332287332377) (lf 53332287332377)) (lf 3211529)) (node (node (lf 119307280507029) (lf 8486340035802906968104) (lf 119307280507029) (lf 119307280507029)) (node (lf 8523341883) (lf 1026932872340865100) (lf 8523341883) (lf 8523341883)) (node (lf 53332690018337) (lf 1130534362313244752) (lf 53332690018337) (lf 53332690018337)) (lf 3522881)) (node (node (lf 10625756950164750401552) (lf 8855274919476792344620) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14027382981) (lf 1080983765390327898) (lf 14027382981) (lf 14027382981)) (node (lf 13282196222757368004648) (lf 891794097059708948) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3416479))) (node (node (node (lf 92369178402948) (lf 9371909843336049639448) (lf 92369178402948) (lf 92369178402948)) (node (lf 102266125508770) (lf 8412679166894570913844) (lf 102266125508770) (lf 102266125508770)) (node (lf 14430134419) (lf 1130534358286712852) (lf 14430134419) (lf 14430134419)) (lf 17114783959)) (node (node (lf 117108257235077) (lf 8486529180390187106332) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691307031) (lf 1026920777712959542) (lf 3691307031) (lf 3691307031)) (node (lf 52232909840411) (lf 1130512369530224682) (lf 52232909840411) (lf 52232909840411)) (lf 3326223)) (node (node (lf 50031738707987) (lf 8855392010868080934952) (lf 50031738707987) (lf 50031738707987)) (node (lf 401441) (lf 8486511196778003169364) (lf 401441) (lf 401441)) (node (lf 9445746397716005126304) (lf 7969714090555602108424) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244369)) (node (node (lf 12148088995) (lf 8043744281021662281772) (lf 12148088995) (lf 12148088995)) (node (lf 1663051) (lf 125352379498596) (lf 1663051) (lf 1663051)) (node (lf 630829) (lf 792716004769005590) (lf 630829) (lf 630829)) (lf 125352379449355))) (node (node (node (lf 112161730035853) (lf 1080947480969691160) (lf 112161730035853) (lf 112161730035853)) (node (lf 3288719403) (lf 1008905280631341108) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 1130496975293464602) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105565)) (node (node (lf 10256777044238889312262) (lf 7895981175048344272936) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 450585) (lf 8486457139288823463994) (lf 450585) (lf 450585)) (node (lf 15101305037) (lf 1130512370872401982) (lf 15101305037) (lf 15101305037)) (lf 3490077)) (node (node (lf 18143888236565) (lf 1008898682622050344) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 8412697199984778100822) (lf 1613893) (lf 1613893)) (node (lf 15369789637) (lf 7010429357724455305228) (lf 15369789637) (lf 15369789637)) (lf 3342687)) (node (node (lf 1026919682631073954) (lf 8855464070661142249516) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 44535388921925) (lf 1130496974085505032) (lf 44535388921925) (lf 44535388921925)) (node (lf 17047609574) (lf 8781623041275036631066) (lf 17047609574) (lf 17047609574)) (lf 756688307395821592))))))
set_option maxRecDepth 524288 in
private def p32535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c03082850cea19c464c835705ce06bc0d38c6719d23bfc63f4f118d6a33d477586750ce201941458f1903420d5c16c82e7035e069c78e8f0f086a024c1358f03008e0a2c032808d0db21acc3738f1101f21ac40548c8e9e23045c08e8123189e3c5c78846b1808e19cc07c80ff001e02a424886b11e3f321c73f8c889e3b308c60d8c43183e02740238123086a02a47804f1b809e000c07c4f198d6a33d461681a11e253c5e019805e9e270a2c03286750ce2326c1ab809105ce06bc0d38c6919ee320477fc123086a06047724cf59dc61ad433a8671035e06ac0d381a106ae0b6467a82431dfe318c1af8c689dff3bfc21a8ef7008e3c4c64d8c8119ae300409180a90516025c7804f159e0e0232789cef7050a0d7c788c04718f62fec0548099024e3c06780808c9e1b1ebc3734eff9e1e33da67aceff1dc6073c1118f0d19e93c3e1af8cac9e1b19dc33986350c5a18542ce8e7f06be32646578ca50c0e17244cb4f0b98ee048c6574f098cee1852783c6e71e0b1ebc36c4eff9dc6073c01d822b04463bfc67a4f0386be318a780c6db1cf203e277fc22b0c6a18b42ce8eff047208ec6084eff8c6a189402f83b707920f0c01181510b0203341014cf59dee18d43168c9b1902335c6348cf70516011c0548123086a03e437386b30db2023404b809f180233d41e3859c9dfb12445c04efb800e0eb277cc5c918dd3bde031806518fd3bd6414882b0bca20ba779c7bb0dc53b960238ee49de3013c776c08d112b225435e46b185160194339842f0b9227bc12b87150d621b5c046809d18f6137c6564ee38cea075c1334ed98b060eca62fc6750ce206ac76147cf85b20d5a35ac1a10d691d5e3e787088d6b32cc3ab86b504f23b62478c7bb0e111d5e62486b51dd60684659809100c219ec33c8eed19da1d5c0d781ab034e351c63c8c93032e060447881170242046462f48f18152011c76786711dc602341438cd50482088416c80f90dc61b9435686b10e021bc40df816302c2144412988f098bf317c609803f1d091d5e62481a11966069c64981811dda33b40e78cd5050e0124010809100c219cc0d781ab07f6351c63c8d371d9e02a426f87569ddf1ef43784eed8d6a09bc775c67b0cea09f4774c1d104cd1ad60d086b49dcf1eec3a34d17884a012c04686d50db21ab4359875b0e9610e428683aa8eaf058c04686f10deb1ef436b46b58d6a081c6768065196606bc0d581a71a8e31e46498ecf02463b4c0548ee70122025c04f8c49182634fc018807d07fa104420b8d371a2e137c1b3816307d21bd43cf87569dcf02a402380650cea19cc3388ee3011a09341278b2902c22c2c37785110d5a1c040df4ee38152011c7714ee581520234771c6d50dae1b6435686b10d661c0437886e7037e058c28680fa9dc31acc36080569dbf1ba44f5c79f0e1d277e07c804f11271b8c3e7c7bb0d791ad635a889313d51ad633987cf040e33b431b862d035e06ac0d381a11a8e31e464980a90d6a34dc73f8d25095a12444ef4ec39d860d5a4f5c6730ce218dc31681af0356069c6a38c791926137c69b8e7f1a4a12b424889ea9dbb10441fb49e18d6e1c42449c67b0cf219dc33986370c5a06bc0d581a70342351c6498cb30a32144426f8ed31a6e39fc1fb84ad112627840cb84110abd3b6e388808d0d6e1b7276cc35f19f5081e33a826283ff07fc00c82069daf07341084ed5811a1c7444ac7bb0da91ad66498cb31da63b3c031867b0cf219d433984df13de26e4129889502c6065c0ca86f10dea00e403e86b10d6a0ff436b875707d202341b3809f1a2e105c69f4ed382fa05fc0c08c5f18923b4601c80789d9f19cc218842d1d9b349473f8d369d97073c1104ec9839e088a728c64b0d2239443374ec7803600840fe4ec58cf218dc312839708fd3b0e31c862d05e53b0633a867106ad3afe33885fe9d7b1a8c2fb869a9d7719141c8850308fd07660ec81db0c811aee35d87b89d730c6430f84e29d6f04341794eb582ba061a759c64b0d251c963df87249d630cd406c8ead8c8e3ab2757c311101d3ab615d82d69d5739dc0114ea98a8e112c3c28ea78ece11b2752c03b04013a8e32a86929d43191422984cb0a0a036c2404e9f8c8a0af407082d69d3b113423647a98f52188274dc6fd0ecf1edc3b34e998ef21e243984e978ec61dce3e187729d2b138c31087770f6e1ea23b5c7c30ed53a4e33a8325064e0b2413047278f6e1c9a748c01d003e15da747c7b50f6e1e12746c6430b013a2e0e981d11cf93a2673e8e8783a20982139c1d104e6097a742c24700bd3a0e16980af01d53a061b983f29cff0dcc1fd43298cea0cbc1944e7d8cea0ca273dc74d1cf31e7c3744e7783a607543204e7581621192739c4ff083939c6317863b094d39be05580ec9cdb13fc2104e6b8ce219d45944e698f761d6a733c0cd0957078c01144a5895618c42524e659812137c6074e63877e1292730c1fb03ce008a72fc507066e1a2272ec5070d111e2e3df878a9cb713fc3444e598c7e18c410e82f29caf18fc31881a51cab069c1784e538c7e18a407182d69ca31ec4727c7c30f812e2e31d86310442168a5b1ce4f16c612cc5c54e4f896e12f45ab4e4d88ae116401145e983da07dc49045e78bce17a40464e4b8a1a113c2704e4986020c3c49784b7125524d6180830f1269) (ReplayFast.packedGroup 6 0xc40cd817a9efb3df4631813717ed3df6094812517f532ae6398cab024230325c4c48d0a7e2e227bdc60f0bf53de61dc84ac8d771aec3b44f6f8cf619e40ce8f6f05513dde29f848d0a16129c2ae8b889edf09e40cd4f098f8a1dd63df877492ef250437047179e1a1c5a4a0c30f05fa2bba370c977033a19c4370899b0cea250419f89770342320a3dac7b70f693b0636e808c92ff320c0d28c6a92ef19d437089410ce2266c19f8f0912ee069c63d49779e121b847bc87ff12fe3dbc76087c50f7e1dd433986e112ee19c44cd8f77021a25b4227851909c53de64bf8f090dc2045c09781351eee06946268f1717f13dde0d38c608edf1dbc3c487ca92ff1b844bf81230ffd1d963df876492ff3c2433986e112ee19c44cd86790cee069c0d7897f191d3dbe33989770ce2266c33c867713323acc285897f8a2214644bf896d099e15727aec2b506313c2664181a50dc218e431682f112660c044cc46e1849a1b847ae8f6f1e113dce7b98c9c9eeb0fec6804f7386be33ba7b8c26719b13dbe0d286390c5a3db61788f6b8cea3dbc7b68e6a9ebb093464086e106b2320a781c0490cea3b5c1088f1118fd1b8612681a71eba3202126c24d0dc219c433a8357049a1b8431c862d0356090417946e18dc218e43168f6b19063c0c7b7c33b0ce20cfc5784f6b834a18e431682f10dc219c47b582a7142226cc19f8f709ed718e431682f10dc219c47b5833f06762bc27b5c6390c5a0bc46358f6f136607b46848adf15de16d457646e18c7218b433a8e6b137a0a9c3708f6b034a0bc455683431ee331ac7b7c2df048232ea75fc5fb0b3d1b8633a8b251cd619c41ab81a7035617ec35a8f6f0bd6087458f424d9d7e069c75f86e1049a09040d58f6f98c218e4316867518fa0bcc16f8aac9d7f1b841268ebf1ed53db61a18aac9ed7320c73586390c5a19d41a18aad1e0709041774ebf8c7218b433a81a505e22ab41808b268dc309343708ebf034a39ac31c862d0cea0bc455683431e113afe3708ad39ee6320a370cf030c7218b4338867506ae3afc7b2424d9ede069c12686710dc22bc47b786390c5a3dac7b2451b8ca6144c349424d84d23dbc1038c7f049a3bdc37081ab18c219cc31c862d035e06846478c7b0246146c7b68ad28a37011c28c851b01fe1ba43cf86db0e1e023476b809718fa090c5fc4f6f8dc23dc464181a518d6011c134820719b209347ba8cbb1dae1c443be86eb0ce618e431682f715a63dbc0d4819d1a0e327428c812301fd3dd61208f0999de0d7c78446e19ee23dd437081a7034a0b7c6354ec39a0210bc68546e1834a069c635804704d219d465d8243039e0904602826519de242c0938cd9013209ac0278c310d7e063c3de8c550dc2029417c8ec29eeb3dc464182d91d813dc67b8833b067e19c457883390c7218b417782411ee70d646404f718676069419c833f1edf18e4316867105e22bc27b6c2f31ed73afc12080929e13067464e4ec38ce619d40c78c55019205f40bd801700f1063e3398675031d242e3398675004e00a46188c55031f02b40c7817a91ff0adc1a383188f87105c03e47c18f861f0475945e58dc21ef435f4293852619c47ae88ff0d6a3b0c48589050bca3c244834f0f98fe17246444ec3852623fc049822d04763342732c14100bd24067328bf891ff3d74339862d0ce218dc0d581af034217fc7618599095a3c3c7b5890b1202146447f4f6b84760d7c6574f69847635127aec6710cea0d5c7ae8f678c7218b47b2c1ab05e53d8e31a862d0ce23d862d185fe9ebf09fc1408cb69ebb0a4c7818ebf8ce219d41ab821d1d7d3d660238f5f04fe3b547ac8f5d181d3d7e0238bff1ebb048402b4f59886210b46038f591a313d2e218842d1e95305e7ae8f5f182e05fc60f4f5f830a06046264f5d989e31ec0c18c229eb718642fd46f584ae023437a87149eb319cc73f8f4518da009c090804e9eaf19cc6718e7f19bd3d5633983f71e8a0ff4013806e9ea71ebc3864f518f5e1b027a7c673181239fc6034f4d8ce610bc2198f4b998e39fc6614f49808e023478381008e571f0c3954f4785be2b9a7a2c6731cfe0fdc61a84111a353d0e04e809917f53d062468b809e7f19c45788aed0bd62b9a781c1ab1e053cf6663858b1a313cee3de86ca9dab3b541524f398b16161c6904f378ce631f4644858b1cfe321a79ac03b00f11c2e0328049039a3c2c12b870b1e671ef438a4f059e0a1c32798c0491e153cbe0c0808d00de3cb636a87bb0d913cae01880789e5319d43388b230bca2c7a77dc67b0cf200c401981988e13179450346b9885e10cc68c46b78ea2023435c86de8d5b1c2438886ad0d6e1af43a78efa9e4f1b6404646b3811a1b5436c86ad0d661af43a58efb9df6014a792c08d075a1b6478ec7af0e953c4e675866d19cd3c460e582669e1707341094edd8ce63b72781c0931d8719d43388ec29dff0da424883b299eb162c1d646b18ce610bc2198cf31cfe33c2049c6b51dfe3c4467a81a11dd619d4338835705b20b9c0d781a701263c4c6164093851601941158f1d04d6024c7878f03086a011c04686d50db21ab4359871d0dce0a9435886071e153c8e73f8d1e9dff33d477582071dfe1ad2788ccf51dd6081c35a8f111dff30ac0d08efe9e431b9c07c4f198152069c63f4c5380be00cc6294eff99ae)) (q (ReplayFast.packedGroup 6 0x31460138029184e063c6284fbf808a3d6601580509e9719cc7a540898da2067433986710cea3b8c7ac8089085a10d421384311d9e3d5c2ff85fb0b3234646508d1b07f63d14090860f003e009c678817b04d605f47c44fad852233b27b7c5c91ef632ca7acc1a70da23b8c7d88f6f0e9a1e7c374874b0f5e1b643a387bb0d7a1b2416c81590dc206740d481a5009a19c433b81cf044208a411582411f7e3f0403385c91e2217ec2cc86010c3210dc16e8c9d1f5a33bc04b824f1eb13efe33986350c5a19c473f859d1f7e17ea7e0c2dd1a013efe33b86190ce63ede22083f69edf0b6436881a7008a3dbc16e8ed98ce6340473f83fb19fe00841b184911db208a27b7cee30da2056437081a71ede17247d8c2dd19b13dbe16c86d1034e01145c485831dfe3c442cc82dd19fd3c4616e8d0a9713073c1144ac584563b2a368c1a5034e31ac0ce86af86b6318a2fac58304450f862a0843c84171a342fa8601055d021e0ac86e1033a06a40d381a5008a19cc31c862d0ce219d410482f7010e082c6318c6b18ea025c1468faf0da23ec47b7808d18361b5436b86d9004e1eec3de87af0d921abc386826518ce07341f0821902f6160c0be85ff00da31e4128868d15611b460d281a7041631ac0ce8c6306ba31a2105c19d009a082c36889df812e3d0c64d46d18416021c0d281a70c7218b410482f702b21b840ce81a9008a1b441178cef19ee326c7d28fa90f3e3ee47de46d1810e06740d481a5008a19cc33a8fb7051a179c5c48121189e32b40c780ad184605ec030817d0d8a1c443be86d08d8b19d476b82111e2232622f3c0450d8a1df43888211001e00144ef420b810e06740d480450cea082c7db828d158a179c65681210d8a1df43888ed704223c6e7888ce88d8b011436286eb1e352b161058fb7051a021c0ce8045012e023c611818f04e2313c64c811b014a3b5c76f80f88bcf082c7db828d010e011433885e70f3e1b6c3878211042e002c2c1808d0bfe26de21a8ece8bcf082c7db828d010e06940d386390c5a082417b81590dc2067402286711f7e3ee456289390fa626dc15385fb15ea32cc2f185e71e0b3c1410b49b78ce219d45588207136e094464c4ac5810e06940d386390c5a082417b819d035219e431a86710cee1a3428c8511196617fc2fd860f0b46157c1dc8ac49f7f082c7db8087034a069c31c862d04120bdc7de4fb7810e06940d386390c5a082417b819d0352011433986710cea242c64e8d07012e048402786bd0d821b0c3dd87af0f3e1b8c3828fb901f203fc56b80a30a263eda105c1a7046e34240ce82370416021c0d281a70c7218b410482f702b21b840d480451f6a3ea43cf8fbd033a06a46578fb91a893ef633986710cea2b5c19f8aa49f77329473f8ca09f731c1c37480450ce619d409080f901fe028c2868fb782f605f40df4fb584ca33aa7d9c2651931082e04b8cae810f069c10582e1010e312e11b8d08841706740d381a518c631ac105835d1f55082e0d281a918ea3ebc0d38c6b051a0674631809702b21b8402286730ce219d47d8808d0daa1eec3648f6f1836009c1058b89189602b40bd817d00de01b41fe826907ee081c6378c67080617246388f7b18f1082e0d28f6f1836009c0d48c751f5e069c635828d033a318c04b80451f62023436b87bd0d5e1b543dd86bd0d92056437086730cea013c115820b07c205ec0be806d04d20aa21f0c1a5033a318c339801f014602b41fd8015189631bc1f0818500dd3dbe0d281a918ea3ebc0d38c6b051a06746318097008a3ec404686d50f761af40c78c4b005204b4027822b1ede3e1a7d8c06500c2319c1388c1a9f5f19cc216843118de39fc6364087833a069c02286730cea0b844858c9d012e048402786bd0d7e1eec3de86d50dc61b2c7d6808705020a1c6778cd9040e09c4133826918620074036817d02f53eb60d3819d193a048404b81a91a0e01143398fad18aa029407d849119fe39fc6808067085a02327d6c1a7033a327404b81a91a0e01143398675031e02b4618817b00c205f4046842d084e10c47aa8d009f5733bc1708c689f530a1c0e680650ce21b6c387808d0432160c2f785ff1d9e351a7d3c1ab05dd3e9633a8ee919ad3e8e7d18c9284cb07441324fa3862e33b27d0c3fb19e53e7e0e8827c9f3b1b7c1d887518e721d42138c67504e2098a796cf2d01193e6e36b808c8bcb02342f284389cd3023421e85e59cd21b52064c029008a025c0bf80510bca03227ccc097033a32527cbccd7062e33ba7bec3891cc1099633a826f04c92e2608d8b8899573df46554f95862e05827c4c045011e01b40288f859ea21b3272ac0a901f1313618b82548da31b74368808d084e10b42188f5519491cb63df872c971304b463146e18dc206944bb86390c5a3952370cf85189a25dc370822b0c7218b47c4803300be052409e8b8905e13dde33c862d0cee18dc7bb4f899f122fe27c9c6e90f3e1d341d84f918f5e1d2c1d64f8f8c7218b417746d38ec21ce43694b89991a19e431686770c6e068463d81ab035e318464784a70aba2e227c4cf8919213e363be86d09f1709e41544f89847e1b827c2c6e106063e127c3c2791e693e1605d86390cf6189416b86e1061e2a5a7c1c4d909a214e27c0cf81017e030c4664f81909a03143f54895811a22540284f7f802e) (ReplayFast.packedGroup 6 0xd0c58740898152018c3818160804b048404b80f7010e0114338867501120b641ab829505c2320c031870713be105c68186c1004a009c0158c3119fa01ec7c384131f563404117828108463bb402b46c1810e320c0548063036603dc0d88121012e011433c86730ce219dc02886bd0f761aac371801501f60d8c24483fb0a7234042b1836706d233f41e08cfe882f021c64180a900c606cc07b81b10242025c02286730ce2105c02886bd0f761aac371801501f60d8c24483fb0a72340429d86c0882f0094013802b1862105c67e46c1810e320c0318097008a014435e86c10f761ebc3558705002a06fc1b387d919f9277e33a81cb039a3dc23ecc17f030231546188039082f105c03d47078242025c0be87d9037e1c143d786c10e0d1f660d980870cea19c416c835705c2320c05480f70362048402286730a7614e424480fb0dc61eec35e87078cf619e40d98087032e19d433882d906ae03dc0908097008a015c115822f1f163eaa381c6730ce21bcc37887af0f7a1b9c38180fb0d9f06fc2f7c4890a7614e214ac6750ce2022416c835705ba32ea044c121012e03dc0438045011217bc63e80631caa1b8c37487bb0f3e1b2435e86db0d9e023404b8045052a013c0128027184e3e1c03c8cb904ea3d7a14ac08718fa018c04b822b052a32e47c382a9184e09a4368c0270e0d1b3e33986390c6a18b43388f4d1e96335466685ff035e0bdc65d8fbd1ed60f946638e7f0b4517be0908097010e1b442f78c8104ca31fc14385e7046e32422f7c6d10242025c02280631caa1ba43cf86db0e1e17bc36746d18242025c11782810bcd17be02281211caa1ba43cf870f0dc61eec35e80970ce217bc3ec85e7009e0a3c00286d1042a242e2c185fe8fb308dc7da4707830201b2368c26519d917be02281211caa1ba43cf87190e1e1b6c03180970ce20734143808d0bce08641158583055217fc134825704aa3ea42f78317035e342a367c6711f4a0734143808d04321ac42c1818f8bfe33ea044c1b3010e19ec33c819701121b3c031867b0cf206cc0438197008a04843678e550dc61eec35e86e90f3e1c3c368822f04561b9c3d786f3015205f40c7816302c2137c7c58fa519ee092c0d78f968da3048404b80450ce2179c0278281050e0a3c0028fa5042a09c42c185ff19d91b3e0908097010e0cf42f38281050e32041388c7e867b021c115822f0679063e0be8121012e021c02286730ce2063c3cf86e90e0e395407f81bf1912122429d8e7f0a72321c2488c8e831f048404b86c3031e093a19ecf8b1901063e36d867b0cf206cc0438197012e011433986750056063c73f83f71dba104c03b8d0d1a22098c2128cdd050e02320c7c33d045608bc0c7433d8242025c2f3828d18be3402127c04500a1063e7c58cf2811319ec33c81b3010e065c0be8121012e03dc022867318fa018c0548e550dc61ba437387bb0f3e1ebc35e86db0de605840b18089198e0fdc2098f59197d022603186390c5a137c66681af05ee32ec7b5833d07ca0232043c6730c7218b433a81a5034e06a40ce80870da202240c782f71f3232ec6668c9518a23f0465b820704ce09a400e802102f60fec0be8cc700ce0d747de8cb91f7209c43cf8c270d9e01b20c7c6d1033a06a40d286730ce23b8c7e4824f031e10b421a842708623b3c2ff85fb0b32346c128cfb71a31093e33c86730c5a19dc31b806500c2019c64c8c2b19c63d5c73f8edd092212b42af8ce50a821f620c7cfc91dc60224368819d0352069c0d28045049e336464c80970242094404686d9031e1ebc0018f2084a33b8c64c86790c5a19c433b86750c6e0a441418ced19ae17fc2fd860f0b32157c67284ad19be15042488b8f06922c120c7c6d1033a3b8c64c8121012e069c66c8fc90112011433986750daa1b643dd87af0d921af4373804f01f208ac051835d02f6335c0be82a9031e09a4036424f8da2049c12880890da2069c022824f0006242c07c82891e29093e1288fc901121b440d380450ce619d4127817b003a007c05183fb01f21b8c37487bb0f3e1af436d874d009e023411582890516088c6808d0b0b06166477f8cfe84a3067402680971e86023c7b78c9a849f0674026824f13be069c1278c4f02fa3f2404486d102b21b840ce8045011a1b5436c86db031e1eec3d7879f1f121c04373873704d6094407f8c9b19de06fc289834c989f0a2413f8cee849f05f47e486d102b21b840ce81a9034e069402286790c5a19c433b86750c6e093c7b7818f011a0a241458253193a342c2ff85fb0c1e16642af8d03095a33fc2a084911609063e04486d1033a069c0d280450ce618e431686710daa1b6436d87bb0f5e1e7c38086e701f203fc052818f1f7206fc28982f115ad063e611818f189d3dbe0ac86e1033a19c404b809b1952308c76e8f6f1949093e0be81590dc201140478f8904d2093c04686d50f761af4027822b05513f260ce81a9034e341c7e3c35b1959022636881a9034e022416e8d069f8b19c4215842f1a3e351c365c5990bfd0d062e48d2e8113021c0ce81a7008a19cc33a80891f3232ec64a8f4b18a23f0465b820704ce09a400e802102f60fec0be8cc700ce0d043de86cb00da309c1388fc386ba32e21a0c6d7068202327e0c08718a23d2c368819d192a04840d38cbb1f32011403282891129))) (q (q (ReplayFast.packedGroup 6 0x1e9c3878063011a1b643d7874b13d6149464a8fc3197514965658525045e3e92565c1ab033e19d40e589df04ce1c767d2835d1931149621a804500c6023436d879f0ef61b643d7870d0daa1eec38e81ab033e1c64108858b05b214945658ca515bb137c14a45258b0610d433a8d0119fe336467784df04ce098c0108269077a0a9424485eb0a492b2e1ae82951547137c679470f8d8a06ac0cf80870e1d1e9e36281ab033e1b2404387a70e1f320c63d835d19011b2621a8929010e011433986c90dc2099477b8c7f1e1e02342e48e7f07f61b6479b870f190d1b4604686d50f761af402946c98d8a067c3d38fb3086a24a40228063011a1b643d7874b0f4e27ac36d879f0ef61b543dd86c90d8a06ac33a8aa315ba1a3456584df19c6098c13882690da230e256ec0630cea3364131827104d21b446184acb8a4214fc2a0826519be2a9e67383c519c92a8e21a8929008a018c04686d90f5e1d2c3d389eb0dae1ef43a986c5035618d431683a70b4e2a8c66384df06d2170c1f74aa38b160994339867119b2338c34684df176d27ae02286730cea0f7c1fd802106c6099c65b8cf51ead1e9e21a8929008a018c04686d90f5e1d2c36b87bd0ea61c5436a87bb0d921b140cf81ab0ce618d431687a71cfe0fdc1fd85a707fa0d8c4f5836d086e3b745518acb154e30d40c08f549597018c65f8c27005606040374aa7808a33d2551c045154527ae33986c50356067c21a804500c6023436b87bd0e2a1d4c3d383fb06c639fc36c87af0e9627ac551cc9519ea32824f5c7070d8a067c33b86790abe19cc0d58435008a018c04686d70f7a1c543a987a707ee0ff436a87bb0eb61b24338867513d61a3418b8b23162606e42a08f550b1633224f5cd030a8210e23d3c063086a27ac65d89df1a02137c2e487a693d719c433a868d062e171459447d38ce619d43e98c9c9293172458549298d8a067c0d58707010e19cc33a80970132023c04d8c7b193a32b46598c9b184632a41388edd19321f4e65283170b92137c58546c5804a19d43628ee918cd1c6676d82128d8b00943838c751f5e3194362808718c2018c0228671050e1c6463c85ff0bf6160c3e982130e221df436e808d0fb3026404d8c690c1e31c23e9c23718ed1c660128c65050e1c1c63a8faf0d8a021c6308063008a19cc338871918de137c2e48bbd0d1a31ac0d08c63012e023436b87bd0e2a1d4c3d3c2570bbe0fb238cc6c5008a19cc73f83fb18da0d8c2c583ad0e9e1df4388823304251c3e1b18f908e0f00940d681af18d6068c35746c58cea072c0e6826718cd105e339842f08663eea19ec267193100960128087067a145c20b8c83034231ea28bc1a3035e327220bc417046603dc012833d0a1e105c31c862d0a2e0bdc64e82df0d891b8e3df87a70c411b164ef80a900c6011433986710d8a0844388877d0dba1bac72a8101025212446828cff1cfe340421684df011a2b5c04d85131a06155c56646c58cf219cc338867505020a1c1478cef19b2342c133826304e217ec0108c310c1e0a9c1fd8d03083a340420189288a2f02a420b8025008a19e433986710cea06841ab82d90a2e329426f86c505020a1c1478c9b193232cc10382710bf6308c30782a71952107420189488d8b01140548517194a10b403180f7009a1b14388877d0dba1bac0468e550202026c655849119520f1465045178ce619d473f83fb19420084248826702023264374828713d63b5a287cd07034232b219ec417004a03dc04380450c7218b4338867506720a3417082f71f7a3dac19e850f00c6145c2a686e319ee02643838ab1062e3ba467447078ce61c1c10b87110efa1b7404683e50be234bc6a38e7f1ec51c1e338870e8dc71534170828d008a19c433a86e315621c1c3be8711042e1c3e2c185ed0bfe351a383c0450dd6049c72a46e380c60a340228675062e0574674826704c609c40e5826918860844047802700da3e3438845e5867e249a2a6c2371a89145e03182e1051a03dc022804d0346145c6558e550dd21e7c38787190d8a08ac1178c9b1f660aa40e6831704d2095228bc1a30152018c02286730ce2145c65085e51952153429c848902021ba43cf870f0d8a08dc65745e5834601143398671013610940468f490daa1b6424487bb0f5e14e43ad870d0a761b1421e822b045e18041578c9a8a2f068c03180450ce619c473f8499194a14e41f283e30a761534654809b0bc9143e64781a318f50cf67b582e11f7a0a3419c80f7010e18b433886750c6e142c0d8850f067a1a3419f851919262a8c7bc85fe867b021c02286730ce21f4c383848d0922143428b8c8d190e2b7473f86e30aae322404683e30db22aec3d78e730e1a0cf478147078ce21f4c28580f7010e011433c86730c5a18dc56584a7095a39fc644842d07c62aec371808d1e921b6400787af0e1a084419e841f077e1072371c08701360f14645450f867203dc043850b03623ef4339862d0ce218dc03180a909be1b8c19f815d117a070c56e850d0a1e2b2c7a484a7095a026c73f83c51a511b8e28580f70c5a19c433a86371562144428c8aa7154613342534417804a03dc04386730c7218b433886750c6e31f464a81a103460bdc65d8ccd052a137c6638e7f07f6330c25680210922099c65b831715460d0c58342958ce619c433a8fbd0676) (ReplayFast.packedGroup 6 0x19c42fd860f010e009477180451a76339464581ad062e31c4090808902fa06047c38c3c8d6301140128ee3010e3bdc33885ff0b06015c12880930bf6183c30083e119ca0a2411f86b284a319cc3af87610f5e1ce43a586df075a02341b1836905120fec671418f8a8239a202bc0930ce217ec30785ff0b0600941d380871dc63bdc33c862d0cee19d431b80570dc2320c63f8c91191606840d581af18f6157c2568c61191e08fc2a084910d66094c58240578ce217fc2c180571a1206840d581af195e31dc0c78d4480af19c42ff8583008a09442878057193a067c63580a909220ec43a6879f0dd2049c07d4057808a06840d58c63024e08fc054849100ae224c07d450f8a2e143a128c0930ce217ec30786010bfe160c022867304a2142c0d7854d1a06048405486b1075a1d1c3a687bb0f3e1d6c374843d0bde03ea358c00700261b02128c6710bfe160c0228251026a08fc02b86bd0f761d1c1d683690e0d094604986710bf6183c30085ff0b06011435881ab04a2063e054818e8d6319cc6818541087a1d7c3d7874b075a0d8c1b48f7484a3024c33885fb0c1e18040228c710a8204d411f843d00ae3d443af418f808a04843584093804a021c022867104a232040c78cef034206ac0d78093193631a467b85ff07ce0484054858319e210c4358c4911f2603ea0c7c02504a219cc3388677031e1ac467d85fb07ce1864678842b1f6e33ca0c7c0251dc6094466b8289010e320418b8ef7008a19cc04686d70f7a1bc438a8753031e33c473f8cf307660f9c67d85c90d9709642ef83ea87cf19c436543b385120c5c008801302ce0f9c12d418f810e00947718ef704a2335c1448045011a1b643d7874b0ce633e40c783ad06c60da47d0418f8ce2160c2c2818e85070d6c64d426d89221a345834251810e00947718ef7008a19cc338867704da17fc2fd85830b32180430c843712520a0c625819f0346094404686d90f5e1d2c6288c5f1a8a31dc77f84911a660ecc1b183fa98bf08f43594c51810e00947718ef70506011404686d70f7a1bc46438d1f19be31b46908317015208f40b38ed509be09ac7a28d1884a319dc30c867318a2347c216825098a319dc30c8673086210ac7db8d2e989724a414186770ce209b42fd80250c3217fc2cc858306be021c7718ef70ce632bc650823d0d6610ac7db8ca48d670114359492984da009433885ff0b32160c1af80871dc63bdc02285171252326464e8ca1195a09fc0d5843118c602342488f9c92530d7c28b826d004a19c42ff85990b06021c7718ef7008a067c0d08c6b045e33fc683849108621adc1d84417885e105a136c045010e00941af80931dc608bc1ac826c8e0f01143398d2f1cfe0fec68f83630759105e3398417086a10cc0d187a68d8b39fc697426d9dc63bdc28b8c9d1906342c66c8d07033e24a4635808d01521b5c3de87150ea61b142e484df07de004c13682568d8b24a404686d90f5e1d2c3398d011db239fc16c8cff09223d2235cc6b91a4a10ac69b454d9a0e06b463545258daa023219ecedd1a01098e0228056845f313c1418cd8804b1b140d5819f004a325465d8fc30d8a067c0128c95012e021c63e806304c601143838ccd1e96023436a87bb0eb619c429285fb0c02183c1f08cc8804b098c33885250bfe160c362819f0e0e021c0228025045e323c6568063012e153419e89eb06ba33da4f5c6710bf617fc33986350c5a183c2d18d3b1cfe108c697454d845e1c1c2a6433d811a1b643d7870d0cea1c647858f1a845f098c33885250bfe160c362819f010e01143398675045e0cf463d809713d62e3c133802103960fec38c806719112e3e77b8c7f039a1c624f5c673085a10c478f433d845e098c33885250bfe160c2fd86c5033e0114339806313d60cf45658719085a10c47dd4acb8132026c64d860f19510cf633a81cb039a0cf24f5c063045e009413186710a4a17fc2c185fb008a19cc31a862d0cea025c2d183a71cfe27ac0e5800f000a07341338f57085a137c04686d50dae1b6436d87bb0f7a1ebc3cf86bd0de21c343bd804f02ce058c10b8347036e14824f5c719084e10b4694860f06ba33ca117c0250a4a1b140cf8707010e08bc11b8caf192233e433885fb0bfe19e433986350c5a19dc33a860f0b46157c69e8e7f04ca15046998ceb09be0c5c584402584c619c429285ff0b061b140cf81ab0e0e0094022897f193a277c6838063012e24a46258718925319cc21684311a0239fc67f42638ce214942fd86c5033e06ac3838025010e19ec33c86770cea27ac1468281050e25fc64e8d0719b233bc13182710c1e0a9c68481971862157c6818237125127ae36281ab19760a241418cb704ca32e2494c1810a82222a292c6c503561494387c70f051e0a4465d470f99aa0a34685452592521b140cf81ab0e0e19d42928cd51966342c6a3870f1dd233b2387c0871926018c0228ecf011a1b5c3de87150de219cc18b81cd04aa09a4769816102ca004400184df1a6e39fc1fb8d2507fa3cbc6248edd1a2e34fa292c9290d8a06ac38380870ce614946668d07191e1b2467483170e1e10bc21987a79e4634ba387c6c919d207340438c8f00c60114339808d0dae1b643de87af0e2a1d2c12d85c91a5e39fc1fd8d1f06c633d2364c6751dd1149649486c5033e06ac02284350d92)) (q (ReplayFast.packedGroup 6 0x148418b8cff1a1639fc1f78d008a431b6c3cf877b19b2337c64c8ce919da1a3429085410a7e2a9a1a2c3c519cd0d06339817d068a09541a08cff193a39fc0bf81811a02315461885c900720fb41fe807a868319cc3388675062e39a45878b0b1cfe1a341a042559966342c769831704d2059c0078254868b336464c8ce919da1a340dc852082bf009404980570d8a021c7718ef7008a345c4db876103561ce412d86df0119056e02b8093010e00947718ef7008a19cc0ad819f0342068c688825b1a1a1b1404686d70db61ef43cf86f10e2a1d4c39b815f068a39fc20b83170e0634bc34685c51cd51c0e18b86cb8b920ecc365451798ea137c63744179a8e137c69943459dc6343418b8d251a3e31b434682dd0699057e04380251dc63bdc02b815b0342096c022809303461b1404686d50f761d6c33986710bf60f9c300860f1a3e346c26f843b18a234620adc057004a19cc0ad81af035a145c12d815f068a1b3c73f83e71d860c5c3808251082d1c0663c842f18dd094602282508d9f06b40d78057010e00947718ef7008a32846368ecf0152048438143459dc6337c1f38ecc84b7096c144828b19fe0f9c685425b9dc6336466f83e70689057e28b815b035a06bc02b8087004a3b8c77b80450ce6023436b87bd0de21c547678e7f07ce02240af8161001e02a412d8ef918f1057e0ad851701121b643d786e70daa1eec38081af0a1619cc338815f062e1b3c64e40898db21ebc37381af004a3b8c66c808919313b3e6368cdf19fe02a47ca45178a2e316c7678417882e32ca767c05702fa024c0c08ecf085210bc7a28b129d9f0604769827918913b367ab842f19d9145e0ad81af004a3b8c62d851719eb0d1467a451782b606bc0d68c5b02ba05f402b8093010e00947718ef7008a19cc04686d50dae1b643dd87bd0f5e1af437887150ea61b9c65f8e691cfe3b346598517194a0ecc2e483eb04b20ff4035826900fe308a766c15d02fa06b40d78057012601140c08cb90242395476685c50242021c0128ee31dee011412d800500a13b3616c8d0b1a66171c7b54e6982fa1c1a65fc087004a3b8c77b8045011a1b643d786e71932319c0908fb11ca9316e0be8057012600941f38707994206047c38c3482b7015c0498087004a3b8c77b80450ce219d468686c50e0e06c44db86b50516023436c87af0dce056c63a8cbf1959056e0ad80251dc6015c68680870e0e06c44db86b50516024c3628ef70ce6137c7348e7f194a316c6374e6980ae021c0128ee31dee32846368c5b82423b920adc087004a3b8c77b809300ae1b140228d0d0e0e06c44db86b50516023436b87bd0e2a19cc0be815d02b6316c68f415b82fa021c0128ee31dee024c02b86c5008a343438381b1136e1ad4145808d0db21ebc373867309be056c73f8ca503022c4e7c38c3882b7137c0ad815d0cf219c433b8675194231b468c892903023d142868519086e157c58949b78126009402b86c5008a0f9c68b8ca118da34843af8121047e3b82383c0250126015c3628ee31a1a021c77b80450356344418b8289011a39a436b87bd0de21c540b08003001e09541348087004a3b8c77b8045011a1b543dd86bd01261c1c15446c58ce639cc4db8d1f1f8a1b12739c6710bf60f9c3078d1f084e346a734c17d004a3b8c02b8d0d035634441448317010e3bdc0228673011a1b5436b87bb0f7a1d6c38a8d171cd2347c6a38c5b995a39fc0bf81811a5e316c62185c91da209a412c4e699a2219cc26f8d3306b6328473f87d29a6719cc7664d1780ae024c01286710bf60f9c300860f1a3e32841f08d1a9a2319cc67f8d071cfe137c6804d0d9eae137c6744cf98b92340267accd90516342a367c54d02421b3c4944cbf82421f3e3e78e5499733e1c60d4cab87f61062649c8d9083931a61208c5f85e23b2a628c3fd07ed312e01e8078960b3264374c1811f0e30aa02bc0570dd2024a494c045024203ea46cc36d07f51ba601283a70c6a18b40e782410dd11c1e11580528dd3167411146e184820aa2360c6370a1618b41d384ad0ce619c433a8b0f160e137c2488c6e8d67009477180870d631b847878c9287df17241f74089810e00947718c7f008a06b463381211caa0cec044434b8ce619c434684df11b10d161448fac84a304840444057874e024c02686730ce217ec30780570856109469483fb06da0f5a02bc0930ce217ec30786010bfe160c01280871dc63bdc022867300ae0d146758d3d0512023412886d908761ebc1fe874b07ee0eb41b48d32868b015c04986710bf6183c30085ff0b06021c0128ee31dee011433982510d621acc1a283b1075a12441b1836907f631bc0cf8ca4868b3bdc33986710cea1d2c3a687af0f3e1b64374808d0512326463f8ce5033e10ec63383fd015212441fb810119c60d2c1a284df161d1ace02280251dc6021c77b86710bfe160c02b8251012617ec30786010d82068c67486b31a751b063588045004a3b8c0438ef70ce217fc2c1805704a2024c2fd860f0c02326465486b3851210f4046853b0dbe1d4436046b1808a009477180871dee19c42ff858300ae09442fd86010ce61ac4359843d0a761b043a5874d0f5e1e7c36c86e9011a0a2463f8ce9035a14e46338489024202a407d46c1808a19cc33883b1075a12241b485390e0d1ace35880570126) (ReplayFast.packedGroup 6 0x3dea1a5c18106951b06339842708461e9a35cc045011a1b543dd86bd00a6001438c46b3986209c466c45f1811a3c1c07d45eb8ce60fea2abc6010ce219d459485eb0cea3ca4590452185c2143e2e48aac882733b41388c48868b1bc438a875306890fb62218618867b018c19e43b3807602021a2c3170512018c365434185c2179a012c341004a337a1a0c3a708560094671433d81520b847a4425b8b0a2c7a12ac58b163d057e35a8d0a82b7009c038408986b233ca043cd370c6a18b433886750b4e3cf4591405785b6331a028c35d1949009631a862d0ce23b8c7b040078ce2021c0038099011e026c0128c81183e322c76e8f7b0d650096003809b011e026401286730cea01440d081a300ae3d14044815b04aa057c6838d2f1a8e0c5c4a4415f84aa0224003808f0136015c7a28051034219cc338867504b62c2c587815f0d1a33e20afc671011219d4339825b161e009400380990136015c0ad8051033e31e469f815f160612342898d430aae2c220afc02500a2067c00380990136015c0ad8d3f1a4a068c0af425b84aa009400380990136015c0ad8089011e3d1402881a30342067c339862d0c6e0c5c6358d0b1a02172412d84a71e82341212dc0510342001c04d805704aa0c5c68183c519fd095601280070132026c02b815b011201440d181a1033e3b8c339867119b2337c6338ce919da33943468255170a12341a24255804a001c04d80571dc601440d1819f19ca337c0afc62d0c6e0f14253415b8ce217ec1f38cf10c1e346a044c007011e026c02b8f4500a2068c0d0819f01320094771862d0ce219d431b8d111a1a056c18b8089082e057c697868d04aa129c695848d160d095602b8007011e026c7a2815f1a520f1468c415f80ae01440d18025000e0264047809b0112105c7718d0d034234440cf86390c5a17247b640898ce217ec1f380931a35015e02881a30342067c003809b011e009477186730c5a19c433a8637074e12b402b808902be094418b8b0b16062c3c13685c90d1a095412d8c7484db351c2488c7884a318dc31683a7095a19cc6838c6b1a16340c61884911dba33e45c0415f8c6e18b41d384ad0ce619c466c8c6719d233b4248868d1709022602b863700a2068c316819f074e12b40d080070136023c04c80251dc602240ad815f062e096c12a84df04a233da12dc25b04da310c76e8d3a84db19c433a826c84b7312476e8d3e84ab34dc697868d0d8109460128007011e01440d184df188605961208f8a82bf341c6818c3109be0cf20adc51718363b74638408999d230ac67284df1dba338a02bc63700a2068c316819f074e12b40d08007013602640128ee30ce619c433a85fb0fb2015c044815f0c1e3e5c0ad8cf682bf19cc33a8d031a760c5c0adc4911605022600380990ce217ec02881a3011e0224049c60f185a33dc76e8aa28113014400381a3074e026c047804d0ce634ec61e84df1a520fdc20983d680af335c3078ce480a3001c04d808f012e0094771804d0ce632646118ca91dba32940288cb30b9202246508057067206ac2878c6309be049c43183c502a902260038097011e308c04d8ca91dba32940128ee31932014465985c90ce618b431b83a700ae0ce40d581af0a1e318c25684df1df9015e0038097011e308c04d8ca91dba00947718c9900a232cc04c8c9b0c7218b43e98cad035a31a2028c007012e19c456585fa800f0094043867300ae001c6438e7f07ce1aca003c0570126021c0128ee31dee01140ad8007033e06840d1825b0d8a023436b87bd0de21c543a9808907ce19cc0448e7f02be01441d980a902ce0c5c68085c907de0fb400985df04ad014663c80511a15057e339867119b23d5c6748ced0d1a170c5de408998da337c67f805181520c5c0b3400782b6015c04380251dc63bdc02286730ce219d402881af035a096c0af80070d9e39fc04481650de21ef436b808d0e023b0c18b8b0f161609442f88cb282cb058c0b280a9062e31aa044c02500ae06bc12d80871dc63bdc0228ecd01120232003c15f00a206b40d7815b00ae021c0128ee31dee011433986710cea0d0400382551cfe1c0476180a9062e2c3c58581670be21bcc65987af02421b9c7888e5484ab349465086b9085206047a240078682057c012805700a206bc12d81ad02b6024c0438ee31dee0114339808d0daa1b5c3dd87bd0d7a1bc438a875304aa39a473f83b30152059c18b8c9d1a02048400383ee876731ac63783b307dd0d060af802500ae01440d7825b035a3b8c7668cbe82bf009402883e718b61b3a028c15b00ae021c0128ee31dee0114338867502be014412d81ab0d6a0a2c64c8c671e3204841a081630de61ebc37387ce86830094771805102be015c12d86b505163264049817d0dd101460af80250126015c362815b010e3b8c77b80450ce6023436b87bd0de21d4c1a081ab0d6a01440b18011015231b46338e7f07de31ba028c6730dbe39fc0498521010e00947718ef7008a023436b87bd0ea61b543dd86bd02b61c0c6318ca5024e01441f747038ce639fc0be8087004a3b8c77b8045011a1b5c3de87530daa1eec35e815b0126060465c812100a20fbc5894051808a001e00380508dbf05f402b8707012514860be80251dc62c121a0c6db0f3e1dec36b87bd0ea61c543788ef70ce60d040b281630022)))) (q (q (q (ReplayFast.packedGroup 6 0x1b1468184230ce217ec3008087074e018c07b819f035a153464e8b1f1a22099465d80490dbd015e31c862d02c20d2c663805705ee31bc17087cf1a6e18d431686710cea0c5c5588aad0bda167c555405782c20d2c69b867b0cf2067c0d68f8f194a34bc3468413062e338c1388c39032e060402b88bc882719c433a805715610d2e13284130c7218b41a582f702c21c3c0438521078e105a2e1c5c91ed5105e29081a30c6a18b433b86750b86184c2cf8417062e2ecc33c8cd518f20b84359441799da32dc365858719d5104e31c862d06960bdc0b08087074e105c125827108260f1c00386730ce22ff45fb8c131202303c1708ad688270e9c31a862d0b3e104a20bc5e3062e1ba420b45e399da32dc63382e117810d2e0b08087033e06b42f183c70695105e3398675155a2a942e484168697001c33d8679182624046078bfb0e022ffc138819706962fd22f1c1ad033e05843878087074e19ec33c8f8f0bc609c420e8197160e1b722f1c0630cea178c18b86051a8e32b469d842f0b920d1404f87bd0dae1f5c046460589be1c045944161810e018c31c862d0ce21b142ff85fb0b0618043028cc700920a3438182f718de02a417087cf062e073445a82191a5e1c440d1877d194a1bac37b80f9036a058245ac2e101520a3402486730ce219d418b81cd154a2ac410c851917021c42381cd29074e067c0d68ca5164234bc360818e8c0b099430246dd852a09540ae88bc8c0b18e4316860505ee19c42ff85830d8a021c03180070cf21f6438181a30b861b2c18b86dd18ca2ff46648c95008e02a40188423013e023436b87bd0de205840be87a7988601ea36ec1a305b6073402486710bfe160c36286790ce619d412a8aad154a086420c83e50e221df436e808d07862c4a365c1a300c6001c33c86730ce219dc5ff8ce5193232dc63380310846027c02482e1067a1b2c244822b0a72017c26c85628b8719ec33c8675083a065c3d3831704aa22d41708cc9192a170c61348b58cea318c63885c318351e9e6728c99196e30ac633840303020b8445a47038c7218b430282f70d8a021c1d380070cf20a544808d0d18920c5c359cc4304a9181613281ad0d8a067c04383a700c61f647c785e315ba33340e68049035a067c33885ff0b061b144f58cad1a762c8c6a245e38cee19e42af86730ce219d46728c991a1a33a42a08acd17520d1c58445c38302100c45f426d8cee19e42af80070ce619d44808c0f18162fec2a08b0884ab19cc33a8aad154a0f8c54f40879ec6021c680815f04aa172412dc26519b1095612a8c6b0c7218b417b8cbb1ec6057c67f858b0c6a169c7a3425599763d8c0af8cff0b1618b431a85a70cf619e433980f7033e153464e84df0f4e172466c86b304e206040cb88d4810f18b47b186350b4e18e4338867504aa331c69b8f3d0c0a3d8c69b8f3d0c5a18d42d3867b0cf219cc338819f035a34bc3468087176e0c5c0ae8ce311d609c40cb42559ec618b431c85c305ee09b40d1870304ca18b431a85a70cea178c12a8cc3196e334418b85c904b51c0e31686350b4e19ec33c86730cea335463c8d2505c2352c2c48aab15a23e8c0ae8271032e22da136c6390c5a170c17b8f6304d9170e3168f630c6a169c31c81ad05de0a5426f8ccd05b6170a302c2f718de0b84555833f15d509561708255062e319a2f1c6751292143e18b850e8a43001c5ff83170a41104e33b86130cf2107459b84130bc6312417087031992181466845e38ce22ad479f85ed0bc62bd2209ccd505c219cc69f8413082e100c5594ab58ce62b4457383e3156909b61368c49052909b631686350b4e19cc1368cd51986333466884df0b0a2b42136c6370c5a12b433985c315a22b0c79c826d1a49170e26f8d471e72170a45ec6710cea22f419f88b2966f19e420e86730ce219d428b8c711836100c57c8b37068e2aca627cf2d00e12ee60038c05074e34445dc4b818efa1bac08046e998921ba43808b809893137c28b82e11999095633a82e118da31e44db82548a43001c33a8bfd17ee14846094c43878610625e0c6730ce233a46868ad78d1a2b5a4a4cced0c6a18b466f85a71292170e2e18ae697730f1c5d2cd07193a19e433986770abe340c2a08ba49653351c33c867716512ed622285629653157c5948d3e976717242ab8b2497030b6c66a4b298ce619d418b8701161215046594b23846a027c38c4b219a52027c6524b1f9a06027c64e4b13800e2fec04f8c0a961f137c39b4b0b827a017a3ecc7d905120a1c65d47d98fb23362583c2d9052a015c26f82db19992a8e0228aa301192c1621583e719fd2a8e02286d50db21eec3d786bd0dce013c55180f89607182421d49b7936e31e2565ccf319ae172467d4aa7888a1862551c22b05b20882117cc4f045e335a4dbc5c918cd2526676858b196d218e31c862d05e208a23ecc28d196d1f4e77386bc8f9f099467147a79976057c33986350c5a169c67f858b17651cde7c782948e0f19c433b8f5a8e0719cc3388bc1177217b45da47018ce619c433a83170d1a2c3a374c6730cea347c6748d471cfe0c5c4a48d2e8dbf142c129818e87df0da41f746cf8ce619c45c083b10bda2e12129c4370cf219dc0d985410abe094a1a4cc9d05123262129c6730ce219d45848ba9174a094c1a48cd88d973c1404646c58ce2) (ReplayFast.packedGroup 6 0x249a155c051000e0d64600408780ae3b8c028835919ad0146012805700a205940434259808e3952043cee3000e304c0d1841280a3009402b800700a20594604405180ae00940288165010d094616e8516844f00841d24165848a18e431680351d9639941784087862e059404340938f5e1d2c48583ac810f001c3628c0b0cf219cc33a8bf5083a100c57c81a31201014602b80251dc6001c5ff8035000e3b8c5ff824507ce337c31c862d0c6e399402f8c6702963ec467384a905e2123c7898ac8804b00941288f72804b09440288251010e024c1e3805704a2021c0128093044e090c04383170556189431a862d0c6e017c1e6837d0b3a160431c8637039e080c11782250046399c129c105017108be0e78200844f3b8c38e409380ae0944043824300ae094433b80871dc6009438e83170556024c33c86730c7218b4338805f04a608bc2b18539035a0ee4178822684a73b8c33b871d012619e4339862d0ce218dc02f822f0ac614e4254810d0bc6170c1af8cb2845f19cc3388f8281271c74302834b19ed009602b8251010e3b8c1178ef70ce20f9c12c85fb0bfe160c0498025062e0aac1218252855719e43398675006600c477d8037182e107c46188c507c622fa129c6730c5a19c431b805f07a2111429c8161821612a2012ccd71932009466f809d04a5024e33885fb0bfe3b8c0b08069006206c4155829509be0d2c04942ab843a042402f42598e0e094602b80070c6a18b412c8251180a09141a2825100ae096400383491809094612c8057000e18d43168251181209141558345878e167476442ab84a2001c604805704b20d22128c25904a2015c7718ef70ce618b4338863705560d241e3834507a211141ae43ef877212a21a4c6770c260d1612282ae85573b8c67a80070cea304c5ff8bfb085e172418b87d7068a1ef436b879b011a02445fa81ad055618042f98583039e218a155c0071dc62ffc18b85c90cea2c942ab82ab043a170a155c2790555096602b80070ce21b141f385fb0bfe18042c18259180a340464e8b051a062c7c67f804b06d20eb43a387bb0eb610f421d854307fe34141e78cfc84b3015c33882510bfe160c2fd860107ce1b147718ef70ce609646718d2916423464144804b084a023436a86d90f761ebc3ad874b087a17bc1d8425980ae19c412885ff0b0617ec30083e70d8a3b8c77b825b048a0aa41f7850f04b20d2465480951f16308a1a4c6c5013e02442904259862e0a2413483490c02023436a86d70f761ef43ad86f10e2a0964626800f000a059c1f18c4f0876148613c8c3c8a1f0f9c023804b035a31b21f7c3491dc632646728cdf013e012c1b483ad0e8e1eec3ad843d0876150c1ff8ce7079e33721f4c3e91952025461143e9813e024461e43498856108c68d425b800e2ffc5898c0b180e0a24211825380960da4792425180ae3b8c77b80070ce618b431b825b180a340466c8c9d1a0e091421684df04a6057c67a85c90fb62e945dc843719fe0fbc3aa87530f5e1ef43a586d7011a024461882510062017c0a28d050946122c36742539a0e10b40038c05048a327477186c507ce340c58f8cff04a615040258369011a1b5c36d87bd0f3e1d4c3bd83e90a3a0ffc248848b19fa31ac6828037028a017a12dc25b04db0d6c652425b80ae3b8c12d8fc709be09b4380835b196509b61ad8c9884b7015c7718ef70ce619d4362825b07ce09b42878349048a0aa415782690c021534290809f193232b418b84df161a0c3c49d454d86b632a2290c08d0dae1ef438a86f10daa1eec3ad8fc709be14841f08c988a430c5c626800f02cd0d26144834919d2339426f82528a1f10ac739426d8cee19e42af86750096337c68f8d1b19420c5c2a087d484b7001c5ff831704d9015e12d805715a5096e02b825b1a02143c0d18cef1976341c29086390c5a0bbc26f8cbb000e301433983d11a0a34243368ad505be0bfc635814110c914861168d07050201240318d030a421b643d7870d033e31ac16f89df0421143e12d80571ee50d7629c81ad0951096e1ae81a304b509563388255067e2aea12dc0570112015c12d4413800e2ffc4808701181d0d7602b805100ae153420981ad0d9218e431682f70cea178c1ae8c95193232cc63182e10a1d178e5658f6a8a9b015c2f186390c6a18b43388677033e17fc2fd82f70a9a068c00389010529096e1ac825a80a3014467945e38ce217ec2ff80570c6a18b433b80870a9b18641e385a28a430284213808c882f1b6c046441380ae096c209873684b72c3c67b41618cf619e413e81970e3a0c5c0b0825b0827137c1a5c35d1959096e339867513720d741358c2282c319cc33a8c9b185a33dc0c084df1185021e0038c0106ba2fea02bc0571906021c13286b0810f099464486c51916108c33885ff0b0632447b18c7d000e2fe40438095013e307c20b8c7a810f0a340248235171d015e02b825b00ae05840af8cbb1a02021c31c86350c5a17241a582f718d6167c68485871e8d0d2e0cf81ad1771058613280571a021b1468184230ce217fc2c18d091976277c02480630fb205840d18b1f069505863ec805702c219c42ff85831a121b146818cbb1a02001c60280870362104c61884178062105c0e08e84882f00c436286790f4d104e21189df0092018c04a834b846a1c620b0c0571a02)) (q (ReplayFast.packedGroup 6 0x1f561cb84128fa7068c2ac47cf8d4e2ed23dfc45309011ef6269835c8f77199c08682f08f6f0cfc18d47af89f61e823d6c4d10f5701741ee47a98ade3a323d3c667021a1e9626884a68f47199c08684cb094d1e860b984868f3f0e5c746479b8d02184a3cbc03900f5139628884e48f273a9c3bb479181ca0d323c6c5710ade008a3c4c4bd08da11ac05d837f0f0f066c21081b3086e152a3bfc45508fd1df61978688831703140c5477b834e13aa3bcc3bf06b91dc639586f8831306e40c4476d889a139a3b4c0490e9e3c744f08f270016084a3b0c067085e14923abc01703f91d5627c84828ea70fdc1fd836d1cd91d2e1d687d300a51d1e0c2806c8e8b191c32182028e8300c403d456189b2156e2b0867f0ab508163208e77004615bc102459585c203e2038c1ff066a07fc10082bf05ad00be04a802f081601c22c7c58f0b2a190239fc5050d111ce61de83d68e6f0ddc1ba8640849b1d5c109421185c2093476f82108e6b0f440a847338466098a38ec027049d1c6626e81668e2b140c34446118c221a22388c4c908a63aea387c2df04b11c362a181be8e1739dc100470389220402380c0d103be008a37fc36b07791bee2c4836507591bde1c98e8c8de3110430c437186e20dbc32046ef809e224c12c46e98d4a396a373c6a50cbe14ac2764147828e3c5a17ac12104b10bb6176863305e9082e21a820a8dbf018462746dd80921c6236dc4af1eed1ab602586ac8db30374733415f8092057a36bc06518990f8621383e0867b0a3419e40c9814e032236ac0611f11056e030815a8d9f0a1c3854053808a014a027c045009d0156022805484230124108407180c201c212bc06504ad058e031816282cf018c0b343af80960eba1d6c04b075901b6030806c87d7019c1f543ab80960eaa1d8c04b0761085602482148433012410c42138092084a10bc049042d0406023810081f7011c07d40fd808e03f207fc04701fd01be030806e8d971edc3d446c98f6e1db2362c7bf0df51b063d787908a4b1eec29240158f760052359c7410e7d1ac63a087328d5f1e243c346ab8f121de2350c7890ed11a7e3c486fe8d3b1e943cb469b8f4a1e3234cc7390f45189639c877e8c431ce43b846058e721d822f7c77d0f41179e3be87928bc71e7c3bd45c38f7a1d122c0c7ad0c41155e3d58620802b1aac00a40f9808e03e22a6c03100bd14fe3388ebc8a430cb474f450f807e3a0a279c6710d4113c6338869e89df19c434d43258cea0c92276c6710d3113ae338869c8903191424044878ce613b2242c67309dd120e33984f088ff19cc27544138c8a121a1f2c64509050d76322847e869b191424242d78c8e0b5a1a5c3351ca50cae33a832a864f19d419343238cea0c8a1a4c67309e504661ef8118868b10943604007800e3d3a155c007181d0a560038c0c8507001c6044271800e301a136c007180109960038bfe84b7001c5fd4255800e2fda128c00717e9064e0038c108323064c3438190849b01241708e5482cb049c16f85e682bf0a3418b8ed7069a1c343d7873482330094338867506ae3d9c0124093806a3a12046c03316150226220841880a31eec3774025804a06740288f7300a20d641414057814a046407c4051804a05640038051011208ac1268245180a067402b408980a200940d286390c5a317a02bc0511dc6001c6048bff00ae17246094087803e0e9202bc0671dc619c41f386c51216096a028c025033a00940038051180a34041238007180a095464e8cbb02b225fc0d286390c5a0bdc33d86790ce619dc33a863700be015c1388267003a05ec0d4819b1a0e0524682855d094e0b7c724853f15b5015e0038c0504aa017c08b806702b225fc65d81a5012618e431682f712ee1f6466c85c902be1b146818b1f0846023436c87af0dce1c3416f805701f1014601281a50c7218b417b8051048e00940d286390c5a0bdc0288255010e1c3c0ac897700be045c128824b040e09c41348295055e0224220816481131804044826c84a300940d286390c5a0bdc043815912ee069415782650882094212ac03304a9099633b8613055d0946128826c84ab19ec33c86730cea3dfa128c295136e0f8c12a82e1196e172466a4087804a069431c862d05ee014412386c5004a069431c862d05ee05644bb8679010e092c138841d052a05963e783e30d5e0b7412a408980ce0222043c025034a18e431682f700a21b143ec808700ca05644bb80351d0a045c15782a91f161804134826d01130fa414a809307ca0f8c357808d01121b5400187bb189e1d6c21d8c3c8127011c0248c648113023436a86d90f761ebc3ad86e7087603e41708cc8810f06946718cb71932319c672806700920b84211809f011a1b643d786e70e1a015c07c81170232314a02bc0490ce2003c485821880a305644bb81a5000e2ff46048bf7051a0b840288c130b9209945ff405180ce012400386750d8a302c5898423011a1b643d7870d00a208640e581cd04ce2ffa028c671121500960128ad3004a322402b8ee30d620f9c64383690856320c63f8289000e2fe477b86c5191601440b28c7a80a3012c338809f011a024c36c402580ae001c0288c050486015c01286390c5a067c62f405180ae014412182aa80a3021c18b8051004a067c31c862d05e20a540d180890cea137c1288cf71ed2) (ReplayFast.packedGroup 6 0xd3c0fc8e9595120c045104df388820e4c1eb4d9d867229f44568a531532298c01181a103722ab428980751be6060c6ce4e85860e2dea741c30717dd17a674185cd15360c3c2f44e83952e07b46854e73860e2f8a735c30717cd39a617c8ae0958f0be45634e67861e248272ec1771dd10e861d084209cab0c1c5e84e53860e2f2a724c62f1d1938562e688ae9b6f173c6d8c30716d936ae1838b7897cb17345f24da18b9a2f8a6cdc151079e05326cccabd06022db26cac301113d364e0dd87e289e313c4275865d0bf135ae06281b91b71359e1e285a09aab00641334d53815a03ca6a8ca971a9f0c045114d4b944a0c0454d4843896e210a6a3c1b9030d35162e685cf1791350e2e685cf16d534fe2ea8b689a77293c2e78a529a6f097401148ed905a0c0440b48e191c217544764d33860e2392697c30711dd347e1838d1797de17545ef4d119512173c54b4d0d860228a2685c30f123d316e62d8a850b9a2a1a62dc5d50b9e2a521f5c42f07d50a6613f82988e0307bc380416584660592624c45b0f4d2c8e0248b229643109c5904211851a084236dc0f70db52ffe1888c5a970319146244aa788662e023a3c6a517fd1b5e016874687c31a9c553428985121b5a096c09f07c1032609680c88dab009c36a47bd89fa1ef2648c50719211de632f8778954b0cd455247a189f61e8202bc04700ad341e339867502f6007c1fd81a7004933e615e8cf889db1a8c2764d0586da0d32681c1731a03121c31f8e7c99ff0b0c1774cfd89920d7267dc4d1094933e6196832299ef007400b8202844b073c1124cf582421692449c893049d33ce31f82f299e30af4196832499df0904765474b86ca0eba356c74b0d5933b629880f499d700fc0794ce986220c1c40c4cbf997e33a42eb85d5167d33a665f8bdd0bb62d1a65fc5cd0ba2173c5a04c01980237da5e0ccbf178237c2673cc7b1ab204746a94ce589fa12025f6c6570c9e194c5f64ce398f604ac66fc1331a9d3376332856d0b39336612382ae99af031455644a18cce12841794b7396e60e045a24cd58a8610f2668c64106e233362ba80229993075c1304cc79aa6049c6d64cc3896a12e425d8b64863b1d943c1854a84e70c741394cbf830a05fc6ca4cbb8d461a2265cc49101f532de746863b069932ce28e86258c4a1bb2656c28f0dbd1aee35d866e85070a1c798411982320a0a654c17305860c9264ec7b30eca11c264dc74d1e3a39e4793800901f5326631d862f095131e63238c788ec31d8435e45a5851a0d022d0c5a50c5e168264ac64b0d1d324603b84208e97004c002874a991706cc0a64c8987fa0e922e1c3830b861afa641c44b08d532060958d5498ff048c6a74c7d9aaa04746a84c7b826a04c40938daa8203086476f81008d671acc3e64acb866e2b2a63cc3351cb931ae13782a898d315b42d146ad8d5a084a633c26704c20b0c632c32f0649317e07880eb0a0a0d72602c01b004239341f247598fda0c1c3f1471b86da0fca367c1d904410fae1f585f30bde1d6234cc3311cb9162e26f8166854702a4080429f88ba0a6e1bd86408533012c2c580670b92073414c86dd04261b3c389829f0d3217ca14cc29904ae1c6c79986991f360a8c2f9429985360a6460285f298b70c3418289228ef314ac35284c70ab2114c3bc84a298ab070c61c4c5382b20c62628cc5118a61f9c06188ca98a702fc062884898a3209445480c1149d313e15b815d1d2913b62fb865d09d93136326866e9893114c621c6670c8130f61de83d8987314042af4c318c9619ba616c56d1d1930ae33384a28aab19fc736855506b9309e28884e0983f0cdc03b827c982f0e241cd8022810f005c0434c13807a0202126c24d00a52fde0608bf68a7f197429f45578aae1a842354c1180ba054a607c5070839303626b8480981701740aa4c098cc60fba603c4fd098e1efa602c5ef1d812fde22584b508d92fd65fa8bf6980336f40c18da097eb2fd46db81831b312fde5fb8dee97ff14ac2ae4bfd8a22138a5fdc45b0905056e013824f1f0a056a5fcc6cb0f8d2fde6d881851b252fd60bf81811afd2f060c18d9a9773197c2754bb783ae088a5dac89301f12ece0e7824104452ea672584b70a1a2e963ba8b8f8f06151a5c0c58b07612cde05485f096530fd41fd8b2589f203d2591c28d1e4d04a609480fe964314f42914b1f8ca21a42589c26f161f074412f4b0b803e2b5c72680ec960f2c1c6b582331c292c2601a805e960f08ec11682391acd1f063e087b0960b0ed401147a188b61e8257ccd89025235ca57acf0909c501be201806e95d716641144ae7814a02a46ba45f1808e17c256ec04300452b5e2b98ad38cca1902568c4330b0a0eb2566c2bb066a0b5a190c32104bd2b2e283807703352b0e22584b108d92ab62258aac9577144c55ac51b1567151c558c6af0f952ab6258851b08da1d9c3e34aab86863a8a552c0d905ad2a7e27e868893d713f41ae40f588b6121a077c0f5002e03ba4efc3390a3526e6746837f08d526de31d8e8c92ff115475d497788aa0d724a4c6a7127711143e987ce924f14442a3490b89ee115424049018a26146c46ac35b0a8d23161c8834c918711541a6478780ee1e1a45fc2bd05ad22f608688b78cce12b245ac2bb0f75218e33382f08fb70e5c3ecc45307c91f5e0ab819f02a5))) (q (q (ReplayFast.packedGroup 6 0x324472686450cea1a242aa83df0e2211040b581970366347c56c85cf0b9a351476c8ba91729347e68f8eec9e3f39341ae848106da3c1e069802296ef0db423e802302de0662441c311110523160b6825d118a0e747898e4d0a060d7426b8f1f1a092316462825d02da3c4c7268f2516ee316a462c25d02da23142698f30918b3cbc38888c504ba05b47898e4d0a06191433a832f0d120f7c79b86a909ae3c1c79c82cb18ca0c1c7904f3994fa22b441481b71dd93cde12e816d1e633c4c7268eba9e5f09740b68f131c9a3c92796c31110e9341601180eb1a093ca618288789e4b05b4792461b8c361a4a792c5030722110421080751e473c1c78fc01f07f51fae0dc87ea9d1f151c747866e918b09740b68f131c9a05b478988c49e2b0c1c5ef4f1380360fea3c8c503073e1e426aac19d0ab9231628188c482db1154281848702da140c22a848702ee3554462cf07015a2312783c50307223aec1a684d701d53bfe181899c91c30c3c48940f191c203c43ca4efd8606267a125c01b040503c612588e101e13b662e78bae9d3f0c144434e9787263242078c507066e01dc07841c7838e3a1618288809d0711740114c27821a33ea34ec307089a0f7c5e88bf10a22309c3bb86ab0eea1d9c3e5878315562bbc34e854708da06cc05d8aca8d3b12bc25f84b111021a745cf40f187f6007c00d816b01e1392e1808a1a9c2b0c0450e40f1833203c40cb4dcf88863bfa6cec67500ee0cdc28383fb06da3244306868902d618ac6ce819697e72e845ddce8d06f60fea3c3ca710f0e294a5d0c38d07f51e2622685071e0e1ddc3ba87670f061e223c9c1c7062220a23c3ca9715320cdc2838a7d1dfa12f4783879306fe1dd405d87830f0d092e470824b0f2929ce1fd8a6586f60db474647998cca0bba3cac2670bd300841fd424b9db217a41258e85060e17345bc431d88be008a125c5e91db2238478a831d060e092a34ec10d0949172e2d78c4c849717ec12585cb0b9a1a72365c6630b391a760f68ee88b9739fc1ef8bef17e62efc2e58beb05f2337457945cb8ca217b42e586cb0d3a0ce474f46cb889a159c32885cb0f2a1e6436586ab05663c4c3b645e99db217a478a46e9872630b2301c1a505e113c61a18a22863b13c418e8603060e17345bd460389e20c1c30146958c3e11b2301c31d0c0617344794603863a13c42e680c50cea0cbc32186e907be2f4c5df86950c06197c5d08e4b1d2e2b0a301c60309e51a561a882f915e5180e2fc83fb06da30b2278c31d09e238541ef8675065e190c37486030cbe198451281b90b9a29cc5d48a648c07180c27983510d2928961808a1e8d2b0c042e68a248c07190c33a85f907f615b42e683790c820b0c1808a2489e3173454d431d8cea0cbc32186e91e3e36ac33a832f0c861ba478f8d2f0cea0cbc32186e91e3e0c1c33a832f0c861ba478f80c51d062f445dd84f11e423c8c319865f0d2a31940fc8b9f1aa6143418e86031b9d3c8e27986430cea17e41fd856d06f219041618e5289e313c4790c3511ca53c7e321867507be29f454b88ad03723bb432f83fb053e3c6e1618d4e9e2b3b6478a4e839d062a5278cc43f0ab11e4e783844d097a1e4a78acc5b16ee347a789c15918c906360dc818c9e230d3c1784f0f834206ac0a64165851a0592785c30313153c1e2268c269e0b008c1658f0388be190277fc6a70c253bf65388a7d152e2a6422684bd184e3a5c2354efb81560bca48cc919061e29fa77cc45f022222da77bc30717753686220842091af19d41a98da091a7235c46948b9917223ba76dcedb1d2b173c74a4edb94e222b453e8a231db62a6246bc0c5031a1bf43b38ac3060e0be456448d391ae23bc5d488d29ddb29c453e8a971752298a774c303060e2662773c30f12353b9618788889db309bc76c4ee18bfe184a76cc8e104ea3b6276ec7730f013b661fd836d08823b6276dc51103720d0c7044ed9884219fc30c4ed7861e2462699ced7031634ca76bc6f90ee61db41838bb09da71a9c2af4da18d4613ac311868891c313e46d088e09cbb173c58d4da180ee36840b683371cb93b0e6858a969cbb06640cb848701623554078c1c101e1368603b833709f205cc0cb84870c7e36760d08c648b97159c2f685ca9b330cfc58d4d43986219bc3278a68956b144c258833f03722ad269fc3071635238672e88e11dd12f9635087b918610c7625880c503720c745614ac781ee1252470c4f9090e118c31f862901ea19cc197825d18ca1a246ce88e10d4e0fc4563802303f22dde1838ad98b9e3682563c02303f2347a470c25d1b320fc44708ac71d82350a563cb77004607e469f48e19b323b0c19c83f111c23b042e78d45158e2b6406285cd11c52b665568be4958f173c2e68b9491c3008c0fc88e1069e0be456c48e186722384062834f158e2ab417c8af09d870d441f88ec31d82173c767c3071d9b0be45714ec3860e394e17c8aee9b331a8c1f88339004607e41a78abf0b9e366466bce6b1ca60c1c4728cd7172d2afe7618b7906022afa761cebd1caa0c1c76148b9860222e2761c8ef19ae2e7a75ec30717e1367627c848704ba118c6ce83f11d793b060fc80229d7b008c0fc8c5a9d4f146c5314e9f8f921a426cec67309f2121c314832f0d1218fc632825d08c603d41f886a70d4636741f885cf0046) (ReplayFast.packedGroup 6 0x191433a8ba1031a13f43538f990ab213545f983f90042007c00d83791d8634120c6cba1031a17a41fc8a651e7d06362f48ba1031a03c45dd8d10831b2e842f4818d14e61a8c76d85cf1d9906360788ba119a206343348ba10bd2173c33a80f1177601dc78983310a0619141ef8bb117ce2f2c28885550c2232445bb82c91cee3a2c191864902b20ce43498f0909c919a62f48ba10cd11c8e7b683228cd329cc7bd44e18cca0dee2ba8640831b173c5d085e901e236842aa8cd1065e234c766832f0a0623641a688d301760d743228611084201a4789867507be235c1fd801f06f603ac26586690c820acc45c82d10e461ca472787730d3e06347748cd709c2113c5cd418d91ea06345ea4ee98a3214445c64da18bd22e845398f788bd32e842f483f6904f0c4441345e9974217a40788ba10a063ba47898f1500ee2ddc6d04f1581e22e847898e4d1e45245618789149def098473e4ee9860e2e847c84ec386621a226d8c05d07ad2fce28186450d4e2fca5ddc39d17752dde1988b771e3d2fce3be8bf299a3115c1fd4bf38a063e647d04ba181e2115427b8177090d0c9e17c89b4840b198c32041c78cca3342078c0f1038e2de40e380f1060e294a0e3c205038e2fcc19348d78ada2e84746432794ca0fe20e3c5cf01e236c407881c717e63cc20e3cf6101e3081453980f10d463b6c1938f97038e354478a8f8301e20c9c3518edb1e791e4e2258b828d3b1a8c3094327864e0814539432781e21a8c76d8f97038e3d8c2e78f58838f0cbc19388d681e33e4c078869d040a3e643538793152e23bc0e38c388f2708147cc86a7060e22b43c98c388d3b03c4102869d14e63dc2697c307141d1e1e7748ec28d3b08141fb820507be03c47c98d2f0f0e39fc34e8ef69a5f34bc4564fa397be36761838a848d3319d434c43278a0e0c9a078cd9d01e208147cb84ff08863e8676983fb0ea6006c0e180789e9f0c444174f0b854e0f826cec0f10d4e08141fb8443064e367430940f1840a29cc07848d58f0623547594cd78bda19443474bf3840a2fca3c4c21d1e9d03c60788f63060e3dea078c78919ae0c1c19380f1183e0a9c2e78f0a9daf0c0c4bc4d0380ba0f6a3c4cfa11a061e242e78a888f130cbc10283df064e03c403b8c1f054e3e8c3c48ed69f470c3c48b4fa19f42335c19380f1060e307c1538efc9f43173c5454f9d861e24927c9c20514e63e4a75ecebd15313e6622183f69f273e4c7cc8f719f0a3dc27cdc5dd13513e66102817d064e0fda7c9c20514e63e4c0be8f97064e3dea7c9c3071f253e5e10283f69edf13fc7b74f958c6618f42ce4f9382fa08141fb83271f2329cc7b14f8f8922362a7bbc4450ac13c96289868e9ddb0c1c45d4ba98b9e2762102cba91e4a3ddc27c8eed09f219d41024f8d8c7a3a227c4c66505e508161c984411d1a18f4321839308423a3431d862f007608127bbcba91ee63ddc7c2c30717be3e0e2ee8a0e8d2b1a541684f7f8cce04342534f7797523ddc7bd4f598ba63d627bdc5cf1ef3174c5004f7797523dd61838f739ec63dc64d485dd15093dbe22185589edb332467f4f6b837206d44114f698bc23d9e22086129ec7173c2e989a69ec3173c5274f5f85f22b7a7acc2f913612cfe7a58b3e9e4b3c945d48f59167d0a6e1bc829a9eb33c947ac4f5b8ba2174c4e74f5997523d2a5c3c4b3097a2e1a7abc5d30ba2268a7aac4450c253d3e3328cfe967f2cfc2ee85db13952cfe4fe85df167d3d3650785df16913d2e2e885cf0ba6271a7a3c9a90bbe290a7a2c03b00f5392e74682029a67392c6998a569c970c1c7254f4385f22b6a7a0c5ab1899335e1838f3e923324641838cd69db33b645ef4f3f8ba2173c5a14f3d860e353a79cc2f915713cde2e8830114313cc62e88a3a9e5f0c0c4a94dab86da0fd2488c30f12212ea66d58ba91e4b29941fa4f21982e3a32776c46302f2121a76dc3510cc213aa754c2a70c3139562898ea89b5736ac5d48e550b9e0c1c76cc5db169139566d58ba91caa3c5274acbcb09622e5a72ac3070ba22d0a6d5cba91b5536de1c08c8289e313c454c4dab9a062a146a2c5db148534ee1b983f49a0717442e78a3e806f0f4c01b83da97530cbc27c80f11a060c9e1938ba914e534ce17c8ac099af0c0c4c14abf85f222ea45cc2f915a9105649182fd144d0c9e0788ba9065e0c9c20a827d054e22e40d383fb1d16092a45cc32305923c4c101432781e20cbc45c8443064e3b4a45cc8b91a8a34ea45cc0f1065e2ea41fd836d19ae1084034837911ae39fc1ef8dab157e22e2193c19d03420c9a66bc01b00420cbc208861104fa0a9c3a24abf957e0ce40d381ab1cfa18cc25685cf19ad2afe197832702b2173c69948b981e20cbc4698ba91171234e161834f064522e61fd8379065e235c73f88b90672069c0d58e7d0c6612b455f48b9865e0fec1b683791cfe0f7c19183270c5618cc0d28611095a108472a806911a606e445c4dab975203c46d5834f1d2a35426d5c32f11ae0c8c19382c3033a3b6a6a2cdb71b55347e18188909a03069c1914611865e19d43084ba981e20cbc27c81771a011846208861104f91df633a877c972b19c432f8640918b06e40da886882db05b43ca855582da3c4c281832f04ba231403b8f1f16ee0fec1bd8e8d02da23142818f13065e097403b8f1f16ee)) (q (ReplayFast.packedGroup 6 0x3f6605986409faf034416b4fd58cce3c0a47bc30711ed3f4e06880229f9b0afc16080228f870b147e6403d807a1f0a7e8c1ad02a93f3e082814e9f9b0b1c0114915860e24527d3cfa705e53de62898b82921f0c1c187890e9dfb3de41838efc9f97199c22f82c70c813f26084814e981f01dc6074f4f85f22aba79bc10d05d93c4e31f82ee9d3f3a7c702c3071e9d21861ac835b1c09215619d883c90a7214c430851910a9217e433850d10bd20ce79b8bff1e251fbe5ff830f0fdd0bfe41982fd05fe200a419c833061a24da7e3c31106020c3c3f84fc392c20c0c52b4fa186860cfc5574d63822622da583cb07047e08ec11a8d629f3b02bc05886408d33192c34c4f799f3a2a725d0c507083d274e0d682ec934b118c24349238c9a2e7220ac3a11742105242cca9b0542248a157c1ed055d0e8618383a0909f0c1c4d2484d909a12cc2608858901b12ec427480b901612cc260880c9017274c25d880a909b2d5425d884c995725fc65544b593ba27a425a88149edb16ac2da8a8e995714041c8843f1d76115c65548ed862223b27b1c65117353cde5ff882c9d3f3a7c54e43e387c62cca745c3071e6d268e18389a290130c444044bad8b9e3cf24d7c301135d2bd6332859e957b13643e748f580ba13641ee468f8ca61dbc34746998ca6195456443838ca614642278af50d1d0bee226844f16b10b2e1c182cb05f63e845e542fb85960e0c55e8bdf1b3a3a2c1658383157a2f7c34c8be116d20cc417d8bad0eee367217dc2fb05863db217dc2cb07062af45ef869917c22da41988adf11ea2eb43bb82fa91eb23d431f8f6c85f70bec5424ea583a23a9255ecf7907060b2c7e18abc9cab0c1c5454abd957a3de41c182cb0ba60c4440783071d623d8a43dc31110f52af67bc838305963eac72a82cb07063de47d582cb07063de434c83311eda0c0455e4fc5970e2b3e25b8b52957b2af4567877715c93f0e16182bd1f553de61c182cb1ef10e0e1c183071f193c6e1f88022981b036c60643838b9e0e0c15e8f1b152d3f06182886e9f7b198c7dac641199b15cc6664089872202221c1cfb5060e0e0a441c4e100450e0e44185cf14fa3ed418883829d9b13043fc476f8ede1252441cecd11053eee7508a529107220c7cdc5cf1f35201e18888069d9b0c1c7da49ef97ba3b32441ce551f6a220c4f78ba89f7313243df4ebd83be07bc01149ef9eda0cc43bb85cf0bba27ba686c665043a15cc1db85a2925b0c0449648839f6a1a6444185cf1d792bc61838d0c91072bc475885cf11052bc62e7830115e13ede1838a589f6b0b2c7d9cf8d1f2d3ec654e82f915ed3ebe3338eb69f5b117456b4fa19f423ea61838a789f430af41658aa50e470c4443446999f421a647d482cb06621c8c18089b09f533e8434c8fa89f570c041838a209f530b2c19885d306021c8c56f4fa5860e293a7d0c69905963e5e50085d317bd3d0e7a18a7e9c2b0c1c70a4f93835e13b279ccf39148d3e4645c8a749f1b17742e78a0e9f0b16ac2dc897c9a5f0c1c52646998d3217742e78d2f13513e0e2fb8f66975317745d44f7d898212cc42a46998c8e0b2c7be86a30d322cfa7bec2cb02d93dee329844f0a322bd43494e55866239527b8c50b15672acc349416d82da17342e985cf13fd1ace359836090a7144428988528e1317b438448f582e60cc447a87ae9d170cc47454f6d866205cc7444f618722299214dc29b07f53d6e01084649eb3186404983d69eaf1cdc1de4f4d9d1a010c0fe4f4788ba3982798c45d17290e0e552886c85970b2c1c1490d8ba22d32165c33103f624341658e8d02de3df2791c45d0c811dde288844d057a12f459787770f8e2ce47598159067233c2597c767165e11b278fc1a71cf93c263b984e2965f02ec16b49fd8dd215523a1c39308310e0e784838319750b2e74489fd05920b2c60b43839e120c1c5394015802a1d0c1c149d98cca0ee42d149c39386177c2e889d893872cbc2e989c299773d5c7a34bfd889a138a569c6430ada2b4a59cc44d17f9271659c85d10ba6271259ccb390bbe27da486c5710ade32ea1d0c301061e2432039c50700e60e82784c3931e113c565d3844d16c9338e0ab88ed19c6339a789c303100523b65ee88ec9e130cc40b589fc9d9b20b417f8a269d8717ec2ce4e8b857a395607382d694b7296c53b850d14d1296e289851114b5394e18888229b43368441184bb14b9368626184b7103d3446198832503420652682c5bb0b662a3a67ecbf3064933462298b9499770cc45f9802302de3bda5f9c2c90596008a391c2c306a219843914bdd860e0be4182883297770c1c5d0c2f9060624da5bbc3fb083d2d2e3218cba93a32d2c2e885d313a12d2e50885df16952d1e2298cfc8aab15542e885d30b9a27320c6c18d0ba617345094a739eb63d32532c50501b6283626b841293fb3e3474649df860e3d0a4e5c397185923d60d78e9291af39dc0fe48d3873a30b2394c2c306a20c92334c4b11ca9192621085e99e560f5a2aac5550bae17644e54555968e177c506418d97de1764507416d82da17642ea89fc82db2f742ee8a0c81e32e841fb818d01e217a40b68a97150a17744d4832f0aa905b60c680f10c920cbc183816d11a6394a324c5e9031a3e12308ce4f13bd15562aa88d31a9d17a65d08a7289cb144c5c8418d81e2) (q (ReplayFast.packedGroup 6 0x8dc35c40558d860152848c19d0299422e311862b0c8e422a691cb9b0b7225aa660ccc10b0e16246914cc199a616146604cf7854e191c3218cf6a11f068417846d38da610ea846c02100361d12845c2f3082942265c180f09a03191c5ff45f182ee33c2008c5f1193600441d543299a020ca2843c1c50ab531fe0e2855c911731fc0dd81b5111531fe3fc81b90fc131f6227849298f731ec63f8c7ca10b06e475a50798ada17dc32e90790b3908162298204a1070efc7464bc1889612cc2364991978226423e7c4d30f9d42061cb89b70f7941fe1cb8b46a0fb017c1ee507b8d463d9a83cc6a3185a0efc3094f558d4e3d5283bc6a70bee3d5283ac21d0491131e22984c7095106fe0c081bea0e708742d1863d05dd3aa63408ea8a0e311043438681072610847c386f0a0df033c08384cb02a50dee338865d06f51d562308754a0d341a452b5061a0c221e2836c311060e2092835c043040541a61c08a46a0cf029407e50658c8e1052831c6470fdd41862ea8884a0bf175454d505d854e1bc282dc30714b941660e2852d0ab9212e5af84c31095415e0d7886290d712f4260886aa0ab233c06188b09573176c55c50538216129a828c1c102ad24ee341867d1275413e260885690e3176c4a941618772058242fc3031511214e429885f10e1413633282f68e7f191419b873ea0973e7401147558eaa41260d4847ea08f140c1ce835c9fab3f5401150458cbe14dc275504388a6199c08684a88edf194c3b78692a083112c329851b0a2612c43b7503f89aa104a81ec68704f940ee018807c9fdf3fbc1b680248f47114c3d1450f980e13f4263804106b90c9601f850f01d605e41924f138a0a0d326fac2db1be9389632382d70cf619026fac28d042d35663188f1297d70d6c71245c38486073c173822080a700ac1b384070b86023c0294bd78a06104a4c8cd891b6606046dc45a9932216a22d8c185030637d22d4c5b1131626742d4899293232f5c4c889890b5e26124c8c5ab0b6a26425ebc5b30b7216ec5eb48d7806a235a2d8cbeb17c616c45ec4beb8b5a16dc5f5423d847a098a09cc123026a04e46ac4ce589a6339281cc2b7063131fe09781b318f631fa725c0351c9540de411881f0a2620ba386c09f0e19075e0eb8220a06b2f145b384bd17b11da61b983bc80271da41d6800d00261b722f9c5d90ba617ca08ac0ab022940ce1808307143140b60868154934740c43e18fae9013273c40489a2935f108c21d4809939e20244d749c99f9a008c06682d69013273c4e4902d1011272647d89cf13922022818c5730776168a4e4c5b3206227225f2c44b09662f942364ad785762b5c7f550318cca0aec2dc89c7185a0e247308105019a0bc40d08d9aa05f038426b83e4a05b273c15d81f1138e16ac4e48665043a3434179902b820a3af2814c0e71599202e31f8633094d12d640584b484a3191c12847c98a06108234dcb1f0d361f223ccc2bb0f31409e22f84a883130adc0c4833b0df21cac18c502580863fd274cce9909c53fee2eb894e960717342e889508da30284581417f808a1b420b1c2431d95029e01480a702fe025c0b18ffb049d10ae215836907551046208807b00360fca811c08f004e1bba629c2b718a511460528451092940861988324981b14146064f998eca320a3a9cf990ea5407e2cc8222a03b080c1008d2586663ab236dc1b30db52e8603b8ba08113140c0444b4b8ce22d2a36bc0910dad0a4e27d8292917f0cb445f497789ee25da3bcc4fd0ef11ad63398d250d6a39fc0124b0b80422c2a105c29104153c060238f009937011c64d4b3780c62cda80dc0351d552ac62a28ab10d253e4e7c9853ea0333a340f08c16a02b038480a501786661a2280ac4d519c9404e2ea8adea0231a9433886889d371134060846d1d363ad2807c1b90a8d2d2602e810d09a2054a486c90d17de175c5a4490d8b9a24323e0c7c118613a8e2888ea2a01b044464c500b82220bca7eac7c31fa9402633389eea00f04141795005821a3dfc31f8862a007090c1794e1f8c6218cc05c46f38de63c341514e078ade0e3c746486190c2387c1af8e06944b277c51249ef91da27ba800c1a100493ffe12082ec9ffb18f431782f09ff73bbc35f4f638c963d8a7fcc5970c813fde285855c90630cfc4184ff1834205327bcc6650b4505be5f9850502de008a347c44b0d1d3ba67748f79174d3f5e1fb80249e9b11741be4f238cce3c8a491c0cb04a520ce5f689228fdf20cc18387ee9e5f07ec7eb4f039e5e291a663c1fd15af073c7d7425185762b5a103c26d040e094230ec61d0d25310e3318f02970706a40d7832494530cfc18c49a5867628a2149c171134909ae22d8c42840f081c149826b04c9074e31e81d31e9904c66638131023a35623abc01d0ead0f8e5c183e3173d066e0cb819b1fe202b40d38041004a3fd61b680229fe7029407d4ff18042069c7f7c5eb00493fb631f82d69fcb190c7f28f478c863f547a34f6397da3d8a7ebc3351fad3fae1118fae9fd3124459b4fe7965a0cec57b4fe58576310a7f1c3f108312016187831110093446187830112711e4e27d846302e20fd424142fb85f61e4c5ad416f81a605bc6884fd79cc23f347eb4fe18cca1f0c32043eb8b920faa2f2c3430bc93f7e533830312dd238618388e09fbb0cfc5804fdb85e6) (ReplayFast.packedGroup 6 0x86476f82a2831f109c0c7471f86b635fa38ec35b1aed1b761b88adc8da316246c646c186be35f2310c1af1f1d17ce0e78243044516f63a68e7901fd13161ac8d7e87530ea46c4814b01250a961d48d890296363c15280931af90ea636885f30d820ea40cf8d730346362c29e85bd0dda19b4095862109891b0621286c107611b4621285f307561b062478609833e35ca2f9c74d1cf216f60d181a1033e362c6bf819d1ae62b9c16e8702881b068c6c5432182120bc218fc40d1b5509ce1e38d8284bf181c2c38231001606bc6c584350502012436e8ed5039607341348d7b04e60c8412f831f1ded09362c390930002002c12643419ae62be41a042a58476182414280a10da20a942c284250b7a1e742f945bd8c120a1405086d1054a161436085dd0b791b46212871f0e423c743028ad10da20d8c1b483fd07ea3612313c60119b1025604a85990c4e0d542ff471780b60f7236fcead007e03b236ac31110e5102e20583050622291a369c80f0bbe20fa366ce6b15151b1e2688c0a812b166404a87690d7f08a42ff4683867e2bf233ecae506762c7224dc343067e2aa224bc49b092e1902314c8550c45189e2cc8b888c4720c441a45a58b4a357c0938dd88b4b04ec64044ef9f423f9a144c2890e2e0a8a194c32f065110be405886287d71f0c431410b8216054a1bac667094d08a63519044812b16642ff86a3012a093c2cc83bd004208a437f83771d1a006c2ff866109d606b40d1837500ba05541e28619054e13bc20d8b3e86eb02542cc85ff077a0084114866109d6068c29781ad049e0dd400d801f0dfe0f9c21784ef0de201f40f483ea89df183c153807d00f213a6283841887d7186437883c5078e01f403d8c5f0e7e13a41f5886089d331ec2e8840a885f02542cc85ff077a0084114866109d6068c0d481ad049e1bfc1ba801b003e090412182f10c321bc415d83c518be064463d875917ea0d6c1ac840b1b2e380c2038e0088172104183881a87ff0ffc6e084071b0d0ffe20583ff1b090fae426888117a212fc5bc40958b32025435185fe812b166482285fe80db025420184230da601b2113d08f02a1056e0d784a680c30d94568402783660a9c013815b20c60534153906500c22ecc10f803f0e89056e1538061006a0d9a013c22700c2009c153815b20ca0b9c1ad8c02844f01840d982a707d6418c113815100660d9a1f5c1b3054e418c113815486cf190c32381cf0405093e80f859900420ef2030c061044f0a9c8318647021210520c2c4b11f85056e32381450fdd029e24780fe811f109466a4061854e422a017c3071235009e013809b054e09e4846802f0c0201848318117011e056c6198fbf0d8e181421d8427014d056e03082790c86191c15380430406073c612802720c6045c04d802f188a067c0d0823718321694617408f8c8619141fe808f00860e92047c3fd18660ffc1fa8c3680c3009c153908d0c8e00bc67b864504d20184047840b20c6045c36a817d19d6315c0c1819d1909023e04d8647044d018604d86430c8a191c02183a507fa089a013c2a704f24234321864504d234040138043074a0ff42208c3b011e056a013c279005e009c0308c3b0c1e311c21a80a783463102030c027010a0a9c0178d01211a09a40ad83fd07ea018430781a3014e34d421a8d2c814f10bc2038d1480c3343c2038d26804f0a9c13c908d005e009c61d8061186e11041fa40618c1e311c1378c290b92311c34186230cfa18a40ce81a10346307424384ef185e310434684df1779009e1538d0104d2023c0ad82a704f209bc0228027187630a4619860f00ca00ac0538c46804f0ff4153826f211a191c1fa8185080e343c66d860f1a2a2ffc145802700c2011444a4185804e01840228d2719c2183c69a80a78516418c08b8894809b00e4079402f854e00bc04b808f1f163082017c02f009a190c32282a704d2029c6878f8b0086340461d908d1912056a053c02f009a33dc3228647054e09a413c80a7193e30cc68086d502fa06146758c56814f0a9c84686830c861914323826900860e941fe841d014e3084113cbff02b5029e3218647054e010c10181cf0c8a42341d283fd19ee09a4680836719d6056c60a8029049e1b1c3028227183a0fec26e80a686cf1a0c342826902fa065c36a8c25044e1d7c7a88732844f180409681a91881014e02080f2805f09e413482a7009a014c015837f19ee1a0c34286450c8e1804210802f18763404846824f0d8e18140968c41044e30dc1f984dd09d230740cb80a719d63052113c3ff135d00be67b82a704d200ac32286471a02093c36a86bf02fa061479d8ceb005e3162029c02b0c8e329c7c58c21005e1b347a88bff049d013602282a7044e013464f8f8b04de00ac8468c970c1e32c41458c21193e183c658826908820fd4651842f080e1b7a026c60f0c4e188c15380530b3e16741e2804d0c8e073c6778745007e3f243f740539766183c153822704de3e2c846804504d2180422083f500a6344c6a48c451a62333c0158407085e32b2029c3671a2a334c6238d35046e014c20390950b56254a1b3c71d212a08dc65e8c25196a33141458367080e0faa38ec0451982161c1e28ccb184a32d466281370e3a0a2c3b050958c8e264c835c3071239089e3218647054e110483586430c8a00641135093851e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36246c18d810b121d2c245848f001e362a009cd8d000a35340418d77000635e41188281013a0f441e383cd1b12360c6c0858906ca004c04584310e26362c3a881ad075e123c6b940518b1209ca007c1ad1ae500166c680031af208dc00780971aee067c0ce81a11ae635d46bf82e10b7e09141088e79000a0152007c00f000635e411b80511b061624009828d1afe0214105809880a316fc0284085834206ac6bb81211ae501460288d8500ce003c0228d89010a3efc16f408580ce000c6bc86bd1ea23bcc5918d7f0356069c6b9870f1ae901160018d79046e05046c582630d7a3d447798b231afe06ac0d38d73091a0112028c0031af208dc0a0800f078a0efc09b8d8104c600ac35e805102020a1c0428d7a820304dc0018d7900923bc40318d75034a069c0804177846e0a3c12640859a7639fc20781d109ba099c130831502ee35d424381670c7e02a416d8c64801f000c6bc8237010a05046c584311b06003c35e8263078a04da0a0c0031af206b40d781a31ae605046bf4101868235fa045c08b000635e42c48431042e362c0d681af1ae6013e1708d7e801f23c40288ef30116000c6bc804f0b060a0c10982171af6072c00781011ae60b846bf81a1035e35dc6c58929091a0f146c44101834a06b46ba8d8b085a36141b9826707f60c5438c404f9de602140018d79020235fc0278d8b035a068c6b9814199ea35da080c1a10356069c0d78d771ae62b9c6c58929085a12243b48d84809f021404580031af2142c2168d8506e61da41e28341034a2ca2001c04f000635dc041819f08523532001c003081a04d4027c04f1de604046bf871d033e050412241299aee020c6a64101809e3bcc09480030356069c04c8d7315ce360c08080fb1b1e0a9457540998356069c0d78d7315ce32e46c5404f80061af404c804f1a9902666c68003013209046be4099813208f2094c003025235341208d7d1b1a026411f86bd047908fe09480031a9a09046be82d9047d09160cf819d1ae609646ba423f9de6131410ac1a10356069c6bb82f51ae504a6001804f810609146bb40038bce013c2798002809f058c0418d77039e181a001cd73042a35342df804f012e000c6c4823f0252082e73c86c304c5013e6bb81a11afe068c6c5819d1aea073c11182210b82160c16c8d8f04b210d414886eb05ba17bc04c820a8007353409080031b1e073c2e0404595ce03ea001cd4d0242025c1ac84f3008a00040018f01050a0a2c38f8d7d075235ea022c121042a13cc04b8045009e00245da40458b7e011410a809709e61bbc7788d750522069c6bf423f9b121234304423b82a22c2210ac23f02c608fc11d82151ae508ee562823f0be6087c07b8d8d04be08ec6be423f9b1a08fc6a645c18446407c6c1822105b2160c2fa8d8b0862179c6b984910b81179e0d5819f0bcd18266c585f5835e17d2303c25f0d8117d60d185e78e3e35da2e0c0ff0dda1d441b441379b122be409b819f1aed16fe09a8d77033e10a60938d7286b310cc21483591b05082e1058d7c86d312441d84101820206846bb8369024210361228d4c820335fc0808d4d024e35346bf82910e3e35dc0ce81a31aea362c21a824105ba02646be4369848a073c1b44245848a1b021b4c1af1b1610d40d38d7500c62b9c6a68097081a3fa41b48d8289e70b6476542f585ea35d216ec0a900c60b74780440d85160a441428d7b1afe35f41d4ccef069e2c4a1b4c063166e2a8c246802b1b120b7e1e08d8085b706ac6b942a585b6166415242db891200841de82a58c42360a144c5990779097e6b98083048a0b641118583006a017c08b81511b360f441e48d811b0e360c1b28425075a1d3473c825901fe35d424881a91b15086604f80a7011e18143764215810635dc173871e839b0b94320837101663934232414b86d20eb2041c0470486020a0a0c2dd1ae5020e6c68141029636240d08d7f0cda020c0cf8d7305ba24da041c2d90106360c6c68141029636240238035039e399480e8d730af20b6c37585e70bea0a220a0c0831b06011c6c6822b047635f401a81cf176633bc1d4901d1b0e0f3461640838106050402381a11b1a08ec6be8035176633bc2cd82f1076e1f0a0a0c22b02822c22041c19f081a020c02381cd039e407a0e6c047034204046bf4083808e06846bf80830203091408040839b1e06846bf868d0a1635cc0a58d89091a052c02381a1039e088c110859b09e610bc4b84047808e3624041815f8792360a041c6091af208641158d8d0b12011c6c483cf1b020d940d18d8b08620eb43a789e10e9a39e416f8215001e1c0a023c047043208ac6bc80831af60a1c0e6819f034606840ce8d731b1635fc6ba848d05c21c840af85830d1617fa023cd8d1af2363c2c3828f043208ac2df82a51b12091c6be866d0b821e3c4788df50426011c12f8d7e854b36341e883c91b0e0a946c145bf9b1a086430382471af90a2633685be84330a2410c8d7c8297052c58442899b1a0a241e88d8707920ea46c142899af236240d18d8b033e35cc24682a904d2020c0d08d7b1afe06740e682e1051235d21acc3c51b0d0b6e247812b01fd08660d084c4810706846bf808302030d646be4083848e31aa023c09d1aee08b4041821705b606846bf400b808e0b840058f271e923d4c00782188017002400581008e43) (ReplayFast.packedGroup 6 0xe1c1ae43838706162654a85d918b607b44d4458789fe40422a8c6610e520b0c1a886028a830ee433184530945147628e85410aa2290c26c8f18863f25dc18f877e8aa30e0c2eb8a948a830e0c54a84ff0bae290a1c1c38309b21476414850186222a5a1c1c44507062a5c1889087105108de3228236870711143538613152e142c35385e10706150425785510a5e2a643258c950f8e1b2477085290a5a06bc5388a63089e124c1d38501123e0c04511866520e51406189851c8707178435386870a0213d4456852d0a5e298c5388a99035206bc1c1815d0c321e1c51a82a71d25150635385258346158a291c6a7088a3b8228ecabd105113ce32186f708820e4c31d86350c5e15c446b83d703fa00ec0224187818a061a26ec563079a053a262c3071a1510f66a582f9060e2bca21ccaf11f6110d627c83f1071a107a216c663095110a64e480dd1d59109e2b385ed0b19105e330835505dd103e22284da881b140c1ae406580ca1bd21ffc75719d50b4615a82d08023004417943ef85763f921d7c303121108360868ec7041a1f0c66343ab9d5a03741174057889612c432985130a3641041d48aad15621f1c02b81bd0d921bb42498605084a10ea1d4c4b115750d965318a3506b30cfc28d41ff83fe3e7c10143418c7a0b1c1628f20867b0dd4615811116090c5675987c505eb1cb43ba8eb885c341240bd42df8032007407642dd81c6034466642db884213e41fd841a854b19742754195832e00e40ca429181623a0a147c2bb04a2220a146c3b50cce114c322839907861f0c0c9906f1f5e07640114287a0922fea141c21d0cca3adc163862b0c7218fc79b90311346406c06b8f0e850313441f74273944a3d0a131cfa115ed097e2888ba509c509367748bd4848b1614249423f803a005c100423d8d4e396a11bc6a7153d08d680c81f30f1908c608482c31e21085e33f8420842b0aec43181f50222008a109c33703290846340868720b1083e105820d807e00d40a9420b8046033480e41d185763eba0e5cc930841063e00f801b01d505fe06080c3114d05de0bb88c9017e292a0bbc0c10186229209cccc3027213042618b5082cb21ac425415f9f0220a20a0c243161104e66618139171904ee21f8e6c8273330c25f8b58826f04dc43788510962217209bc1371efa211a09bc4bd108504c6318863f05e104b654685af152904ae09c85a48253114c823412189961efa080c67309f203ee323901680c70b0c031409d87222f5a04cc397136e0f9204bc62f0f3d018e1988062811716e44b34085896636da041c50509020f2c789406397061eba02ac3cd01261862028c63d0c5e0bba027c131025604ec66f40498c460d0c31440478c1e0ab2022c41b1cfe13e4210402b839e1b72009c22f1a4a080a008c1d90445000e2128125091e000c0068010800704942478002801f02d405b800b8b26166c32040098b223fe2002cc6519920caa001cc9b075500060028d870002109c3044001800a361c009802b1aee000c6bf81ab034e06bc6b98ae71b16150409180011b12123407d86ed0c0a04b42eb8438800300046a6800b02bd000e015871c800300ac6bb80051b0e004c0018d79001e018c00080091aea06940d38d731afe04844498594801f00146c38013001e000c6bc8d8d046e1ae41468d7f0356069c0428d731aea098c35e8ef30e1d00ae0028d870026000c6bc8047033e06846a68d7302ca35fa009c09b013e04a2007c5830016360c0028d87000635e40098d4d010635dc1e183c91b1a36046c485870a86363c007800b1b0600146c380031af2012401587690912011420b85250bc61d6c21c83fd1d021374299851d1b1501160058d8306e6000c6bc828d1afe069c0d78b28805700146c380031af201241ff84390eb6149414382811af635f40e8826f04c1004e00980031af20a34107820d1afe021410582148027160c0018d790026362409b8d8d046e011400081008027002c6c180031af20f046c68d81046e05dc0158d8f02fe003e03380631b0a35d43b485f9034e1afa005c0051b0e000c6bc8425001635cc0d5819f1afe35dc146809f001e353436886ad046e3632007c0051b0e10940058d73034a35d403180031af201240cf8d77013e06ac6bf828d082e178c7938f1d035a362c0c78601009e36242458b2107622a9c34585830bfa363a005c0051b0e10940018d790092003c6c480131aee027c00584911b1606bc0d48d7f1aea2b9c14682e100c63c9c7808f1d02423534027c3cf1b1a1bec6c0400b800a361c0098d77013e10940058d7f034e35d40278123166d013e02780051b0e004c6bb800b1afe06bc6c58541084a027c0018d79051e363c1d8874d1e3a178c3af8523087a1a2c30085fa809f000c3688d78801700146c380131aee109404f80031af20a34368800a802700146c38425000635e4023819d034606846a68d751b1635fc04d84910679003e0028d87084a000c6bc848f001e35dc023819d034235346ba8d7f01360cf2007c0051b0e109404f8543001e1bb430284390bae023a002c0031af2363411a8004801f04940018d79014e02640274005801e36340028d4d000635e40098d73035635fc0288df4802701540028d4d0106004c6be80f702a2024a02ac00507a23532007c7130ea236340028d4d000635e41e883c7079a)) (q (ReplayFast.packedGroup 6 0x9d475242079dd6081a270c4cb2085131626487da890f1a2c7b143a789ee1dfa132c4530a1d096e33885fa800f18d4316859d0cee184c1e3859f0ce219cc7b383f7004a06ac22283b90a720aac800825b074e001c35a8ee304ca17241e282950db60952219c2bb1e8d10261638fda833719ec0cd429988660a621c1c4f91fc509ae339826a86cb192c41942b39f8e0bfa145c2c509c10a0e6598ff283ff38547c841bf807e3aaa048c091037d06f63188cf2832b03940698ccc813313fc21f8742810b1a9c7b7406583761faa02bc0e1024100c64ae85b916d100161598a95000a00c432f85011052019454b8f93151a16ac2d98a85123e08d422f81070a6e1e92018ca970062142c02b87870a0220a4002806505662a5454b8f93151a16ac26b8a850132033c11a4031952e0acc54a80050d4607fa013c35509d5001654b838314fa2a6401880050a2614440de8a62800b2a5c032866d1532009c1c18a7d000a298c2a38a970c961e0472783010d26288c1888194800b2a64013838314fa151c00286110f0100162448a971532192c0328027070629f42a387850f021e1c18087b50d92393c51183651e4a1e240028a8d14e2161463e4065952e0e0c53e808514c612dc1418a990a260192141c2b3152a1a8c54b808514c6193c1c18a7d096e009c747850b03ff0c04511866109d60a0c54b4085952e07fc0428a9905070c041aa8a2283ff021454c82b304522a52042c38314fa2a5c34580850062019428881bd94e20c04511845b06221e9c4144085952e00c41c18a7d097a130c52988290f46353a032ca97004e0e0c53e8c310f721abc2a34027952e0e0c53e81bb105213140138a99050607fc03285ef0f8101960138a99152e131414181ff18621ecc3968031070629f40428a85037222b40de87d10a2a1444538845b09f61e8424385dd146a056419f8a290f6e394415c828b00c90a0e0138a9905062a5c1c18a7d14c6144c02b41ff870629f40dd8829010a2a1454b85ab151a009c01883b9184e353a013c2b3152a1a8c3388085150a0e0c53e81b9115a06ec41481b30bb6177452189a9159601dc72f833720ba035c01381fe85070e0c53e81bb105206e44568085150a3d846a24085870629f40dc88ad037620a40428a530a0a036c26b87d4810b021453182b3152a0e0c53e81b9115a2a5c23380570a16144c2868a9914e213ec1498b4b066e32ec11a84f2810b0214262838314fa06ec41481b9115a3a8452982830eca162429b84d10cbe414a042c4c50ad62a3420487b11c9e0e0c53e81bb105206e44568ea114a60a0c3b2872d152e2a6401884d10b123dfc51184f11d4629c427d87a1010a121a2c4c4490c7626e22b5c38314fa06ec41481b9115a3a8452982830eca13141598a95152e3e4c616866300620dfc1dc84d108d611242514283898a0e0c53e81b9115a06ec41482b3152a2a5c3d987c5060210245118a8d1f262a643c3835b05063a9a262c38314fa06e445681bb10522a5c25b84bd1f76298a204c409152e0c04511838314fa06e445681bb105206cc2d9891f00ba08d40658105029910261598a95152e30c46268a991f262a32159c6010b121e1a109c0bb1a8d06562e0882883230cfc1d4412d873a381c746863b0ae23c4c3c88f06802b15942b58014810b314c51a405794a6298c225864f070629f425e83110f0e0c044148a2300ae151c3c187850eca1ed43648bc1190619bc24a849301760dfc07b83a700ba05341eb812d0882290c04281a1150a3ff4746412d952a04b42da8665043a31a454240578f0e16241c18a7d037222b43c3835b0602288c188882914c6294c08481910c02288c1c18a7d00ae2a6433886a30cc20d54178862b0d12141c5218cbb0bb607b454241918602288c1888829021218041ad8a63070629f45298681066e015c65d8a9906aa3ffc37840578c9e12f4759805715621f142048f9882f30d6c12f40318a162a64325803080c70f7437f83da80630e0c53e84c5006212dc54b40319aa20e0c26284890a7229f454c81790d261f2c357900f115a00c41d48a53152e0c442f38828806313141c18a7d1532122429c81790d261f1c36487cb0d5e018c0d78173146a403c45684fb0f8a1cb40d981bb1052065415982c5058e28a40ac8483035a00c405d80db155a294a018c4fb029a0644109903b00623c6a0cac38314fa06ec41484c51532122429c81790d261f1c36487cb0d5e06bc0b9900f115a1ed40d48923035a0bc43328a970f0e2a347a0859482e71124563813080c70e0c53e900f115a13ec16185f500c60b2c19881730366118423181951a6e39f20bcca9906720d6c19f84f1146a17d43c287b5000b0b0c54b878706221e244148a8d1e822a1411a810502f2001417645f58706151c53e45e788aa3032262ca971a9e14044148a63152e1314257838314fa12f452984530bc6410c1da87c3035e1eea2f1c0df07320f92262c5011052298c54c84c50bc626a42ee8cbb150a179c2f7c5c109e1179e1c18a7d15322ac421b83930f59178e5318501105213141c18a7d15320c045118667021a170475987c10f8a1f1c3e587650f6a1abc80788ad03da3a845428a530af63d042358a8d08920a022e0c339067e1eec1618a348b7f1e3474645a58ada3b0a2cdc1bb097e151a2cac23515090e0e1c187868b1b) (ReplayFast.packedGroup 6 0x287444f8211144d14763408687095e15740d9851d0176301c2cc8167018a34ca2ccc0bb180e289c50d84c1023a205a28ec33f0b32287444f8a2702ba3ad432586f91c9e1cac34887b70b8a14722ccc1ff02ce05742f38eb48b17197c29584eb03421d1a29dc7310d621aac3e6861b09c514b619d827a817f02fc2228049095e1a1c34085258a4a156205fc11d017d0c5e1dc84e0862b02ec5a44265862e3a320dac5cd0ba22912094ca751d6a22c2089c5cd000902fe02484af06661a1c34080bf022614ac74f40bf86660cdc07a80490a3e04a419f81b50d82099428583c9017e0c54217c15d017d099602484af0d0e1a0408941b58a3e0ccc19b80f5009204a425786870d0206d428581138aba044c0d0842e836b0cfc13281b50b9213042c588a2836b29d4458882d036a14ea132c307060a21443f6886502ba113474c85c08253199c257845304ca301c05d80eb0156129c285852d0b320c1c18288850bae418409488408b330cfc2cc882d0b931f8c10888208b330f242c5c1b50db614ee19f815d1d6a1be4727872b0c0914b63bc8e9e81e7007c00d80f28a3f0ccc197811d0949131e0868151205a00cc07944a599d219f2208cfcb170203ac3e1836b09c10c5e0fc878c85470794790427b82ba113413bce99207108460ae8314809304740244177942e22cc0628aa082cf3bb444f415f942e0c1c557411d899e0842061c1dd03d6008a024c337066613340248c0701861a04343826501d602ac08e852d0ab104760d186f481871c0c34386810ac60efc603826501d602ac80484c6809314b402440bf82ee21140628820814b02fc061881880930ccc19b80ef0df6133434386810d8615740d0804904f63002024c32f099a0a8c36186810d0e156419b855d033e068419980f50df6047428f880b094a03bc345804905b2199c17b8167014a39146e481831b4e104413b8e391c3617240af40a581ea122419b868d1b9a37b40c180a520ce36a4372841104ee3bbc71e8e1d062e162a28fc80b094a1a2c6fd8df70d1a01246ff866705ee059e2cc84450bf9047634386810aba067c07781671ba604746d941678d0e1a042ae819f094a06842ac80ef0912059c0ae8177067e36f20b3c0bf1b7a36b428f80a902ce0d0c37940bf817e0304515451f9b92137c6e1843f1d010a8e37d84cd0a7603d4244833706660cbc34386810d7e14b436185590aba067c0d09045101618a405f86f501de36cc6de8dad1b920a8c1838b2c85470cec0ae82a30c4a147a314c867107a05746fb88630c511c0e22989ea8d7f14b437d84cd01ea0ccc19786870cf61a04361855d0366067c0d09045101639c453b882f14723a6c0ae8a591bee2e0435f46fb866e0ccc1e446f588a6398c4f546eb83663fda36dc31114e91b4615a815d0632138c74f83390a162ee2361c6870d023552360c6c120aa030405f8a568d8321443f680c510591afe4d28a388cfb28dc182883a8c573f0453f461d81723332302c61d145114ce19d9038894318f41638f2081eb14cc07a447f860e3b9a1e8ceff153501960e480ef07a201942e7847f104a35ac3f3406581de00140328f811b7111fe0778c51037636e21e8c1c907a205fc6dc81b50c550f4643485cf10d90f263ac83c9062222c21e4c3050eb10dd642f898a86e70f442104287860e244207ac3730cfa0a1c22d868701ea06943338ffd0c090dce33e845b0d0e11fc143833701ea069445b837306ea128419983eb05da00640ce83c5077213441e4822301de31ec75486208d7b29e40dc88a88d730c1c51f46b58baa17347d1467d8d0e069c07a45f98d0e1a042fc465583da1882143c33313de134414340c38caa230406187e48cab031405f8836850f0ccc143834783da1052143c333050e0d1c2e78005060e2bba1a3ca21060e2b8a143c6b5050e0ccc19b84a10cfa19542e783470a16149c55587cb0d5e0be453c88a9149e403c25e8a88868f1a1c197833301ea0d1c170465586660be400243478caa0564340834711fe1ac43e68f690d211ad6343833308721ab622d853119da197c0d284a6850f0ccc14386228cfb10f42ea85cd1ebe316a316cae10b9e2bb2310c62110ee173c43f44a18e221282315c8db0b9e237203ac07501d518862ea85cd10e91286143845b06661a1c342867b09922d1c1c3840b0c42188c33384e11efe0b140ec84a08c4740cc79c462188620482308c06511ba06d443646098606250a303c3cb077e3262143c287060e181a143c28703da17444cc83030c0f174419980048c0b12b425383c11d1917e62988ced0cbe1dea2f1c31110550a1e143833309a2178a2face73150d126e24d867c850f14cc14345ef9a8e179e3b885c0850f0a1c2eb85db08b61a1c19980f5034a0dd42f385ef1cd22a1a2f7c1a5033a129419985ef078e338a2f7c3331d5210522f3c3370d0e03d40d283331aa603bc019819d02a90a1e19982870996178e2ed8595a0da16522e0c33f1eb90a1e1fe845b0d0e0d746d582868b2b21e41828a8885c334fc518417b85c2120a05ac0b502f515ae22785190925145634c865b15ed143e7748bc28863033c06f8022863f13dc18f44278ca2109a140c66305010da621883688007027c00140a7824a029a047c09f011d14063298f24840b191410243f187e21d5227dc4d3195513ce26b85e289e3))) (q (q (ReplayFast.packedGroup 6 0x1a0419c8fdd208a2df2085c0af004e0104343810b20fe1c4417c812195722b8a085c67b0d0a1a1c19983370266199c020802720fe3ee45a3839901d63e7408886071d520c1483040af866e0ccc34386850cf602bc3f78133082902be01383331f8501360db84bf1d35010602480f506660cdc013832f0d0e22c453f8a75146e06e40ae804d015e010205ac339208901060138333065e0cdc07a8049009a01045488681146e22c453f81b914ea057400287c519ae2a743c18549086e17445239045016a01a40c48355144d02d634381ca815f1b143ba812917fa02ec7dc8a56809b0ccc0138337009a00142e785d1151241c4523404d866601242858681004e03d453a8a7f0a222a7432f84eb06720cdc45881b9009a1cec1b08a9b10b217540f68a88809b0ccc1978a37066e22c40ae872d0eea0c6418d861f09ce171c0024041804e012407a8333008229fc53a80af0a16144454e84ed009902be1998027065e010451b80af01ea29d40ae804914fe06e419b810b024202d417a87830a921fbc21b81ed1d52417c54440b594ea057453f81b9016a295c13d8a27077206bc6134121821628dc53a815d14fe06e409781c9016a295c13d8a27021a04c414040b58d0e048405a80bb144e04a43b88532825f37bc0d48e08821728dc19c833f153a14fc026c11315350106013832f00823d3c1978041009a0ccc05a84a48083013401380f500820c1445c80b510c901060578049004e042c026812f056a0ccc0ae90850bde0be437c872b06320c1419c8041082a10e40f6853f15c6175421e404188a61a1c342867b051601041998e9f0fde14fc32a412f85f22b6c05a8fc0809b042c024802701ea02bc199832f025e057c4ef804d1231057e0af832f066603d40248027015e042c097830302ce22e4026897882cf421437e872705a1057e197833301ea012401380af021604bc18182f9155e01344a1412f894a1a04182886510de21440ae9085089a17bc37c87730e561b42085c0af018a057c01383331f8607b45b685cf16f102be1998337004e02bc458830307922244026c10d009902d634386850cf6114c1458040815f0ccc19b802711620cdc55f8027860e009a052c4d1021a054481684c700ba007422f80af05023faa026ce5905010106229812109961384218836b06b9009e188812f009203d41998337014a1224197868704d2009c0e4881913de2084411866702ba06e46a386fd0df21a7c3b387730e561cf405a881d021601340208b4682171a1c7dc404d85b2063c07587c3014602ac05682f11ba20ce407e836106320c6c372827f0c3e0ae479984e70b8e095a013c12f009203d41998337014a0cbc34386850cf61a040268a2f145a0c040dc8a170cce04cc51584bd1d3a1d943c18927201e009c51c404d825e012407a8333014a1a1c180804d143e28740dc8eb50dfa1d9c05a8d330e2241fc50c85db144102d625e8e9c809b0c3c268812f009203d41998337014a1a1c342867b0d0204cc05a817f009a1b143b28eb51496245c085805d08da40b422481a30f4d013619983370cf61a14343813302ce0134029857f1f95013607a833303da244c026891682cf19ec342868706660cdc099812f009203d4340817703b601344898a4f02ce176c82e8a3a83b71ecc3c1810d14d6245c0858a6d201e3d042858a6f1cb21e9a0bfc4d1036606e4816805d12310136226812f02ba01241998337014a1a1c75a86fd0df21d9c3b98e9d08de1db427184bd080a0f7c2858a3d083e1e9c22f804c816b043418784d11692054405a8913122e06cc25e815d0a3905de099810d09a203cc020805307d6007422f81af0679059e52785d514a904ce2298121168e13cc1c3841108621f0c0ed8fae825f012419983370d0e229c09784c3097a1f8c4518b470602059c336828d09c104be19983371dca0cdc1998d9506660cdc1e4812f01ea0cdc19988a50092229c052810d09a20174816813311463a7435087650f721e0c2a3854b0a1610dc3d38ea91cb222bc2e588aa8267068c3d1412f86660cdc02488a7036606ec3f180c1821a1b1a052c049066e0ccc05d830702be030409780a507920c3c5a48888825f02ec09980b5097a05dc40e40a58182012419983070176029409781b9016b05fc41140a58182057c07a8333066e0c1c05280bb061e02d4217815d04bd02d61878311018203d41998307017602d4410825f9692245a0bfcb49123102d618880c10cce057c1998049060e0cdc34080b502fe2074226825f1c0a0844013c50b004d08465fe8edd201d02d6060815f009203d41998337060e02ec1978681016a08445a4851d861e2464470844d04be24940d09044842313446f840b5816a069c3dd417f949a05fc411410b94d612f452540c182be0ccc19b8307060202ec50d889f0182205c2688333082a01740854177969223820afc68701763ee208ec6810c31029634380bb014a0484197833319d10296199832f060e0cdc45080a5060205dc05d8b49121d02fe288821080930cdc19980bf00920c0405d8c07023a1b02024c0bf0a3e1a043438049095e162c07a83370666057c17c8a9d14ea22c40ae88ff0e621ac434f87cd02521bac555415f860202fe19980bf065e0cdc07a804902be1a0434384af0b1610e419f851d0a16166418388bb15aa057429d85c08b33) (ReplayFast.packedGroup 6 0x259a058c1a102a102a601a82430786000c0b1809f0b22199416c858300ce045c1e783cd06ce073c1178203203a0ccc1698eb1041e051c0af82f106c60e141b6836f0ce6341c0d78797085a02841a280a9014e31846398c7518c631b460d85170916060446840a98dda3c343a88705075a328468e8c35190e060438640a784b203fc646848d191d02863398d1b1a7231c4694848f0cda0f8a04fc665039e33742ce822f040615cc199842881232bcc037c2fd1339019e12181cf006a04f4033822080db073c117820306660b5a033d01d020a305a025c7ed00270c3c3f0400d933a0a744844003879a003400180131bcd00b6117820306663ab4110401384860f3401a8e651c1e170c1ad8e2a8007000c0b180130122058c0e78243044616442c1859700da029c1e18003001a027c212803506ce0e241c9804b1dc6128460b8fcb04ae028c0e68daf1bca377c6ea814b01421d2479d802d1b2209d481d402d805a060c037404b871202440b181cf0486088c2c8806d014e0f0c006809f006a0d9c60b804b0b8602cc0128fe08097088c2c18425009637946ef8ddd00ce052c050827f0d6d024612181cf0121029e0018243039e029c048c2210486073c0488222814f0db401a81cf1fea090c1e6836702c61c1c3e182530726004a036c0030486073c01a8cef203a0e241c9806d011f17ac054406d806a090c006808f19de000c0e7901d0dc209a45d980910b2209e41b38627014e39948008daf1b223794051802d1baa060c03640a7995e36ec6cf8e0d014600b42d8806c811f33bc1218003006a073c049901d07260e2437082691766160c13c83c3079e003404f842519b218041fa80a7011e04246f540a78ebe1d7478e8f3b0296371436b8da4813f090c01a8de31cca170c5f58e0a801b090c0e7822100060f3c1e18243079a00d41b381cf05b200346e38e411c5e34f408f848f20ce407437683930ea210ac71b8ff50942094c66e8222801b090c0e78223001a0f3c2c1809f084a029c376875106d20ec42478e110346390a053c0910b220b6400183cf048600d41b381cf014e050408b901d0162419c2478d41014637f2058cc5d014636d2053c259022e050204fc0910b22003400183cf0786090c01a8367039e34847058dbf203a0e241c980a31bf202a471684231c66027c24680a681530fcc2508256813f38cc716809f014f068c71a409f823e027a051c389182e02dc7f0409f89be14f4141409180060ad2006c243079e000c0d980f70475000e12183cd039e00d407e816305a2029c1638123000634f40a082eb0445000e05380ad0146007c07e82d102c60b641e783c30486073c01a80f91e1a1c140018e331bf2150c386809102fa368c795854d0f2e1b641c982028007028c16c80f90dda1d4404f80b1015a0b1c121803506ce073c21282230b060ec41d6848f001a3504001800905d6391c04982851c45029e168816305b203f41e783c304860f340e790250152350469e8d21004a069c09284250446160c05340a9839e090c01a836705c20ae2053c0a90e9a39e405382591bf902a61d8814b091e38ea001c42500063c040548dfc85c3058c12181cf0cca088a168c16301fa0b841ad8243006a0d9c0e782d118ee37846ef822305d20b8c04986dd05d702c40668ad304050b861af80fc85a3090c01a836705ce02ac17282eb1a1200aa07ec2431d960f3c12181471c220f0c7058141027a376c2478117079a383c212803506ce073c11182d9195e160c33283b10e9a39e407e80a305731b7460b82d304050ad615a80138486073c01a8012856b33742b683c31d190a3623c8e7484cb0c1c2f14263910a0c1454d425f8966203212bc023044608842318ad284a7088c38d84630011076e34082a90c29072e540851914b9062e32287148313062444885ab111d06262d685b911d100ce019904a830f116c253417f917e3ab41ab417794021754509416788aa118c076415f8c820b5c05886dc826709940f28c16825f107462584188253042c5a185df1401042e2ee85db139d03d62ee85db101102d6343868109b211143e98abc815f1164075407588b201d2034c2c704a5012626b809c80830124013833700d223cc2ea88e5015e0102034c337004e0124020806911ca02be0f68d1e80d30cdc013804900821a042ed88c720ba347a024c049004e0cdc07a804106660cbc34386850cf61a040578b11174e057418289df10de199c0998b651e2a031405a872f0e621d9c34f86ab08de062c3b6837f080e01a41ef841f167502d60ae8f5d0b820ce41ad8bd509d63ad42858f090df102be01380f5008202bc76b80f5004e02bc05a81ed176102d601380f5015e1a042ed8b3520ba17545df40af815e057405a802706660cbc0858afb0bb607b4170410b804e0cbc340905d03da2cac2ea8b1a816b02bc0ae8041004e0cbc30440af80820c141978333066e03d40138041037202bc06281870dfa1d9c37c87730e560be40858339016a098c0948e9d17fa2ce4257850b200a221a094cb0d0bde2f0a05ac681065e0ccc19b80f5004e01040dc80af018a061c37e87670df21dcc39582f9016a042e2338f5d094a2c345578e9d17fa12bc285900503420292057c02701ea0104199832f015e042c5ad8b0102ba0c144288d3302523d74398869f062a4212094c32f004e)) (q (ReplayFast.packedGroup 6 0x11bc72b82f101661194011848509fb07d4154848e823739146b88ded1b9a046c429446186de1182271c3f30941137e3328fa6894f128415d82ad088200240cf84db08de19942ba8573094e164c2c88087199a07d40ed82d705061b7a253c2bb1eca0142043c017010e118602f83d885cb07d4666419f855a11bc1dc8ef90cca067c10f82e50942191c23085911ac618dc04f84a706961b7c340833305521862263c54d07ad129e0cf82ad0cca0ee417284a108c2164410f86471ac618dc04f8ef908820d2c36f8333167d0b9631f82e50959067e1dc819f1ef111861dc86cb033f18ec6b14009833e14a4156866508de129c26384a10576067c230824f035e14443238009088a137a230c19f09420aec33281af05dd067e25082bb0c8e0ab426384450d4e199462a819f0b22118476986790d0e13f2230c2ad08de129c26384a10576138c0cf824f0d4e111432386650aa60684288800901f60aa41f6846109bf137c1784511888a19cc7f7802507ae15343a9446188c20fd40ce848489fb0b5c7ce86de89cf006c585419f855a128415d86a7088a3154332819f1da61a1c16b8efb0dbd067e15d81a1033e0bda271c4450ab6138c0cf81a1049e4132271c445006d12ae32584aa89bf02cc232801b06de017c1eb44c79eaa0ab2255c64f173216e44b844a7888a0ee4266803787b600dc02f44398c7615cc240839f81d210e21c5c39f09020d741c58430873f140c22b8e4d08620e7c20944a586c2076c21444a188de1fba24fc63b0b2612b2248c28315990cc604281a30661123e33f8614891b18ec24f8f788917122c40e84bb1491122e25984c1103d11be23783070622101400285cf104911be6868307055a199410e840d00ba41d41538ebd1ee5119e264805d0f46068c816435f877204341408c27035e04c2156c35f0b5616d415685a9060e3db40f485dd140d118e3b483d6855b0d7c2dc85b508ce0ab4231446788ce0d7c2dc85b50b9e265a233c665043a34342068ebd01860d7c2da83070bba26aa231c31110010ab6156840506be16d4132445d899a01740e2902c889f14643278e4f0ed632542c2856a8877077c0f7902b0876008a221c1c502a910ee0668c1088730354011442f86221f9a215c4bb09662122212c31110ad108e084817c883b199408482f288230e1c21842ad9a1a0874332805d20ea0ab4206c2c7200d101e10f8f78855b030c15643b18a261a3a1d6c30714bd0d7e1d8835f075a0c1c62d4405843a0fce332836287d302ac4c843e38cca3afa1d8c3b107bf0c3c4c443b1860e2a1c1d6c1e902d90e76332821d1f4d0de60d0902c86db0cfc1b4c51315650d9e10e89d884230574108436385763e9a1b0c6d91a490d7e2dd85cd130d0d161838a82868711747de41878a4e061a198c6a7088613fc2b1431d80ee141c0cb431b8d5231e218cc4ff01f50c56286844f189d0bd639f82ca85d719747da42e9869a116422b81f509550896323822485c7112c2598b2e85c334ec1a442118a1a0842169c0ad05ad0b4600e8f5a8573069c24242b5860e0012150c531094d0a76726828587161032141c0e31fa5066603b8507159606740cc427f843e2bd213cc1271ad909d66ad81351bb509a609381231ac1096627b88c284af0cc4654425386860ea2128c6a701f508ee07383351fda3c4a114c4fd0ab100562b48014844f12cc6414225865a08f210cc4fd0f9d083e31e86330c7218fc36785a284170e742818cb6840719147ce8479037d07361aa82288397007c3808acc83373ba40c1c3070303296c0e58a6a82c713d427e846482bf12442de83688273175409c414182ba3dea09cc5db169904de14b82a114250286726834c813f3c8c7ea4033827204da016c02d06020bf44b7402d92560c3c56440038006090c0e78035028200b409e803302be0282019c13d0486073c01a8225020a16fc80e402d84863b240e78243000602840c0802d039e090c00180a1028200d476582e300660b5404f83b7139100b60e782430006028401681630b2e04941aa85fa82bf00cc15d8220805b05040018243039e00d40af81490be630b4016415f800605040af83c70882090c0e780350be60284616822f0666060c76582e905c63ab455287970336183c04f419b839e09f411882668307073c12180030be602840c0c22102fb1994092415f8282000c12181cf006a0f4c80f8617176633bc0508c2d076e082a0a5c43107c9049615d82f0823f19cc32080b188c602c207fc28108ba0c72058c461004502a60548ae3061e24c2054c301014f0bf44c540a3897a257a050c035040615b4725408f86f20942007c3b7001e008a033c63b0c3900ce616806c8007090c01a805f0486073c1118067079e073c01a816301520e241c98c170f86000c3a080cb0cca089a001c0a3039e000c05480350486058c1e1809f07120e4c04787c30b22199403383cf079a0d9c17881af19f6028401980b08147058c05480670cca00d41c487c3211e00d412181cf0006058c1e1809f015216441b380a30c16029a051c0a30cf2066c68340a7806a073c1218163078602a41c48393011e1f0c60b866505b2160c0338117079e0f341788151035e0bac1a283e901fe047c201843b0ebe3c74786814b014e31b208fcca518de34ac10c8d1881ff306c6118c3f043230d207ec4b3097a) (q (ReplayFast.packedGroup 6 0x71c32582ad08820ce421b866d06160604558850b080e309c26883c706f10d2e003834b085b0ba4209c5ab0b720c443fe42e986220ba2203c3f30302144c13f43f39f0a144c0de43e7897a256a1f2c021003608021dfc1b903110d2e0848007055a1104176822300420d2c1b0830b03b60d362e887868697110459f431f8e6a0532185c5ab0b72176c4a6421996ce16cc4ac41c7838e086217bc0091b9106060c0897a85d31fec2d9887284ff25a42d98b90847f16ac2dc8f85038e06f4556895a843326342d98bda83b72cf42d9894a838f16ac2dc8994837b16ac69141818b662f120bdc48107960d320b3c45509ee05ec056848282333934320400990a60c2c0c0400788de19940048645090a0aec00380e109ae3494756823f0cf61a1c24084130056023617781ab0379001e24282bb001219941568007011a03a406a8ccd09da059c08c83b908a613240d6842c82cf03a406a8ccd01ce0aec32286710bee2c2c13f839e811b02340d78006811b001c24282bb00121994156853f011a13b408c845309920fca08cc53903460862046c2ad0a7e001c004863b02320e44046411999ca0f941a684c909ee14e2046c0090c76339431a82ad0a7e001c24282bb0c8a0e640e3808d0a720ee4264900c811b121415d80090c7615cc1fa866509ee180c2414007890a0aec004846f0cca0ab404680070882046407480d501ce1e5c02f8ccd02ce076c2a083d9091e093c7b241db8c8a0f1423b859d0c82183c103416781d203546668387077e101c1cf4119855a001c2208485023207d459f41198012121404680070cca0aec08c834b0576129a08cc2bb0cca0f2c1df839902ce0fcc7bc821f1c99001e156846f001212140ed82e90cca0aec07480d5199a13b402f83d71cfe191402f83dd07ae11dc320800707ce0462174c665057603a406a8ccd09da19141c3839108f20e7c38d8641043e017c08c41db85ee002424282bb055a11bc17481db20f90ba6253847305d20aa408e82d685ef0bdc0048485057619941cc831f06960fce32286410cf2120218fc2bb0cca11d471242f78012121415d863b094e023424282bb0012059e1cc81a70356019a046c48505760024322846f0cca0c7c046816709da0bdc23b847d08f619040128e7f07e60fda17bc6650012121415d816709da0c7c23782ad05ee140c04483910842153421cce7f07ad0bde3328009090a0aec0b384ed011a132423782ad063e19141fb80250c8211cc23a82e905ee185c3cc8003049e0f5a17bc46f0551059e24280090aea15cc1cf82ad063e0aec0b385910f360b5a0b3c7990909023618f800902ce121415d846f0cca10e4074849508f239341ee821f011a0bda24ac4ed0c8a3aec7eb864088731994004848505760c7c0b384ed0c8a02741fb80250c82076c1a5c4ab1c99076e1cc803507b9059e24282bb001211bc33282ad0aea059c21c82f70cfe076c30c431f855a121415d80090cca11041a5860d063e125425284ed8c8a19cc22a8640894b19141fb80250c8211cc07d8b3e892b0d2c2c88050863f0ab41a58441090a0aec00486450cca0c7c1fb8025094a190422b849509c712ac1cf44958cca121415d84950957087c7d3449580121994322848505760ab4220834b063e0fdc01284a50c8239341cc84950825129615d86450cca18ec2ba85730b220e7c17b83e5021e0e640e3434b890a0aec00486650696087c25283c50796167431d8573073e129e24a834c894b0ab43328009090a0d2c10f82bb08de123c2ce857308720e7c24ac68705ad123e332834b043e001c1db83bf0b260e7c07c84fd08250d2e2cf85a10c7615d42b9839f06950fce1eb854d084106561c3837c810718ec0ca80828697359c1df83e481f319147268fe08013002424281af0cca06b40924009855a11bc27684a50cca002424283f3055a11bc029848f092a128419c84ed0956178434887c50eca0b9c2c8821f0576191c1a581a108a202ec06e811f01f22f0401885cf061e256207cc0f9061e3a744aa43f387e61212252c30f1336173c4c644a18212049224ac21f0cca16742b984a4892719947b2448f843e0edc12784a4890b11bc23f846f08cb173c3c344619f321f12228c00302990186030850081f32dfc2dc896480c32f042258c8308a2124c24a80f91cf60182005c3b708ca002a1a5c0590117022c0cf85b905032b3c5ae419f92aa12dc4ab40ff82120bb2045cb87096612f40454059888a13648434053877204342688c270502326422f8f79035e087c45a81a301fe01647e483d901ae014a004c46f033e002433281af05cb06b4178419f85761fba043c1af13a50026004819f09b611bc04384a109c6087c0b382e5049e00da172c2ad0cca11bc003879b0c2e16741db82a90c8e07d40118f9d1d59076e154810f05c9059e2c98036810f128415d82ad088200240cf84db006611bc33284a709c6087c0b3824f010e11840d3848f03b60fd42328023090a0d2c34386de891f191c3208e251e2e0a52230c2bb0c8e11841788673023e0694320801b06960fd436f8687090911861fb80250c8211940edc01b08c1059e10f82bb0c8e067c156846f0cca001c2ce8641076e34ec28881a703b634940fa828302ce39d20edc2a903b6123c16b84851ce91446332859d1a760edc32382bb055a001c320821f033e) (ReplayFast.packedGroup 6 0x2fc0178213055a0184351802f20ba3dd2109c307042506f602e84d1038240b20acc7690c91019603080bf00ca00bc0ac8f2d060e08640024159855a1984351802f060e084c2e9905d134e0aec0de4065817e00bc0ac82ad00c202fc01782271f8a0c1c11f84db05d23cb403285d303d23aba11fc661048a08fc00242458cc21a8c10985d320ba269c11fc3550941089e15681cd00c1084e2e88f4b03d228fa0dec6450ce2110428180890722108414d8ed104b106062d5818083233a447e540bf80c2001c15683070b5600bc05f81e902e717742e78a04817f1a8c2ed8a4120ba3dca030c173017e1c8c0b980bf00c200bc10c8fa882f3135c485841112ed02fe0b980bf10f605cc05f8061005e086472a40bf817e05cc11f40bf805e02fc0308173055a148418384d7061628fc2e88004817f018405f864d02e605e40de866d01b63ac401781910a260c1c51884d700ba0cfc0ab81b3156506f63368179005e018405f864d02e60644289830704321af4518833f1565064601783070432297a0bcc06108ce00ba030c17300c200bc0acc30714f207a44f985d3178d01860b9806110f601840b982e902e602fc0de8fc500c20564212906d0586089a0acc4250a26112c0ac842f20da0aec19a8b2f0f0a1f1c2cd8359107105660dc831107520cfc41c406182e606f40c8806116de05647588e5482b300bc0b98b990586239c1838a8b117e0cb40f481df05c602ec37e8d4702b23bda030c19102e606f47e280bf0c9a01845a981791d623e920bcc513119606e48078ab30f060c1c19c86c5149e33c445f815904250186161802f017e19340b980611d620c1c52f805d08960d1419c902104ae05640bc8a6c80c30b0c08b80bf0c9a05cc16c8307048a144c11388a9201e1e0c3c287810eca1b247278060848b05cc52f832d0eee2dfc1a785f0844f112c289864d117e0cb405d82e315861f1c3b185010ed609120c8c02f02e606f47e28191060e2a2c0f48a030ba62f820c8c173017e06f4183864d03221a0c5278b531d62144c11388ca832300bc05f864d02e606447588a3114be0cfc02e83458a26112c3b78aad06a22aca0c8c173032200bc0f48173068a0cfc02e834b155a41041d48351817603dc645434b93c6174c5c94345805e07a40b989bb0ba62c5a0c8ca3114be1af40c842e9862221220dec173037a08fe0178307062220940f4880f0ba621d20dec17f005d02fe0de8173000e02fc58a86d50a420d120dec173000e02fc58a82c30cea2f6c3258bc5005e2d9c81a8307150622fc19681ef03be02ec3bb8bab01621b54758823f11be06f45c8423f8cce191c7588429116a237c39b833903723dc445e40bf82e6001c5ed864b178a0c4419f8873017e19b41a282bb1d62038446f82d703721a1c559805709c902fe0b9800717b62f141888873067e192c5b39035060e2a0c75888df037202fc55983a91756142c6248b90838f0c1c413417382e616ac0178007060e209c0f481818622177440841738b56001c0b981c703022e745e7823f16ea1484174423f896e16ac00382c3005e112c1838a93117e0cb40f48eb1165e02ec47586fd1a8e056474441818cda001c01785ab030208fa185c44107221eaa11fc307047d09fe0848152830305cc0e381810a4208c618385cf000906062d5802f000e060411885dd060e275c0f48a508463144c13f87630eca393c46a4181805e16ac00383070301071e333823082e705cc0e342e9860e2a4a0e3c5ab000e00bc1838a9303d2177450541738cda0c1c325802f00ba05fc2d58007038e3ac453d8a3314c20d6428987c50f8e1d94364827f14a2135c06d8c0d02ae06840b9427f8af6320a0e3c5ab005e001c0e3823f94f607a42ee89f4838f192c2d5802f000e071c10c8a3314c222ac19f8513044f06e4559421989ae038421d83871809071e2d5802f000e06040e388ab03d2177444c41c78a26192c2d581b9201e2acc3c1857b067e1d941138afe830329840f485dd13c905fe02e84d1205a04f60d081a3200900be156813d02fe1a9c017852f1db500be003821905d20c3c336800704320ab40bf84d9130a24ec05a81c70d4e04f433a802f1d5a148456b80bb12b209fc5e08763089e25cc27a868882ff001c0bf82e9000e104c0bfc17f0cc204f41a88007005e33fc5db8cf882ff0c3c003817f0302071c003813d005e148445f8eb115ae256405d888d04fe06f60dc866882ff001c0e38f850b56001c2dc813d005e148445f8eb115ae256c05d83bf0cd206f209ec007027a0ba40038413027b0ab40bf80b5088a0f8409e81db835e06842b0417f800e10b4003817f038e08641878987000e08fc2e881da847f001c01782ad0d46110437885d312060ccc1aa813c8433001c0c4c5ab0b72173c4c7417f861e001c0c4817f0bc224f44c2833f163e1f2c357833f000e0604336802f1d62223480780bf0a16101c62489728313192c0bf85e1000e16ac2dc893f067e1a443e586af0b56001c2dc833f1f0a19b40178eb10312403c05f850b07e631244ba417f855a3d54003842d055a0c2c34e82ad0616185c3cd8007038e00bc09e817f067202ec0708ad7047e09fc0c08aad043104f6003802f1d5a22d45d982ed027a04fc031430b800e10b41a58355061500be1bc83450b6600ba1bcc5ab0b7241aa185c34b000e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c2c1a086650ada07dc00386430cda1fbc26c8242805f001c04681f1000e0024046823506820f84353844502b600bc8408241021e3e9c17681a7034206bc70f8c3901dd056e11a80458cca0874022408d801201f615483e0808b043c1794037838a0532004c007006e08d4087800700fa1e7c3178397006e08d400b81e11c9a272c00f834105e2023400482f300061ce2004c07d000e0d0401b8235003e272c1cb801703c239343cf862f05e2023413884d7095e0d9419c81f103da011421b83f5035e0e9c74f800903361a4a046c4c902b501f6003803703da001c01b8235021e00dc00381e1046a007c0b28491032e001c01b8235003e01140b287930a720fe41a0808d0532136c1388033002e08ac16c8009081638e403e8169030501f671f840300fa369a0c1cde900fa0f3413c8182832f05940038037008a0d04333823502220bcc431801708be07840d08257035e358c04a807d067a0f143cd86130cfe065a14cc165000e00dc11a805d020a032c0e0814c82cb00dc00381ed000e00dc0f88165000e011420583070bbe201a138ce8d187a18bc8014257834e218a0b2c037000e07b40b241a5895e018a0c1cda71ada37a48118dfa82cb001c01b8235020a07c402e808d008a06940b28257029a0554257818284af095c1df41838176007c138818306fe1ce2138cfff077d05960038037046a02340f881a500ba0114082801f086e059461e815302aa0dfc05d81b30cda0fcc3c1854b138905960038037046a007c02283f5086e02341b2810503e212bc1e58e8d0c763ff419c81af034e0d244e8816503371f2c35789c5033615120d2c1050cce029422f81a30f49060e1b2833907e63b841fa87c50cfe09c44e8816583061a4a046c007006e014e1a0839c806f001c02980370f3e02340fd834e8103088c1764037800e02340fd81e7080e007c7978007011a07ec0f3840703ee0d0401b832d05a63a2201bc08d000e07dc58781fb008a0204029841303920ab426d81e7080e007c0b28341069e0c2c0d28299077a00da14cce8d07ea420c1e68298834b06941f4430b86221f842d987e885330724122812b0c620c2c0d782a90446069c2ff834910a60a62156c007011a07ec0f3840700a60d0433382ac869f0d3c174441383f6079c208c0611d1a0ae660b8105019a0ae2203cc170b7d0ffe1838cba87e71d9423889c287630444008416582ca16cc1f983b109861fd21f9c4bd1d990f1e1cb84d706a101462b8822300a10ae611182b8877f17fc30b43b196be16cc4ab43a99dfa24641a28914869b3bf448c83b112290ae66cd828983420bb20b8c3cd07961f5a046c007008a0d34143406185d204143c64053800e30b41c4808d1e5e19940038045068230b404683891cc207dc02982551396304c03084db006604960e4856d0cca190c14a8ad31f3a02cc05b8ce71322004a030c3b900c23be40d78fee811b1fbc029c007185a0e2433280531cc203340828d9b03420492029c0070ada30b4332825500a605c40e08289054619b40038c2d0cca09541a08295011a2b4a144c0cb1f9d02360038c2d073619941a081fd039e0232138c1af057105c6336817084ab0f0c0018c6882e3001c1a086650c8615b40b882a300a6090e08282f30006082e14a8f9d02a505c60038053139630b41cd866503fa0ffc0e78c69078609fa029c0071396014c08b8c2d073615b433285830682190c16c84af079e0f04634821f182e047c082853901723e741788d9b02bf0ce40d98efd0c9624640cd8ab281730954138815f055501161a083930dd21bdc220862f0ade01140f681f3046a0b6c03c84e901720f741e9824320161da205cc393088201140f981ed0dee15bc16d807909d204b411a80b90682136c1d4814520ae3be20a2ce7f09320a4a05cc6f70ade18bc220839300ba1eac6f9840d09a209041448616808b1bdc2b8856f0c760e4c2208341028a011473081fb03ee0b6c2a6807907ba37cc09684e9050639fc1d48171017101160a286f70c5e18d431d839308821ba41a086430022082c1d483dd07a6153402243a98752136a105c20b025a0de21d4c6f70ade18bc31a863b0c86044424e901b1be5051637b856f0c5e18d431d83930882190c0a283dd0006103480d41458dee1ba417484d10dee15c42b784410dd20e4c0828145004600ee6f9803b0ed2106a1bcc0ab007e03aa1a8ce071d1a18ec2b8814a85d318f4174434f821e1e32185c1c905da2ecc43041d39d1a074c174c62f04890b0e730856f07dd0ab60888244853338c471c8e171c42386c14c8e4484af06847ff42459d920bca113c513201d01862b686650c862b4c7e5802b091a0bca003c2ad00c21a9c05f8006844b3a447ce40bf8cc20d5429784ea805f11740e54007817e0ab4030802f1e16001c11281cb00ca089a11fc42b209e2d4a113c3110da508961888061055a00bc78580bf08ba133419886d28303304c81d83dc817f0ab4030802f1e16001c05f81cb0301086633a82248397111426c80f59a061bfc3d540bf805e0ab40308f0b099a0cc407a40658bfe373a030c065055a01840178007017e07340e586710d461cfc59f41cb8d46110404483910de21da412383d6817f0194030802f044e072c05f82b483971984338864705763ac40e584db1d7a105c0ef86dd0e6e084e00183d8817f) (ReplayFast.packedGroup 6 0x11041c986f70de23e1c2b782da8457110420d827105b506d65c382808313001c0c44009845606d400481fb03ce101c00f8f2e85332a9414ac63d057e0b0479040098012001c7458f3c801308ac0da8009000e1bdc2b78f2f0c8611041c980730dee18d431e862f0ae223b413cc17d154a07f20bec7ab00ba13440be4271870610e20acc4410e22140c1c881590111093e3b485e88313062405441b584e2093c0da8b3f04e3093c1158441046a0e4c00f825b9e6a0b6a127c00706020c3c1274257879a081a127c9330ba623e2121c399070e3f3206dc8ed00ba036c26b905084432a940b041718702155a0b0c0071f8d0026004816102e206d60f883fe82cb0cd40b2417182c22cfa004c009005208ac61683891e5d05967e6828305ad0586374822a8257198c0b04009845606d40f88007001230b41cd83891f9a079c20389cb055208841f0812b05ae04740b88fc6825703340558f1709b60724583812b02c908ae003820b860207e60fc89b10b9e26ca0fcc5d30bba2b7a0c1c2bd065a060c15e832d1d0e0c8a0e9c007093607e42dc81d3067624e20fcc0070bca16e424d4187800e0c040c341d3928a16e458e41b59eea1ba41ff419f89ae25da0cdcba913aa174c5b44197860e2682051c441072202244bf80a2830f24e42dc8ae482cb0c043f8400983ce07c4616804320f215b43218663001205941ab8fef0c82117c36e41658cea30b4021856d0c86198c0b24183834e3a220b2c3711e09049635383ec805733342cf4029800e0e82004c647041e0eec7e64007805600240f8800680130494014816500120d5400486a30cc213ac003834105c9056e08782f0817f1a9405f41258012056c16386610249056e003823500550496082835505e1026e1c68e8c80a30d541904029801200ac0038661043a15b4338864308123434014402b8056026c0048051000e0494188830f02b504960f382bb0cc219c432181250afe1b747ec82448137014400381f7013506067ce80ec80a300ac028800700560c1c00286e90369026e003802b13f9025e05982f080a30c1c04b402b8012001c02883550c8619c4330857f0682190483c8245016600ac17740518012001c83c835500a23a32017c09b005d025e6828096811b0e3c0464169872e1ef422b811388b200a2007c39700ba135c0b44009800e003c0f883070226001c00781ed03e20c1c00280090ba626aa0becf5707ad046e333811b046a04440c34165860e178c2d78826813717342ec8a0480c315b41b3402983c207cc011400f801e00240be8029001205f40b2800f82fa026c00381fb03ce003c2038061019a04140e28d9a82fb0024003809b0dd207dc2aa411b872610fc04c80a39cfe0f4a04dc30f0012028c3f7800f09b2001c616838900861f0c2b686650012190c04d82a30cda090a04dcc2d008615b40fe821f07c500a62dd85b3062621f2007c029006a017c003809b03ce00a401a800f0821026e004800f0136003c00480a3860e025e48e85af124100a6004800f000e190c01484af01460e5c04b8ec507b205f415d811b1ead05f61cb817d02d1045e010811682fb0e5c5a384c50a0a1e7c1a8837905d1028e0be80a30b5e0f9c4be40a3814626020bec5bb0b662f3425e8b7081733ab434380a08053001c014800f072e02e20b2c31102b5046e26484c51d8a035416140b99d1a0046317863d0c6a18ec321801103560142014c009017200a408d800703ee0ac4583415b8ffa16bc400411b82b60024007811b000e00a405c816507262c0a0b2c16509b605a63d48c3c82cb07ec0f382bb0cce0bcc088840682b700a400381e7001e0ae40078029000e04960fd806080531fbc004800f01360024007800700520e4c581811b8236265a014c00f000e00a407bc1f900c3018474640298012003c00381d301ee0434014411b8b5e263a08bc01f0036101a05cc00f1d91026e2dd85b3060e2a3a017cbe90ba6281a014c8e11dfa0d343c385d30e11003e00389cb000e056c1cd80b900be001c0ad839b07121f0c3328fa7000e190c0ad839b0ada0e24004802f0136045c05c84db052a3f841ed87c30cca0b6410f824f0046047c0078f9d016614e408d812503ee00a2092c665000e15b4321815b07360e243e1821f001200bc04d80b909b6045c14a80231f3a059456686e9030204920b2c007001200bc04d80b909b60f6c12786650ada190c0ad839b07121f0c10f811f022e0a547f08023016614e47ce811b001e0b64014c029009e3bd205cc009000e026c08b815b0cca095405c411796c616ec07ec0fd033d02e6003815b0712199405c811702bf10347304117800e15b433280b90b3e056c004839b07121f0c3218c6904b6163c04d8d59067219ac1d488e08173001c0ad839b071215b43328643043e008c082820b000e19942b6864302b60e6c1c487c3043e047c004809b0a72008c08281170b060b641e080b902ca07dc33280070ada190c0ad839b0712008c7ce8fe10f86047c08280090136366c0af813082cb1994003856d0c86056c1cd8389043e008c16c800901361f0c08f8539022e160c08280b91f3a07f40be81a108a1056e6168006813719941dc85a4805314e402782f710a637ec6f48d6d1c7e00a404d83090ddd02362b683a301f100be00380090dd2111a004c0090a46001c004802f0266)) (q (ReplayFast.packedGroup 6 0x5360ef8647116a0744086824100060684103814d03220c9211fc84d0b9e08fa185c3b506150c9633382bb0c8e07bc45a810d035e027c148802306ee12b2135d02902b1063e0c7857704d5036e2ea80da84f702fc13d432389a6149214ac32d0aa1061e298865f0d5a0a5433f8186864311041c887c8863f098414c416180ee0582171c3950e2d0a6678f832284f709ec14c82e284bf0e8c12f430b8aee125a16cc2d902722f8a17bc07314e50bd65e985d913f50bb65c1908685cb327433742e183d207c40cb8fb2859312641704177859205da16cc5d70baa2d0a045ce4d011504d60cb818c824f3aec16c4123824e04d40918d56824f375c0938d5c8417082c5b642998bb2175440789bb13aa27b44f9804d112d09ee13d829885c7204c44d89bf13b627e402689f085b7063c011427589920e1c1da83d884270edc1b882130b4506ee0dd827485b30b642ec85d70baa271a16cc2d913fe177c5a042d98bb617744e642d391e62dec5df8b2b110a01345e942c98bb217745f1424d9dd20934287850d17450b0650985d317dd0a662ec85dd10ed09ee2ec85dd11c62f2458c8b6b009a2eba116ce19045a388a13cc1e303ea05920fcc2bb0c8e06040fe81f8827f12b409f84a284eb310c1a18022847315b400840839f9a020a0dfc03f1cee19040df856f040108ce11c822d046635a211ccd650472384a134c26904e9006e00f801b01d9082e4728b1b15c609ec5d841fd85ae00fc73741f98b260bca0ccc66103f9065e180819703320c040fc8301032e09e418781e9126501ce180819700e6066679e830f03e224ca039c301032e01cc8098aec80e7065c1808299156e082c13c80d9033201ca14cc301032e082c2ed8adf04f207c414c4279832e3cf2039c9b30bba2b7c13c8072854310fc47a4197832e0a840fb8301061e174c0f888f885430c040fc81970b9e07a4054419786020a842e98347032d0a862e78faa852b116c32f82a084f3079c0fd86470dd20e4c14a84410dee18d43178278857f11043d540578a06015a15cc4cf0a56111484341fd8d4613aa0bec4d90dd20e4c04c843f02761da479583d480e7190c37486f70726110431a863d0c5e15c40398e9702fa07f2050c0a1149212dc52642ad88620a96164825d0651094604d8e60847719cc27a825080e308ec038428f88823a5a105c20b1f8d08162b68204851b163c256423b84760e3c797425f871e3f32072c09b1e5d034e07280d30f1909666488ff5181d01c6073823b008601c2105c8ed03e2082c0f488ec844b3a445ca4221844a03b2107c6a30ce231e207dc6710d4603ea0b3cf6b02cd05ee31b817a837718bc24f4199866e06620d8c64f0a2906561b7828c831f13e41f8409b8ade026a0c4c647051d05ee31d843282df18442e788c50fce06ec46d41679b26229a0abc1e902ad05861c2813a82331974338811882af07c4202820a8117022c3de4119999a046208ac5731e6103266fe8dcb1c2203246b740f186a62e0c152408b87320e1c1cf8e4d19c900be22b839e8013002407885af0b7600bc18080f1000e16d42e68ade805f173401786e9011607b42aa402f805e07b44c7410388ae3982078c009000e0c043168009000e03c421e40ab89b210fc05540f1800e00240f8893481d7157c1e5855c81b7097c5ab84c110b502ae1c987aa8147135c3d540a1897a12cc52e408b8b9a3fea044c15701560552013cceb063d00260048027011607a4081403181461c4428183910112135c2108769098d00a626487d8804f0024018802700520ccc0f181f502c239344e48387205d020e1cf82d680b30e4421040298052009e00481e9004e00c400380a309ae23b2013c00903d2002415380270c3219fc018800703d60774726805911d9019e726805901d6008c1c380a080b3135c0418480804f00240f48031000e036c003805900123e4c1ab8f0b006207ac7a281dd1c9a019c343802702f6020c0e480eb031e045405683f50362059c29c408389ae16342184059801207a4004832f0cea3c2c018805903d6020c17a860d03ba05bc72683b7070e0df47ca908880b30024018800703ba07ac02c81a1035606bc07888ed1c9a135c0a880cf086233341db819480b307ac726832f00b2030c66683b7070e0df41fb8179064a0962018c0310312022c081800883a73a745e08b84806300240458031031207d40f18647000e08840b283b7041d062600481e90115061e0d584ea811700a400481ed011504ae1ed83dd076e0e92081c1f7031100c6004803103da040a045c0070115040e0188009000e07a4045cbad1f55019e153827d03ba099a018c009006207dc014403180623e4c0c4403182c2001c004803103ee0e8202cc32f003e005c0ba8cfc8063001c004802900620f8426c8331030e016429481d306ae0fdc1988445000e19b40548e271c5216e420085cf129d00c60c4812b001200a419980070116019c2f08d11055a0af400380a9005a14043e382e30b9e00c2033c18703ea0af41998617088201ec13e81d704ba16841db80230db2040c0ba80671c3e167a0c3c2bd18d60ca2045c18701160ab600380a90b720c04497408b83a6022c00380a9005a146c3e2857b0b9e1d94641803082570584014800903ee00240038029031213441dc812b03c62e2a14cc29907410a060f3840684e3) (ReplayFast.packedGroup 6 0x13415d813f0242139c008833301d20c2a008c6470ce2013415d813f0022040e273866109c500460088119027e049c074845700e311e40384011809a04fc06a82bb0ce2191c00884e71cc1004609f80d5009a198415d86710c8e00440818640802300440264119809a04fc07480d50576191c23b814d06f604620a6c04d027e11dc0a686710cc203a40abc0190c8e1c2a0a6c04d0c8e19c415d8661027e11dc32080118032004209fc04d1a4a03d609f80f50d463e0c09040f582da03d4374813e81eb03d40b64149800e1fb207ac01903ce013433082bb01e904fe0268d25026b2cfc09090790aa90486026866101f70aec00c80f081eb088c7d340f19d923e9a039c54d012609f2038cc3d0032017a037c0bf009b013415e832d053201bc039865f009a0af419686710c8e097403881e903ea029c1488737170604fa06cc29d100625bc25c898280e701340cd8072812319c4175407380e600640cb807101b20bfa039c04d00e6024419686a3057a0a64037826f0de1029e06680dd0045024600c804d057a0cb4038829903ae01cc338864701f6024432e806f054a00fc27882b3019a1b6466687370b4e029c078409181f6006402682bd065a01c414c81d700e6191c2d4806f054a161c0cb84f104de048458380f505fe0524048822c81eb140c07a839106e503ee02681f70305029e33f86710d2e0a6c632841f02ea1b72048c29f0b9e029a039c04d057a0cb40f4806f00e2038403980fb0a12111426c82ec80e701bc0cb81f705b101c645f804c80df060c026c04d00320244107807100e601ba038c1f70122013410782f680df097c05482fd1571016e00c807080af3cfc76c404d80de197c04886a3009a02447c9809100de07a40cb801900b6015c0f88135128208841354135832e264c49b89790cb2113411f405b812201bc0f482b9032e016c28480fb14e5016e03781e9099603843ec84530c8e016c2798243070e05bc01181d51729016e2bf805a809b14c427581a703562c940ab400980120b4c0a6804d0b6e22444b08983100612fc4c1880312f206dc74d404d91ca2f2c5d88b6d009a21e2048c019026a02441468135003207dc2ea82e0826b006449a830f00320a340fb83010baa24c2037c06f1f26065c0c881f7026905364a18b2b0b6e2c6a09ac06f1f2604d2090c98b0b9e2662080c9870bb6253a037c2370456065c03786a3056e05345608ac9155e2b6c45d8271024204041084121832e07dc090414d845608dc03786a3056e082c0cb814d0202250418f85cf02e105360cb801903ee053472e8b268417065c00c8999041604042e88952856f065c164801904760bec11f894103ee09ae2e782e0847f065c4cc8993126e250c44889790ace0adc0ae85810d6214ca11bc22b00de03ec27b83330ce208dc351818b032e07dc00c823f04d63cfc4a0426b92860b8c4c5414d85920adc0a680a8844b089459d414d85fa264c4b7896104d605344a940a79d2a2db2037c325045607dc0378ae30baa2bca037c019014e17540374325803208ac0fb832484e309c456443258152175449a431f83ee08aa13bc50d067609da171c2c9126e0b8c4bc431583ea0ccc185c1e301050b8e4c9896f1122159418a423f847e260a170c98b05fa2b8a164c2c91592195c57442c98cb2196c5cd42c18ed20f4a14fcb9f17a212c45bc41ef83de241c2ef8950853b0a7426184b70fed0a764b384bb0ff108ae00c829d032e08ac7cb82fd0bba26d214ec28d04420a72108c21115a90a760cb8a72851b00640cb820705820bf42ec89b484e312c456d4207840e2672135c0fd130625bc258896084bf21c44c5423f85fa2b6a115c1971332174c484422589622cca110c6a304e1082e4bc898312de14344bc8961112224dc2968942840f176448441f195820bf44b0412f825e273c2eb8a1283df17642eb88fa83d3006417f80191f8d077e32e86e70a560a320cdc3530be1064656c8d16803307a400c40518cc2014200cc01903e23eca0b8cbb1172e05c42868bca82e305c4105418f835e3be20c3cd9917cd05ce5cb8b6d15862f2a0b8cb1b06762b8a0b7c45f0449055e32f853108b6061c27584ad034e0b220a6c565089605c2097c5df0bb22d3200cc1e9003101967688b76803307c400c405b8c8e097c668401982ae0b8415d8019065a077c18f401985c205b459f826b05c20194333816d167e0aec32380191d622b340688ebd08820e141da84e91eb219dc14f401980ca05b459f82e1000e053433382bb0c8e110400c812f0c8e081a00cc44100320e5402d82e307ae064c185412f825e0aec323807908420e140b782df031e23620b7c6471d5a19ec0c88ebc829b019417081ef00f20532060c1a1018101960b68b3f05c209ac03240f581d20a741cf406582da2cfc03280f5039608fa07ac4af0066110407a406582da2cfc170816f017e01920b7cb3f02da11040b982e1000e136c0cd81c902de38420cdcacd01a23af41c283d30ed213a20b9c16d03960b8475881ef167e001c0b6817306ca19bc03c87b30f621d94727819b044208ac1bf8c83069508ae02e822a8443173c2ee89f71422279c1ac89bc82e70b84003816d00ba064c0ef8b3f08820aec32386611eae36c41bf83850aee1904224819b08d61a843dc866f189a193c0b98b90840f19e434382211d59))) (q (q (ReplayFast.packedGroup 6 0x2d6428985db1662110430b85e10a02018c3e584af0d5e151c80781b3119e2b2c065825881070464041835b059e19a2052c0131f19024e3c187c51201022e28981190af60d6c0d38b8e8107112c32b855680830104052407b802615e40c8402b80561354039c05d00cf0424221402b80e60064015808301be033c26b818300ba022c15381dd00f6019c0b0903c811700ac0c180130271020e26b805d04fd00ae023802b09ae3aec31f80508057011c00984d700ba01241c88711024200ac61e40478026042a015c0cf01be017426b8665043a04dc18b8d0d20ea33340158539049a011c155820307b901ce0cd857900263d840944071843a3e22037c0190755010608686671692134406580d700460a441da84a880370b140a540138036004c2e785dd00320c3c482401b860e3e6c009c01b0462001c020807100e6004c19981e31a4a00fc15d80190c8e199c07686df03fa06dc7c4800303260c6404f81f90376153c8064013846201c4039801b0666078c692803f0c8e001c21f810100260f8411e80930325004e03882310032004c037864b0082001c06d85cf061e1aec0e2896d17ee1ffa039c0b100e3006c11881e31a4a00fc15d8647000e03341b081c100e213fc26c843f070a01cc09e4071800e08c469281e303820d84066801b007e0aec00c864709b201cc0388579197d01ce3328ccd076e084c0b68f788083006c11881e31a4a00fc04540318cca084a00dc23100820ccc0f18d2500120064323800700360344071850700621aa40ba877d0326099c0394031807e06fa00dc231008201bc00c800701c600c4041801b036d020e0e4803309b6173c3088e1080630724004833303c6349401f82bb0032191c00380830b9e184465784e703161aa4220803081c70104058c2310032038a020c2311a4a03340708eb103c600fc05d80090032001c0e0804105b602c20e0c0cd007e0aec323813503a20a447de816d8006064a020c231003215e42e7804082cb199410e840d1a1a030a09ec2c108310296268813d014905563d184cb035e068c79b8003205904c635186190c2a0704084835500a205547fe819902621f0c04a83cb0a6a0fdc1be4161821205540d0819d18cd03b60b0816480e3002411d80e1017601c41b286bb0b9e05b40e2407180e2173c18780ec81ff088c07f844503b50716187895c80e30c3c03841bf888209620dbc66706660aec0fe82448203034412c408186720202071c5db027d02c6058864b0c9e0c3c4b840b1816219bc2e787b30f721d94357810102da038c5aa416d9d3a2f0418789648203074c187896280830c3c080401b8082078c0fa8d2505220aec1dc80070dbe006c0fe8ef9042a3024285833902d904de339813683630c1c6a14037821200da0d5c35501fd069e3b287250f1615f434a82cf08d21b8a050c3070141066e5328c0d070e116406140af9d7602bc04e418389ae01240908181819e030a0adc35502b505ee1838da080eb134c00c83911d76027409d82a100e905e623184e882eb002418d40fd81fa0c2405040218042092a051c441014505c6351905c82df3a3c1ad87c082db12bc3e041578a06135c1c540a38722028a0a6cbe512b1040e18881028297086c7d7413f86220c3c3f940138622004a09bc64508aa0a2c0bc413580322b5a093c4890361048622b82848233194c1a2400b8772002a08ac56d05d103d61438f0281db25b45f2895c81d30c1c72940e788a6132c0a540e396c2089c46640d3860e122a058c30f01f9024631d80d31e25023e47e85df128d01c6004801912c612cc4b8406f80120064402404d838a31fc0d684dc801300240378121009a19843388071027e034415d864703c60a0c36e808f174101c6004804d02420aec3238071022a02c2038c121009a002433082bb0ce2024409f80d101c612ac0384091801201bc02681210576006432380f501a2039c071809105a21ba4100406f809a0024090813500de191c15d811504f101be09a806f024201340048eb10cc20aec0f180e909b604fc16e80ed0505040e18787fa81db191c338821281d301348148008816304fc16e8283043e2762006c137001901c605881888013013400482bb00a100460218a0c8013002414a804c801304647c980710c8e013415d8011023205340fa80e900060ccc08186610ce20064093818101da07e40fe863b1df2077c29881c9001209a43104127843e191c093414d809a004408c80e9020605b2093c2bb022a0e7a081c661057619c4323856d040a07ec0c040e9809a349408180e90022049c0264103809a046400882bb0ce205ec56940e9809a04640088d25009a198415d8671040a114c0ab80e90205046600c8ec900e301c4008804d0cc20aec08c8333007e078c17981fd08a6132429b833c823301c4008804d0cc20aec33880190c8e0b54179811103fa114c0df4071809a34940268011039a013403880110232049e13d85f91d59046602680110cc20aec33882f302220b0a038c04d1a4a004402682bb0ce22e0400c81d500e20804081c043005101c62628011802204fc00c807105be04647c9822280e304fc02682bb0ce2191c081813f0c8e19c4026866101d2006408c82230042076423b8070802304fc0268661057619c4323801105aa00fc0c081fd06aa3ff208cc04d0cc20d8a008c6470ce2) (ReplayFast.packedGroup 6 0x1c477e40178026006c3f783c700e601ec03480010266041408a8e8d06fe320c3b18e4f003e005c0f28919008a198477e85130102020a034c9151fbd018e034806280f723847e14073923203f40c28fde80d7004c035407186720462035c0630b9a1e1a034c5d701e9018e08483d080c3050c111828880a3004c3f7403b8c8618ec31a856f0075011e0f28ec0808b008c111840c8077199c3e183b1004500ae111802a8037004c008847f002600441ba4013800207b400d8013002206f42ca401b800207b4000801300221654086801b09a22d2402e803b01e607ac675805107d500ee27083b5086100ae333808a802700040228f0b000207b4009801100561ae400880130ba23672015c0130022011401d800700560004023864f0189004e02280011e16004c0f680008027015c00880450002004c023c1710d99004e00880010b2a0594022801117962e5c2ca8bd900c2011c049801307fa015a030c0110146014e5a185d117bd011600081ed008901460d08088808f06d42588b6c80271d9432b8a890fbe1f745b681730962112c009404580221ad42fa403b875a2e5a015cfa91795003e04b864080030114000800f00c1000600780010056038c2ef8286805700ac0088001001e00ec23f402b800201a4007c0450056003a022c00f017e0004023812900023a7c008906d0fde001c007804500a2099406581251b9e1784728810f06723ffa028c0010bb2011a022c001002241b43f7800f095e005402280d2808f0c1c4034041887e13fc1914001801e000403e804080030004007805108ba018c0398045899a046a000c05100a60144023800f0d4e01ac0e583e1088a00040e18c39035e06b47ff4001808a0002023c10b001e0144055812e8003102c02383c901de1b04000406b80a205a40074051801e0044544802b1e5101163748044800301ac03f8000808b10fc04c8393049e39b2007c011001e01443f7847f01c60184022800f00a201a607185d90211014600780510fde0186268820c80a3003c008807b06ea0634022c0d70077190c22086e907261bdc04d87570c7618d4317878d203600ea020c07b0bb20f42007c01100e2003c02080e91f5204341a080c110c501060078071002203a47d4834100a201c400780111f5203a407c8d2f0142416c00381b10f661d9411a810500ba01145e0400f801e19840808f7500e1003e03880070082003c3338061068208d400b801f02220fac17983390182082474f81c7056a109c2f6869a801f0104038800701da08d40078a691d3e12dc02e80f9020a06c47db87b308961d9423680458b1202ec8488068801f01c402080ed068208d40228007001e02840d887b10f72393c3578901018d003e1888365001e0e5c3cf817b206e02440b38e8e81db0c1c038404180e2004483680ed0036055402040ed802239543258007060e297c062c4b70a2605ba038c01101da2f2c038834100a218aa038c01101da2f2c1a0823500e2199c08882f1018218aa038c01101da2f2c0988235068229fc4fd862b00ba03e40828071018904c617a80ed81da04dc11a8017003e04441f580c1026104de0768011151205fc79440ed81da26b42e9800481db03b43308fb302030d040ad823481db06347d98341046a04c402e80f9020a01c408080c58ba629cc0768441072605e40624101942a04044f48a09141e277424382cf0a26159c66b844b17f104c602385d300c504a62ef840a822726b42ec8a9a8217098c2ec804681f3135c0078ec51a1a07cc2b681e101f104261838e6681c70c3c47b40cb83c207cc04d8022818f0ad42e9884e817b1944559407b875e26b200ac1210226411a009c0bd018e0b3c64180150dc50046065801101c6004c15d84d9083a000c033401381960044004852300f5004606580111a4a07d40f180130522038c1b0810d116a04d41dd81af116d004e06580111a4a02ec004801301c603842e780ed97e22de45cf80b117a103661868840804f036448440118196009c2bc80ed07ca004445a81d1039e01b600180a701bd004606580ed1d62004c0138011001201b445f80bb021101b62ee889d13f628544f489dd156a2702008ceb100120aec2bc852101c20b5c343810b002201b2085c5790bba22744fd8a1513d2270419f81b9090e144c55984af013a04a2084c5dd020327ec50a89e901622772076c027002603b42ee890881db177406cc30d102902964458983133e029406c896f06da250a06dc99d061a2212036c66500da036c17740e3804e004c2e78881061a266206fc2e71fe1036e117849281af177c07a40cb804e1192062c8ef018a2de2058caad06b619a2052c6510ca625aa04ac15d14e9022e163900a8107121c34940738ba2102a013c0270032004c2e780639d0a0012023c815060a26b2013c02700571364039402782fe01ec02e802b0032018c3518047054e417430c824906aa07ac0848051033204c416381a3004d011e03d806300ba011c220907b0356014404a83d7070a0e543e1406380f601740158013014a0a9c0b281dd03d6018c04185cf17a1020e02e801901060dfc1c080b120d22dcc1128b33169e15945f6808a81634174220867f08321da46d84083854e017400c85cf0bb6020c2208617034a17845f88b9f08c21402041ca47168a08945998b4f0aca020a031cb6516fa)) (q (ReplayFast.packedGroup 6 0x6401a899c805f0e4421f80411da2085a013c4d7001d006e00d802f1eee003a00dc02f004e00640f08f5507c23c2c13080310bfe30b40f98241048e0e240d481af035a021c00d819709de048c01e8bdd105900f626c8fd08063009c83b852b0061009e013807c805f00bc26c800e805f068c222802e80770004311403585fa007a018c1cb001d007e0008a27003e2b8c00081f7136a174c577401f8002173c577400f8062003a00ec0010879004600e838900223984012401d802200d42df4011802200ec1e1801f003a041c67d8025014e068c6cd403b803e007400884d1020e3a3473881a302a2029c0124037851e00ec01b8acb066e0c740568077008e0e3421a8ba10f2a00dc19b816b063900ee1578c1e806f00dc04d804707f6068c149403787262e82019c001015100be3538619006600bc00c86a7045202141ed83dd05520dac02181f7074900ce0178019210e2c22018c019002100be843800e805700047d5402783ee0096000841480372fcc195401792860cfc4cf40138002002420a401180020aca007c00113dd0036000819680170d5c012400789a60272001c43f00b1000600082bb0006199c003800b0c6e18d4712800d002e079c33986e9077230b438d8c17031e0092006c8b503a2087c0d780a7077622f2005c00700060004005856d07dd002e00180010576191c0038fad002e22d40e8821f00d9001e0008003000e0064005863503ce006c746400b8002001c001800b003200fc0f3803b07dd002e15d80190c8e0b5c0f381fb0cf600ec04f40078006000409a80168007000400c80270016001c0fb8c2d000619dc7f782a90c3200f412b4003804e1994003856d00020aec323800b185a010c0f3811f03ee006456986dd06e202340ca80b30812003c05b8f2f05ae000c15481a1035e1a0434380df00f2047463d840f0aba00cc4c8804a800f000401382bb00320044009841d0002006400880270016004c758800d0c6e199415d86351c4a02ec00480e100e219ec0378003000e014a006c00100220064013800b0026002415d8647001a02ec06e80cd01c233340c48071016a111426c823d006204ac0b181471579003600880010032009c00982bb083a000c06f842280170004004800a800f001c0c9400b808a000400c803703ee0ac401382bb09be000c0058193001a09b2005c6650ada0aec323821f03f6047c5698f9d005e002c015400d800e0032022c00105760b5c33d803703ce009c2b686650c8e0114616838904aa305c0af80df001d011600082bb05ae1a1c33d8681006e079c013856d0cca191c0228c2d182e003c0d081af01d5011600082bb004e00dc2b686651f4e000c71281fb03ce393456681f7059a136c01981c90dd230b41d98c17016602dc02780c91322052201bc0010012005c0008027057610740008019002e00dc07080bb00e2000c033801901c202ec26c8070806f000400480010576005c013841d0002005c7588045000600da022c0110032349402888bf008a17641ef404580d6262a00bc017000100ae2fd8cdc804f000400c80271d620aec56680d101e2005c0f38c171c91009e0008019005607dc0048045017607ec0268027000e0d9414080d5019a08e409f8e8d06fe01542ef84b480ab0b9402f4027809a000401581fb008a07dc00c8281019a009c02a85df01b1017e187808e809b00ac0008393003208e47464045800200ac0fb82bb05ae0114026805f016a04bc187801903dd017e0fb817c809b011400082bb05ae1a1c015804d129207dc00c806100c60e4c02f4063827e07bc2eb85df0626204a030c0270bb2036a02fcf35027501360228001005607dc00c807d009901562ef8952809b03ec31781e703ee006474682b107260f3c0f78223160d0116026804500aa05440a9800305110116000802b009a079c00c8061008a18bc02a8d9b1d190156000802b009a079c0fd8105080d0116000802b009a07ec0f38019022e0112026c00105760b5c340802b03f6079c45f800903ee006402684db006603ec31780631d1a017c111805505522c1a02fc03309b60ac4764805f0465018e0e4888b014a001c708404d83f6079c1cb80b88057000400c8011001200ac02680691a4a02ec0388063061e014e11d800911ca2e5c5d880730432014a039cbe7030e050458d40639316001c0314071802201c41878be7172e2db40588bca80e325a44bd898d01622562034c011000200640288069061e3eca034c5d3130d01360008009002e0aec00c852101c20b5c69286810d0e01a426a804d207d01a6008805100d20c3c035c8e517ce2e5c0c38bcb052e146c0dc86b280d325a44bd888d131a262c49e89850a2606e425b833f017900ae0008009002e006400885a90056349405d80e100c60c3c0c8402b8002004400c802b061e05da031c969131a05344c5405192060c3c500402b920617644c4401780320044009c10313160c3443c400180a2005c26c80010022004c01580630cca30b42b6834104aa0a8c082908f0111018e0318013002e014400080110056079407f40638026018c0098051002200ac000839301ed00ae23f8374803700ac60b401780261fbc00b835f002e004c00d87ef00020d040f28fea802f004c00d806b0fde24640008069078e0d04099807300f6041408a8e8d002e199483c825505e2) (q (ReplayFast.packedGroup 5 0x7c00c852101c200b40248035002e002c011803d202a12bc026836900a5002e00380030056050402e40078016007c02f8051000e176c019400b8016001600385cf0009002e005803b0021002e005800d00ad0046005800d006200a2006c013001a00a400c80450726004422082511be60084274400d806e00342e98004802700142e9801b0026013c00a40138026039400081f70072011c0178041007e009c129403183ee015a005c00b0061006e005801b0061002e2ec8055001a1804005802880ab175400380550baa00ec003405583ee00a201dc2cd009d002e00c801f00c1000e001800b00bd00ce019803a807b008c24084f7007900a600285d30b9e00a4027800680670064019402783720162009c005002600242e98015801a00a2009c01303da173c00340058002015400f82f9004e0064002400d801a0052021c00d00850136006804c808b00340224031801a00c200bc00d002d0186006820680bf0034539405d801a224202cc00d113901560068aee80a700344c14049801a267a023c00d13b9010600689fa807f003450a4039801a26d201ac00d128500ce0068952805f00344f4402b801a25ba014c00d1359009e0068998803b003400e81130bb20052011c455007900860a283dc802b00041934007806600640114003801e0034013804901c200a4281839109ae0d74224800300a600043888021000e135c017802b002a00fa017c04900523b44190402b800e05da010c03d006a22c451b8a2714ce008413b4007809203840ab839103ca008c26b802b0049000e00180070052038401780750049000e0038503000600e42698121005202bc18a802e804f009c02080550a06014c023405580ee0b2a020c4fb004f014c1c88503001e009c0208121055a0192029c02712fd00f601e801900aa014a02bc4410726026c12d402f805e001a02ac0010032007c4964053803e25e2028c1f7009f00041a3404b91a607b40968158803f0bf4181830f003d011e013839102422dda020c027013900ae15f85d5003900a67b0800e804700ac0208a888043025451b400b801e1c4400084530016067c81783f70046008407381e5032e015a010c3b5008e0082011c05d04ea002c0c080288017002c1c3845309e61324322804f1cee008c21881070096054a027c4c9009e041c0678e1f035233ec0ce83c3029d013e1c3845309e6008c06181e30049002e38880010cea19c43398679168e1c6c005404d912206e44c1404b87860f3c81340478ade3d32022c191121a00dc0c640438d32049c5d1402d800200b2020c0011d9d00fe0008bba807b00040ff4035800209ca018c01d059a) (ReplayFast.packedGroup 1 0x402880048003000c004800080070014003805f003a012c01240018002016c0034001800e000c0008043001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32535 : (runProg 6 (evenMask 217) (s32535,get4 s32535 0) p32535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h79 h82 h96 h100 h116 h117 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s32535 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4765,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z913 82),(R Z5301 u124 124),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u54 Z1927 54),Z5988,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2878,Z7436,Z2878,Z2878⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4899 u117 117) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1135 7),Z5402,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,Z6252,Z2185,Z2185⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z519 u15 15),Z5065,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5549 u124 124),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u126 Z2390 126),Z6580,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3469⟩,⟨⟨Z654,Z5175,Z654,Z654⟩,⟨Z1729,(R Z5792 u117 117),Z1729,Z1729⟩,⟨(R (R Z2607 u116 116) u118 118),Z6893,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4791,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z964 u67 67) u87 87),Z5321,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R Z1976 u118 118),Z6042,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7727,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4938,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 Z1200 32),Z5421,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2233,Z6324,Z2233,Z2233⟩,Z3263⟩,⟨⟨Z551,Z5085,Z551,Z551⟩,⟨Z1487,Z5578,Z1487,Z1487⟩,⟨(R Z2425 u15 15),(R Z6648 u116 116),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3551⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5193,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1757,(R Z5814 u124 124),Z1757,Z1757⟩,⟨(R Z2662 u116 116),Z7005,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4857 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z997 82),Z5368,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u100 Z2068 100),Z6090,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2964 121),(R Z7844 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z453,Z4969,Z453,Z453⟩,⟨(R u121 Z1271 121),(R Z5471 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2258,Z6422,Z2258,Z2258⟩,Z3353⟩,⟨⟨Z577,(R Z5111 u117 117),Z577,Z577⟩,⟨(R u32 Z1558 32),Z5740,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2463,(R Z6696 u116 116),Z2463,Z2463⟩,Z3620⟩,⟨⟨(R u79 Z785 79),(R Z5233 u124 124),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1846 100),Z5836,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2691 u36 36),Z7158,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4876,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5385,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2126 121),Z6172,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3057 121)⟩,⟨⟨Z482,(R Z5043 u117 117),Z482,Z482⟩,⟨Z1358,Z5496,Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z6470,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3413⟩,⟨⟨(R Z620 u15 15),(R Z5155 u124 124),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5770 u117 117),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2505,(R Z6791 u116 116),Z2505,Z2505⟩,Z3696⟩,⟨⟨(R u82 Z894 82),Z5278,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨Z1877,(R Z5859 u117 117),Z1877,Z1877⟩,⟨Z2825,(R Z7263 u116 116),Z2825,Z2825⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4773,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z5305 u124 124),Z917,Z917⟩,⟨(R u54 Z1936 54),Z6008,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2888,Z7458,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z310 7),Z4905,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),(R Z5406 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨(R u79 Z525 79),(R Z5071 u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u28 Z1409 28),Z5559,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2396,(R Z6596 u116 116),Z2396,Z2396⟩,Z3498⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5180,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1741 100),(R Z5798 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2623,Z6897,Z2623,Z2623⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4795 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5326,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1987 7),Z6054,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z7787,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4946,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z5425,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2239,Z6332,Z2239,Z2239⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨Z555,Z5091,Z555,Z555⟩,⟨Z1498,(R Z5583 u117 117),Z1498,Z1498⟩,⟨(R u79 Z2431 79),Z6656,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3569⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5204 u117 117),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1779,Z5822,Z1779,Z1779⟩,⟨Z2667,Z7033,Z2667,Z2667⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4862,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5373,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,Z3018⟩,⟨⟨Z461,Z5013,Z461,Z461⟩,⟨(R u121 Z1279 121),(R Z5479 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2270 100),Z6432,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3372⟩,⟨⟨Z587,Z5140,Z587,Z587⟩,⟨Z1568,(R (R Z5748 u117 117) u124 124),Z1568,Z1568⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6710 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3644⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5263,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u100 Z1853 100),Z5840,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2735,Z7167,Z2735,Z2735⟩,Z3884⟩⟩,⟨⟨⟨Z247,Z4883,Z247,Z247⟩,⟨Z1076,Z5389,Z1076,Z1076⟩,⟨Z2145,Z6192,Z2145,Z2145⟩,(R Z3069 u124 124)⟩,⟨⟨Z486,(R Z5049 u124 124),Z486,Z486⟩,⟨Z1385,(R Z5501 u124 124),Z1385,Z1385⟩,⟨Z2336,Z6484,Z2336,Z2336⟩,Z3427⟩,⟨⟨(R u79 Z626 79),Z5159,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u1 Z1672 1),(R Z5775 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z6835,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3713⟩,⟨⟨(R u82 Z901 82),(R Z5283 u124 124),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1893,(R Z5863 u117 117),Z1893,Z1893⟩,⟨Z2829,Z7287,Z2829,Z2829⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4779,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R Z5309 u117 117),Z938,Z938⟩,⟨Z1954,(R Z6024 u116 116),Z1954,Z1954⟩,⟨Z2924,(R Z7484 u116 116),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z336 7),(R Z4919 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z5410 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,(R Z6288 u116 116),Z2207,Z2207⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z535,Z5077,Z535,Z535⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5570 u124 124),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2404,Z6612,Z2404,Z2404⟩,Z3505⟩,⟨⟨Z699,Z5184,Z699,Z699⟩,⟨(R u100 Z1749 100),Z5802,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2652,(R Z6915 u116 116),Z2652,Z2652⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z977,Z5334,Z977,Z977⟩,⟨(R u7 Z1995 7),Z6068,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z7827,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4950 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1234 u72 72) u96 96),Z5430,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2243,Z6346,Z2243,Z2243⟩,Z3320⟩,⟨⟨(R u28 Z560 28),Z5096,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u126 Z1536 126),(R Z5715 u124 124),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2439,(R Z6666 u116 116),Z2439,Z2439⟩,Z3595⟩,⟨⟨(R u79 Z754 79),Z5216,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1790 u36 36),(R Z5826 u124 124),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2673,Z7059,Z2673,Z2673⟩,Z3858⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4866 u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1032,Z5377,Z1032,Z1032⟩,⟨(R u57 Z2099 57),Z6120,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3029 57)⟩,⟨⟨Z472,Z5021,Z472,Z472⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),Z5483,(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨(R u100 Z2277 100),(R Z6444 u116 116),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3378⟩,⟨⟨(R Z595 u92 92),Z5145,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1592,Z5754,Z1592,Z1592⟩,⟨Z2487,Z6733,Z2487,Z2487⟩,Z3651⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5267,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u100 Z1862 100),(R (R Z5848 u117 117) u124 124),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7173,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4297 u117 117)⟩⟩,⟨⟨⟨Z270,Z4888,Z270,Z270⟩,⟨Z1105,(R Z5393 u117 117),Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),Z6216,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨Z490,(R Z5053 u117 117),Z490,Z490⟩,⟨(R Z1390 u92 92),(R Z5505 u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2346,Z6508,Z2346,Z2346⟩,Z3443⟩,⟨⟨Z632,Z5164,Z632,Z632⟩,⟨(R u65 Z1695 65),Z5780,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6880,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3732⟩,⟨⟨(R u82 Z905 82),Z5289,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1902,(R (R Z5871 u117 117) u124 124),Z1902,Z1902⟩,⟨Z2839,Z7303,Z2839,Z2839⟩,Z4753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4785,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,Z5316,Z943,Z943⟩,⟨(R Z1971 u118 118),Z6034,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2930 u116 116) u118 118),(R Z7628 u116 116),(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z340 7),Z4932,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1194,(R Z5414 u117 117),Z1194,Z1194⟩,⟨Z2220,Z6304,Z2220,Z2220⟩,Z3258⟩,⟨⟨Z547,Z5081,Z547,Z547⟩,⟨(R (R Z1470 u30 30) u61 61),Z5574,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2413,Z6632,Z2413,Z2413⟩,Z3522⟩,⟨⟨Z703,(R (R Z5188 u117 117) u124 124),Z703,Z703⟩,⟨(R u100 Z1753 100),Z5806,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2658,Z6937,Z2658,Z2658⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4820,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z987 28),Z5339,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2052 u36 36),Z6080,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2960 121),Z7837,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z436,(R Z4962 u117 117),Z436,Z436⟩,⟨(R u57 Z1253 57),(R Z5462 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2249,Z6408,Z2249,Z2249⟩,Z3328⟩,⟨⟨(R u28 Z565 28),Z5101,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1553,(R Z5734 u117 117),Z1553,Z1553⟩,⟨(R Z2448 u103 103),Z6676,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3613⟩,⟨⟨(R u32 Z774 32),Z5227,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1799 100),(R Z5832 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2681,Z7078,Z2681,Z2681⟩,Z3863⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4872 u117 117),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1047,Z5381,Z1047,Z1047⟩,⟨(R u121 Z2119 121),Z6150,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3033 57)⟩,⟨⟨Z478,Z5035,Z478,Z478⟩,⟨Z1341,(R Z5490 u117 117),Z1341,Z1341⟩,⟨(R u100 Z2286 100),Z6460,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3385⟩,⟨⟨Z599,Z5151,Z599,Z599⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5759 u124 124),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2501,Z6760,Z2501,Z2501⟩,Z3668⟩,⟨⟨(R u65 Z851 65),(R Z5273 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5855 u124 124),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7198,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,Z4595⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4892 u124 124),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u82 Z1114 82),Z5397,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2171,Z6232,Z2171,Z2171⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z514 u15 15),Z5058,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5534,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u126 Z2382 126),(R Z6528 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3451⟩,⟨⟨Z644,(R Z5170 u124 124),Z644,Z644⟩,⟨(R u65 Z1703 65),(R (R Z5784 u117 117) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6888,Z2560,Z2560⟩,Z3739⟩,⟨⟨(R u82 Z909 82),Z5295,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5968,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R Z7381 u116 116),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,Z4761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4766 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z914 82),Z5302,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1928,Z5994,Z1928,Z1928⟩,⟨(R u54 Z2881 54),Z7438,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4900 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z5403,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,Z6260,Z2186,Z2186⟩,(R u126 Z3205 126)⟩,⟨⟨(R u79 Z520 79),Z5067,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5551,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u126 Z2391 126),Z6584,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3470⟩,⟨⟨Z657,(R Z5176 u124 124),Z657,Z657⟩,⟨(R Z1735 u36 36),(R Z5794 u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2613,Z6894,Z2613,Z2613⟩,Z3759⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4792,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z966 u67 67) u87 87),(R Z5323 u117 117),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u7 Z1981 7),Z6044,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R Z7728 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,Z4942,Z387,Z387⟩,⟨Z1201,Z5422,Z1201,Z1201⟩,⟨Z2236,Z6326,Z2236,Z2236⟩,(R u126 Z3292 126)⟩,⟨⟨(R u28 Z552 28),(R Z5086 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1495,Z5580,Z1495,Z1495⟩,⟨(R Z2426 u15 15),Z6650,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3563⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5197,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1758,(R Z5816 u124 124),Z1758,Z1758⟩,⟨(R Z2663 u116 116),(R Z7020 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4859,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z999 82),(R Z5369 u117 117),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2070,Z6092,Z2070,Z2070⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7849 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z456,Z4971,Z456,Z456⟩,⟨(R u121 Z1274 121),Z5473,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2261,Z6424,Z2261,Z2261⟩,Z3355⟩,⟨⟨Z579,(R Z5113 u124 124),Z579,Z579⟩,⟨(R u32 Z1560 32),(R Z5741 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2472,Z6700,Z2472,Z2472⟩,Z3632⟩,⟨⟨(R u79 Z788 79),Z5258,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1848 100),(R Z5837 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u54 Z2722 54),Z7159,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4879 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5386 u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2128 121),Z6176,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3058 121)⟩,⟨⟨Z483,Z5044,Z483,Z483⟩,⟨Z1378,(R Z5497 u124 124),Z1378,Z1378⟩,⟨(R (R Z2318 u46 46) u61 61),Z6472,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3422⟩,⟨⟨(R Z621 u15 15),Z5156,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1659,Z5771,Z1659,Z1659⟩,⟨Z2506,Z6807,Z2506,Z2506⟩,Z3707⟩,⟨⟨(R u82 Z895 82),Z5279,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1879,(R Z5860 u124 124),Z1879,Z1879⟩,⟨Z2826,(R Z7276 u116 116),Z2826,Z2826⟩,Z4735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4774,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z919,Z5306,Z919,Z919⟩,⟨Z1937,Z6012,Z1937,Z1937⟩,⟨(R u54 Z2890 54),(R Z7472 u116 116),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u7 Z316 7),Z4914,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5407,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,Z6276,Z2194,Z2194⟩,Z3211⟩,⟨⟨(R u79 Z526 79),Z5072,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u28 Z1410 28),(R Z5562 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2401,Z6600,Z2401,Z2401⟩,Z3500⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5181 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1743,Z5799,Z1743,Z1743⟩,⟨Z2632,Z6898,Z2632,Z2632⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4796,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z970,Z5330,Z970,Z970⟩,⟨(R u7 Z1990 7),Z6056,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R Z7789 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4947,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1231 u72 72) u87 87),Z5426,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2240,Z6336,Z2240,Z2240⟩,Z3317⟩,⟨⟨(R u28 Z556 28),Z5093,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1499,(R Z5584 u124 124),Z1499,Z1499⟩,⟨Z2433,Z6660,Z2433,Z2433⟩,Z3589⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5205,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R Z1787 u36 36),Z5823,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2668,Z7038,Z2668,Z2668⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5374,Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z6104,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3019 57)⟩,⟨⟨Z467,Z5015,Z467,Z467⟩,⟨(R u121 Z1280 121),Z5480,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2272,Z6434,Z2272,Z2272⟩,Z3373⟩,⟨⟨Z590,Z5142,Z590,Z590⟩,⟨Z1571,(R Z5749 u117 117),Z1571,Z1571⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6712 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3645⟩,⟨⟨Z811,(R Z5264 u117 117),Z811,Z811⟩,⟨(R u100 Z1855 100),(R Z5841 u124 124),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2745 u61 61),(R Z7168 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3885⟩⟩,⟨⟨⟨Z267,Z4884,Z267,Z267⟩,⟨Z1079,Z5390,Z1079,Z1079⟩,⟨(R (R Z2157 u46 46) u58 58),Z6200,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u28 Z3080 28)⟩,⟨⟨Z487,Z5050,Z487,Z487⟩,⟨Z1387,Z5502,Z1387,Z1387⟩,⟨Z2342,(R Z6488 u116 116),Z2342,Z2342⟩,Z3428⟩,⟨⟨(R u79 Z628 79),Z5160,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u65 Z1689 65),Z5776,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),(R Z6837 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3716⟩,⟨⟨(R u82 Z902 82),Z5284,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1894,(R Z5866 u124 124),Z1894,Z1894⟩,⟨Z2830,(R Z7288 u116 116),Z2830,Z2830⟩,(R Z4747 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4781,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R Z5310 u124 124),Z940,Z940⟩,⟨Z1957,Z6028,Z1957,Z1957⟩,⟨(R (R Z2925 u116 116) u118 118),Z7584,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z337 7),Z4928,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z5411,Z1182,Z1182⟩,⟨Z2210,Z6292,Z2210,Z2210⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u79 Z538 79),Z5078,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u28 Z1414 28),Z5571,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2407,(R Z6622 u116 116),Z2407,Z2407⟩,Z3506⟩,⟨⟨Z700,(R Z5185 u124 124),Z700,Z700⟩,⟨(R u100 Z1750 100),(R Z5803 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2655,Z6923,Z2655,Z2655⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4811 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z978 28),Z5335,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1996 7),Z6070,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z7828 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4952,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,Z5456,Z1235,Z1235⟩,⟨Z2245,Z6348,Z2245,Z2245⟩,Z3322⟩,⟨⟨(R u28 Z562 28),(R Z5098 u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u126 Z1544 126),(R Z5723 u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u79 Z2440 79),(R Z6668 u116 116),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3596⟩,⟨⟨Z758,(R Z5218 u117 117),Z758,Z758⟩,⟨Z1791,(R Z5828 u117 117),Z1791,Z1791⟩,⟨Z2675,Z7064,Z2675,Z2675⟩,Z3859⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4868,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1038,(R Z5378 u117 117),Z1038,Z1038⟩,⟨(R u121 Z2112 121),Z6124,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3030 57)⟩,⟨⟨Z473,(R Z5025 u117 117),Z473,Z473⟩,⟨(R u82 Z1322 82),(R Z5484 u117 117),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u100 Z2279 100),Z6446,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3380⟩,⟨⟨(R Z596 u92 92),(R Z5146 u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u79 Z1595 79),Z5755,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2493,Z6744,Z2493,Z2493⟩,Z3663⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5268,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5850 u124 124),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7184,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4367⟩⟩,⟨⟨⟨Z291,Z4889,Z291,Z291⟩,⟨(R u82 Z1107 82),Z5394,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2163,Z6220,Z2163,Z2163⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z491,(R Z5054 u124 124),Z491,Z491⟩,⟨(R Z1391 u92 92),(R Z5506 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2347,Z6512,Z2347,Z2347⟩,Z3445⟩,⟨⟨Z635,Z5166,Z635,Z635⟩,⟨(R u65 Z1698 65),(R Z5781 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z6884,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3733⟩,⟨⟨(R u82 Z906 82),Z5292,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5872 u124 124),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2848,Z7304,Z2848,Z2848⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4788,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,Z5317,Z945,Z945⟩,⟨(R Z1973 u118 118),Z6036,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2940 57),Z7682,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4934,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1195,(R Z5415 u124 124),Z1195,Z1195⟩,⟨Z2223,Z6308,Z2223,Z2223⟩,Z3259⟩,⟨⟨Z548,Z5082,Z548,Z548⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5575 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2415,Z6636,Z2415,Z2415⟩,Z3525⟩,⟨⟨Z704,(R Z5189 u117 117),Z704,Z704⟩,⟨(R u100 Z1754 100),(R Z5809 u124 124),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2659,Z6942,Z2659,Z2659⟩,Z3820⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4824 u124 124),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u28 Z988 28),Z5363,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2053 u36 36),Z6082,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2961 121),(R Z7838 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,(R Z4964 u124 124),Z440,Z440⟩,⟨(R u121 Z1265 121),Z5463,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2252,Z6416,Z2252,Z2252⟩,Z3337⟩,⟨⟨(R u28 Z566 28),Z5107,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 Z1554 32),(R Z5736 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2454,Z6680,Z2454,Z2454⟩,Z3615⟩,⟨⟨(R u32 Z777 32),Z5229,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1805,(R (R Z5833 u117 117) u124 124),Z1805,Z1805⟩,⟨Z2684,(R Z7080 u116 116),Z2684,Z2684⟩,Z3866⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4873,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1049,Z5382,Z1049,Z1049⟩,⟨(R u121 Z2121 121),Z6160,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3034 57)⟩,⟨⟨Z479,Z5036,Z479,Z479⟩,⟨(R u28 Z1346 28),(R Z5492 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2291 u124 124),Z6462,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3386⟩,⟨⟨Z606,Z5152,Z606,Z606⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5766 u124 124),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2502,(R Z6762 u116 116),Z2502,Z2502⟩,Z3689⟩,⟨⟨(R u65 Z853 65),Z5274,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5856,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7200 u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4893,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u82 Z1119 82),Z5398,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2175,Z6236,Z2175,Z2175⟩,(R u126 Z3199 126)⟩,⟨⟨(R Z515 u15 15),Z5062,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u28 Z1398 28),(R Z5540 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2384 126),Z6532,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3452⟩,⟨⟨(R Z650 u69 69),Z5172,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1704 65),(R Z5786 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2572 54),Z6889,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3754⟩,⟨⟨(R u82 Z910 82),(R Z5296 u124 124),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5972,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),Z7392,(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩,Z4762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4767,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z915 82),(R Z5303 u117 117),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R u54 Z1930 54),Z5996,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2884,Z7440,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z306 7),(R Z4901 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R Z5404 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,Z6262,Z2187,Z2187⟩,(R u126 Z3206 126)⟩,⟨⟨Z522,(R Z5069 u117 117),Z522,Z522⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5552,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u126 Z2393 126),Z6588,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3471⟩,⟨⟨Z663,Z5178,Z663,Z663⟩,⟨(R u100 Z1739 100),Z5795,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2619,Z6895,Z2619,Z2619⟩,Z3760⟩⟩,⟨⟨⟨Z35,Z4793,Z35,Z35⟩,⟨(R Z967 u67 67),Z5324,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u7 Z1984 7),Z6050,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),(R Z7780 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4944,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1205,Z5423,Z1205,Z1205⟩,⟨Z2237,Z6328,Z2237,Z2237⟩,(R u126 Z3293 126)⟩,⟨⟨Z553,Z5087,Z553,Z553⟩,⟨Z1496,(R Z5581 u117 117),Z1496,Z1496⟩,⟨(R Z2427 u15 15),Z6652,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3564⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5199,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1763,(R Z5819 u117 117),Z1763,Z1763⟩,⟨(R Z2664 u116 116),(R Z7025 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4860,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z5370,Z1002,Z1002⟩,⟨(R u100 Z2073 100),(R Z6094 u116 116),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7850,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z459,(R Z4975 u117 117),Z459,Z459⟩,⟨(R u121 Z1276 121),Z5474,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2267 u36 36),Z6426,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3357⟩,⟨⟨Z581,Z5114,Z581,Z581⟩,⟨Z1564,(R Z5745 u124 124),Z1564,Z1564⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6704 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3633⟩,⟨⟨(R u79 Z791 79),Z5261,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u100 Z1849 100),Z5838,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u54 Z2723 54),(R Z7161 u116 116),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4881 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5387,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2131,Z6184,Z2131,Z2131⟩,(R u121 Z3059 121)⟩,⟨⟨Z484,(R Z5045 u124 124),Z484,Z484⟩,⟨Z1381,Z5498,Z1381,Z1381⟩,⟨(R (R Z2319 u46 46) u61 61),Z6476,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3424⟩,⟨⟨(R Z623 u15 15),Z5157,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u1 Z1663 1),(R Z5772 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6814,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨(R u82 Z897 82),Z5280,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1885,Z5861,Z1885,Z1885⟩,⟨Z2827,(R Z7281 u116 116),Z2827,Z2827⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4775,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z924,(R Z5307 u117 117),Z924,Z924⟩,⟨Z1951,Z6016,Z1951,Z1951⟩,⟨Z2912,(R Z7477 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4915,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1146 7),(R Z5408 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,Z6280,Z2196,Z2196⟩,Z3231⟩,⟨⟨Z529,Z5073,Z529,Z529⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5564 u124 124),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2402,Z6604,Z2402,Z2402⟩,Z3501⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5182,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1744,(R Z5800 u124 124),Z1744,Z1744⟩,⟨Z2635,(R Z6899 u116 116),Z2635,Z2635⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4797 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z975 28),Z5332,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1992 7),Z6060,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R Z7821 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4948 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5427 u117 117),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2241,Z6340,Z2241,Z2241⟩,Z3318⟩,⟨⟨Z557,Z5094,Z557,Z557⟩,⟨(R u126 Z1533 126),(R Z5586 u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u79 Z2434 79),Z6662,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3591⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5206 u124 124),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R Z1788 u36 36),(R Z5824 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2670,Z7049,Z2670,Z2670⟩,Z3841⟩⟩,⟨⟨⟨Z141,(R Z4864 u117 117),Z141,Z141⟩,⟨Z1025,Z5375,Z1025,Z1025⟩,⟨(R u57 Z2089 57),Z6108,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3020 57)⟩,⟨⟨Z469,(R Z5017 u117 117),Z469,Z469⟩,⟨Z1288,Z5481,Z1288,Z1288⟩,⟨(R u100 Z2273 100),Z6440,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3375⟩,⟨⟨(R Z593 u92 92),Z5143,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1579 u15 15),(R Z5750 u124 124),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2485,Z6713,Z2485,Z2485⟩,Z3647⟩,⟨⟨(R u1 Z823 1),Z5265,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1857 100),Z5844,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7169,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,Z3886⟩⟩,⟨⟨⟨Z268,(R Z4885 u117 117),Z268,Z268⟩,⟨(R u54 Z1080 54),Z5391,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6208,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u28 Z3091 28)⟩,⟨⟨Z488,(R Z5051 u117 117),Z488,Z488⟩,⟨(R Z1388 u92 92),(R Z5503 u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2344,Z6492,Z2344,Z2344⟩,Z3430⟩,⟨⟨(R u79 Z629 79),(R Z5161 u117 117),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1692 65),(R Z5777 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6878,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3719⟩,⟨⟨(R u82 Z903 82),Z5286,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1895,(R Z5868 u124 124),Z1895,Z1895⟩,⟨Z2836,Z7289,Z2836,Z2836⟩,(R Z4749 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4782 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R Z5312 u124 124),Z941,Z941⟩,⟨Z1959,Z6030,Z1959,Z1959⟩,⟨(R (R Z2926 u116 116) u118 118),(R Z7586 u116 116),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z338 7),Z4929,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 Z1187 32),(R Z5412 u117 117),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2212,Z6300,Z2212,Z2212⟩,Z3242⟩,⟨⟨(R Z543 u67 67),Z5079,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1447,Z5572,Z1447,Z1447⟩,⟨Z2409,Z6626,Z2409,Z2409⟩,Z3519⟩,⟨⟨Z701,Z5186,Z701,Z701⟩,⟨(R u100 Z1751 100),Z5804,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2656,Z6928,Z2656,Z2656⟩,Z3805⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4812,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u28 Z979 28),(R Z5336 u117 117),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1997 7),Z6076,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),(R Z7830 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4955,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z5459,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2246,Z6402,Z2246,Z2246⟩,Z3324⟩,⟨⟨(R u28 Z563 28),Z5099,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u126 Z1545 126),(R Z5730 u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u79 Z2443 79),Z6670,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3609⟩,⟨⟨(R u32 Z770 32),(R Z5220 u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u100 Z1793 100),Z5829,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2677,(R Z7066 u116 116),Z2677,Z2677⟩,Z3860⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4869,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1044,Z5379,Z1044,Z1044⟩,⟨(R u121 Z2115 121),Z6136,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3031 57)⟩,⟨⟨Z476,Z5031,Z476,Z476⟩,⟨(R u82 Z1331 82),(R Z5486 u124 124),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2281,Z6448,Z2281,Z2281⟩,Z3382⟩,⟨⟨(R Z597 u92 92),Z5148,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u79 Z1598 79),(R Z5757 u117 117),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2497,Z6749,Z2497,Z2497⟩,Z3665⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5271,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u100 Z1866 100),(R Z5852 u124 124),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z7186 u116 116),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z4393⟩⟩,⟨⟨⟨Z292,(R Z4890 u117 117),Z292,Z292⟩,⟨(R u82 Z1108 82),(R Z5395 u124 124),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2164,Z6224,Z2164,Z2164⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z492,(R Z5056 u124 124),Z492,Z492⟩,⟨(R Z1392 u92 92),Z5507,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2377 126),Z6516,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3446⟩,⟨⟨(R u79 Z637 79),Z5167,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1700 65),Z5782,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6885,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3735⟩,⟨⟨(R u82 Z907 82),Z5293,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5956,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z2850,(R Z7305 u116 116),Z2850,Z2850⟩,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z5319,Z952,Z952⟩,⟨(R Z1974 u118 118),Z6038,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2941 57),Z7684,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4935 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1197 32),(R Z5417 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2224,Z6316,Z2224,Z2224⟩,Z3260⟩,⟨⟨(R u28 Z549 28),Z5083,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1475,Z5576,Z1475,Z1475⟩,⟨(R Z2423 u15 15),Z6640,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3545⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5190 u124 124),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1755,Z5810,Z1755,Z1755⟩,⟨(R Z2660 u116 116),Z6943,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,Z5366,Z989,Z989⟩,⟨(R Z2055 u36 36),Z6084,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2962 121),Z7839,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z450,Z4965,Z450,Z450⟩,⟨(R u121 Z1268 121),Z5467,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2254,Z6418,Z2254,Z2254⟩,Z3351⟩,⟨⟨Z574,Z5109,Z574,Z574⟩,⟨(R u32 Z1555 32),Z5738,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2459,(R Z6684 u116 116),Z2459,Z2459⟩,Z3618⟩,⟨⟨(R u32 Z778 32),(R Z5231 u117 117),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5834 u117 117),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R Z2689 u36 36),Z7141,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3868⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4874 u124 124),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1054,Z5383,Z1054,Z1054⟩,⟨(R u121 Z2123 121),(R Z6164 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3055 121)⟩,⟨⟨Z480,(R Z5038 u117 117),Z480,Z480⟩,⟨(R u28 Z1347 28),Z5493,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2295,Z6464,Z2295,Z2295⟩,Z3388⟩,⟨⟨Z609,(R Z5153 u117 117),Z609,Z609⟩,⟨(R u32 Z1614 32),Z5768,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2503,Z6784,Z2503,Z2503⟩,Z3690⟩,⟨⟨(R u82 Z891 82),(R Z5275 u124 124),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5857 u117 117),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7236 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4685 u124 124)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4895,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1126 u118 118),(R Z5399 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2177,Z6244,Z2177,Z2177⟩,(R u126 Z3200 126)⟩,⟨⟨Z517,Z5063,Z517,Z517⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5545,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u126 Z2386 126),Z6572,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3454⟩,⟨⟨Z652,Z5173,Z652,Z652⟩,⟨Z1706,(R Z5788 u124 124),Z1706,Z1706⟩,⟨(R (R Z2584 u18 18) u58 58),Z6890,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,Z3756⟩,⟨⟨(R u82 Z911 82),(R Z5299 u117 117),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1924,Z5980,Z1924,Z1924⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z7393 u116 116),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,Z4763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4768,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z916 82),Z5304,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1931,Z6004,Z1931,Z1931⟩,⟨Z2885,Z7457,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z309 7),(R Z4903 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),Z5405,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,Z6268,Z2188,Z2188⟩,(R u126 Z3209 126)⟩,⟨⟨Z523,Z5070,Z523,Z523⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5558,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u126 Z2394 126),Z6592,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3472⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5179 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1740 100),Z5796,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2620,Z6896,Z2620,Z2620⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4794,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z968 u67 67) u87 87),(R Z5325 u124 124),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u7 Z1986 7),Z6052,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z7783,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4945,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1221,Z5424,Z1221,Z1221⟩,⟨Z2238,Z6330,Z2238,Z2238⟩,(R u126 Z3304 126)⟩,⟨⟨(R u28 Z554 28),Z5088,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1497,(R (R Z5582 u117 117) u124 124),Z1497,Z1497⟩,⟨Z2428,Z6654,Z2428,Z2428⟩,Z3566⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5202,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1765,(R Z5821 u124 124),Z1765,Z1765⟩,⟨Z2665,Z7031,Z2665,Z2665⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1008 82),(R Z5371 u124 124),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6098,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7851 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z460,(R Z5010 u124 124),Z460,Z460⟩,⟨(R u121 Z1277 121),(R Z5477 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2269,Z6428,Z2269,Z2269⟩,Z3359⟩,⟨⟨Z583,Z5138,Z583,Z583⟩,⟨Z1566,(R Z5747 u117 117),Z1566,Z1566⟩,⟨(R (R Z2477 u46 46) u64 64),Z6708,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3642⟩,⟨⟨Z797,Z5262,Z797,Z797⟩,⟨(R u100 Z1851 100),(R Z5839 u117 117),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u54 Z2729 54),(R Z7165 u116 116),(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4882,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5388 u124 124),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2136,Z6188,Z2136,Z2136⟩,(R u121 Z3060 121)⟩,⟨⟨Z485,Z5046,Z485,Z485⟩,⟨Z1384,(R Z5499 u117 117),Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),Z6480,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3425⟩,⟨⟨(R Z625 u15 15),Z5158,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u1 Z1666 1),Z5774,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R Z6816 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3710⟩,⟨⟨(R u82 Z899 82),(R Z5281 u117 117),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1888,(R Z5862 u124 124),Z1888,Z1888⟩,⟨Z2828,(R Z7285 u116 116),Z2828,Z2828⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R (R Z5308 u117 117) u124 124),Z935,Z935⟩,⟨Z1952,Z6020,Z1952,Z1952⟩,⟨Z2914,(R Z7481 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z335 7),Z4916,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z5409,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,Z6284,Z2198,Z2198⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u79 Z531 79),Z5074,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5565,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2403,Z6610,Z2403,Z2403⟩,Z3503⟩,⟨⟨Z683,(R Z5183 u117 117),Z683,Z683⟩,⟨Z1746,Z5801,Z1746,Z1746⟩,⟨Z2651,Z6900,Z2651,Z2651⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4798,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,Z5333,Z976,Z976⟩,⟨(R u7 Z1993 7),Z6066,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z7825 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4949,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R Z5429 u124 124),(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2242,(R Z6344 u116 116),Z2242,Z2242⟩,Z3319⟩,⟨⟨(R u28 Z558 28),Z5095,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u126 Z1535 126),(R Z5713 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u79 Z2437 79),Z6664,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3593⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5211,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R Z1789 u36 36),Z5825,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2671,(R Z7051 u116 116),Z2671,Z2671⟩,Z3854⟩⟩,⟨⟨⟨Z162,Z4865,Z162,Z162⟩,⟨Z1027,Z5376,Z1027,Z1027⟩,⟨(R u57 Z2095 57),Z6112,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3021 57)⟩,⟨⟨Z470,(R Z5019 u124 124),Z470,Z470⟩,⟨(R u28 Z1291 28),Z5482,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2275,(R Z6442 u116 116),Z2275,Z2275⟩,Z3376⟩,⟨⟨Z594,(R Z5144 u117 117),Z594,Z594⟩,⟨(R u79 Z1591 79),(R Z5752 u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2486,Z6731,Z2486,Z2486⟩,Z3649⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5266 u124 124),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u100 Z1859 100),Z5846,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7171,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4221⟩⟩,⟨⟨⟨Z269,(R Z4887 u124 124),Z269,Z269⟩,⟨(R u82 Z1103 82),Z5392,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6212,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z489,(R (R Z5052 u117 117) u124 124),Z489,Z489⟩,⟨(R Z1389 u92 92),(R (R Z5504 u117 117) u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2345,Z6500,Z2345,Z2345⟩,Z3441⟩,⟨⟨Z631,(R Z5163 u124 124),Z631,Z631⟩,⟨(R u65 Z1694 65),Z5778,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),(R Z6879 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3722⟩,⟨⟨(R u82 Z904 82),(R Z5288 u117 117),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1897,(R (R Z5869 u117 117) u124 124),Z1897,Z1897⟩,⟨Z2837,Z7298,Z2837,Z2837⟩,Z4752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,Z5313,Z942,Z942⟩,⟨Z1963,Z6032,Z1963,Z1963⟩,⟨(R (R Z2927 u116 116) u118 118),Z7627,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z339 7),Z4931,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 Z1193 32),(R (R Z5413 u117 117) u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2217,Z6302,Z2217,Z2217⟩,Z3246⟩,⟨⟨Z546,Z5080,Z546,Z546⟩,⟨Z1461,(R Z5573 u117 117),Z1461,Z1461⟩,⟨Z2412,Z6628,Z2412,Z2412⟩,Z3521⟩,⟨⟨Z702,(R Z5187 u117 117),Z702,Z702⟩,⟨(R u100 Z1752 100),(R Z5805 u124 124),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2657,Z6935,Z2657,Z2657⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4816,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,(R Z5338 u124 124),Z980,Z980⟩,⟨Z2030,Z6078,Z2030,Z2030⟩,⟨(R u121 Z2959 121),(R Z7835 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4961,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5460 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z6404,Z2248,Z2248⟩,Z3326⟩,⟨⟨Z564,(R Z5100 u124 124),Z564,Z564⟩,⟨(R u126 Z1546 126),Z5731,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u79 Z2446 79),Z6672,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3610⟩,⟨⟨Z771,Z5221,Z771,Z771⟩,⟨(R u100 Z1794 100),Z5831,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2679,Z7073,Z2679,Z2679⟩,Z3861⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4870,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1046,(R Z5380 u124 124),Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z6138,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3032 57)⟩,⟨⟨Z477,(R Z5032 u117 117),Z477,Z477⟩,⟨(R Z1337 u92 92),Z5487,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u100 Z2283 100),Z6452,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3384⟩,⟨⟨(R Z598 u92 92),Z5150,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5758,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2498,Z6755,Z2498,Z2498⟩,Z3666⟩,⟨⟨(R u65 Z849 65),Z5272,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5854,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7193,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨Z293,Z4891,Z293,Z293⟩,⟨Z1110,Z5396,Z1110,Z1110⟩,⟨Z2166,(R Z6228 u116 116),Z2166,Z2166⟩,(R u126 Z3195 126)⟩,⟨⟨Z493,Z5057,Z493,Z493⟩,⟨Z1393,(R Z5508 u124 124),Z1393,Z1393⟩,⟨(R u126 Z2380 126),Z6524,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3447⟩,⟨⟨(R u79 Z641 79),(R Z5168 u117 117),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1701 65),(R Z5783 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2556 u117 117),Z6886,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3737⟩,⟨⟨(R u82 Z908 82),(R Z5294 u117 117),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5964,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z2856,Z7366,Z2856,Z2856⟩,Z4759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4790,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z5320,Z958,Z958⟩,⟨(R Z1975 u118 118),Z6040,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2947 57),Z7701,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4937,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1198,Z5420,Z1198,Z1198⟩,⟨Z2230,Z6318,Z2230,Z2230⟩,Z3261⟩,⟨⟨Z550,(R Z5084 u117 117),Z550,Z550⟩,⟨Z1484,(R Z5577 u117 117),Z1484,Z1484⟩,⟨(R Z2424 u15 15),Z6644,(R Z2424 u15 15),(R Z2424 u15 15)⟩,Z3547⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5192 u124 124),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1756,(R (R Z5812 u117 117) u124 124),Z1756,Z1756⟩,⟨(R Z2661 u116 116),(R Z6944 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4853,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u28 Z990 28),Z5367,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u100 Z2067 100),Z6088,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2963 121),Z7843,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z452,Z4968,Z452,Z452⟩,⟨(R u121 Z1270 121),(R Z5469 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2255,Z6420,Z2255,Z2255⟩,Z3352⟩,⟨⟨Z576,Z5110,Z576,Z576⟩,⟨(R u32 Z1557 32),(R Z5739 u117 117),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2461,Z6688,Z2461,Z2461⟩,Z3619⟩,⟨⟨(R Z780 u15 15),Z5232,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u100 Z1845 100),(R Z5835 u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2690 u36 36),(R Z7156 u116 116),(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z4875,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5384,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 Z2125 121),Z6168,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3056 121)⟩,⟨⟨Z481,Z5042,Z481,Z481⟩,⟨(R u28 Z1349 28),(R Z5495 u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2310,Z6468,Z2310,Z2310⟩,Z3390⟩,⟨⟨Z618,Z5154,Z618,Z618⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5769,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2504,Z6789,Z2504,Z2504⟩,Z3691⟩,⟨⟨(R u82 Z892 82),Z5277,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1871,(R (R Z5858 u117 117) u124 124),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7246 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4687 u124 124)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z4898 u117 117),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u7 Z1132 7),(R Z5401 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,Z6248,Z2183,Z2183⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z518 u15 15),Z5064,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5546,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u126 Z2388 126),Z6576,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3456⟩,⟨⟨Z653,(R Z5174 u117 117),Z653,Z653⟩,⟨Z1712,Z5790,Z1712,Z1712⟩,⟨(R u82 Z2596 82),Z6892,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3757⟩,⟨⟨(R u82 Z912 82),Z5300,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1925,Z5984,Z1925,Z1925⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z7394,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,(R Z4764 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32535 ok32535)

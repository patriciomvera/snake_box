import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s40410 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375401) (lf 6051225692985136201750) (lf 90117)) (node (lf 123156108116112) (lf 1117002668079775816) (lf 123156108116112) (lf 123156108116112)) (node (lf 5033730115) (lf 9150539918246993887276) (lf 5033730115) (lf 5033730115)) (node (lf 122610245066955) (lf 8634112174264247173210) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 900799099506311300) (lf 3424597) (lf 7231844337501482516506) (lf 900799099506311300)) (node (lf 10920724719606218129416) (lf 7527046286976412385308) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 48933166964805) (lf 9150566945342316298294) (lf 48933166964805) (lf 48933166964805)) (node (lf 6913024067) (lf 6493974564656153624584) (lf 6913024067) (lf 6913024067))) (node (node (lf 14026940557) (lf 102263909990407) (lf 7674593222366639472676) (lf 14026940557)) (node (lf 35737416605737) (lf 864785690750451752) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854107422429315212) (lf 8043699256020504772672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986469458690250) (lf 6272559594774731063308) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10330573028833030733832) (lf 954863185621057590) (lf 7453367408067613327408) (lf 10330573028833030733832)) (node (lf 35737953558569) (lf 981902372551442472) (lf 35737953558569) (lf 35737953558569)) (node (lf 48933972369477) (lf 9150611991234194735176) (lf 48933972369477) (lf 48933972369477)) (node (lf 1941725) (lf 828739303156154380) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1204359) (lf 3309873) (lf 6125057705276382412822) (lf 1204359)) (node (lf 15235080355) (lf 1117009264881107028) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 9150638997438796218412) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832804045) (lf 6124949611188743929864) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217707533) (lf 3342687) (lf 7010528444612839030810) (lf 42334217707533)) (node (lf 8633913991695816810634) (lf 8264979100320919928860) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027399365) (lf 8633941019886220738618) (lf 14027399365) (lf 14027399365)) (node (lf 1603336999258325028) (lf 7453223270889304653832) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10403111059) (lf 1035913685531148316) (lf 7231952429390097743908) (lf 10403111059)) (node (lf 3959873587) (lf 963870381587218472) (lf 3959873587) (lf 3959873587)) (node (lf 16040730831) (lf 8634040102376557953088) (lf 16040730831) (lf 16040730831)) (node (lf 61030076833871) (lf 6493929530858903093260) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 981886983751221386) (lf 918836587893719098) (lf 936849883469054008) (lf 981886983751221386)) (node (lf 34638576115755) (lf 1053968763756265512) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232775720983) (lf 8486511192379956658252) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 7305586274501646270484) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 7453250300183650320406) (lf 4630618117)) (node (lf 125905692565637) (lf 1026943869403299936) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 8486367065097252634678) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321431) (lf 7231790284410349322248) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046286980775231620) (lf 3441003) (lf 6494001599448057430048) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 8265042150715703230492) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206509478091) (lf 8265096210403906191418) (lf 129206509478091) (lf 129206509478091)) (node (lf 15504007367) (lf 765686709349597192) (lf 15504007367) (lf 15504007367))) (node (node (lf 3691175955) (lf 117656804573224) (lf 7674611237864660615206) (lf 3691175955)) (node (lf 12349489316) (lf 900825483422728232) (lf 12349489316) (lf 12349489316)) (node (lf 123709085573325) (lf 7822338331533634011208) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911055) (lf 7674539165976971395084) (lf 16040911055) (lf 16040911055))) (node (node (lf 121506840682645) (lf 954868683179196480) (lf 999907975236354118) (lf 121506840682645)) (node (lf 1564735) (lf 8633913990591875072044) (lf 1564735) (lf 1564735)) (node (lf 999917328870719638) (lf 8634058127770183745620) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211535) (lf 7231844334202947633172) (lf 3211535) (lf 3211535)))) (node (node (node (lf 73735) (lf 3162443) (lf 882787996242837526) (lf 73735)) (node (lf 1035927981061849222) (lf 1117021359777448042) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768159698950) (lf 8633995060882726027318) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6510288929) (lf 7305586267904576503816) (lf 6510288929) (lf 6510288929))) (node (node (lf 1695879) (lf 3539315) (lf 8191183119025716002848) (lf 1695879)) (node (lf 7449468967) (lf 8412679153700431380508) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 8486529196882861523002) (lf 44535388872717) (lf 44535388872717)) (node (lf 1876169) (lf 882780299661443080) (lf 1876169) (lf 1876169))) (node (node (lf 3825393673) (lf 918828891312324652) (lf 882796792335859750) (lf 3825393673)) (node (lf 93696104730989123407757334) (lf 1053952271081603112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 8265105225299742343240) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 738667310608580620) (lf 811059) (lf 811059))) (node (node (lf 6375596055) (lf 954873081225707592) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 8265042159511796252716) (lf 1581121) (lf 1581121)) (node (lf 8120901717) (lf 8412724221582542372950) (lf 8120901717) (lf 8120901717)) (node (lf 3326235) (lf 828743701202665492) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 286731) (lf 3522857) (lf 6789095455934860443670) (lf 286731)) (node (lf 1335331) (lf 1008918476045942860) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 8265123224305089069100) (lf 13624713411) (lf 13624713411)) (node (lf 999920078253867210) (lf 8634103170363527299168) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 109960827576452) (lf 3359063) (lf 6125057707475405668378) (lf 109960827576452)) (node (lf 58827831877675) (lf 8412490002516081475612) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964745) (lf 9150593966940080570422) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369789635) (lf 7305631303900850290696) (lf 15369789635) (lf 15369789635))) (node (node (lf 11879587985) (lf 819740903416971292) (lf 7010528450110397169700) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 963864884028997672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5436465223) (lf 9150503900445091135552) (lf 5436465223) (lf 5436465223)) (node (lf 1071985919098699946) (lf 7231790286609372577804) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 85231410240267290920763402) (lf 1008906381418037302) (lf 909823887658270768) (lf 85231410240267290920763402)) (node (lf 66524279136297) (lf 1117010363385823272) (lf 66524279136297) (lf 66524279136297)) (node (lf 1531272257522401300) (lf 7896161338824648720460) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1949886) (lf 891789697939456012) (lf 1949886) (lf 1949886)))) (node (node (node (lf 1335435) (lf 3424567) (lf 7010501420816051503126) (lf 1335435)) (node (lf 1351717) (lf 1026938371845161046) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 7822257256844736544822) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826911) (lf 7231754255613330292744) (lf 1826911) (lf 1826911))) (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 8781415875692177211418) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 7527136358968959959068) (lf 26941055131685) (lf 26941055131685)) (node (lf 936859236700815496) (lf 7896107285733515526202) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 125909316706469) (lf 6272640657369000624136) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14161240211) (lf 94567328481320) (lf 855774095059959844) (lf 14161240211)) (node (lf 1532083) (lf 1053942375476805672) (lf 1532083) (lf 1532083)) (node (lf 14966972615) (lf 8634058116775067467840) (lf 14966972615) (lf 14966972615)) (node (lf 13503516619794991923246) (lf 7674521151578461880332) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 15944730714125) (lf 1008908580172857402) (lf 7674737351848366751806) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 7379517379178834346028) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232641372183) (lf 9150611993433217990732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 8781325800401094754324) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 7453277321781414592534) (lf 9463472261)) (node (lf 30239321546787) (lf 1053965467436007520) (lf 30239321546787) (lf 30239321546787)) (node (lf 7822338331541218279556) (lf 7822320307239519846454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967070927) (lf 666607517547266056) (lf 14967070927) (lf 14967070927))) (node (node (lf 385031) (lf 3162479) (lf 747685504979615776) (lf 385031)) (node (lf 1062946280693907596) (lf 9150485866255372320796) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 120410416439491) (lf 9150539925943575281722) (lf 120410416439491) (lf 120410416439491)) (node (lf 15503777959) (lf 7305703361494888349704) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782145171) (lf 123154631229480) (lf 7305703377987562766374) (lf 118209782145171)) (node (lf 12349374612) (lf 981890277923356712) (lf 12349374612) (lf 12349374612)) (node (lf 15101206735) (lf 8412634141893413404744) (lf 15101206735) (lf 15101206735)) (node (lf 16040960177) (lf 6493974566855176880140) (lf 16040960177) (lf 16040960177))) (node (node (lf 990879889489084564) (lf 1008911878707740736) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 96111964126363120197550110) (lf 7822284272944942678060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 5973401685) (lf 8634085149367948017748) (lf 5973401685) (lf 5973401685)) (node (lf 3326223) (lf 7010501419716539875348) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1122439) (lf 3293515) (lf 909809594007109654) (lf 1122439)) (node (lf 31338833174565) (lf 864776894657396764) (lf 31338833174565) (lf 31338833174565)) (node (lf 127007486189767) (lf 8265096208204882935862) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025212065) (lf 8781325793804024987656) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1140957193) (lf 3424633) (lf 891800693055733792) (lf 1140957193)) (node (lf 12819243183) (lf 8412724189696705167388) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082885) (lf 9150639005135377612858) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076801099) (lf 8191246156226359771144) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3825475605) (lf 981879286095626284) (lf 936839987864404006) (lf 3825475605)) (node (lf 105015777091735) (lf 981896874993221672) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586579) (lf 9150548940839411433544) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 747674509863337996) (lf 1859763) (lf 1859763))) (node (node (lf 2214830097) (lf 963880280748900424) (lf 2214830097) (lf 2214830097)) (node (lf 4362592289) (lf 9150485875051465343020) (lf 4362592289) (lf 4362592289)) (node (lf 8120901705) (lf 8486529212276024311894) (lf 8120901705) (lf 8120901705)) (node (lf 3473693) (lf 7674728321559367811092) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548899) (lf 3309867) (lf 6125039690877872898070) (lf 548899)) (node (lf 6644129827) (lf 1117004866834595916) (lf 6644129827) (lf 6644129827)) (node (lf 14161600707) (lf 8412724198492798189612) (lf 14161600707) (lf 14161600707)) (node (lf 999919527894007962) (lf 9150639026026098540640) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 352267) (lf 3391835) (lf 7010501423015074758682) (lf 352267)) (node (lf 102816082665643) (lf 7379517370382741323804) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933703852041) (lf 8634112154473037873206) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007331) (lf 8781370829800298774536) (lf 15504007331) (lf 15504007331))) (node (node (lf 1204243) (lf 900805696709787676) (lf 765702102512386084) (lf 1204243)) (node (lf 11879702701) (lf 1035922479140667432) (lf 11879702701) (lf 11879702701)) (node (lf 6375989323) (lf 8412670166292385923136) (lf 6375989323) (lf 6375989323)) (node (lf 15906726061) (lf 666609716570521612) (lf 15906726061) (lf 15906726061))) (node (node (lf 102814874558611) (lf 1053942377423388726) (lf 7305793459875714990136) (lf 102814874558611)) (node (lf 8120705081) (lf 1117012562409111592) (lf 8120705081) (lf 8120705081)) (node (lf 121510330671253) (lf 8634031101774372962380) (lf 121510330671253) (lf 121510330671253)) (node (lf 991329) (lf 5903633724897170210836) (lf 991329) (lf 991329)))) (node (node (node (lf 1597603) (lf 3440955) (lf 6272640665065582018582) (lf 1597603)) (node (lf 55528357404677) (lf 1117010364661170262) (lf 55528357404677) (lf 55528357404677)) (node (lf 117111747289283) (lf 8633913996089433210934) (lf 117111747289283) (lf 117111747289283)) (node (lf 105784551419033653416149022) (lf 5534689829625983565832) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112710479126669) (lf 3539301) (lf 7453313352777456877594) (lf 112710479126669)) (node (lf 1351106279510458404) (lf 8412580074508629049372) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979623499) (lf 8486403096093294919738) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307497435301) (lf 7305658325498614562824) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5704491029) (lf 105562176487464) (lf 891802892078989348) (lf 5704491029)) (node (lf 12282388643) (lf 918836583665713192) (lf 12282388643) (lf 12282388643)) (node (lf 1712209) (lf 8634085138372831739968) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 6125012663782550487052) (lf 16040943791) (lf 16040943791))) (node (node (lf 1279038238836817932) (lf 1053944576715079738) (lf 891820484265033796) (lf 1279038238836817932)) (node (lf 105015911276699) (lf 8633895976193365557292) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976631495) (lf 8043744303011894837332) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 7231817312605183361044) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 7453313350578433622038) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 1053967666190827620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167501956) (lf 8412616117599299239990) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332690018385) (lf 5903633718300100444168) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81605370723245044590002182) (lf 3309935) (lf 7674638256163890004000) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 8633995046589074866204) (lf 3288719403) (lf 3288719403)) (node (lf 8634004080183119200394) (lf 9150548933142830039098) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071983720075411622) (lf 7010591485112017682440) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 117659959222406) (lf 128652189450280) (lf 7231952430489609371686) (lf 117659959222406)) (node (lf 31339772698647) (lf 1116998268757737512) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206733) (lf 7896161336625625464904) (lf 15101206733) (lf 15101206733)) (node (lf 1941713) (lf 7305631306099873546252) (lf 1941713) (lf 1941713))) (node (node (lf 2214846491) (lf 1035933476472012864) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405487) (lf 8412580083304722071596) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526426882121) (lf 9150611997831264501844) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326231) (lf 7305658332095684329492) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122313) (lf 3490125) (lf 999881586957287446) (lf 1122313)) (node (lf 31338833174537) (lf 963856087935942684) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023109831) (lf 8265105215404137693238) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709958095008) (lf 6272586614173472079880) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 3288473609) (lf 3539321) (lf 1071944679627096096) (lf 3288473609)) (node (lf 16040452267) (lf 8486529180390187106332) (lf 16040452267) (lf 16040452267)) (node (lf 114912724033677) (lf 8043681241621995257920) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630363545429098538) (lf 8191291192222633558024) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5973155861) (lf 1053936880133685292) (lf 7453313361573549899818) (lf 5973155861)) (node (lf 100617327796375) (lf 1117004865827602472) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916691) (lf 8634058121173113978952) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 7453250294686092181516) (lf 8121147479) (lf 8121147479))) (node (node (lf 53330676293661) (lf 1008916277022687304) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691323553) (lf 8412634126500250615852) (lf 106115691323553) (lf 106115691323553)) (node (lf 1558297154224275530) (lf 9150621006130030886998) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359011) (lf 891794095985967124) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 7010483406417541988374) (lf 1204357)) (node (lf 12013838499) (lf 1008922873824018516) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 8634103141776224976940) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832853149) (lf 5460866824533992112136) (lf 14832853149) (lf 14832853149))) (node (node (lf 1400971) (lf 3539291) (lf 7674593216869081333786) (lf 1400971)) (node (lf 129205167055019) (lf 8412535038512355262492) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490512069) (lf 7896071256936496496698) (lf 13490512069) (lf 13490512069)) (node (lf 1876069) (lf 6789140484234552836104) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 963856091493089308) (lf 7305703376888051138596) (lf 10134659219)) (node (lf 11879686289) (lf 864791188308672552) (lf 11879686289) (lf 11879686289)) (node (lf 7449862223) (lf 8043744292016778559552) (lf 7449862223) (lf 7449862223)) (node (lf 15906676941) (lf 5903633720499123699724) (lf 15906676941) (lf 15906676941))) (node (node (lf 837755303000948874) (lf 864793392365174842) (lf 7674737348549831868472) (lf 837755303000948874)) (node (lf 136902151184567) (lf 1117015860944044072) (lf 136902151184567) (lf 136902151184567)) (node (lf 990909030104334484) (lf 9150548943038434689100) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3187075) (lf 6493929535256949604372) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3162431) (lf 7453232285785140805654) (lf 1409359877)) (node (lf 125905692565667) (lf 1026940571136852058) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377215173) (lf 7822284278442500816950) (lf 125908377215173) (lf 125908377215173)) (node (lf 12913148743045081579550) (lf 6124985639985762959368) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 6346382602072256233604) (lf 3457383) (lf 6272631663363885400096) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 7527172387765978988572) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385855918090) (lf 8412634134196832010298) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13208400242012121219142) (lf 8191102041038283653128) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 14295474325) (lf 112159246352424) (lf 6789167522324991524902) (lf 14295474325)) (node (lf 12416606373) (lf 1008908577555300392) (lf 12416606373) (lf 12416606373)) (node (lf 101553310987325458780586000) (lf 9150611986836148224064) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958063) (lf 7010456379322219577356) (lf 1958063) (lf 1958063))) (node (node (lf 86322065875085) (lf 900825487650652224) (lf 999906875724726340) (lf 86322065875085)) (node (lf 104466155454618) (lf 7822257251347178405932) (lf 104466155454618) (lf 104466155454618)) (node (lf 122060220809414) (lf 8634040113371674230868) (lf 122060220809414) (lf 122060220809414)) (node (lf 3178765) (lf 6125039689778361270292) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 855766398478565398) (lf 13221666949)) (node (lf 127005875298467) (lf 1053968765970890854) (lf 127005875298467) (lf 127005875298467)) (node (lf 98530627489893313900199942) (lf 7822338321638029361206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332689952801) (lf 6493929528659879837704) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695889) (lf 3391859) (lf 7305739403486046912544) (lf 1695889)) (node (lf 3154468903) (lf 8412670146501176623132) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 8412724206189379584058) (lf 1679437) (lf 1679437)) (node (lf 2040039) (lf 855758701897170952) (lf 2040039) (lf 2040039))) (node (node (lf 5972877333) (lf 837764098019508268) (lf 7674701309857208188966) (lf 5972877333)) (node (lf 93694038668630720082395158) (lf 981894675969933352) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085524113) (lf 8486457146985404858440) (lf 123709085524113) (lf 123709085524113)) (node (lf 130857723101360) (lf 6789140486433576091660) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 2080595991) (lf 1116998270033264704) (lf 2080595991) (lf 2080595991)) (node (lf 12819325111) (lf 7527172396562072010796) (lf 12819325111) (lf 12819325111)) (node (lf 66526963769429) (lf 8265123247394833252438) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 765693306419363860) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4899086345) (lf 3293521) (lf 6272613645666841002010) (lf 4899086345)) (node (lf 31339370061833) (lf 1116978477548240924) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486466157489772093574) (lf 9150548930943806783542) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859683) (lf 693629115311538184) (lf 1859683) (lf 1859683))) (node (node (lf 5436219409) (lf 3383707) (lf 7010510435711887654948) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 9150620974244193681436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 8633977051981774651456) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407411962059) (lf 5682263784414951669772) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5973155849) (lf 864791193073483830) (lf 882798991359115306) (lf 5973155849)) (node (lf 828762948696850582) (lf 1026937269984591912) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14698569923) (lf 8634085142770878251080) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 792710506137124876) (lf 7986667575) (lf 7986667575))) (node (node (lf 123705863938193) (lf 1053952273296474184) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115624206496) (lf 8043735273822407524396) (lf 106115624206496) (lf 106115624206496)) (node (lf 122610379350227) (lf 8634085152666482901082) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227943) (lf 936830092259754004) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 286725) (lf 3408169) (lf 6125012669280108625942) (lf 286725)) (node (lf 123158188531868) (lf 954875280517398604) (lf 123158188531868) (lf 123158188531868)) (node (lf 6644342851) (lf 8265105209906579554348) (lf 6644342851) (lf 6644342851)) (node (lf 122610245066907) (lf 9150621008329054142554) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 900799099506311300) (lf 3473749) (lf 7305631313796454940698) (lf 900799099506311300)) (node (lf 1400875) (lf 7822194192156302082076) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 8412724203990356328502) (lf 40136939708425) (lf 40136939708425)) (node (lf 6913024035) (lf 6789122469836043321352) (lf 6913024035) (lf 6913024035))) (node (node (lf 10805715081) (lf 117656804573195) (lf 747687704002871332) (lf 10805715081)) (node (lf 26941055115281) (lf 900814488306286632) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854109071898083468) (lf 8265060184905422045248) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986469458690218) (lf 6493920523659648335884) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1269787) (lf 981884783385329718) (lf 882802289893998640) (lf 1269787)) (node (lf 4362543159) (lf 1008923970718318632) (lf 4362543159) (lf 4362543159)) (node (lf 1531272257522516036) (lf 8634112164368642523208) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1933532) (lf 7453367388276404027404) (lf 1933532) (lf 1933532)))) (node (node (node (lf 1335431) (lf 3326257) (lf 6272631657866327261206) (lf 1335431)) (node (lf 12013887651) (lf 1117009265149542484) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 7084387493895012302902) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832803997) (lf 6272523563778688778248) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217674757) (lf 3408225) (lf 7453250302382673575962) (lf 42334217674757)) (node (lf 8633913990596238000266) (lf 8412553052910864777244) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455598217) (lf 9150449853951027707962) (lf 114912455598217) (lf 114912455598217)) (node (lf 195719848296484) (lf 7674584199774221926408) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 12013723795) (lf 1053928084040663068) (lf 7453313358275015016484) (lf 12013723795)) (node (lf 3691405347) (lf 981884780365135912) (lf 3691405347) (lf 3691405347)) (node (lf 13893198023) (lf 9150548936441364922432) (lf 13893198023) (lf 13893198023)) (node (lf 13503516619794991923246) (lf 6789077436038792790028) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1286173) (lf 954865384912748602) (lf 7305793463174249873470) (lf 1286173)) (node (lf 34638576050203) (lf 1117019159478976552) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106488855) (lf 8634085144969901506636) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326211) (lf 7453160227091591118868) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 765694405930991638) (lf 2483200005)) (node (lf 15369281669) (lf 1026943869671735392) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311429) (lf 8633941017687197483062) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101321423) (lf 7305577260705321746440) (lf 15101321423) (lf 15101321423))) (node (node (lf 253969) (lf 3457387) (lf 6789149504627947126816) (lf 253969)) (node (lf 130303739076749) (lf 8412616103305648078876) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410282221763) (lf 8412670162993851039802) (lf 120410282221763) (lf 120410282221763)) (node (lf 15504007335) (lf 6789194527430081380360) (lf 15504007335) (lf 15504007335))) (node (node (lf 3691241495) (lf 117657073008680) (lf 765703202024013862) (lf 3691241495)) (node (lf 12349489300) (lf 918839882200645672) (lf 12349489300) (lf 12349489300)) (node (lf 14027448525) (lf 7896125307828606435400) (lf 14027448525) (lf 14027448525)) (node (lf 16040911023) (lf 693631314334793740) (lf 16040911023) (lf 16040911023))) (node (node (lf 121506840682637) (lf 963875882433953856) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244535) (lf 9150422824656682041388) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287348821) (lf 9150566961834990714964) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 7305631310497920057364) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3195211) (lf 7674737329858134196246) (lf 188423)) (node (lf 1035927981531652230) (lf 774704900767809564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113812943986883) (lf 9150503894947532996662) (lf 113812943986883) (lf 113812943986883)) (node (lf 6510223393) (lf 7453160220494521352200) (lf 6510223393) (lf 6510223393))) (node (node (lf 1695919) (lf 3252619) (lf 855771896036704288) (lf 1695919)) (node (lf 7449600047) (lf 9150548916650155622428) (lf 7449600047) (lf 7449600047)) (node (lf 1495239061920104516) (lf 8634103149472806371386) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2040009) (lf 8191237149027105013768) (lf 2040009) (lf 2040009))) (node (node (lf 5972877321) (lf 954857688331354156) (lf 7674737338654227218470) (lf 5972877321)) (node (lf 101717107957927) (lf 1117002666804314152) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167571) (lf 8412679177889687191624) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 6272640659568023879692) (lf 679987) (lf 679987))) (node (node (lf 6375858207) (lf 954873077803057163) (lf 6375858207) (lf 6375858207)) (node (lf 35738356228145) (lf 8412616112101741101100) (lf 35738356228145) (lf 35738356228145)) (node (lf 66526963769417) (lf 8486511197877514797142) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375389) (lf 855765298966937620) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548875) (lf 3162411) (lf 7010456384819777716246) (lf 548875)) (node (lf 2617548835) (lf 1026932874287022156) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 8412697176895033917484) (lf 14161584323) (lf 14161584323)) (node (lf 999920078253867162) (lf 9150612004428334268512) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1138699) (lf 3408215) (lf 6272631660065350516762) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 8486276978811053899804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852101) (lf 8486529194683838267446) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369789603) (lf 7453205256490795139080) (lf 15369789603) (lf 15369789603))) (node (node (lf 14027071633) (lf 837755301926486044) (lf 7231889378995314442276) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 981879282806915112) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376005711) (lf 7896161332227578953792) (lf 6376005711) (lf 6376005711)) (node (lf 1941739) (lf 7305577262904345001996) (lf 1941739) (lf 1941739))) (node (node (lf 85232590831888008332066826) (lf 1026920779659116598) (lf 8191264192615101841456) (lf 85232590831888008332066826)) (node (lf 8120639543) (lf 1008926169741606952) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 8043735291414593568844) (lf 121510330785989) (lf 121510330785989)) (node (lf 1818814) (lf 936825694213242892) (lf 1818814) (lf 1818814)))) (node (node (node (lf 1597579) (lf 3522871) (lf 7231862349700968775702) (lf 1597579)) (node (lf 55528357404707) (lf 1035945571099918422) (lf 55528357404707) (lf 55528357404707)) (node (lf 97926681079912863791333380) (lf 7896044233139708969014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690034775) (lf 7453115184498247565320) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 7453277323980437848090) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 7896071240443822080028) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 8043681238323460374586) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 6494001586253917896712) (lf 15906676933) (lf 15906676933))) (node (node (lf 7748434236364146507923) (lf 100064618266664) (lf 7453367401470543560740) (lf 7748434236364146507923)) (node (lf 1466531) (lf 1116992771199516712) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 9150566950839874437184) (lf 16040714439) (lf 16040714439)) (node (lf 16040943847) (lf 675616915825278988) (lf 16040943847) (lf 16040943847))) (node (node (lf 18143888187405) (lf 1008908580441292858) (lf 891817185730150462) (lf 18143888187405)) (node (lf 1414164371814563866) (lf 7822239236948668891180) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 65426780905495) (lf 8634112166567665778764) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 6125012668180596998164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 7674638250666331865110) (lf 10000343173)) (node (lf 30239724216359) (lf 1117015861950873696) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 7896107283534492270646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967038159) (lf 8191020976244990836744) (lf 14967038159) (lf 14967038159))) (node (node (lf 385055) (lf 3244399) (lf 765699903489130528) (lf 385055)) (node (lf 1062944631225090188) (lf 8043699236229295472668) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129207314800843) (lf 8043744288718243676218) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407143526599) (lf 7453277314084833198088) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 100065692762246) (lf 125353654517800) (lf 7453277330577507614758) (lf 100065692762246)) (node (lf 1499191) (lf 1008911876090232872) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 8486421118188385828936) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958097) (lf 6789122472035066576908) (lf 1958097) (lf 1958097))) (node (node (lf 990879889489084556) (lf 1008911878976176192) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11732417495893935505438) (lf 7896071249239915102252) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332287348809) (lf 9150593983432754987092) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211543) (lf 738671708655091732) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1237127) (lf 3342667) (lf 936831191771381782) (lf 1237127)) (node (lf 22542605918217) (lf 900805692213231644) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 8412670160794827784246) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025113761) (lf 5903651732698609958920) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 2214731789) (lf 3449251) (lf 7674755349754201849888) (lf 2214731789)) (node (lf 16040468655) (lf 8486511165991677591580) (lf 16040468655) (lf 16040468655)) (node (lf 121510062301387) (lf 7527172407557188288576) (lf 121510062301387) (lf 121510062301387)) (node (lf 61030076604459) (lf 7674755336560062316552) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5972959253) (lf 1008900883591462956) (lf 999890383050309670) (lf 5972959253)) (node (lf 101717107859607) (lf 1008918473160097832) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150867) (lf 8265123239698251857992) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 6494019602851450667020) (lf 1728691) (lf 1728691))) (node (node (lf 4362346525) (lf 981894678989979720) (lf 4362346525) (lf 4362346525)) (node (lf 11806208975238511067168) (lf 7822338316140471222316) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1794139) (lf 8634103164865969160278) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 882786896731209748) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 6272613643467817746454) (lf 77978150488493595035746308)) (node (lf 87650737709102135901454371) (lf 1117004867103031372) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15235342531) (lf 8486511174787770613804) (lf 15235342531) (lf 15235342531)) (node (lf 15101305051) (lf 9150621013826612281444) (lf 15101305051) (lf 15101305051))) (node (node (lf 614411) (lf 3440987) (lf 7453223280784909303834) (lf 614411)) (node (lf 129204361732267) (lf 7527091322972686172188) (lf 129204361732267) (lf 129204361732267)) (node (lf 12101460473106039095304) (lf 9150620988537844842550) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15772442819) (lf 6125057697579801018376) (lf 15772442819) (lf 15772442819))) (node (node (lf 1543675923) (lf 918820095219302428) (lf 8781415881189735350308) (lf 1543675923)) (node (lf 12953460911) (lf 1053936877918584872) (lf 12953460911) (lf 12953460911)) (node (lf 7449731147) (lf 8486457142587358347328) (lf 7449731147) (lf 7449731147)) (node (lf 1941733) (lf 8191020978444014092300) (lf 1941733) (lf 1941733))) (node (node (lf 120407060603027) (lf 1053942377691824182) (lf 7453367412465659838520) (lf 120407060603027)) (node (lf 8120639529) (lf 1026943867054456872) (lf 8120639529) (lf 8120639529)) (node (lf 120960574963908) (lf 9150539935839179931724) (lf 120960574963908) (lf 120960574963908)) (node (lf 991297) (lf 6051207677487115059220) (lf 991297) (lf 991297)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 6494001593950499291158) (lf 7158066364012550996100)) (node (lf 10773096719422698307588) (lf 1008926172627337306) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125907840311491) (lf 9150422830154240180278) (lf 125907840311491) (lf 125907840311491)) (node (lf 12913153249393756520478) (lf 5682263782215928414216) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 112711552868493) (lf 3359079) (lf 7674674281662374150170) (lf 112711552868493)) (node (lf 1351106279510458380) (lf 8486367050803601473564) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829979607107) (lf 8633977048683239768122) (lf 58829979607107) (lf 58829979607107)) (node (lf 1062975421309026468) (lf 7453232278088559411208) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10537312403) (lf 105562444922920) (lf 936838888352776228) (lf 10537312403)) (node (lf 12282388627) (lf 954865381221548072) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 9150593972437638709312) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958119) (lf 6272586616372495335436) (lf 1958119) (lf 1958119))) (node (node (lf 1279039888305586188) (lf 1116994971229945914) (lf 8191246189211708604484) (lf 1279039888305586188)) (node (lf 105015911211163) (lf 9150404810258172526636) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976631447) (lf 8265105231896812109908) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227913) (lf 7305604288900155785236) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 7674674279463350894614) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 1053967666459263076) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1630279) (lf 8486403093894271664182) (lf 1630279) (lf 1630279)) (node (lf 6510338137) (lf 6051207670890045292552) (lf 6510338137) (lf 6510338137))) (node (node (lf 1187979) (lf 3342703) (lf 792721501253402656) (lf 1187979)) (node (lf 3288719399) (lf 9150503880653881835548) (lf 3288719399) (lf 3288719399)) (node (lf 8634058124478226456714) (lf 8265123232001670463546) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1892581) (lf 7305739390291907379208) (lf 1892581) (lf 1892581))) (node (node (lf 2214780949) (lf 136348502523944) (lf 7453313359374526644262) (lf 2214780949)) (node (lf 34638307680295) (lf 918844280247222312) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556881) (lf 8043735289215570313288) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941681) (lf 7674566187574735667212) (lf 1941681) (lf 1941681))) (node (node (lf 2214846487) (lf 1053947874981527616) (lf 2214846487) (lf 2214846487)) (node (lf 12953575611) (lf 8486367059599694495788) (lf 12953575611) (lf 12953575611)) (node (lf 5973401673) (lf 8634112170965712289876) (lf 5973401673) (lf 5973401673)) (node (lf 3408153) (lf 747678907909849108) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541129293829) (lf 3178833) (lf 1071939182068957206) (lf 22541129293829)) (node (lf 31339370061861) (lf 1008892084880736284) (lf 31339370061861) (lf 31339370061861)) (node (lf 7896134315035445444742) (lf 8412679167994082541622) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1013431976714698912) (lf 6493947543058389352456) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 5435957257) (lf 3187075) (lf 6272640672762163413028) (lf 5435957257)) (node (lf 12819226791) (lf 8634103132980131954716) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301325) (lf 8265042170506912530496) (lf 121510062301325) (lf 121510062301325)) (node (lf 1630363545428901930) (lf 999873890375893000) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3825475593) (lf 1116987274648551468) (lf 828755795830571050) (lf 3825475593)) (node (lf 105015642742935) (lf 963886874261880872) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698602707) (lf 9150566955237920948296) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 765688908372852748) (lf 8121147447) (lf 8121147447))) (node (node (lf 6510092321) (lf 1026930675263766600) (lf 6510092321) (lf 6510092321)) (node (lf 106115288670369) (lf 8633995055385167888428) (lf 106115288670369) (lf 106115288670369)) (node (lf 1558297154224275482) (lf 9150639020528540401750) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195173) (lf 8191246162823429537812) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 7453205264187376533526) (lf 1335429)) (node (lf 15235063971) (lf 1008922874092453972) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 9150611975841031946284) (lf 1613893) (lf 1613893)) (node (lf 15101305045) (lf 5682227753418909384712) (lf 15101305045) (lf 15101305045))) (node (node (lf 1663115) (lf 3162463) (lf 747682206444732442) (lf 1663115)) (node (lf 129205167022243) (lf 8633895967397272535068) (lf 129205167022243) (lf 129205167022243)) (node (lf 110514274869385) (lf 8265006138411358617658) (lf 110514274869385) (lf 110514274869385)) (node (lf 195719848542276) (lf 7010501413119470108680) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 10403094675) (lf 981870490002604060) (lf 7453277329477995986980) (lf 10403094675)) (node (lf 12953460881) (lf 900819985864507432) (lf 12953460881) (lf 12953460881)) (node (lf 14027448523) (lf 8265105220901695832128) (lf 14027448523) (lf 14027448523)) (node (lf 15906676909) (lf 6051207673089068548108) (lf 15906676909) (lf 15906676909))) (node (node (lf 981870491076804746) (lf 900822184887795719) (lf 891813887195267128) (lf 981870491076804746)) (node (lf 16711688377) (lf 1035953265466703912) (lf 16711688377) (lf 16711688377)) (node (lf 120960574849172) (lf 8265123241897275113548) (lf 120960574849172) (lf 120960574849172)) (node (lf 3195139) (lf 6789077440436839301140) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3277119) (lf 7674593214670058078230) (lf 2483101701)) (node (lf 15369281699) (lf 1053962168901124186) (lf 15369281699) (lf 15369281699)) (node (lf 117111478853765) (lf 7896071254737473241142) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025195735) (lf 6493920521460625080328) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 7526974222789667537028) (lf 3539303) (lf 6493992592248802672672) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 7822320292945868685340) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385788735498) (lf 8633995063081749282874) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13208400242012121219110) (lf 8781397851398063046664) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14295408773) (lf 112159514787880) (lf 7010528451209908797478) (lf 14295408773)) (node (lf 12416606357) (lf 1026922976333217832) (lf 12416606357) (lf 12416606357)) (node (lf 12396576851988690042896) (lf 8634112159970596012096) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040943847) (lf 7231817308207136849932) (lf 16040943847) (lf 16040943847))) (node (node (lf 121506572230805) (lf 900825483422728203) (lf 1071964470836396100) (lf 121506572230805)) (node (lf 104466155389082) (lf 8043618180232095678508) (lf 104466155389082) (lf 104466155389082)) (node (lf 122060220809366) (lf 9150548947436481200212) (lf 122060220809366) (lf 122060220809366)) (node (lf 3195149) (lf 6272613642368306118676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3408201) (lf 7305793441184017317910) (lf 13221798021)) (node (lf 127005875364007) (lf 1117019160485757030) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 8043699250522946633782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338081) (lf 6789077433839769534472) (lf 6510338081) (lf 6510338081))) (node (node (lf 1433739) (lf 3424627) (lf 7453313356075991760928) (lf 1433739)) (node (lf 4228243499) (lf 8634031075386093895708) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921925) (lf 8486511182484352008250) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892553) (lf 7305793433487435923464) (lf 1892553) (lf 1892553))) (node (node (lf 2214780937) (lf 864785695783780396) (lf 855775194571587622) (lf 2214780937)) (node (lf 93696104730989123407855654) (lf 1008916274136809512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027399313) (lf 8634031099575349706824) (lf 14027399313) (lf 14027399313)) (node (lf 974931) (lf 7010501415318493364236) (lf 974931) (lf 974931))) (node (node (lf 4228112411) (lf 918844284206678088) (lf 4228112411) (lf 4228112411)) (node (lf 12819325103) (lf 7822320301741961707564) (lf 12819325103) (lf 12819325103)) (node (lf 6510288981) (lf 8412697199984778100822) (lf 6510288981) (lf 6510288981)) (node (lf 3244315) (lf 7231916391796985692180) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4899282953) (lf 3342673) (lf 6493974574551758274586) (lf 4899282953)) (node (lf 10920724719606218145828) (lf 6715389547731715719196) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486466157489704943750) (lf 8265123229802647207990) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913040483) (lf 6051252706886319079432) (lf 6913040483) (lf 6913040483))) (node (node (lf 9731940489) (lf 85771235328007) (lf 7231871364596804927524) (lf 9731940489)) (node (lf 1450033) (lf 9150638988642703196188) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 9150485886046581620800) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407411962027) (lf 5903624713299868942348) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10330428900450144256008) (lf 900819990092513334) (lf 7453313364872084783152) (lf 10330428900450144256008)) (node (lf 855785096552431766) (lf 1035944469373550632) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14698569875) (lf 9150593976835685220424) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 7231952416195958210572) (lf 2039929) (lf 2039929))) (node (node (lf 123708011454621) (lf 1117002666804314119) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115221553312) (lf 8265096202707324796972) (lf 106115221553312) (lf 106115221553312)) (node (lf 122610379350219) (lf 9150593986731289870426) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260711) (lf 999880487445659668) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 548869) (lf 3424553) (lf 6272586621870053474326) (lf 548869)) (node (lf 1008911880453062800) (lf 963882479503720524) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5033746499) (lf 8412679162496524402732) (lf 5033746499) (lf 5033746499)) (node (lf 122610245001371) (lf 9150639022727563657306) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 109960357789828) (lf 3490133) (lf 7674566195271317061658) (lf 109960357789828)) (node (lf 58827026571307) (lf 7895981168451274506268) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933703852103) (lf 8486511180285328752694) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504023779) (lf 7010483398720960593928) (lf 15504023779) (lf 15504023779))) (node (node (lf 11879456905) (lf 85771235426332) (lf 6494019616045590200356) (lf 11879456905)) (node (lf 35737416572945) (lf 918828887084204072) (lf 35737416572945) (lf 35737416572945)) (node (lf 1695823) (lf 8412634137495366893632) (lf 1695823) (lf 1695823)) (node (lf 1071986469458493610) (lf 6789068428839538032652) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 50031738724379) (lf 981884783653765174) (lf 7674737344151785357360) (lf 50031738724379)) (node (lf 66524816023607) (lf 1026938369496236072) (lf 66524816023607) (lf 66524816023607)) (node (lf 1531272257522515988) (lf 9150620998433449492552) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16040845503) (lf 882782498684698636) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1597575) (lf 3359031) (lf 6493992586751244533782) (lf 1597575)) (node (lf 15235113123) (lf 981902375571374166) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 7379535399074901999670) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832738461) (lf 6493884492663606050824) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 3514795) (lf 7674611231267590848538) (lf 42334217805837)) (node (lf 8633913991695749628042) (lf 9150422815860589019164) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490495625) (lf 7527172404258653405242) (lf 13490495625) (lf 13490495625)) (node (lf 15369789637) (lf 738665111585325064) (lf 15369789637) (lf 15369789637))) (node (node (lf 14161207443) (lf 1116978478555529244) (lf 828752497295687716) (lf 14161207443)) (node (lf 3691405331) (lf 1008906378532012072) (lf 3691405331) (lf 3691405331)) (node (lf 14966972619) (lf 8265123235300205346880) (lf 14966972619) (lf 14966972619)) (node (lf 1648378493627121710) (lf 7231799293808627335180) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 18143888236565) (lf 963872583899070522) (lf 7674728344649111994430) (lf 18143888236565)) (node (lf 32439015923739) (lf 1117021358502264872) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232641470535) (lf 9150593979034708475980) (lf 52232641470535) (lf 52232641470535)) (node (lf 3350935) (lf 7674521155976508391444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 7231916392896497319958) (lf 4630683653)) (node (lf 1026915284114751620) (lf 1035951068658057312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182341) (lf 9150449851752004452406) (lf 125908377182341) (lf 125908377182341)) (node (lf 122610245099727) (lf 7453151213295266594824) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 647185) (lf 3506539) (lf 7231871362397781671968) (lf 647185)) (node (lf 792728653582860428) (lf 8486403079600620503068) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129206375243971) (lf 8486457139288823463994) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040911047) (lf 7010555456314998652936) (lf 16040911047) (lf 16040911047))) (node (node (lf 5838921751) (lf 119856096297000) (lf 8781415882289246978086) (lf 5838921751)) (node (lf 101167016476820) (lf 954868679756480552) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085573321) (lf 8043699260418551283784) (lf 123709085573321) (lf 123709085573321)) (node (lf 1958125) (lf 6125039685380314759180) (lf 1958125) (lf 1958125))) (node (node (lf 121506572181645) (lf 981890280943468608) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576148527) (lf 7379562415175108132908) (lf 34638576148527) (lf 34638576148527)) (node (lf 48934106603593) (lf 8412724220483030745172) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260687) (lf 7674566191972782178324) (lf 3260687) (lf 3260687)))) (node (node (node (lf 319495) (lf 3244363) (lf 891795195497594902) (lf 319495)) (node (lf 8486322024707295297670) (lf 819740897712603164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497987) (lf 7896161326730020814902) (lf 118210990497987) (lf 118210990497987)) (node (lf 12986944728738332016672) (lf 7674521149379438624776) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 927837190414745734) (lf 3375481) (lf 882793493800976416) (lf 927837190414745734)) (node (lf 11879702699) (lf 8412697168098940895260) (lf 11879702699) (lf 11879702699)) (node (lf 1495239061920104460) (lf 9150611983537613340730) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136354878750920) (lf 7674737322161552801800) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 5973155863) (lf 963864887317676076) (lf 891803991590617126) (lf 5973155863)) (node (lf 101717107957911) (lf 954875276826345512) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107603027) (lf 8486466154184659615816) (lf 6107603027) (lf 6107603027)) (node (lf 1666396739890462770) (lf 6789149493632830849036) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1318945) (lf 954873081494143048) (lf 1318945) (lf 1318945)) (node (lf 35738356228129) (lf 8486403088396713525292) (lf 35738356228129) (lf 35738356228129)) (node (lf 6510288969) (lf 8634085150467459645526) (lf 6510288969) (lf 6510288969)) (node (lf 3391773) (lf 7305793440084505690132) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286739) (lf 3195179) (lf 693636811892932630) (lf 286739)) (node (lf 2885984291) (lf 1026932874555457612) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 8486484153190006341676) (lf 15235326147) (lf 15235326147)) (node (lf 999920078253801626) (lf 8634112177562782056544) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 106507) (lf 3424599) (lf 6493992588950267789338) (lf 106507)) (node (lf 90068884478223274941366282) (lf 9150359765465805717532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 8634103147273783115830) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772475619) (lf 7674566185375712411656) (lf 15772475619) (lf 15772475619))) (node (node (lf 14027202705) (lf 864776899690758172) (lf 7453250307880231714852) (lf 14027202705)) (node (lf 11215908654132681310224) (lf 1008900880973791272) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7449747535) (lf 8043735284817523802176) (lf 7449747535) (lf 7449747535)) (node (lf 15906726117) (lf 7453151215494289850380) (lf 15906726117) (lf 15906726117))) (node (node (lf 85232590957988797898440714) (lf 1026920779927552054) (lf 936845485422542896) (lf 85232590957988797898440714)) (node (lf 4362543145) (lf 1026940568519524392) (lf 4362543145) (lf 4362543145)) (node (lf 121510330785941) (lf 8265096220299510841420) (lf 121510330785941) (lf 121510330785941)) (node (lf 15973728446) (lf 1071933684510818316) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 1335443) (lf 3359035) (lf 7453223278585886048278) (lf 1335443)) (node (lf 24741763391493) (lf 1053959969609433174) (lf 24741763391493) (lf 24741763391493)) (node (lf 117111478853827) (lf 8264979114614571089974) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690034719) (lf 7674476113383164837896) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 95117487743109) (lf 3457381) (lf 792718202718519322) (lf 95117487743109)) (node (lf 24741897609229) (lf 8043645193033766928412) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829174317131) (lf 8265042167208377647162) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906676901) (lf 6789149491433807593480) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 100064886702120) (lf 882795692824231972) (lf 1220629)) (node (lf 1466515) (lf 864793387331960872) (lf 1466515) (lf 1466515)) (node (lf 16040845519) (lf 8412724209487914467392) (lf 16040845519) (lf 16040845519)) (node (lf 1958123) (lf 5903651734897633214476) (lf 1958123) (lf 1958123))) (node (node (lf 1279039888305635348) (lf 1026922978950807610) (lf 936853182003937342) (lf 1279039888305635348)) (node (lf 1414162721943142426) (lf 8043600165833586163756) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 103367511432038939215151174) (lf 9150621000632472748108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3383707) (lf 6272586620770541846548) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 792716003695263766) (lf 11074084997)) (node (lf 56628540153895) (lf 1117015862219309152) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412670170696942895236) (lf 8043681236124437119030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1008928926708973774) (lf 8781316786604770230280) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 647199) (lf 3260783) (lf 7231916398394055458848) (lf 647199)) (node (lf 1062946280693858444) (lf 8265060165114212745244) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 129207314768067) (lf 8265105217603160948794) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407143526567) (lf 792708307113869320) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117657878806662) (lf 126452897726504) (lf 7674638259462424887334) (lf 117657878806662)) (node (lf 34638441930791) (lf 1026926274868150312) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027432137) (lf 8633995070778330677320) (lf 14027432137) (lf 14027432137)) (node (lf 1958065) (lf 7010483400919983849484) (lf 1958065) (lf 1958065))) (node (node (lf 990878240020267148) (lf 1026926277217255488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732412989545260630046) (lf 8043645201829859950636) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526963769431) (lf 8486529211176512684116) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227927) (lf 6494001592850987663380) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1368199) (lf 3391821) (lf 8191291199919214952470) (lf 1368199)) (node (lf 31339370061863) (lf 918820090991149084) (lf 31339370061863) (lf 31339370061863)) (node (lf 127007486173379) (lf 8634031089679745056822) (lf 127007486173379) (lf 127007486173379)) (node (lf 123709890896033) (lf 6051225685288554807304) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 3288473613) (lf 3473785) (lf 909815091565248544) (lf 3288473613)) (node (lf 11745452199) (lf 8634085118581622439964) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849541) (lf 7822320312737077985344) (lf 121509793849541) (lf 121509793849541)) (node (lf 58830516477995) (lf 909801897425715208) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3825377289) (lf 1008900883859898412) (lf 792726998811541546) (lf 3825377289)) (node (lf 105015642841255) (lf 1026932871938015272) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698586323) (lf 8412697192288196706376) (lf 14698586323) (lf 14698586323)) (node (lf 15168323762) (lf 6789167508031340363788) (lf 15168323762) (lf 15168323762))) (node (node (lf 6509830173) (lf 981894679258415176) (lf 6509830173) (lf 6509830173)) (node (lf 106115691389105) (lf 8043699245025388494892) (lf 106115691389105) (lf 106115691389105)) (node (lf 52232909840411) (lf 9150611998930776129622) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522845) (lf 8781532965983954173972) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 6493974572352735019030) (lf 1106053)) (node (lf 11208532131) (lf 963886877550231636) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 8634085127377715462188) (lf 14161633475) (lf 14161633475)) (node (lf 14832853205) (lf 9150639028225121796196) (lf 14832853205) (lf 14832853205))) (node (node (lf 1155211) (lf 3473755) (lf 6272640667264605274138) (lf 1155211)) (node (lf 102815948431523) (lf 7822239228152575868956) (lf 102815948431523) (lf 102815948431523)) (node (lf 12101460473106039078920) (lf 9150639002936354357302) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15772442787) (lf 6272631650169745866760) (lf 15772442787) (lf 15772442787))) (node (node (lf 1812127763) (lf 954848892238331932) (lf 6789194542823244169252) (lf 1812127763)) (node (lf 106114751766673) (lf 1116987273641295912) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989319) (lf 8634031095177303195712) (lf 6375989319) (lf 6375989319)) (node (lf 1941709) (lf 8781316788803793485836) (lf 1941709) (lf 1941709))) (node (node (lf 120409073885339) (lf 1116992772206690358) (lf 7674728341350577111096) (lf 120409073885339)) (node (lf 12953526455) (lf 1035951066443415592) (lf 12953526455) (lf 12953526455)) (node (lf 120960574963860) (lf 8043744298613848326220) (lf 120960574963860) (lf 120960574963860)) (node (lf 794689) (lf 6124994653782087483412) (lf 794689) (lf 794689)))) (node (node (node (lf 1089541) (lf 3506491) (lf 7010510428015306260502) (lf 1089541)) (node (lf 10773348921001831055364) (lf 1026940570868416602) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125908377182403) (lf 7379562420672666271798) (lf 125908377182403) (lf 125908377182403)) (node (lf 12913153249393756454942) (lf 5903624711100845686792) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 112711552835717) (lf 3408231) (lf 828746999737548826) (lf 112711552835717)) (node (lf 1351104630041640972) (lf 8633941003393546321948) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99739700883462732043010058) (lf 9150485882748046737466) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892455) (lf 7674593206973476683784) (lf 1892455) (lf 1892455))) (node (node (lf 14295408787) (lf 109960223064104) (lf 999889283538681892) (lf 14295408787)) (node (lf 12550824099) (lf 963872580610506792) (lf 12550824099) (lf 12550824099)) (node (lf 53331750395977) (lf 8486529200181396406336) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911055) (lf 6493947545257412608012) (lf 16040911055) (lf 16040911055))) (node (node (lf 88521223397525) (lf 1116994971498381370) (lf 909834882774548548) (lf 88521223397525)) (node (lf 102816351084699) (lf 7379535393577343860780) (lf 102816351084699) (lf 102816351084699)) (node (lf 118211661586583) (lf 8412679184486756958292) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 7674539170375017906196) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 828744800714293270) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1117018060974129252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151028807) (lf 8633977046484216512566) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332690018337) (lf 6124994647185017716744) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1187975) (lf 3482023) (lf 7010591498306157215776) (lf 1187975)) (node (lf 4228259887) (lf 7896161312436369653788) (lf 4228259887) (lf 4228259887)) (node (lf 8634058123378647646346) (lf 8412697184591615311930) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16711999717) (lf 7674674271766769500168) (lf 16711999717) (lf 16711999717))) (node (node (lf 1543675913) (lf 136348770959400) (lf 7674674288259443916838) (lf 1543675913)) (node (lf 34638307581975) (lf 954873077803057192) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027432081) (lf 8265096218100487585864) (lf 14027432081) (lf 14027432081)) (node (lf 15906513073) (lf 720652912099065868) (lf 15906513073) (lf 15906513073))) (node (node (lf 4228128799) (lf 1053947875249963072) (lf 4228128799) (lf 4228128799)) (node (lf 12953575607) (lf 8633941012189639344172) (lf 12953575607) (lf 12953575607)) (node (lf 8120901719) (lf 9150621005030519259220) (lf 8120901719) (lf 8120901719)) (node (lf 3490073) (lf 6494019607249497178132) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2751537157) (lf 3211601) (lf 6051252716781923729434) (lf 2751537157)) (node (lf 26940786647049) (lf 1026906483658653724) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486430125394151096454) (lf 8486466144289054965814) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709957996704) (lf 6789095448238279049224) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 3288604689) (lf 3219847) (lf 6494001601647080685604) (lf 3288604689)) (node (lf 16040452263) (lf 9150611967044938924060) (lf 16040452263) (lf 16040452263)) (node (lf 121509793800333) (lf 8412616123096857378880) (lf 121509793800333) (lf 121509793800333)) (node (lf 1630361895557480490) (lf 1071931485487562760) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5972959241) (lf 1116987274916986924) (lf 7453340383171314171946) (lf 5972959241)) (node (lf 855785096552530086) (lf 981901273039798312) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14430134467) (lf 8412724213885960978504) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 6789194529629104635916) (lf 7986798679) (lf 7986798679))) (node (node (lf 87046201075363972919820304) (lf 1026930675532202056) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115624272048) (lf 9150503889449974857772) (lf 106115624272048) (lf 106115624272048)) (node (lf 1558297154224209946) (lf 8412724223781565628506) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162407) (lf 7674755343157132083220) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 7674566193072293806102) (lf 1597573)) (node (lf 11476983971) (lf 1053958870097805396) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 8634112148975479734316) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101305037) (lf 5903588682303826657288) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 3277151) (lf 6494019610548032061466) (lf 1155085)) (node (lf 6862972516324592599178) (lf 9150404801462079504412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399367) (lf 8412580091001303466042) (lf 14027399367) (lf 14027399367)) (node (lf 195719848542244) (lf 7231862342004387381256) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 12013707411) (lf 1008892087766876188) (lf 7674638258362913259556) (lf 12013707411)) (node (lf 864788446912544912) (lf 918834384642424872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448519) (lf 8412679173491640680512) (lf 14027448519) (lf 14027448519)) (node (lf 15906480301) (lf 6124994649384040972300) (lf 15906480301) (lf 15906480301))) (node (node (lf 981886983818403978) (lf 900822184887795723) (lf 7674755362948341383224) (lf 981886983818403978)) (node (lf 136352328261814) (lf 1053967664244621352) (lf 136352328261814) (lf 136352328261814)) (node (lf 1761367) (lf 9150566957436944203852) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 7010438369321756573716) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3309887) (lf 747680007421476886) (lf 4630585349)) (node (lf 11611185285) (lf 1117012563415990362) (lf 11611185285) (lf 11611185285)) (node (lf 125907571875973) (lf 8265006136212335362102) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101321435) (lf 6789068426640514777096) (lf 15101321435) (lf 15101321435))) (node (node (lf 7527046280383705464964) (lf 3359083) (lf 738678305724858400) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 7896107269240841109532) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813212455107) (lf 9150503897146556252218) (lf 113813212455107) (lf 113813212455107)) (node (lf 13208400238163494748198) (lf 6494019600652427411464) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 954848892909928580) (lf 116557292929064) (lf 7231889380094826070054) (lf 954848892909928580)) (node (lf 12013838485) (lf 1053944574500093992) (lf 12013838485) (lf 12013838485)) (node (lf 12396644407632502259728) (lf 9150620994035402981440) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040943823) (lf 7305604284502109274124) (lf 16040943823) (lf 16040943823))) (node (node (lf 121506572230797) (lf 918839886160166976) (lf 936857580050448454) (lf 121506572230797)) (node (lf 102816283967642) (lf 8264979109117012951084) (lf 102816283967642) (lf 102816283967642)) (node (lf 118211594469526) (lf 8265123246295321624660) (lf 118211594469526) (lf 118211594469526)) (node (lf 3293453) (lf 6789122476433113088020) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7231862348606289805445) (lf 3457353) (lf 7453367393773962166294) (lf 7231862348606289805445)) (node (lf 819750800901554310) (lf 1117019160754192486) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 8265060179407863906358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510288977) (lf 7010438362724686807048) (lf 6510288977) (lf 6510288977))) (node (node (lf 1695883) (lf 3473779) (lf 7674674284960909033504) (lf 1695883)) (node (lf 7449468971) (lf 9150539909450900865052) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921869) (lf 8634085135074296856634) (lf 44535388921869) (lf 44535388921869)) (node (lf 16711999689) (lf 7453367386077380771848) (lf 16711999689) (lf 16711999689))) (node (node (lf 3825475607) (lf 900814492534374444) (lf 7453367402570055188518) (lf 3825475607)) (node (lf 93696104730989123407855638) (lf 1026930672914726952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206673) (lf 9150539933640156676168) (lf 15101206673) (lf 15101206673)) (node (lf 974899) (lf 7453223273088327909388) (lf 974899) (lf 974899))) (node (node (lf 6375596059) (lf 918844284475113544) (lf 6375596059) (lf 6375596059)) (node (lf 12819292335) (lf 7896107278036934131756) (lf 12819292335) (lf 12819292335)) (node (lf 66526426865737) (lf 8486484176279750525014) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 7305703368091958116372) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79791760605864921497911300) (lf 3375445) (lf 6789122479731647971354) (lf 79791760605864921497911300)) (node (lf 10920724715757726105608) (lf 6862963500321660567580) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1646665) (lf 8412697182392592056374) (lf 1646665) (lf 1646665)) (node (lf 7181475939) (lf 6125039683181291503624) (lf 7181475939) (lf 7181475939))) (node (node (lf 10805715085) (lf 9328459783) (lf 7305658340891777351716) (lf 10805715085)) (node (lf 26941189365801) (lf 819749693805658152) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707800064226900869260) (lf 7822338327135587500096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407411765419) (lf 6051198665889813790732) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10330573028833030750228) (lf 900819990360948790) (lf 828759094365454384) (lf 10330573028833030750228)) (node (lf 855784546461073558) (lf 1053958868151468072) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8043744303020015894674) (lf 8486529204579442917448) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693419988264353848) (lf 7453313345080875483148) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 123708011454609) (lf 1117002667811340360) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 8412670155297269645356) (lf 1597507) (lf 1597507)) (node (lf 122610379350171) (lf 8486529214475047567450) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309863) (lf 1071938082557329428) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155659) (lf 3457321) (lf 6493947550754970746902) (lf 155659)) (node (lf 123158188531856) (lf 981896878281670732) (lf 123158188531856) (lf 123158188531856)) (node (lf 13356277955) (lf 9150548925446248644652) (lf 13356277955) (lf 13356277955)) (node (lf 120410684874907) (lf 8486529217773582450784) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 109960827576454) (lf 3539285) (lf 720660608680460314) (lf 109960827576454)) (node (lf 58826892337187) (lf 8264916049926136627228) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535120453641) (lf 8634085132875273601078) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772459235) (lf 7231844327605877866504) (lf 15772459235) (lf 15772459235))) (node (node (lf 14026940553) (lf 774704907143184412) (lf 6789167521225479897124) (lf 14026940553)) (node (lf 91880723694654925561987088) (lf 954857684640038952) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5436465227) (lf 8633995066380284166208) (lf 5436465227) (lf 5436465227)) (node (lf 1062978719843958954) (lf 7010429357724455305228) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 50031738740763) (lf 1008906381149601846) (lf 891809489148756016) (lf 50031738740763)) (node (lf 3825655849) (lf 1053959967663112232) (lf 3825655849) (lf 3825655849)) (node (lf 1531270608053633044) (lf 9150639012831959007304) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1949918) (lf 7674737324360576057356) (lf 1949918) (lf 1949918)))) (node (node (node (lf 1204363) (lf 3408183) (lf 6789140491931134230550) (lf 1204363)) (node (lf 8338730055520019054755) (lf 1008923973335646294) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150469) (lf 7527109351664846848054) (lf 55530505150469) (lf 55530505150469)) (node (lf 8265136760400524181660) (lf 6789032397843495747592) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 80999653353768227677749252) (lf 3375461) (lf 765696604954247194) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 7379562406379015110684) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 7822320309438543102010) (lf 14027399305) (lf 14027399305)) (node (lf 15369789605) (lf 8191093033839028895752) (lf 15369789605) (lf 15369789605))) (node (node (lf 12013756563) (lf 1116978478823964700) (lf 8781478931584518651940) (lf 12013756563)) (node (lf 1499315) (lf 1026920777309929512) (lf 1499315) (lf 1499315)) (node (lf 16040714443) (lf 8412697187890150195264) (lf 16040714443) (lf 16040714443)) (node (lf 1648378493358686254) (lf 7453160222693544607756) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 18143888236557) (lf 981886982677020730) (lf 882809986475393086) (lf 18143888236557)) (node (lf 1414164371814629418) (lf 7084369473998944649260) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 65427317907527) (lf 8486529206778466173004) (lf 65427317907527) (lf 65427317907527)) (node (lf 3449251) (lf 675621313871790100) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 7305703369191469744150) (lf 4630814725)) (node (lf 1368103) (lf 1053965467167572064) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 7527172402059630149686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070935) (lf 7674512142180183867400) (lf 14967070935) (lf 14967070935))) (node (node (lf 385035) (lf 3539307) (lf 7453232291282698944544) (lf 385035)) (node (lf 1062946280693907620) (lf 8633977032190565351452) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 129207314784459) (lf 8634031091878768312378) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911015) (lf 7231916385199915925512) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517546408279781031942) (lf 123154362794024) (lf 6789194543922755797030) (lf 84023517546408279781031942)) (node (lf 11946721428) (lf 963875879145439272) (lf 11946721428) (lf 11946721428)) (node (lf 14027448521) (lf 8265060189303468556360) (lf 14027448521) (lf 14027448521)) (node (lf 16040960209) (lf 6272613637970259607564) (lf 16040960209) (lf 16040960209))) (node (node (lf 720662262378037388) (lf 981890281211904064) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576148511) (lf 7527136367765052981292) (lf 34638576148511) (lf 34638576148511)) (node (lf 66526426882133) (lf 8486511196778003169364) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 720657310145576980) (lf 3293455) (lf 3293455)))) (node (node (node (lf 581639) (lf 3260747) (lf 7674755344256643710998) (lf 581639)) (node (lf 26940786663461) (lf 837755296490520604) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211393167559) (lf 8043735279319965663286) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025212113) (lf 675614716802023432) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1187857) (lf 3408249) (lf 7674737335355692335136) (lf 1187857)) (node (lf 11879702695) (lf 9150566931048665137180) (lf 11879702695) (lf 11879702695)) (node (lf 1495237412451287052) (lf 9150620990736868098106) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1925227) (lf 891787498916200456) (lf 1925227) (lf 1925227))) (node (node (lf 2214764553) (lf 963864887586111532) (lf 909818390100131878) (lf 2214764553)) (node (lf 105015777091751) (lf 963882476215304232) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107619411) (lf 8634040106774604464200) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 7453232280287582666764) (lf 1859795) (lf 1859795))) (node (node (lf 2214846493) (lf 963880280480464968) (lf 2214846493) (lf 2214846493)) (node (lf 35738356162593) (lf 8633977040986658373676) (lf 35738356162593) (lf 35738356162593)) (node (lf 8120967257) (lf 9150593984532266614870) (lf 8120967257) (lf 8120967257)) (node (lf 3440925) (lf 7453367392674450538516) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548883) (lf 3260715) (lf 6051252714582900473878) (lf 548883)) (node (lf 2886000675) (lf 1053954472319729740) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 9150566939844758159404) (lf 13624729795) (lf 13624729795)) (node (lf 990912328639266970) (lf 9150621011627589025888) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 221195) (lf 3359067) (lf 6789140494130157486106) (lf 221195)) (node (lf 90068884532267569981440010) (lf 7084369465202851627036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166948361) (lf 9150611981338590085174) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007363) (lf 720650713075810312) (lf 15504007363) (lf 15504007363))) (node (node (lf 7674638256168252833928) (lf 900805696441352220) (lf 7674611236765148987428) (lf 7674638256168252833928)) (node (lf 106114751783085) (lf 1026915279751708712) (lf 106114751783085) (lf 106114751783085)) (node (lf 5302214727) (lf 8265096213702441074752) (lf 5302214727) (lf 5302214727)) (node (lf 15906726093) (lf 7674512144379207122956) (lf 15906726093) (lf 15906726093))) (node (node (lf 85232590957989897410068490) (lf 1035927978913873974) (lf 999895880608448560) (lf 85232590957989897410068490)) (node (lf 66524816023593) (lf 1053962166686400552) (lf 66524816023593) (lf 66524816023593)) (node (lf 117112149942421) (lf 8412670172889455689804) (lf 117112149942421) (lf 117112149942421)) (node (lf 15973728446) (lf 5682272796012252938260) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 1597587) (lf 3391803) (lf 738672808166719510) (lf 1597587)) (node (lf 55528357437477) (lf 1117010364392734806) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907571876035) (lf 8412553067204515938358) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690001951) (lf 630578720528236552) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 95118293082253) (lf 3506533) (lf 7231952423892539605018) (lf 95118293082253)) (node (lf 26941055082509) (lf 8265006121918684200988) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829040083011) (lf 8412616119798322495546) (lf 58829040083011) (lf 58829040083011)) (node (lf 15369543845) (lf 7231871349203642138632) (lf 15369543845) (lf 15369543845))) (node (node (lf 46731190509587) (lf 102263909990440) (lf 7674737337554715590692) (lf 46731190509587)) (node (lf 12550856883) (lf 900822184887795752) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125297862) (lf 8486511185782886891584) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 6051225687487578062860) (lf 16040943823) (lf 16040943823))) (node (node (lf 1279039888305635340) (lf 1035930178205564986) (lf 7674737355146901635140) (lf 1279039888305635340)) (node (lf 105015911276715) (lf 8264961094718503436332) (lf 105015911276715) (lf 105015911276715)) (node (lf 103367511432038939215151126) (lf 9150639015030982262860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 7010456383720266088468) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 7010591492808599076886) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 1035953267949748324) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172895966150788) (lf 8265042165009354391606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 5682272789415183171592) (lf 1843297) (lf 1843297))) (node (node (lf 647215) (lf 3285391) (lf 7305703374689027883040) (lf 647215)) (node (lf 1433647) (lf 8412634117704157593628) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 8412679170193105797178) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 127008828350631) (lf 8781442887394336833544) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 963870385950048390) (lf 126453166161960) (lf 792724799788285990) (lf 963870385950048390)) (node (lf 34638441930775) (lf 1053947873035026472) (lf 34638441930775) (lf 34638441930775)) (node (lf 114912724066449) (lf 9150503904843137646664) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040730801) (lf 7231844329804901122060) (lf 16040730801) (lf 16040730801))) (node (node (lf 990879889489035404) (lf 1026926277485690944) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691405495) (lf 8265006130714777223212) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510288983) (lf 8634103163766457532500) (lf 6510288983) (lf 6510288983)) (node (lf 3277079) (lf 7231871355800711905300) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3457357) (lf 8781587010278994346006) (lf 1630343)) (node (lf 26940786663433) (lf 954848888546983964) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023044291) (lf 9150539923744552026166) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709958095056) (lf 6125012661583527231496) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5435957261) (lf 3506553) (lf 936836689329520672) (lf 5435957261)) (node (lf 12819226795) (lf 9150593952646429409308) (lf 12819226795) (lf 12819226795)) (node (lf 121510062301381) (lf 7896107289032050409536) (lf 121510062301381) (lf 121510062301381)) (node (lf 1630363545429098570) (lf 936823495189987336) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5972860937) (lf 1035922481355735084) (lf 7231952432688632627242) (lf 5972860937)) (node (lf 105015642841239) (lf 1053954470104891432) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916739) (lf 8486484168583169130568) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 7231889365801174908940) (lf 8121147495) (lf 8121147495))) (node (node (lf 53328528777233) (lf 1008916276754251848) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691389089) (lf 8265060173910305767468) (lf 106115691389089) (lf 106115691389089)) (node (lf 50033349713947) (lf 8634112172065223917654) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277089) (lf 7674737328758622568468) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 6789122477532624715798) (lf 1138821)) (node (lf 11476967587) (lf 981901276328181844) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 9150593961442522431532) (lf 15235375299) (lf 15235375299)) (node (lf 14832853197) (lf 9150639029324633423974) (lf 14832853197) (lf 14832853197))) (node (node (lf 1269899) (lf 3490139) (lf 7453232287984164061210) (lf 1269899)) (node (lf 129205167038635) (lf 8264961085922410414108) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 7379562422871689527354) (lf 114912455614661) (lf 114912455614661)) (node (lf 8634112179769926238370) (lf 6493992579054663139336) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5570224147) (lf 963856091224653852) (lf 7010555471708161441828) (lf 5570224147)) (node (lf 12953460909) (lf 837769590141796392) (lf 12953460909) (lf 12953460909)) (node (lf 7449731143) (lf 9150539929242110165056) (lf 7449731143) (lf 7449731143)) (node (lf 1941677) (lf 5682272791614206427148) (lf 1941677) (lf 1941677))) (node (node (lf 120409073868947) (lf 1116992772475125814) (lf 882806687940509752) (lf 120409073868947)) (node (lf 16711622839) (lf 1053965465221333032) (lf 16711622839) (lf 16711622839)) (node (lf 117112082825364) (lf 8265105227498765598796) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162371) (lf 6272568606372032331796) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3522875) (lf 7231871356900223533078) (lf 872488965)) (node (lf 11611185315) (lf 1026940568519524363) (lf 11611185315) (lf 11611185315)) (node (lf 117111747322053) (lf 7527136373262611120182) (lf 117111747322053) (lf 117111747322053)) (node (lf 12913153249393488019486) (lf 6051198663690790535176) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 112711552966797) (lf 3424615) (lf 6125057710773940551712) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 9150449837458353291292) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99740291179273090748661770) (lf 8265060181606887161914) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029808136231) (lf 747672310840082440) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10537312389) (lf 109960491499560) (lf 6494019617145101828134) (lf 10537312389)) (node (lf 12550824083) (lf 981886979388424232) (lf 12550824083) (lf 12550824083)) (node (lf 53331750363153) (lf 8634103152771341254720) (lf 53331750363153) (lf 53331750363153)) (node (lf 1958095) (lf 6789095450437302304780) (lf 1958095) (lf 1958095))) (node (node (lf 121506840682651) (lf 900825483422728199) (lf 936856480538820676) (lf 121506840682651)) (node (lf 104466155454634) (lf 7527109346167288709164) (lf 104466155454634) (lf 104466155454634)) (node (lf 122609976533143) (lf 8486466160781729382484) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 693635712381304852) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 7674701301061115166742) (lf 11074183301)) (node (lf 127005338427555) (lf 1117018061242564708) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687899719) (lf 9150485880549023481910) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510338129) (lf 6272568599774962565128) (lf 6510338129) (lf 6510338129))) (node (node (lf 1433745) (lf 3359091) (lf 7231952427191074488352) (lf 1433745)) (node (lf 7449485359) (lf 8265096193911231774748) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478159274122) (lf 9150566947541339553850) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15504023753) (lf 828737104132898824) (lf 15504023753) (lf 15504023753))) (node (node (lf 3825393685) (lf 819749699509993516) (lf 828753596807315494) (lf 3825393685)) (node (lf 65425170161703) (lf 963880277192015912) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101206729) (lf 8412670170690432434248) (lf 15101206729) (lf 15101206729)) (node (lf 1712305) (lf 6272631652368769122316) (lf 1712305) (lf 1712305))) (node (node (lf 6375612447) (lf 1116998269764829248) (lf 6375612447) (lf 6375612447)) (node (lf 12953575599) (lf 9150449846254446313516) (lf 12953575599) (lf 12953575599)) (node (lf 53332287332425) (lf 9150639019429028773972) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522841) (lf 7231889370199221420052) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2751602697) (lf 3244369) (lf 6125039693076896153626) (lf 2751602697)) (node (lf 31338833158153) (lf 1053928081825529884) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 8634040096878999814198) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709823778976) (lf 7010456377123196321800) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 5436088337) (lf 3416479) (lf 6789149506826970382372) (lf 5436088337)) (node (lf 16040583343) (lf 8634112140179386712092) (lf 16040583343) (lf 16040583343)) (node (lf 130305886822541) (lf 8486403099391829803072) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407546245291) (lf 5534689831825006821388) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5973155873) (lf 837769595577647158) (lf 7453367404769078444074) (lf 5973155873)) (node (lf 855785096552530070) (lf 1008922871206674472) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14430134419) (lf 8486511190180933402696) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 7010555458514021908492) (lf 7986798647) (lf 7986798647))) (node (node (lf 106113677893777) (lf 1035937874518523976) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115624272032) (lf 7896161321232462676012) (lf 106115624272032) (lf 106115624272032)) (node (lf 1558295504352788506) (lf 8486511200076538052698) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211559) (lf 909808494495481876) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3260721) (lf 720658409657204758) (lf 1138823)) (node (lf 12013854883) (lf 1053958870366240852) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 9150620983040286703660) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304989) (lf 6051162634893771505672) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740957921293) (lf 3318163) (lf 6789167515727921758234) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 7379535384781250838556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512009) (lf 8486367067296275890234) (lf 13490512009) (lf 13490512009)) (node (lf 1603336999258325028) (lf 7305649318299359805448) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 14161191059) (lf 1026906486276390940) (lf 792723700276658212) (lf 14161191059)) (node (lf 1466419) (lf 954863182198259752) (lf 1466419) (lf 1466419)) (node (lf 14966989007) (lf 8486466149786613104704) (lf 14966989007) (lf 14966989007)) (node (lf 1957999) (lf 6272568601973985820684) (lf 1957999) (lf 1957999))) (node (node (lf 8043618171440365453450) (lf 900822189384204346) (lf 909828285704781880) (lf 8043618171440365453450)) (node (lf 1531963) (lf 1117018059967332392) (lf 1531963) (lf 1531963)) (node (lf 52232775721031) (lf 8412724216084984234060) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 7231799298206673846292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 6494019608349008805910) (lf 2483134469)) (node (lf 15369347237) (lf 1117012563684425818) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 8412580088802280210486) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025162959) (lf 7010429355525432049672) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 7527046286980976582794) (lf 3391851) (lf 6272640670563140157472) (lf 7527046286980976582794)) (node (lf 130303739125925) (lf 8043681221830785957916) (lf 130303739125925) (lf 130303739125925)) (node (lf 120410416455883) (lf 7896161328929044070458) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911075) (lf 7010528434717234380808) (lf 16040911075) (lf 16040911075))) (node (node (lf 1237015) (lf 116557561364520) (lf 7453250308979743342630) (lf 1237015)) (node (lf 12416491669) (lf 1116994970222805032) (lf 12416491669) (lf 12416491669)) (node (lf 114912858317001) (lf 9150639008433912496192) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040943791) (lf 7453178237092054122508) (lf 16040943791) (lf 16040943791))) (node (node (lf 88521223348365) (lf 918839886428602432) (lf 8191291226307494019142) (lf 88521223348365)) (node (lf 855786745484361882) (lf 8412553061706957799468) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060220711062) (lf 8412697198885266473044) (lf 122060220711062) (lf 122060220711062)) (node (lf 3162383) (lf 7010483405318030360596) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3490121) (lf 7674728322658879438870) (lf 1105927)) (node (lf 1035923583015338118) (lf 1117021359509012586) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 8412634131997808754742) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332287299617) (lf 7231799291609604079624) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1433735) (lf 3506547) (lf 828750298272432160) (lf 1433735)) (node (lf 4228243495) (lf 8043744272225569259548) (lf 4228243495) (lf 4228243495)) (node (lf 42336231399437) (lf 9150593969139103825978) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040037) (lf 7674728314962298044424) (lf 2040037) (lf 2040037))) (node (node (lf 5972959255) (lf 900814492802809900) (lf 7674728331454972461094) (lf 5972959255)) (node (lf 93696104703966975552176150) (lf 1035937872303685672) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8265082710607389065360) (lf 8043744296414825070664) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811091) (lf 7674584201973245181964) (lf 811091) (lf 811091))) (node (node (lf 4228112407) (lf 954873077803057159) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299327662) (lf 8043681230626878980140) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 5973385289) (lf 9150566962934502342742) (lf 5973385289) (lf 5973385289)) (node (lf 3293467) (lf 792714904183635988) (lf 3293467) (lf 3293467)))) (node (node (node (lf 79174032212100) (lf 3391829) (lf 7010483408616565243930) (lf 79174032212100)) (node (lf 10920724719606218145800) (lf 7379472334386467536924) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535120453701) (lf 8634058111277509328950) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181492323) (lf 6272613635771236352008) (lf 7181492323) (lf 7181492323))) (node (node (lf 11879456909) (lf 9060024331) (lf 7453232293481722200100) (lf 11879456909)) (node (lf 35737416622121) (lf 837764092583575592) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707854109071898132620) (lf 7896125303430559924288) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 129207851638955) (lf 6124985642184786214924) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10330573028833030750216) (lf 918834388870463542) (lf 855780692129726512) (lf 10330573028833030750216)) (node (lf 1515577) (lf 1117009263874179112) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 8634103157169387765832) (lf 1744981) (lf 1744981)) (node (lf 2039992) (lf 7674674273965792755724) (lf 2039992) (lf 2039992))) (node (node (lf 105563922071696) (lf 1117002666804314123) (lf 105563922071696) (lf 105563922071696)) (node (lf 4765294659) (lf 8486457131592242069548) (lf 4765294659) (lf 4765294659)) (node (lf 121510733373595) (lf 9150612001129799385178) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326247) (lf 5903651740395191353366) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p40410 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52a8ffc66b23fd1f7604787dc88f701bc23d47dd831e1f7414752cf8e5a1e323eed2cf0fb920f644f883c90d720fc435531f811a03b4157803f014d4c76017844ea60f01b4983531b842a0912406c80d051d476e04c91daa63301a40268082a62f147c3ac47c58db6020a068c7c501a11fee02480690ff54c5602691fca4570134915531389ba03bc0545311821a4c3e28f80e4a61b16a46ca407f8046006c03f5283893e020a0a5d28302954c2e035814d250700649414089809e0222984c4870a754c1e363825ea543213c3d747bf81a24a843df47a180c2024c3d092eaa5d301b424e92e8a60b236445a530390e6195c29e5301880a4b9a129c25301a14a3e16c928ea5ff043497e486391ea218a97ec09905ca0392269c09b09a54bee03080d10f7e23cc3d7807d00064a4a97cc31901c94bde0848200a5eb195c31a44d78136135a979c06d05ce0392978c48d0a711f1e06887c725df227c4688726a5d7141c030840525d54bb603092eb890e116a3e1c7c301a14a6694c80d08f871f0c3d9807ca5d31b2423c47c98f920342973c6eb09751e7e030879ea5cb1efc06852e3854e0c22949d29304a14896912830c91b323dc46c8764a5c30c5c1fc52df87ce0c323fec6590a79094e3fe82529077233c41d52dd854e0c723e6c7cd0fb54a6e00980d125361e6a408c89f10214b6e0ea91ed8cb247b296cc1192529216641f88588f831f04068529d8746034494e8188a3db142c068853d23da1efa953c215254d4b5e08c92d580d6052a145c3a305154b4e2b3862b0be54a1e0369286a5a30244145482f91ee20ba967c8cf101d4b36034804b25054ac603492b08f7b204444f87bca557025407f82c125554b2e173825c900f2354403528785ce4a1a448c8f7112123a647588e8a5931f1c068487f91ee21fa958c10525614b1e0fd83f8a58b0fec945c0fd25154b0e29080e4a52b01ac94a520987de4822406c0d125362032405c8f310154b060348107094e021a95dc20f0d6e09523fcc8e30ff11ece47187b2a55b018c06892ad028d20b647c882ca567203495983088f7723d43dd481b90360c2292ac76524aa229a955c05301714aa647a880c8ffb4aac3fc47f580ca4aea054c1d1034e034405487bf11e61ee23d2c0ed055e0c223d0c85901a21e943e447998fea1ff43cc87a10f5e215c95448538f8603423cfc0d10f7e1f0c3cc879f0f5e214c954d2a900f94afe4718852a57b1ff444f8856a577083c12852b9809a47d295bc0a7060e4ad63dd92b391ea2072958c04b00fd4abe04d851b01c91f3647187cca55b1f34955c8e30f850c2e06887c7061620863d08820a553001422d528b812a06fc94552a785e601b41b3825ca54b233c3ee52a391e61fd23ecc8f50fb14a863cc88730a75213e479884ea53f034494ec7d9253723d43e05299a5321f1a0cec09703391fee07d807e8f9f1f3c46787faa4ab23e446b51cfa39e4954460529181324a42905c09b24154a6612792978f421ff245fc8f7117d4a561b4814aa5271ff406887a10f8d4a4617782a0a51f083c127528d860e206e068881b11e61efa945c05101714a2603682f3250f085412e408580d20212942c06d05e6085412f4081809e0202941c10300fd068604b81a0a50314a4337527f8e661e22415c4370c42164a3d5c7ab105549f610f82210ed9490e3129242a4f706140d65279864e0d0a93bc3990efd49d69078032a4e715ac09c8594904b23e441252718aca1612937c6170f0549b60a2835c91b7236c3b2526b8aaa1d62934c7e7110323ac440488f911e23e43f147d58e6e1e223d4c7a90fa9499e03d85d31ccd1eb63d6888f0be149962f983a924c7225c4528834a4c321f492fc8f9111d4976084831ca4b707ec33b47a78b5a12c444685f10f4e224a92cc5f324af1d94449925591d6236a929c5ad24a321f4444c8f91111493e1dc83bb066a0a7a926d2470ed9492e1fc924986360c4c0725247805a00bc34b40b18c4a02c40fc81caa48b0894178829ea48707dc05881caa4831de42e781450b5d48fe177829ca47b0bb414f523b8c421c6421f84f8a473171491bc5630b0548d600c802f0891086610c8217077948ce1dc83bd2463026410b82ef053d48be1e983b8a45b16dc2d8812aa45701a4082807ea453187410051eb881e47aa913c09b0a46103c26b52258fea23cc40d522381b24872910c5290b6e193241cc2d506160f2c40d88f31071487e06c8200a43b16f4326521b90aa486646787cea42f11d490ac6c10ed9484e1948340a42303740708032a41f086410d876ca41b01bc2918472a417149426b5209820607fa903c52d01c9481608f857ca407187427f52018ece16ea8ffc51f0c9947f608191fb80d201fa44dc8f3113547e608c813ca3ef187428151f580d2129c04151f38e3a1e0a8f8c069020a020a8f7c069094a020a8f6c8f310e547ae04d8523099d47a63368782a3cf199c3c151e5840219a43c151e1813610248f051e38a3a01bc24b840708e902060348107094602028f0c4e90a36133a8efc243047600ca8eec6250f05476e17882a0a3b3087414e46f389621bca8ebc8e7115323dc45451d58e3a474e30e8782a3a312c42fb51cf8cfa1d928e6c5450ab203928e5c129033547262b785710065471e19083c3074d471631585670be1470e126838104f5) (ReplayFast.packedGroup 6 0x16521a2c327068950b621f86b2a8570a5c1de5429910220c2a13c6870e01509630c9423832a182aa10c89311021612a0fc84b10e9507634586890065506e2b68608a5f30c4497c54198e721cdc07294150aba19caa0bc73901c950560fc80e4a82704240ff541182720d1aa07c82d0fc5503614b8702a81721bc44a5409862e1d62a03c2f1280b085c14f540391d22302a00c1f1035d4ffe28f855d01c94ff633e86f4a7f71c5c3c153f98aca17da9fbc06510ae4afc94b8853001209429fac09501fa0392921c6252486039404a81caa7e7185c3075305a60a1aea9f8c05501750f361d183cca7df134c26b840923ed1eee3dd8850a7db116c950d2a100f94c3e085930e87930b541f383c8a7d71a3438053e98c3e073a9f3c4830912460a9f2c12125a94f8e04b86430c7a0394010819a8c8b19149f0c5730c114f7e0908198a7bb1c7428053db8c06472a9ecc127065206629ebc10523df013c8f753d58d5e113c30a8594a7a715cc309863b0c114f4608d81b503314f3e122832b06854f36077804109c202aa9e5c199033a04a430452b385524aca9e4c10527614f1e35b8728a64f1a5499346cb8d961db29e2c6970ed94f0e04a81cca783188c3c153bf8c8219ba9dec3652777104c208876ca773216422c529d81220b6c94e480d81220b6c1d1880c89f3187427c53b789e6070c05d53b589ee11229d9c51d08e94ec62538086a75f232444985f0a75b1cdc3c353ab86520ef29d4c06f01c94e9e3a68704a74b0c9c1a053a38a5211ea9d0c49908e94e7e01392d4a73b16443c1539b8cd6081a9ccc6410f154e5e3db887b0a794e563a98782a7271c3c38353918e1e47729c7c73d0f0d4e363858782a6a71c2c9a9538ba52a4e2600c91faa70f005c8fd538585d20fb41b483dea7071c2c9c0c72d0e094dfe03580e4a6fb1b1423a537b8eaa1e0a9bcc0e30abd4dde2f5818ea6eb1c5c165537385d24c429b8c71523b94dbe09e811d06814db62b5882aa6d7197c29c536987fe11629b3c72f01c94d962ce814ca6c71c543c153618232053a9afc7f526bb1ffc9adc83f0e454ca60359328a6b313dc226535786de1db2903c2f7240d4d5629485b708f14d4e3438706a6a31c2c383534f8d4e1db29a6c6210b294d2e08391faa6931474239534781fa07fa9a2c51d0abd4d0e3a88782a68304040e284f301754cfe018844aa67322943e487af10b24ce299ec6a704894cee9078244a67301f40028458a66f16a40a35335a38e4cce41b8764a65f4cbc1ef50698c421e0a7d1cfa302aa05bc8344ff78f6601f27d1cfa302c63fda998c61f0f054cbe17b8786a6334c6496a52df86d24b7a98cc12306854c260e28782a6031abc22652f18f561d92976c10109e202f2973c711059123e647c87b4a5cb042c10052b385a20834959828c89ef1034205876c8587014c16184f701794b7e94a815102460ef495ec3df05ee4aee3208786a56f012c8fd529385a6099c47ac0ed007e0abc47a5283893e4c62914c10b0abd485e02691fa91f3208418448f7a57a116a47ac08d256d094e032929281d7019412940a981d602a2479c06f242d23ae07c93088f43143c3d0479980ce1e62145c0910515238e07992f08ffb142c3fe48e185aa4b7a46fc09325cd2376049930091b7146431c48d580ce4aea469c62524511f1603487c491a301bc94148cf8a124bb203ec06100f906260478188849f019412740ab811a02aa146c0910519062e047818a831f023c0c7445d80ce117222dc06708b5029e04680a6896f024c25b445980ce1162230c06708c1117e033845e84ab019412a425180ca09420a3c063028d12d604984b48973024c25c428f81220a3a25dc09309750636047818c919323ac46d48b791d622da446c8eb111920a64758828900b23ac40248ab91d622aa436c8f710d9205e47b88168fcb23dc3f2479d91c61e72452c8f325c91e5e479879690c323cc464484791e62182422c847108920de42388369033211c40c4809908e20223f6c8470fd91f5e42387d6912f229444b4885914a2212438c8a510e1217e452885e8fd722943f548c391aa230a45cc8d5117121be46a886e90bb235442e48ad91aa22b23d1c8f90f45084e47c8212917b23e445e48b391f222ca41fc83f11a5228641f88a090f720fc43d489f913e234244ec8cf11391fbe46787ee8f3723d43cd484b91ea212a3f9c8f50fe51d96470876491af237c3b247f191ba1d923d1c8d70ec9084e3f8821280271e8c009479d8f3a004a3cdc79b00251e5e3cb8012a65b0e8c0ed82db07914cae177872d07a60a92947c065251d4ba628e92e8a59701b496552738c4649ca922c099248948f604c923ca47f026491f44cf8136133a060c095018102f604a80bc84bb01b412e44d18136134226ac09b09a90996036826484c301b4130425f80da097a131c06d04c50a9604c82a4853b026414e429f81320a7a150c0990541476604c91d885470264151447580de11d20a8c06b02a1021e03480868177025405d40b9812a02e205fc095017d053e035814e829b01ac0a6408380d2020a8e5c0972395066e04b819a8333025c0cc419f812e067a23bc06f08ed11e6037847888e701bc239520d881e48328f8c04d23e14ae608392b8a6530bdc96153278d2600ca992c70f0f054c8e13792dea6431c74163414b80d6)) (q (ReplayFast.packedGroup 6 0xe8c87c8e9b04de445aa81d10920460d548795501896217c27ffc09b012e18547ff54fba9f6058c1aa8fd2a9fb127423a54fb9c7e058c7f154e1a7320fbca69526d8ef249b2844c5630b92161273bd39f01a626d473b9089124e061451f94e10c2618545268a2322ee080409885db03da3f1aa70c9b5273e39dc8448927030a28fc4cb809b012e5334306860f146218a42b0856d144649463bc81450b9204c42d792510b0945de0138017027942264cb80db0052422412e909122ee53844ba51778c3228fc3128a130136025400b80990052025c153833f048a071c9a983ef14c245d614484b129f645d2844c99701b600a4844897504ba45dc3c086230c4a186430f8a23142628fc526856529fa53fc09685db068e160c3b4841b084a1acc52b54ff8aca176c2c254fd8642026c04c887d105a4e04530828909620e9ca7dd04106aa44fa8bbc997211225d404d80950056005c04c8097039607340fd81390f06288ca7d94cd147e1c4c38a870b14ae113c5098a61084a0a242589176a9f7293451185db012a026451881451e5640bc1569042a9f31c4c38a870b14ae284c53094f78cfa0a2425886f4a9eb0abc84e508d812a026404b8f2f21160aac8464fff8ada183a73bce77124e265c06d802904ba3ffc4ba908929c2424604a8097067e0732844c0950132025c16282cb07e6402e3c081ca9fff255406980171ffe47ec8444fffa122025c8058ffea1230a9c04d8095002e02640148097067e09140e693530c4a18645308a13147e41ee14490018962428a7ffc2a70136025400b80990052025c800833f048a071c9a983ef14c20a248504e778136005c04c8029012e39dc1538fff20f60cfc122935314c20a2485083ef29c941ee7ff8e7701b600a412e900192aa034c04a80170132025c8fd90891e5e4244800908b1cda0aac1f683ef02b641ea844c09b0132025c1178a5726a6298414490039ce209ac84a4fff9cee265c06d80d30136005c04c8029012e3ffc12e8955201608bc52b935323f629848038289212939de4cb832112ea400c73b507f8ace4742805d08906aa4002801c975132e036c0698095002e026401480971ffe0b141f991fb04ba255480390771cde056c801500786aa393c13590009fff036c014825d0782068c4cb8095012e0cfc80383f31f1f53bc1aa8f8f1ffe06ac78b500792aa034c00b91fb012e0fe41009399146205148018e4f04de401a73bc0d3012a005c04c8097075220c44558e7705920b1438d87110452295ca718a609cef0fb41f9900b23f641fc0ad8e76a9e718a42f954f18d7e1db2a77c095012e41dc7d581ab1e6153b638b82c8a9d7230c41954e9915a1a6aa73c22f28bd539604a8099012e3ccc83c81ab1f59538e33e869ca9a30f04a6854e18f02025404c83170591537e0c28a3aa14f0a2485354dd8136025ca6dc5730c8e1842a64c09b12d24f4c4b65381813602649c04fbf8f2229227a6c79112d93ce604a80971e7253247df81a91e99536641788269e733ce483f54d787122522478c7ab11e153561c48904a9a7190433854d1a732533e3c8891c93971e444e554cd8136025c2b9860ea99727643ca8a4c9e8306ac0d28f409f5f1cb43ac49ab8f2226aa79ccfaf03563ce2a64c1a5034e3c1aa63c1a91ea953167f090b503523e02a61c2ed043a097aa60d4bf042a1b4c12254bf85ce52caa5ec055017952ee5bc8b6508422d52a5cc223044a1db2a5bc76d044a0ef2a5ac09105a24b22a59c21504bd102e205856b089e1b5c22453a1880e4e82a58c10907e60c72a57c6b708bd52b626884d70c2e5142a55c0930a222292a54c0ed01ea3872a53c6550cbe3bc2a52c36f25a9528e3288636a9430424072549fa32e12348d0549d8a5611e2a4dc2e50572526610b829ca92f00bca3b91c90279523e035948ea92b15cca1154938cfa1a82a46d48101ca025c1de49dba91a276c2118a0aa91b109420f89f2a753137426d8f08a57b22044604ffda57a0ca47fe50738cf619fc6464ffda91a4af410381ff0c3e0ef404b819125aa4ea27d4cfa31f5205540b790730dd6410a7d4cffd02c63e5c3758fa89ffb3f643758ffca9233c440b18ef6a7530f6c32087870cde16fc29093a8a91b081c0ff861f013219043c3866f26525234a47c06f0b7d523610394810c8216fca45c52b0f0d4a8608580fd1e1d0d8628484872542117a1acc3590eba0d82a44c491091a418279fc4b11e7d521e32085baa57b0f7c95e80d7040d06260ec81150311521617483dea9071bac392548181320bbc072547fa44e47ac3878702a8fb049c1d88647034151ee09381a0a8f3016c01954778d1e1db2a3ac3150e3a02cc164547385a20834154828ca8e3038c06c825f0036020aa37c121029d51b62948478a893148ca24546b876651a617783dea8cf0ecc91f5465872e1dfaa31c3f703821e0a1e7c3cf065e0edaa30c0bb0591517e33d869ca8bb158c2e18584a8b722cc45354598cf61e8aa2bc1671db1515630d8782a8a7186c2c954518ae6182aa27c11b033151361cb8376a89715b42c95449881e11d2a23c69b288b22ac46044518e221e0a223c447003a1142a21c101017951063b486b2a87f18542b68594a87b21fc454869b0ebe160aa1dc56d0b3150e611f8346a86f0ca41a35435887250ce2b58596a863155c33b542f8ad6) (q (ReplayFast.packedGroup 6 0x3d8a116c09b013224248ba891a845702647dd89090456534448c81451f2e395c0b3901284570c843b983a710621e44474891d0c3624542f0877c828308ac06d802904ba0a9c0698017013243cc116910504de050474a422d812e026484580db005209741f694b1222d08ae06d802904ba0a9c04d809501160264116822b09661ba48188ea9227e3d8c0318275226e1d341f694b10eae451489d90bf2282144c17193128dd3036c04a809904d63d5c72b8e2307da52c475f8e7f06aa069c48444b381a64e1a115c0d3002e026404b909504d639c40a0c6e10105027e05180a1273e0e6c73b8e9b01b600a412e82a701a6005c04c8097048a20a404f894b123e263449091fb129228e40c29002813f026404d87810e0a0a9c0148017048a036c12e80950116025c3748905125a23f44a88921046208ac4a48945030a3ccc80290952146027c0a1814109661e7485482e10a26214a490c099012e422c92183ef2a051ba604c809b0f021c1406d802904ba034c00b8097045e422c88690f3222612bc374869d1162206415882fb04de3a548fa87589053028c050939f073639dc74d871f127e250c1538029002e091406d825d06fe026404b8829045e422c88490f307de490c4848733049a2482414c98d0ee60c841d3883110520d6c1268733149d250e1538029002e091406d825d01a6026404b83c1128608bc48f898d23f6252451c8185200e42524a4c0d30c2a184c8bb82011f75250e06d802904ba005c04c80972116540c484874d248647f4529493f854e00a400b824501b609740698099120a24b44a58321127e0e9c1d683c1030a540c4a286130c2e080483c493f8f0220cc46187911292184c30e9381128a24ec3798950814702843c0939f073639dc74d80db00520974153809b01320a2405183ed29624e9c4c98923095e23ec8bb861b1f7d23ee04a80971f1e3ce2051c28901424e7c1cd8e771d36036c014825d054e026c00b8099014623ec79a908d048a0cfc9a9899312a2248ca77824d0da6296247dce9b05121e049c084afa1f2184c7df40a385121e0415380d3012a0fbc05183a3095e3d6c19f950d21f212b6309820081471e0415380d3012a025c79a908d067e543449182010c36187450f8a0f0262029477c40a1a73e0e6c73b82a7002e02841f983ef23fa028c1248f35095a4232124c0db0052097404c8097200a425484e90a11ce20d5451d40a3802e47f41f783f31d36036c014825d0132028c47d824914a624fc7ab8ea904ea44da49fc09b012e24144968185128a4f4c307860d1ffe250c2b0862924a224fa7abc26b04ce3af2529c0db0052097404c90f3220a540c74a8a3b84de24b2124c783002e00a41538248941b025404c8f6b03523f5247dc3ef07e60a9c04a83a3095e12b47ad44af855a0aa47bb44ad8f06005c01482498e260912051c0d3040102869cf839b1cee3a6c51d8fad01420cfc7dd94ce8143537c529938d1f5a036c014825d0136025404580990f061c543898fbf141a41e48829243221a3d5c87990b920460b4c48488fb120a244c25684af0142028c0e9811504924a6aa6fca531f5a036c014825d01320fb43c187130e2a283483c9117aa06490c4845079812a02641178905129224ec0f680a51e8d283606d802904ba263448f8a0d1f753eb69c682891f7d281e4898185140d294e7d68289054e025400b8029012e1e0c38a870b0e26283c4918951048a537c5294fad81b600a412e809b012a026404b8f33200a42548518fad21160abc84e83ed26f61e0c8508715214a0d5426e897e9f5b026404b9079067e054c7d64f35812a025c15682a91e693d6e7ad82ab222d3cbe04d80950aa213fa51dd39f073639dc74d82a7002e00a43c18f2f147617aca7a8fbb05121c2c3898715048a294ca828a0ea9eb036c014825d121253d43858922a9eb0c84482828929ea0f041d3883111561c4c48f950b845e538aa7ac09b013245d438a891294774e7c1cd8e771d361e0c797938d29ca246c51d82891f75539604d80970c7a18327ddc09929ca53d40d381a91f7553d6a72809501323c040d28f46a487025404c8f57034e42e2797d1771ffe034c95b8029067e036c12e8095012e490c484892d130a061438a897f014a53d47975243a2ee3ffc06992b7067e1c5450687530e16026c04c8097248624144a2893b12a2541e0c2907aaa0b025404b892312a243e4a6fc0a5045e3cba506c33f01a64adc8bb8fff0e2a04b404d809929be0fb4389870b141a28e48ba8a52a9bf1c541fc83c10e16025404b94df0512248c4a88a0f21f2029484694f59e6209ac70d54df86420e9c41a87eb0e26247c51c8099012e06140d894f52119490e04c822f211a43e414491051d2a09bc87950f9a9be248a74dc095012e3a6c848c61f03f6072a74dc0d3002e47ec06d802904ba037400f80972a0a43e4312924321220fcc1f787830e321e444c48949148608bc74d550581b600a412e82a7012a025ca8387810c461864a82950b038e0fbca868791013602644c48a3322ea2922a86c09b002e026401493530e0e09143b48346aa170dfc0968791131228cc2f087730aca1614a84c88511de1df2a83c0d3002e47ec06d802904ba025404b81cb21220fcc1f787830f2226244a48e9b045e1c4c52155058f22286a87cc79114113a6e04c908d2a06) (ReplayFast.packedGroup 6 0x1e040e581c900a202f24a4c67b0d36138c43888ae925f19f4a2386ee923f0cb409a834692331c7405b82c8920306cc93485868f8b006498e46e9845e0c0415b44ff80aa0302251c2290d3903a604a80990e3608fc16540a38456022e04f84a309fe26d44ac8977273e036c0698095002e00a412e892f07121ba4125824d135e1f1436989ad048a08bc74c8f5901d2409c04b908f0136448c4d789010116076439980a3224d1ba64ac809b012a005c04c802922723d948a982ab055a451c87b87530eae091435784fd22aa454426d89a089ff128c4ac8977013e005c014891f0db226bc36f89ad048a24bc117824d070e43da251c09f0efe128a257c1312111128e257822d0dd2128c04f8975124e12cc9cf80db0136025404c8029012e284c05284ff051229841248a3f030a2464132868d0e761c2227fc0950132025c7998185049228fa257c6e90642128c04f939f0136025404c84af12ea13fc7ff8a3f1236284c4968a61051212c48208f7122e20d3c05283a7124e20cc3118783118653e248dc62126c513fe25184af144625244a58a4d12ea1ba404f939f0136025438a891b09fe185c3128a3f124e06144aa892d14c125561908099012e0a24852909f200a195c1a7926492371c542a6891a9297026c04b85610aca4fcc51f491b92ea036c04d809900521d5c3a5870514c20a2412e80d3002e02644aa808312361b4c52e824d227244dc13c8ea8923725545008a2312ea00ac00b80990052295c226891a92934e7c04f84a30dd212bc4a5891f0dc225545098a2312ea00ac00b802914ae113c1228425045e25224a5ca131446293406e80db01a600ac00b8029140211242af825d0a6a107c8af905f06a246524a4d12120560d4487d4945845e1a8a4a1c12d0b0924fe3bb824d260924ee49d8f2909b63c9249dc4dd09be417a491c405253524863a68786923f036c48ec02904b9246e1228423045e442a414c7450f0d1ba62518997095f027c3bf44a3813e128c3c886e9095e24244c4882904922612414c185012a026404b892d13260a2479980a5096625fa257d39f013e128c3c88829095d23f62b5948690531ba447e891d0c3620a247ecfff0dd223f43c18621124123f67ff870b0e2a247a257d39f013e128c3c886e9095e246c49d88fd125a29241448783012a00ac00b80990e261c54521844f141210940528f6e91fb027c9cf94e511fa2486496891f9242248c87c8289123d248604c8097140e24845078289213d248e06d80950052025c05289229277036c04a8029012e286c47e94e51406285c05281851247097448c491b813e20a448e49138e3e1e32414c8fd29ca244c48d8829124624b638593809053026c04c8289127512be04f84a30f221ba404d8099095e184c30e8829051224b448d8913127712c4a6a9170925b0a2404c8097123e281c84f8921871224ea48fc09b012a02640528f711eda12c41c489449053128c3c8809f0dd212bc30e86130f0220a248ccf371e2e0d44798482990524e0487c4829813e4e04507882907122542257c781013e247425786171466061448c93811491246604c80970512535c84f44af813e535c48e8a09014a286c04d80950056005c04c80971eda3cdc14484af26a6290c22784251ef51ba63e3822d143626241908773013602641c585e10dd21e043128619141228cc2b2891914920a2425891709233026c04c93530e0e290c33c8915884a241e46b8905910a160a374c22d143617844c4838b0dd20264144917291f7221446b482b8e261e0a3e3c095012e188c09c81cc8dd31e0c3858a488947255c04f84a30dd20e2449446e98f8e241c3c886e90f2225b44b08829030a09244b44829813602540158017012e3cdc85884df09ba42bc859855708911ba64b684b38c3a23f2251c957013e4e7c7ff89690136025404b838b0f8e241c0c28f37216240240a289670ad612cca2990b50bd2058c4af8e751056128c4b084dd216512ce48380d3012e25b410081ed20f9027e9cf839b1cee027c259822b12ae036c014825d0dd21f1c48388291252026c00b8029012e1e444b688fb12c63ffc3c18969030a23f4385871312c225c412284b1212e424c13390aa91f725b419087730136026447e8961120a24540c2891911f621f492f87a323a219e49a889709233171ca708966922b25b4a728968920b026c04b85610aca183c4b448fd8e2a3cba414c77311fa20a44b148fd920e17841bf950911f704c42c290890aca259c3c894c88dd308ac06d94b107da00a412e89570f8e241c37491770ea61e0c414c7910c3625b23e3c22d1e991ba67dd8f39074623ea259c09f12b208ae04a8099062e53b204fc39b1cee027c11589ab045b025404b9090845726ac485822d22ee268c11589a70493184ca72422b854e08ac3c1861d1342029404d80952a1a26c409884b11e1908b67ff861b134e1e0c115c92f054e026c04a801700521c2c3898715136226b412289a1045e02942588f5c8283186ca1740a38a261f1a050c89f2591027e1cd8e77273e025404c80971d360284051809f028224141158fbb22ee3ffc3108945127606140528f328457241400b83f307de47f41248185129225120a0c09b01324d4c06d802904ba0dfc069809502820cfc259822b07e60fbc10082490c2618742578a07045a02945068e2304de)))) (q (q (ReplayFast.packedGroup 6 0x24e649c908303523d4249cc1ab034a3cf2299d0bf215e123424885330a6a11f406a806f21ea08040e091b10f061c54037806d22ca009400a844b0d5e44c413589388b5b1d8c3ae85aca1eb42bc248853300de198c87450bfa15e1244299806f00d642fc0aa9064a17f14cc857849100de3fc285cc1672167056c7d350af8bca01bc29980691dcd42a62b6864ca13b0fbc103453388fe121c24280690a663b8229bc02123ba066a299c025002a11f4854844d0d5e1b4c24384850a6614dc1a78069213a42bc75250b19146099c3a68ecca15f01a40368eb7215e1e14451879114b542be03680691d6e082c0358e6700be3b643c481df06aa0b7c3a68ecd04ce23fc94c50a988fa1aac24280e1213a404c32690a58c2a1e0a70ec7910f2a275a70dce1b1c6a38640d38e329c37386c70e81a91cd5386e0d581a51c3542863c186ab804a005438a86ab0895427e38a870b09a13e5e7cb8ed2a12b004400193eca12319ec34d5041862e0fea7cbc487091a46424c0ce4308fe390248bc025002a1aac226434fa11e0d3c848908d01aa081c1a790411302415a1a7d041069e1dfc1cd839701aa081c23e806f00d601a40128015212a399c7738e8f08fe3b840a98f970dbe39240a2844d0272404c48b89c303e2289a84ec06f00d23bcc24391c0a12b01bc035848720ca424e0ad90e8a1231b8c49a508f87361dfa846c3970da9422e036806b02c605d480850418dc61992803d0fd04ea45227d2c06f00da01a424284911d613ce603680691d6a440413a914c93c327842e185d713cd27864f785c5144d260636c86e31e7124f6133826b1d99228e03780691dea1adc7734665a03a404c4f0434fa0820354103834f00d601a41cb900720ae19947338eef1d1e054c7d28e49067e4234845466581aa081c803905700d619940ad8fa502ce09ac7d3833f2115199682b806f00d6407c0aa8fc7067e422c1358947130219942de90131146158449e887f0b09401e036806b200e423c0b1816f02ea3e44808833f04d6403a847c06d00d601a4847815f02d639547328e31067e394c13387571cb1423e036806b00d239f47468e5102b238d419f8e7b04ce1d5c740508d84ce1d5c766508b80d601a483cd02f1d4a056c85e506f9c6e05647295007928e401c2e79013128141b672c81591c75415e036806b00d23adc829d03d02b64322820c39b069d40ee036806b00d240ec72a816f1f2940ee036806902c6056471c4e9380da01ac0348e92a04f1ddc92a4e939d26058c810501da03a289c2f289e6a03b173c2e989eea02701bc035856b0b7927864f085df0bb627ba4f0ca190bca2782803c9470bb624f2801c987148a09344a34ff79ca205947414fd582ba38c27dfc1531cb53eee7dd817302b6059c7cd4fbb9f763ef40b08f909f7705540b690168f9f09543e781469f5b038406a855f0c2e4d0a469c0d501c2157c46993429f4b251c0f989309f2f261c0f989789f1f27bc0f989b89eef056c0b38fa49edf13bc3c14f6b8f06188c31284489ebb0ae418e4f5b87a60fe27acc6190f053cbe036806b07b20cbc1be434f8dc6038406a834f1eb23cbc06a8025002a080431181390f060d241a186ad0ed64f3c2cc871d08953d662af8f578ea241a24c0c941028a24aa1a7c34f13013d3603680691d5a451c13a90f69e6b09bc13591149303038406f80d5004a008400a86d50db21b7c2268f4d0abe1d2c3ab87510f123cd44c04f4d80de01b4034919922aa3b548ca8483126a3ce64bd824d13ed0d3e36f834e9e6f1c6c11f898ba8820d021a7c0e101aa0d3c2af874b0eae1d443c4898b1e6b1e0c46983fa9317037c01080150daa26061ef832926860d0c312813c8dab01b403586d4869f01b4035834f0dab0c9c1bc434f804a0054226834f004a0054226806d00d601a47328eb51dbe0d444bd89810846262a1a7c06f00da01ac0b0906d2076418c82f848312f61b543c2834e9e5f01ac0348f2f20a63b540ad90dc9e5f01ac0348f2f1cca05747464f2f82e6058480e427380da09cc13c827721e909ce03680691d5609cc74946d580de01ac0348025002a0d44732906320de09c435b86d5089a417c24189348dab1b544a6434f80da3cbc1a7835122b13cbe036806b20760d3482b437b80da01ac1ea837a879307541e44f2985a6094a792c79904a13afe3b3876b044d3a6e1528e77865e0ee273ac3ff09021162738c20b1b4f0b841284a5d8a7229667fb8876940701245014a57803a009401580312392165a529d21108e9293e295847494931a343844a438812133a51dc603034128e693e825c90d312dc391889f10d128ce2f6818e943f076408a8146942f018c0f092c8941f0fbc1db4a0d8aea282620b876c940f0b6412a46458c2e12fc3224a0381f6020a181c0670d6e024c375820f060626be9ae825086070c0c4d6c28d26b6204a181c3030143028439149ab8cde523c8e648fd8a4e1be420b84d086df190495d9399028223f433792d706de15ac2dc85930d96478a4d3d41512c1268e4618894934305341be498d80da097c01480e493130c840c29258930b19f433f8da6911f223c0d74901814a24024bfc7450f1125de399878692e315ac3b6496d809602124b4c56f0895259e21189638cfa1a6a4b0c61f0ce525661ea878a92af15cc30494490b812556210869a9297) (q (ReplayFast.packedGroup 6 0x1bc03484f11c86123c7f244f18912120472040a989e205040548629291e11f407080d50abe13bc299901d0a6f01bc0348e491fe2120c7f5453382821e0423e84f101c203547ed855e89e305040548629291e01bc716853711ea240c48b85331c6e25048de90e90cb213c24a0c47d00de01ac4f0848f092246bc83185910b42285248bc62911ea240ca47847d00d2245c4f08489090a167c2408a150b223b7a48bc629291e01b40358917090e45a4835833f0b5244cc1358940920703540e0820091eb008400a861f0c3604f20a0c0a90c52523c036806b00d24e549a18e2d0a6e050447a8515144e3b347778e671d6e03e416985a912060cfc50b8ea5252e082c133824f06aa3b6433780d5213a245a513c629291e11f4337901c91eb01bc0348629291e01ac7728ee71cc219442d0866f144d05067168629291e01bc03588f51c6e05042489063230a1684725414180de38dc314806b230e419419f81410cde3fbc84948f59c5a18a42448487231a0cfc899866f11e9392e13789409c6711f480e453780de392c29b8e329c9701bc0348fed1c8538b60378e4b1c5a122424391a09c5b466c2489198922f18a4a47806b00d23a3c7778e670cb216a451345338c52523c037806b00d23a2477394a71cc2168451340a988fa02a429989171c5a121c24184891dc63b4c8dc8667236d3b8e48b8ee31c593ba610782529dc74d0c2448483090e11f485091b69c5b02a4299891700de01ac7168ee30922058c8314ee380de11f48de848d1dc646c23fac2d90fe938b648b8533015221a423e806f2382123c24891b3237e38b49a149178a6602a423e806f00d2245c7748ee71dca122c7718eda9dd301a423e8ee91dde11fc7718ee09dd301a423e848509023b7c771d0a11da7009400a85911cef18742244e4b80de01a47698ed7090a3b5248bc533015221a448b481d8fe62072722c2671e51245e23e806f00d23bcc774848509023bc477189171c5b009400a84ef0b22112248bc06900de3ba4779848526863bc2451ceeb09be38b22e5c1951ced16ae38c91dc8a673914299834f149601bc03688a30b56122448b8f51148a404c51387710b961df22d5c8a31c8a14cc1a78a4b00d601a47e88e671c963d445229013144e16ac3be806f00da172e47388a90b963e9639986d09ea3115c7d24e4b88fa038406a80691f5a3b84310847f0abe3bba451ce450a660d3c525806d00d228642ee8e4b1d6e3d44770847f08463bbc4518a409ea314cc1a78a4b143217740348e4b08fa009400a844d1ea23a9403680691d6e1b4c4a390b11489228e3a586d311462912725c533069e292c50c85dd1c8a02a423e8025002a245c22684490e323f3a48bc483090e01b48db91610eae245c9f34e458a660d3c525806f00da01a47228e4b143217747739165236212348de8757122e461a7eec7931495392e03780691c963f447734e4b9c8a11f407080d500de3f448e091b1091a46f42af86210b2615ac8544e458a6602a403780691c9614c47ee8e371fa239127f7c0d500de080410381a3037e0f849498f889fbb14c41a78a4b00de01a450c85dd1c8a38da725c53301520d3c5258e4b215e3f727e8c533069e3f445254fdd80de01b4034919922c613c47724e4b88fa009400a84491c963f462e88fa5a026289a725c47d01c203542af8e3700de01a4722cee7233613c619f84f1028138de037806d22ca3e948b14141a262124489740a9815201bc0348e43028238ce7f784911fe1050603780a91fe60504434c6672685050629980a900d201bc721806d1fa21d5c48b8fdc815302a4241847d028221a429b491784de251a29bc489090e3fe2278c26b128d05060548489090e3fec7fc806b0cd63e9c0ad8fc6815301a472590fb02820d3c7248485090243e472380a91c81050687d80691c9614cc03490fd090a12047238e4121f202a42f48a4a815301a423e805f004a005431d8141210647847a88917089238d47228e3709b213c429b80930a1e38640548e32a1fb01a472450fb80d2392c23e90fb203a392287dc06900d638c48418e3502be392287cc06900da38e417082d31c9a1d3471d50f58efa1e8c47250838cd63fb672484851c8d172e20d86790d4a1a6c520453380d2193c2e585e51c92193c29940a9807e02a27edc6211f9d3d5e3b385bc8a67038406a847d0b9614cc3a8855f1eae3f3e010801523ba04f27d6c0e100d2164c2b5856d0c9a3bcc2408ee28a6714cc03485e51ddd172e3c885ca91eb01b48b482d304d601ac83580d502b643bc1008207034606fc1f088f51f15172e2e584891f5a420c299834f00da0cfc4a98f3d9e7a09ac13a91690eae453a79ed103226609bc3ab911e8b970d3c79e85e30bae172c5109013145d3cf6299834f00de01b48de91650eae3cf48c34fad8a660d3c7d68fce9faf1884a174fcf80da01bc7e88fef0eae3f7479ec26f1e793eb6299847d090612247fc886981c203542af87570e9601b48578fcf1fda3f6c078826f10d243d47f3486980da3f3c35b82e10a2e01ac7cf80e101aa157c26c875101be017c01080230126101443486e70dd63f5c14f82a710361e0c7d681d90c4a066c7d850f589d64d0a85fcefb03a63bda857c4ef2685420e841853308fa179446991a0a10701ac2f2905502b6437a7a8c025002a4c0279ec79112a5) (ReplayFast.packedGroup 6 0x108c6a653418d164d02421c8ab1085556602d844caaaf1594aa95555884a50f2aa9c4252a6b54d44418582aa770364071831ca2831874a9d511b8f02446c8a095518a4e1e1aaa7d2d50b81553614193fcaa97158c3d1551faa3e22baaa4c42512c5551e212869aaa8b1ddc3d1554388a61ae2303c6070ed95506a4a869caa7f02740d9553d8aa219caa9dc5510cdd54e60a288870fae05f2a9bc2ad27f954d64568962aa67014c0605531820a0c72504c415141154be36c86e31af954b62e385d91bc154ae05284e6aa53029415a55278d661b84224552580a602eaa91c7910f262abaa90c1010175547e4428588aa3b105c34b551ba9924b463c892d0aa332bbc3ca8ab6aa2f34243ca8da4aa2b1c7c1e0878caa27184c3c153878a364e1a4a4c5351291544628d84d0aa1f0f643c5550d9c16170c6f65509884a48daa82c40f0a461342a81d1ad235611fc8d354f98aca158c6ed54f58b8e3792a77c2f70eb1539626b851b0a0553860f68ab0a9bf23044558962a7a34f4433854d7a4c60eb2a6acb5b0f2a2d02a68d2512601532669f87951c21531e46193fc8a9f153c07254af804a52baa58c575006552be07084d6a953105c26b54a787b21e3aa51d2f90eb1527e2c39495910a22baa13c52705e2509aa23c9a30bed509e152803109ad508e3b385b8a83f0ddc9f3c12103354f5650684d6a4cf051493353d3a40a1db29dbc5770ed949862b293f924c2160a9d3d49f1dad4e2e2a193878a4e1d629c0c02301be0a929aec2f10f194d6e33f9332a6a3232446086f4a683085c359531d884648e2120c44304821aca989c76107594c066e587931a1d4b463c98d30a53b20dc1d652998dea511434e52598bae17646c052518f2a1e4468b52458bae170c6775243843a0bb4152523d8bae17642e18d68a17305d485c4a5d81e62972181c2d1060547d602d93d4a3b3076c94e480d83b620328e3c103010d25262108948a38303e41864f4d8a16528a1b0c0f306c10f3616d83cc91d7143447547a181e61e826d3c7111b4d02ae01f80aa84e709cc7a64f3584e23cd2046c06501191e6e032879a9467077451951bf8a2e52ba8dcc2e9294146ce2b1925085170b6c14547fd81ee1ff2470c0f511c1237e28988de91bb143c46e48db83c6236a46ac2dd11a944be30c912e86c7087c1b1506580b6419225ac5070969464607894a8a30b1864a4a517781fa4eda8bac1052715457e08288d0a2b30ca41db51558e1a509a48bc6c3122d45460289340a29b1bec922514985da476289dcecb227602f28a2c4d309a215b42048598a283134c2688031082a508c151513b8036007414f80e309a144de35b8f24a25f0654306511b8f020654305876b07793b2e06b80d9053e00c42684ea19d963a84137911a9d97099c1358ecaa24f0ecc1fc496183f62582891c21504b9448638f911987aa1e2288bc2e704c54456117827d28be444e4548802a21b046400c802f089a3f5c225436386c60982885c21504c144263b583789ffb0fbc7fe510587e63f6a880c329077143f608080be9e4b425479250fb841609a41274a07841e281a87cc5730c8e16e2858c64728a142be21294929c6738cca639086a153186c2ca417182e238c2850c10d021219d284ec5b706f1424e212842316a5420e6ea84251b5928ee0948a3aa0e32a0454484251505419615c86af203b085c12250078ada182a7fdc76d09ee3fe634880329fe7101c9a444b58802136c25a4ff18d8a293a7f7c21d24792786803826f13c13fb609092949fcb1c3c34984c50e013f7638b831c895b06dc256819a9fb704240ff8207063a3f4630f93fa9f9f04641b292d49da73b4c68785c71a653b4e2e185cd1a2d369e14b82c6922f1d9c93e82e704bd08d6105824f046a1fcc3fb44299c9205847d340418916138402080ef0a120ffc48b8e7510a24afc42588770852176c29c49178916138402080ef0b92173c214941f0a71240e047811503b24a6a47ac5c90b9e17546e548d3810e021406c801d08e51aae35b8da68153038406a806b08fa02a448b88d312061224241848720c241ac3558ed300d6234c48b80a912061224243906b11ea41c43358e7782ce407a47ac47d00d6240c244848320c223d4314867108fa240c244806b090e41ac24190610d5647a2481c06b00d204b423e8e670902397c3558e7712053eb631281ce9edf18842cc4f6b8c8225da7a8c5650b0539161058e449e5308a43514ef18c0a066a775d2d1102252d2771c57d0ed938ce0d581a51e85234e054815511a5240e719847d004a005448190130891234e054815911a5240e037806b0b7e3f5c314834f1206175c2ee8a4a91a701a448b80a908fa054c7478ee31dc211fc77788d30ea247a2771c0690152054c747847d01aa009400a8ee304023dac23e86aa9dc711f447a90a09da73dbc2af4e7791ea1e0a725c4ed0f05245e054891702aa01bc035816f20c938de8ee855e9c5b3f744e44a2789e64d0a4f0c26b2231250630f9342922f245c054479b8122083c3cd491780d201bc773806900de01ac0ac8e60920728642f18a2091eb009400a861b1ced14de3b385988a673a1c746847f1d11023604682d301da1f22278c47f1cc902ae15780aa82830a248e340a9828211f40128021002a02a430e861f0c361124278813d0a6d13c60108015027a))) (q (ReplayFast.packedGroup 6 0x158c212940a902b36346de8db316ee31a42589599045e0e041808145114e20544209051056e0fac81690492926138419f922b063a04347bb8e64ac3f0ca49b88495032a186437195b3077a560c8a6812d26c225b4a5c85612c3e44eca1e95532cb3108c6a3561f9b6635545bb926718d155361949371092a34c4681954d230a49cc6928d0f24c2177c3718cf2aa9b12549b88d312c3e591c0ca954cac3f125468d93711a0634c46878563084a1724a9a560d916220248e1540b845e160c92bd4952925138ea0584e29d971de45e6c56724ad12565e684950b561b8c1949622979b1254311936292931eb4453485f8ef2583224ad61f12924dc43ca885f0dc6125242fc7950cfa1b8c2ed885f0aca3b2a42fc85f1a0124166808d19179a10942b18905215d587e9b8819512921e5419494b70ac21b8c2ed84951d971e54b0f955319d525263ca937119fa34547658d0d09621b8c36c89489d974dc43ca8d150cfa17ac3718ecaa057453464383290b56065430c9185246656cca5b8de52c8604dc2bc8145089e40aab15c4b12c5518c6068889d0c61595e2b284230bbe54d2b2ac87f2111594e6048bef17f6300cb28c5c924c1593e6cd84211ad5593645394e2aa9b3494aa68d02ab5756ac3c5564b8dc644eab24cd2524c2340ab23c623027256cab22c1830391590ea37814f005a0cdcac15257a4ae4712b20c12d04520d1a42fc85f19e158fe311959aac7b08a41a0563b82aa4132b1cc67d0de152dea5b9582a22720644584281a2260a02b1bc103039d58d67f885beac67093435d44bf8c9212fc3065631828a1de4b17c5670c564b4cac9d5930b5d58b632584670b7d153e2938a0909ad14fe29f854eac574fe4b14c9a30ddd589e018857cac0f0f6c3c482f122b150f62c3949512c521be6828cf510de34da42dcd112c4e349a24ad55b0bb633e46838b4f0a6a01eca1e885b09293b2e7658cfd2c4e3402765d62906525734210853510be065430c91012b060ef4ad983db0036008c0188ecb02721124b0385e5236d217e29a8421179a2d242f286a100f622bc42f8494ac5333b467896278c2a04e40ca95b2ac4b08bcb05554d8cfa0ca43118139068e56cc11481830d3a56644535261896210947a892611106060c461954d0779252667689491a25588e31181390b360d1c02d962189ee112ab0fc5d72ad5587634d8c1d8cf63072b0dcc6b028a36d2446c56711192f365e6822f16915866ac183bd005a584a446c62b111a4b4ab0bd25f114d58569dd847aac2700c42be94b8ab33497c45e9598ac1710947a895dfa92a1a8a9a0c2f1053d16ae19485ab249e0f4cb0545ab8dbe0ca42d595a110564d0430c81bb2bbe58461ce8342ac1f545c3c98d02a36b107c8db91b509ba3e12b06c563120d582eb009159042e0d1c0dd882aac1317942e78d50ac0f510c98781caa277177c2e48d609d971864306913b1d9656e2b02c5e51ab9580e2b0876cac030f4c8ac95af053d4d0638986e1268157fe38f86290f0d57f62ba91deabf7149426955f98aea1db2afbc51b09a557d692f95e2abe704dcaf8c243068d5776af395b180aa0732920c5670c564902accc4b123a217d43af95858c5256c4377514d865e0f64ac295952a1e1e24acc914d2bb9493e1e9924eabdf186441555ed8a4a13429a0c3bd07720bbc9a055b18e3e1e1a424c2172b611e5e3cb8849085521be2b284b10bae107c29a858309c621bc44155eb8c525692af4c5650be5579e0e481cd01fa02f2af2c4b124c1578e2b291d0a6834d0414f95e1803600c422455dfab0a56541ec832f2a1e1e2439b914d0c9a57762d9876cabb733c420f8d00abb31a143b651858c8e4612aebc4330d6557562ed85df1af5573eae78d0eaba737ec2b28dcaaba3161c6e555cf8bc633b2ae5d5bd076d48f6ae5923d0bce23d46dd55cbaba2573cae555d19b66372c2e88d54ab9f171c2ee8d60ab9b025c0149582ab9735ec2e28de6aaa3134c2929550ab93173c60355c7812e02641dd55c58b9e377aae0d59703225702ae1c5d50bd23582ae0c14d2b0956fe06c864cab7b0cd419b8032a787025c9e155bb8ee61dc461d55b9840e072a927c3bb0132493aadbd2272a9d56d61e983f6ab6707240e680fd040d5396a728500ab630b9414f524f87a6493c1dd95af85e21e22ad6c7710ee631c2ac2c32f07b256141be55ab8c9a14b43c455a981c61932ad3c3b7229a1db2ad2c3d30f15568e20484d0ab43188c415559f83ee0fe2acec18323a1566e2b58592ab330cbc1db83b91fde06444d05597865e0f641dc5595865e0f641db488d912622349205593911a224a78cc1451e3156465a8958f8f2a2e62ac6cdfb2b171e5469555898d221db2ac3c05101fe02e2ac2cfef076d231e3b388c6ab070ef41dc82ef053d231e12c86d089cf231c46287ed10e2139a8ebd1d70ef9560630a856d0b2650fc204957f80b2112aabec79515dd139e05284e70362106c0968598aaf718542b6805b00ae1662abcc7931a2955de889827aaaeb37145fd94e716ed55ce197876ca6834d0414f55718ace2fdaa04c717281155be3c9956d8f2a372aab5c42312ce241648288aeaacb187cab255698aca559e2b18ddeaacb066c1de55639c161e5469c55618f221e4c696555f884a4982a9bc86f118642bca9b84e6aabb0974368555b884a) (q (ReplayFast.packedGroup 6 0x276cae0834e93b749842128a5f0b0655c44ed887c869f28446cc834f18c528762118d4e93d7260c88d80b1050257346dd8a212b8258646378183069d260e0588e051b86303c6ef8d9d0cfa158c2128583110622b4350822f172124164c1890493b7497ca7949838dc6111c05895511306276c2b28567225e36246dc49db8502187c3c186e3016258640c1914d28de5544ae689eb13b6556c2c1887d24be36f42f949db85021b8c058961903064534a3795cd2ba249844ed86290be6224c455914d143a350c5b384231289276eab889db2a6928762f9889311023d442118da3188d27ae14086e3088e453450e8beb0502187c3c186e3088e45344f58dbd8c5220a24f5cd891b46316462489eb163d36266c48d5116e627ae258822f060236f24c1c9830aca159c685498385021b8c22380b12c32060c8a6946f2aa257344c189eb13a6310c1a78d2093d74984ace49838dc633f450e8c391a1656dc67649058162241414086e32c0e02c48a695cd2bea260c4f58383015157d630f95710c864ffca0a8676ab331094acc4905920a34a2af5c7390f11578e321878caba344bc223914d016255445f592612ad62f625f5cbab17ee2f6c5f595b7884212c40a2905c943b36e450e8c6d069f55c43bc8629069d5676ab58ceaab33108c6a24905920a3432ab8c61f28321e1a9aec3db26ba0eda897c5652ae1446e2b285671b7526e605489b88a830f6cad783b6897f154c2a080e481630a04ae6861f032a18f41dc9583225e1e0c1ed8023223602c425f80e4aa9b17546f049a393464742aa5c5cd1b6954deafd95b6aa6349241fd54ff8dde268c2fa428186520a02a6fc76d1ff31a3c7fc540b87162c92218c4310b3142be02d844b09c700c412242818502138c09c8347068642bc7bbcf7707394fe62588b04a60317342ec8bf6a4cf016c2cc5251828a405a857d60120570f4c10b83b69eef188ca1795c09da718a425585f09b1b552c4534a198aea51da2d5c4252a3e42ba271c5ab09c628646c68dc50b5638241948f77249e0f4c0c1819522b237d4b0085e10aca085c1a3812d0b0a21f492f95e31da53dde2d595609da74dc46cf4d8d8f22286627182810b5637442d582811c160ca450c924f07a6060c0ca91591bfe580410b8347025a53fc43e925f2bd657a250cc5ab0502558a271cd8d09c65694325924f012e0f4c928878889c728647698d8d230a138c19482812a361e4c33e93711a4a583c2b28425287a1a6c09688a7068e497cace9232943336342718a1914363ddc271828126013b4e6c6918509c60a047088dcb1bf640ac76982811c2219f488081830f124dc438f962b2c1d40ae1e984e30502384433e8dcb1b1a46146fd8c1726e2583c25884252056060c9fc8893112a22aca9b502b8652574c70883bd24660a0c1a386f5025a230444095d089c7363481583292b9a138c1e995a50f12192c928d60100462052271c79109c54606afa88a68ca71e545eb44e386524614140951b0f2a56349b885651a12498425884250ca6197427185f0a0571e44815512ba9be58e2824c891117e17ccb1c862912253bae1688eeaa05736341408a23144249447bbc3d32b4a1e2432588149da70ca492783d32b4a060c3c491590c521c7cad382830ac258e44d185f29bf3580c2c24d8d9b1a493c0c8819507a64564b0996009b1b0a041948d8d1bf2546c9b8960f26023b4c3c98dfb2ca2379a769cd311a363b4cb244e65915221fca7196410b0937e66c68329050249443c8879526e234ac6918d3f1a123b4c9304da38ef20d3a6c6c32905020654919959710df0e74909485b89564ff2420d61729250d3e0a28e6485030a0492783d32b4a025c3c487d50c520d3c40ac7392492567c0724281908249cc14088150b5634b442086e31aea4dc46cf8dc5083e111c70491851bea12c4aa88c112c0e2e4c180807b230254c476e4841850220542d58d2d10821b8c6ba8de126e2367c8a68c8318223824b0396472c862e4c0ca8145060201ec6fa955109624124a988e62908316ac140881510b656ac1ed83c11a5a4dc46cf8e091bea12c4aa88de11b8a158c8a68c8318220ca4b0c96432c962e4c0c18383028a0c04acc9049108221f418e810507d616140b38e6290b718640ca8281102a16ac6f0914d19061b8cad99643172625b49338d74902b0a042d5879526e220548c292730dc6349c4378d10902b0a042d58795229a30fc68e85cf0ef2051440a857f2c8e216c0c1962e902b16ac140914d0f2a30fc68e81450b9e590c9b886e31a22341467a8447083e418224ac4252cb10a0640a9273230a55349b884950b5645341408c151b92368c6fc8b970dc608bc6bc85df2c150a0619486e3088e0a046048bef17f640ac5f04281aaa236341408c7a9b1b36347bb8b7716b640ae2ef92609eef12c411783011b7a355421290af2256229c91981832b3136f6210807b225646049158edc9b1b3634b2b8d4685032e2cb278d6b070608bc180949300f60a0240ac329102a4dc42d586e32c452056aa69371092a205460a8dc91b4637948a6964b084a158c6438b970b060e0c3bc8145045e220c43e902b115a2094ad586a107821d841ae4815892a0ca49b8961f2ca655348a696072aa256acb0c96430782060c40a964b1b7a159493086e32cb254d2732d5930be536f66ec8d9b1716) (ReplayFast.packedGroup 6 0x1d646218713191a5b5c1bf8793192a1b64648884316515b5e3bf96d8a9df06044c989910f0e1e2c5d8d3ad05ee0394085866e908719ac32181e5132626441e087852372505c3ac8c430e2e2ec418094e710860faaa0bc1fd2d9d19b639b9416830319a433693ad030119b6334878a83031e0433686690c3631b4b6b8c4329de264c4c891b927ea06042f085df192a1b8c62a41818f02186c30f861d18c231b454d81310c2631fc2b281e50b0a221c3f681b3014a2ec416681812db31e4c64a41818c3631b43098c7f0aca187c54d81310b0a221c3eb8845078207943bf837f254e0cfc0c083eb1fa609bc59454efadb20ba4a7756d98e721e32b6bc669132626440fe96cf0f155b5632193aca4d31594098858524d249eab69d6cf0f120fdcb68c3f529430baca5056cf87ae0392b66c1fd07f15b2e31e8672ad931e4c62156c782da3f8476b815520a95b1638191490da156e604b80952b715b0e04a809b0a015b0604b809b0c1d5afe0a48f56ac8f591c9db40fb81f602f2b5ec79313f95aee3b48376ad7307ec9f456b78a36157ab2cc4452cb15ad62b696a58ae20682b4bc333034142ce34590b2acdf0b2c166831105495806121966e8397073c0e581332d2d572639896a50eb10ac614482b08bbb58042e385dd19dd514631d94509f7f572460b4e839f763a0c7df8e3cad67134ca9d9670ad631c4c99856af886a15bc2cc56ad8e561c0ab4bc097006542ce38990b2ad2345cc8be82ab1f013dce38986b300b23dcaadcc0d32b7145b604d96969ee71c4cb4895269ec33d848b68f79055a447a7b0cf6105520abc7b94f619ec20aac88856ab81a6036c18e564183265902b54c2e505415a9e2b9876cad4b0b941758702ad470b9414e56a1809e0212b4fc217054510a6194834282db10a40b681571ccd5a762af8758ad371c4c343874d0e0545366ef914d1be55a668b38eed04de4622b4bc40900655a562049387099d178e2f18cad0bba33022f1c5d90bc55a4e26a86892d23102435950b3803600c4a934e779cee3f1c8598e48ad1f2ddc1268dc6ad1b0c5c1664e77ad1639dc733568b82a605547475689a1ca3b840b38feaad0f0c5c16383f92d0b0bbc15256838dd60a32b40c415099d59fe0a68378acfb1d9c35955fdacea4edcafe567b9dae45f41379156acf30bcc12f56778a5211d2b3ac3270ed959ce14482b4aacf446cab38dc2ace34e1c2695609ac123f8ab37d1df2cc243dab36d6470ed943de09983429e6b101cb304ead8e260a8cb3391549d333ab474c8f3521ed570e2f395c28bc7178c653566b86f259a6092876caccf1c1c398829caccb04cc0195663873a0d02b30c32b065a00cab2cc4352cb1591e1989660a5db01549764ec38ae6591a756cead1d8559861998032acbf147c2af4935815224d2b2ec2f504bd596e2f085e71aa9596609c9656ac0b0d241a3832707395756aea96051b95595e48f8347065600ca756c27504ce3ab2b29c13906914fbe3a682c6a407480c9f756518aee0ccc3b655cf8ed60dd22ebd5cf19f6345c2eb8d32ab9f573c2ee85d919e5582682c81551db1451e2ed96089d87451c79a8ec2ac9f0164224832709ed5926b24964b87060e345955649988a0e1c5a84ccb8ac6332a08ec11d023e1db29eec62527b9591e30c8608ac87081c0e3562fa6e21e0c30c84ce901b083c40645358a6a58bab20c57b0c1558be20f85d7236d58ae05782c8ac471cb4381561f815e0c541645619ac3e177cb0c561f9a16174c67653efa7de345a901c5e1240536c62f08db0ac3317246775613802a0094034806f089e12a2b07c57909a1580e2f09602a40717546854db18baa36c282fd05f0bbe17246b444bd897a480a9f7c5c91a4512f69f784bd24152fde2f085d517ed580e2ea8db88ba317442ee85c71acd17466ad85d11b71580667685d11a15417e6dd85d31ab9416e60085c9180d397e82f8e5f090e416aafad2d50b79574667781451869573662181451a41255633e8954ab8302a44ae55b7832a183aaced2cd0951210642091d0aab732540a28df2a9e719bc3a38786a84b19bc33b864328294d762038476a05715242ae948c9eef19f437740b181620a0430f832902720d1c7bb81fb039e014c8158244a4c30f4c1db4f7781624dc419481390686588c3718f76a29b12c46cc49fd815227f2058c0b105021d260fd861f0e921e0a4e2c563170102c619480b0869f051482a40b181620d3a4d5c3d924fd02c63c9828126e2453405895cd135627146948d07188610943b98f51110a23bc68049c585024dc48a680b12b9a27142b29261186e1dcc732925791ce34061c5877c938b4dc44e28d01084a54d46d186412ae126ae9b88d0d1a2a33f461c8773071626ac6dec8e70ef926ae258867d1152224445f895527fa33b414189ab077a342c0c1907e9b4715942b18d18869f0ca41a74a1d884a28723a4c3d307f21d243c44d8987824e624a1c64112864e625f5c63d284926ae30f864126ba26aa1a7c34f0502297e30f87830e8a4aea4f5d2571ea1250e30f877f0ce207e47fe488b8ac654d22d7c5630ef205146d185af0306222c0e4887f1285276e88982b693070dfc1a0434f8502573430f834f03f60f4c1fc83b705ca0a7c011924926f6190c4b049058ac6554a1a7d371120a260c88d80b1050257344f596190306))))) (q (q (q (ReplayFast.packedGroup 6 0x26c9a94da7852e369cbb7c2cb2edb03fc05d42398d1608e4076576b8c8e1e1abb4d2130852015cb68575b8f2230f2889c79519110ade15b91130d4107e60fc975aaecf0f7407257658c0a1932bb1c7951a455d863c98d1c91771eac45d575f83f619c2baed2550d35210e9cc92bb277e534c1eb8842aeb719b495d57598c964eb2babc5e71b8d099696a802d04c95d563ca8e0eaea73224a23c79518891bcea7f84b10de61d7ca2354ff896253fab68c29705360912b19c7772c651f561cd83d30faa5b443c443b5876a4f6cad356d1ada256d2ba8c0af05990db6368974f06da1db210fc2f32512097410f8340ae9f0bcc51c574d882a180426b574b823a00caba4c3d307e94cfe00d933eae8f0144060574586560d02ba1c48d2305591eb238032a94314b4a5057418a5a14949f5573f8ae65a0264fc24d06420d6a5e9cbd31a760a2464f481d83b20744728430781e20b44106803b055209d4183881d04654dce3c393730f115cf6309861f033503ee3c082c88093012407d4bf389be0ab45f9573b80a6510a4a4c5650cfa109434d84b112915ce602c8592a4a748dc2b19252aa03159ca8046078c0e0ef29eec68d27b95cde08d811f0c155cd6311859889f3154427c57338e564faa798c1ab034a3cc2b98cdf10b923752b97c2f304b944de28b9136ae5b075407b87c8ae570bc4152496b8eee09344b557298a3a11e2840c6210b353d3e337810b0ce13cee79d81a9034a3d3a79dcf3b035642027d9cfb31e153eae7d58efe9f6f3c447db81a71f8d3ee67d881a71f813ece7e181a71f653eae7d581a71f715c9e7848eff1e16145c10583ff09022a6ab92c51715355c8e37589f8923b2474072572184de40f2b8fd71f2e42057c0ae8ed6ae435c7c72d81771ccd5c7e0ba817302b64152b8ed71d02ea056c826571dae3e3962523d71d02ea291ab8fc15f1d995c76752815f1ca55c6e93e825eae33413472c8489208d5c5e015844aae2b52e414e4a438a4a290ab89c21d260d5c46a5c923e9fe71b0c3b64497892e3fcab87c7730ee2312aad1c51b2b455c2e38b871517d202946a751d780325c2a7ead1d70d350ea619083a882d305a40f28fbb1faa3a0a7c3c50d0a2e3e1ab86cd99028a318ab85c02f089502060408676861b0b44186570995d607cc5595707952e29cc1268aeaae0b0874176825cae0704840a657018206081ab7fc523081e11eab7ed31b2df70c9c1ca805706855be69fb845b2def002c0088252a6d712149b54e1d8e1a3872b7ac5190e515bce031806506bd5bc638b82c6addf184c31e860aaddb0bd413148f981e223e403e56eb8a0e14eab74c61b0aae19bab73c7670c16183c20b95ecadcb1e1c32396e38a4a133ab70c76b0b754e1e60085db182d416e2f385e117f52fde5fb905a8e5f4e1c39787008927115c24956db8aee16f2b65c39524f150061ca93a4a25719f445688c322561a723f1c32128020f0c3f1882d07515ab602d916c9d87191c7615263a4c617cab20c29905220a02adbd1d3040153ee07c853a8f8701843e15451a4fa0982494c099012a0b14494542d8d924e829c0c429247d4cde28485a31ce9401e04c82ed01c9400e287840508b10896150829d044a1c02778c1211de13cbe0f093369c3b1a1c3814a4b8c2a401a523c15b205d2916078807c9483061496949efa7f60a024e4c791123126a62b986470b81261ea2d86bc82ff03cc07b817e928f07ac8084919928e2464525898701521b8c4f74987a8a224648468a4a923327243bd89191c3925ae19083c306b524664c3874b0e3e25ac18b8717285a291405489ef0dc2290433d876f01aa1cb45239461116a1aec80183d51e5e26a41fc938112320802a30c8a9117e517c895d4fb2c7126a606a806f00d200542549613083644ac3c182830c4651824c3c96b062e1c5c05489ef0dc22904a1691192006261c522876f0f120f041e989a906420d6c41388a9105e517c1d394fb84520a0c163496ba85a291405489ef0dc229043b7877b002a008c4b5824529ce08bc45688ed1c3a512c3be90031d25525e3969154a85b2724a165451870e261aa25c39506f527261bf838f071227241bd8986a81b1c44a06542d81521b6c4f751c185ae47021e6c1db07994f7638596ac816f02dc9ee4e2d8c3256da70ece1d1c59090638e8240a84f1bf4a1340ed8e3250b2055c0ed015531fe309945098ef1864b204c618c2a512a621c11902990dbe30d836e986300c4a4b44fd82aa53ea27dc4fd0f0213ea54dc6b711ee1aaa4c9c04d24e90c569988280861f0c5418780e48777184cb654181877606024c8c059246a04f20c0d6db0302264c4c886770cea184c30d861f0c3a18a4320864318fe31b454d8c6118ee03942b385c90262161443e888724be1fb42f985f10306061461896e1188607ac87784dd03655b861e983f9062a493a1ddd6db03025b7431e864118fe31dcb71878505d619dc30f83bb18620fe4b708c42adc75b743208c770c7a31fc07180d72db606044c989910f125b3c1ed8c43186219dcb70c61b0c3e31b454d85c92dbf07ac93456dd8f0e0bdc3c556db8e9621a64348786adb31d0c3c4444980b21122b6bc32d06854b0e26d90ee9087042c96143bb8f120bc42a083bb024e066a0c0c181108653be4bf8782908753bc3358643132626443c291b9282e) (q (ReplayFast.packedGroup 6 0x530c18482a91e0143ee28280f925d63c342938f150017002c29e47f3829e3bda119c07f1dfe0b4c081806723de3c4478483ff02ca3c1498a91fd010e3bf401a84a70416099c787850901f24cdc481885110ae3be43f99297049e0d2c1aa8f0704660fbca358f0080ff09a478a810305ea1b1c03f825e84d31c7c87d8ef704d24c2c7814269a7ae3c2428b88cb1e2239d442b9297020648ac04391fb1dfa006c13482e70db6097a134c4531dfe5c9c17086b7041609a412a8f0506aa0fcc78393b185d23f6a985c10323f6040c8f78f091196145c034801d009a3bf49858eff010e3c4423e84a71cea3c3c42892bf01f24aa443b853b0a7a13647fa86511e261494af690070dce51cc780530b84ce1f3435b8857252e39c287dc10321f64ec478750fb9e2a040c8f78f0907fe4c2c465851708a61c9422c885510ae227494b94211e0648ac8fe814b1e223bf400b834b28ce038c7ed83f107e63c1c78282e321f63bfc1b889170eda16cc78981e31e99519e03492f325fa3bfcb9388f71e01508678a85171196040c8f78f0907fe1c9422c92bf10ee03e40a5853d0c9e446410352b9a006232e2ce88cb26163bda465c5a31e212186789883f8b3e3c42411c0f300f91c962428f108c5f0bc429386fd09a2134c01885ff27f60a7a186cfad1dfe085407c886110e620fc41188cb257e227c28b8067090e14f400586b5298652cc78082f3296a3c1c0ef8ef7061a09841b58f04861b09e41f1830c8017121c28b88cf25d6117c0058f0d0c5e1c9478948138dd651cc409883f284126b616e89ac89371494ba64089880a10047858f0909360222774c0911dd147d6133826f1dfa38648bacfad25723c3a7d6c2e10d6e145c07c8a9b1c324c547888efb2f12121443b8879257e227c22d845f0e460ff4202800b0b3e1b9c7868f130a4a1efc2684f878d6e145c95f87f908b600443554ef188fa021254dc0f905c209bc50fc487226d26be27495a290370b4c03282532592206c104820f113e0a9c780872328ce48fc37383af2b0523ae0f181db1e26181477c47bf83ca074c0e88ef71df23eb477847258a121efc4658861257e21cc22d94fb07fa00441ff84d90e4a3c223dfc2d70a121c9a392c52501360b5c2848a432bda181430086e71df247d40ed81d103b23bf47838efb1dee1c9477f86b704ce26ba392c06b05ae03e428482f306e603940c681031e0a386413c92b32e0a3c02005c00b05ae03e428480670f921efc43d883f0a7a1c9426c84051e1a0ff437395ed0cae3c4a46ad2d500323c4424284891e1e4d2c70c418d91aa3bec96a802f0222048c0908a1f02a23be4781859d03ba076c7898f07245a0fbc7fe8f0b1e221e1406b80d902064a842428f1507be38643208647073e080c0d195b30c4a133c786900310a2215c95f87d9113e21dc0c68725096223aa46ac1d10f374f9477c40738a2e1adc107809105c2019454d845b04de214442b92bf1e064a5c46a834b00e6287c429407380e61e6c08892d4943f4f9477c81d103b6054477d8f0702123ff247bcf7108fa4f5c784849f094e3c2c7c386b707fe23dc9eb8f09020a024417080650d6e235428b83ff0696052c77d83871e0a45d4783808708fa129c22d972d1e1d1f3635b83ff0a2e1182119c20d055208ca0c4ca1f0f9a0622bccc4991fe102be05781ce92971c544a5531781ca19b498b93aca36f5e647708487236d5e6623f84831ddd5756aea965b8bd2596abcbc34124f25e5602b813caf275584ab146538ca6305a80fc5b124f93fde7fb8e8f21be058480f4ff79fee058c0bc9016af2319ec35e4f9182c605bc0ba8f90a70f4e1c15682a91e414e1e78d82ab2049416e82d9386af1f343467e95011a153fa69d48fe89feb5e3c7fa84df1e1d5e3e27084db1e195e3670885db1bad0b5616a87c294b303cc52c96eaaf171b443725083a106384abc4c5090cbe121429e5787884a158ca1e57858f222e4abc1c05b089d5e06200977f89b65bac375977d90ea218c25b577b86962352b75c4db2dd55de629493acad8733d4b14c7931b01520ea6194bf0595508616e9482801f003c22c4fbb820213ccb2f405d8ed20cec19c832b065a106402e80329f6f1594a1085f09d073a0c0f981ed14d13a0e5a581eb14e5049e093819895ab3a0c56a85df15793a0e2e985c9157505a6a738b4082af3eec74181691c6a055c7284f71820a021a4ccc4ed0bf6290a4adc99912b527562b185c70b09272e38c9628938f15940988584937f1e4c4e54999921a27544e389bf13323cce144809b012a026404b80a51ee23ccc2588185136138ce7198fb6ac53188421f96c2a6eb025404c9374a3bb0e541ea8376803f3ffc00f80950056009c00b802923b953b65268fff1446176c00f80d3012a00ac01380170052276410381f329da47768ee813ca9db025404b81c71f8e04c449351dd8c32072a86ac4b12c5217c2827c71d23b9292604d809914913ece04a809929d93d1686a815b209d3a5604a8097038e034c103861f2785248e28789229c4b06a47a2493992723eca70fce952ef2387c1548e24aef30aac1568e969d77036c04583de9d533aa43758ebaaeef4afc22d572d90b25cb29d5c099012e4eaa74ace231d2a0abc75e57758ae6184229bc621087e14dc0765773805e15e40cc93f2a24f449c16457718132) (ReplayFast.packedGroup 6 0x19c06380cb0d1a3c5416f92430a2e3c041d187e1259220f499683e107c60f947818fdb1df51f869218f010032008401380e72f6a03948fd8f0f0a36386478694790dd62cf23edc123024a1db401686cf04bd0b8e367876c819f12ec1cf979c80ff01fc0678f14818f00b412f407f818e0b3c016825d05c63c1c063837306ce3bdc782816100fe38623cec02d04b91b360a3921b20050b7e199812106e60ee2067c0c7059e00b498340cb8d9a1db2063ceff05be3c1c1698f03004e0b3c06397131c3200848dc8efb019305d478840c79dfe0b8478a85271e1a14ac78584050a5a3c4c010901f1e1e0b6478082d31e060b7c78380cf0196032406382cf022200b439e829f054a0ae41cf83b31dfa3be410585ed14661f6c3f0879d114200ec31a8e190cb25f1280fc2e11e2a148497f4639913a18e2471c5270df252b243ac0cb03c606341b48f068c6307840ee81e31dee3be478381791fda3c1222fc06100de194428597b5114a21cc471845f2922136404d840f0a4647ac2f586310b3a11ec43a81510d8200642bd966c90eb018432897b50c621684a10446790ea407c78982211e22194478a821d1e0200c400d846708ea50b423e8f09276251fc2b9927ca76314342988f0d1fea117c37584012ef9119e78a8f0101b2148c2338f0d0e121bacbd891ed8ca2124495d8d7890eb00c423d96ff1cea11dc28285291e1a3c5478988751dfe087478086eb093e12647888e191e124ea432884012efa238a43ac5291e26141443a4a5d83ae47b243ac47d093e12647888e191e124ea43288401007a238c52e887504d6218c77e84b7042e1bac78048c7893a4d22198c331118e562290cc50d05c6214a797cf0703c607547898efb02123c1c0ef8ef703b63be409081d51df606341f98365029a081c1db863b034129161378a448f9f1ad4be440479e1611f43e786b50d6e3bfca5f8f111dfa011c3fe47cf9e160ffc284847d08b64afc43b87fc8a733c2478583ff0a12019c04d847d2f6a14943a68f150a723bec3e78069020a5c4c97992fd05d23bfc7808f070d6e0754bbb82da8f9f14c425445398a620034254445faf6a14c47868ff50a0e14e2134c2691dfe1d5c8fa8f0284d30ffc28b84810d6a116c95f806704d23c0c078827505ae3bf4a4892a706d63c1cb82818d05b63c02134c1751df60b9c882400f801e078c0eb8f071df65f2c9d8400f890e5ed428b806705ba024406888a50f9248643d788590f9e117c35b8eff297e445c77e834b007601f41348ef70b52003c797445f81220b7428b87cf00ce5ed496492970f922164243879f296a117c77b859d04d23bfcbbd81508f9f019cbda92c9252e1f2442c84870d6a233ca5a845f00223bdc2ce8151069609543e78efeaf970fc41f68efb02e63c12b41c2dd2d055f2635b94c31dfd5f1e3a68f14af6b03cc07b97b4af8b003477d57c3a7423c22be0c03d1e114da623f9368af7f1d2c78a57bd81e25eee3ab8f02af7352e41525377854a135c1cf9376af6f03d407897b59df6003470c57b38d92097abd6c15b1ded5c9e7808efd1e060b141548afea96b16a422f5337a3f638628f7c7851e2539d6295847a91971d5c78747cf86d649e2134c2e7297e098ca5a8efc846704249bf414b801a3bec07b845308fa12947888f092e4e5e24023c04707fe03dc284806710ee21ec95f93371cea116c77b859d0d6a530c7808091041a0b743ce87c902225eb40a7407f801a057477d400daf663c2c1348f150f9e09a478a8f11001a14243a58f0e801b040c8f78f0900fe3bfc1348f151de2232c73a823310ae3bdc94b814b06960032bd9c49f238d0036006820b049e099c3e7c74d1e05003698a8efc80130e8c0c7400783be018c1aa800710a64ab43fc800d04a9001e00380090f9d5ec60418e18af5f0b14154827516055eb60e981d52f573bdcbd4c3731e0d59a60919668af4f056cbd2d2d51ded5e8e2ce85a90fe50b560f081dd05a95e8677b81611e095e7e24e8f0eaf3b1b9c152579b82be3c42ba6c04d1dfa099c7b88f02ae5b127c0435471893e1b24a388474894f005c04d80d31e1a020c2538f0f093e1e6c785571380d2041407255a389123c42a7dcef9073e066216dc09105b6214a97fc2d305b23c0c97f8f00a96b09dc1358f0506d63bfaa3cc279122e3c0aa35c4f728f14dae0bc8f10a5730f8c0ef8f0506d63bda3cdc79b01ee4dac78192b910ee5e24788536ba7ae4ea4784810501ee141c8fd8f1100324dac43b92bf20064cdc2ce9421829a3bda95cd2bf2006167495c81d303a23bdcb818ef8a5733bc403380930a0e03dc452887301ee141c788936b275243ee25296a09de30b3c16882d305ae3c0477f97131e291e6e23f8f09009e3bc207cc26704160b4c284806701f2036429685271e263c34049879b1df6075c32c88a510e643ec23f91ef1e1143ee284853923de4ea23cdc0930a12019c39292b910ae4afc94b8853049e07840ee834b05ab1e6c77b42658e4a019c78180f904ea00ec03e87af109e4a8c1328eff05a6082c54d824f1e2a0d2c29685271e263c34a55900303c207742ce8ef728de3be2132c7251e0603e413a803b00fa1edc43d87b510421ebc427850521f61ad49858f150a5a149c7898f0d0126400c2ce85a91dee0994b8183731df23c1c0ed82d4a6173c0c13a80f905ae))) (q (ReplayFast.packedGroup 6 0x7be0418125024600bc0f782dfa42a11ea0f7c0891e2a144c01380210106039407380c71dfe01940908ef9011e048c03f859d245a3c4c0ee85ed0c72034207ac08f01d65be41a588d4818b009c010808300123c1c0638eff024a048c01780c51e1623cc24f8e191e2209bc78191b9019f05d477d40c5804e008404180e501ce002478380c71dfe01940908ef9011e01fc088802f01123c5435b91f50a2e3c0cb8991b9021a386477d8f0f04e2074478280d125921e849c292a5113e3c341cf818f0bd61ca437384d6811300bc0908123024a020c013802101ca031c77f94f10a42039c0048f0700ca3be4047807f0eda1e1478981dd01a222740448f0d0df2182a044c1dd0bda1d2c31a86571e1d020e0048f07018e3bfc03281211df2048c03f802701b2141407a80c50106022478580cf1e2a4ca429685271e1e3c4c78681dd0e4a52ac98140cf9e0247d478188f71c3209c478283bd2709022604180c71dfe03d40628f01041e141406c80091e0e01940908ef9011e01fc08885290a4614ac7898f0d1e2a07742f686eb0f921f74435839f11be022470c827104de3c149c28f028107031c77f80f5018a3c040908ef9024a020c78585290a4614ac78986111e1a3c540ee85ed0dd6033c5c7408383de3c3c0638eff01ea0314780850500ca048477c808f00fe020c78a852d0a4e3c4c78681dd0bda034444e92f48107083c28281211df201fc00c86ab0d6e1ffc774885903ba020c789840504ab149478641ef81ea0314780850501b2002478380c71dfe048477c807f004e1474994851f1e163c5478986b703ba3ba207ad7b51e1e03d4bde8e1881eb5ed4787800d1df603d49e48f02818b14140048f07018e3bfc0908ef900fe03140ee81d11e263bec29685290a3e003478a8f0b1e1e386435b87251e4a09c478283690319031628280c71dfe01940908ef9011e01fc00c80d12592214c3e492a5113e4afc43580c51e2a07bc291851b1e163c3c35b808307fe3c2412a86e70e450956088802f005a0a9414f839f031e17ac26a871d1c95020e28280d908b6233c04141ef82423be4047807f0a0a031c77f806501a24a943e4886b018a3c5442992bf01b2044400c802d1e1a033c152839f14663c4c294851f1e163c3c35b840525d6116c041ce1908fa020a067cf0d1e2a1414047807f00ca1f2443592c9113e1b9c8aa80cf0bda3c4c29493c71e15033e282802f003212ec25c8405080213647858f090932112a062c505022200b4295852d0a4e3c2c7898f0d0bda28cc20280ce8013031c77f806502423be4047812300fe044401683c103b6031412a8373254a0024282852b0a5a149c3e48f0b1e263c3443585ed146610141d181ef097500260628125024653c4013802101ca0dcc95280c504aa048477c81db0782031c77f812502460444017802d0a421e741a98f0d0dfa0b7c9058f010bd600221a9c02f018a09540908ef900fe076c0638eff00ca048c092802700420394290837310764a941e08111005a1b2c16f8f01074647641e6876d031e0f2c1ab83530cf217bc46487e707d206ca365c0650dce1db437d86ca8f3b031412a81211df2031c77f802f02460494013802101ca14841b992a5078204440168f130f3a3c3451983a31e020b7c37d876c8f3b3be437e860b89ae134430b860a8dfb019437386fd0d97203478045218a423c4c28a85111e163c3429fce7511c61db2290c4b51e16142478785210a1e3c32290c5550e5a57b225ac5b71ce90dce062825502423be40ed80c71dfe01940478125024601fc01780d106e63c4c25a85090a0e3c2c78685b70d965bfa25ac02f0246049406281211df2076c047807f018e3bfc032825501a2009c010850501ca0dcc789881f1e1e4a8498881071df63c0c9918e1886e7142c28a8f0b0d965e7c52742558042009c07397b501ca148478740c582423be40ed83c1018e3bfc091807f02220084013802d1e2a095407397b501ca3c3c28e851f0a363c2c7898f0d0d6e17b406288cd10ce5bd446e81ef8dce0b7c78040c5af6a3c3c28f8f130a363c342f680c5254a22740c586350346193c0f7921f1df5095678a81211df2076c0638eff00ca023c03f837307ca0344429889d257e09542ce84b51e161adc3e691bf08c23c2423e801104a65a8403d8e18896b16740908ef903b600bc01080270b6e3c4c78888db1e9a17ac2f68f0f1e1a4ecc29f91ea84ab048477c808f00fe076c0638eff00ca0f943e4886b2592227c94b802f04aa3c4c3ce86b71e165bfc23b88c71e1a126478785ed096a3c223cec3c1018e3bfc091812100fe00b4b7a86e705be3c04503834b02a109561f2802f27463c2c0a880c71dfe1adc03281211df2023c03f81db25924a5c1e0812502460064016834b140e0954075876d1e02082c8fa8e9b1dfa3c0c34396d129350f9609181210a32145c2898f131e163c3491696fe86e73c540908ef903b60f040638eff00ca023c092812300fe0444017802d0eda1a3416f8f01041e0e8c1b9828f0dd63c341f280d1254a063c2f5920b0f1d0f960918121005e008401385050a32143428b84d11e263c3c785853f245a4d221b9c08f00fe044440792a9254a1f040c785170a2617ac78592271e190b7e1dc82a4818f048477c808f024a048c03f879d06960dcc1b5876d1e0e3c140ed87db1e16) (q (ReplayFast.packedGroup 6 0x414b964123801a00240918f0b03ea3c1477d81771e2107d624f808711a64b5404280d90b6a0d9400e88f28247048c87d8f088297003477d865f1e21048e1ff847f001a3bec2848ef12f6a3c4432f812302ee3c12091c067001a3bec004814d25aa4a542ce834b1e0e11641f38855257e1fbc41d885303ea0f2404781a329f503e6026808481073c2c06c8eff01063bf407c8f15153638640a5808681070b4c03397b50a0a3eb478a85270a5a3c347898093080a1c940418853257e20fc22c40838012075c0f08efb1dee00340918e192006215c42c92970f6e0d5c04140f985f6038c07c82651c31082678a85271e1a14b47898725080a024c10480672f6a14140048247042a087477e8f0105a20aa416a92c910a63bac40892bf28e6116422d86ed2f46169c2d285a9260a3bdc1d097a885ab0b540f081e32f550f361e6852b0803119cbd943cd879a26321f2c52907ca11ec1f4c5b729210f9678884912f6a00c41fe8407081e3c24786850729865974780977f1e290f3600481091df65e9c0b98f0507970dacbd643bfa9663bf21d1c03b01ce05d403e8efb04ea0424781437385a600243d987f9011252441abc34b25a90d4ebdb853c85c73c4416b97b709120b7c77f91f5226d0b7e885836b29210a3e244848f1e16478c78442338d0e1aca0f7c4072f31063e17a86c71319048e004936482431014289884f08b61adc77f86b52006167403388471016024c00481211e02237437585eb02463c0c173825f04120a3c1cf83a303423be2091c0092f6e22940ef942082431014289884f0f9e116a088c1d7295503d62929764818f4fdcb7b8460818b3c1ca408f008107020c03e408984de2914041c003049d0026004807f9dee0194a488e1880cb0034bcd8efa801301fc088802f0242048c0928ef9011e002404180891e2a0bac17b82f105ea3c0c7838f011dfe5edc1d18065018e031478584b51e2614fc7868a330a224a7a068c2071df5031600480891e2a0bd477f82f11e02083c00c80d705d63c0c06881211df20bdc78383a302460efc0418125022200b4b9380c5031e1f7c408828b054e4d3c12240c58032002406b80891e2a0bd477f82eb1e0603441788f01018a083c03f825123f6386403297b70106048477c808f0bd603d43d887c10a1e142422a8f0d1e1e29148f097c081eb17ac00480891e2a0bac17b812302420bc41df8ef91e0e3c041d1801901ae3c0c17a8eff01a25c9c107807f23f63864071802f005a4aa4425828b051e0a9c373824509ae1a643578f0d1e1210142588483007a10aa068c26f266d031600480891e2a0bd477f806502423be417b8f0705e23c041d1820f05d63c0cbdb808301c6023c03f8111005e1fdc3fc92a90fb2214c147818f0a1e1b9c06240c781123c54092812329e10226041800902423be40478125024601fc0448f0305ce031c06880f5242a3c2a07aceff00ca145c3e097b51195034606387f70012022478182e71dfe01940908ef905ca3c041078083011e01fc1f287c101a23c2c35588f700ee3862068c00901123c0c1738eff00ca020c0908ef9011e01fc06383e50f825ed478780e3005e53f2063c1211df200240448f0305d23c1c1728f0107460b9c77f820f0106038c03f8111005e4aa43ec828f031e1b9c37580c58bd6135c78640898012038c0928123005e00b40448eff018a3c2c171847b02920982062c1211df200240448eff05e63c1c1768f010746020cbdb808f00fe031470c80610a2e034441d80c71e0a0f8c1e540c782460494016836b1fe60982062c00901ae4e22044c00901ae0064044826f23ea38644688f0a81135edc041800901c6048477c808f005e02247898519018a38640638f0b01ea1ad424f847481eb031c78597b701ae39149418efc818f5edc35b8e4522ea3bf2062c08300ca048477c808f00fe214c95f92c9252e031478586b70d5603ac008834b08c216740a840c58106048477c808f00fe00240718125024600bc061847d11e5030e97d87c30d6a00f4be14089805e022428685171e1e0d5c785408980ca5edc041800902423be40478125024601fc01792c910424a5c0448f070186386400688e11df5030e041806502423be4047807f10a60024071802f01863c2cad18f86818716dc23d84730d6a11f497d408981c60bbc780820f0d56022478540838012038c06b81211df20494091807f005e008401380c303ba07440ed8f131df63c1c903800d23720bcc78a8e191e063bfc13780891e16568c89b400982423be40928123005e020c07a8f0b0012077478980898b6e0b7a004c0270042020c07281ef1df64a840448f1504663c0c28680c501ce002478380c71dfe048477c808f06a6206a0f7c0f51e16022478a802f03de14642868f131e1e0d5e2db88c683df048477c81d106a607bc78680891e2a031401380210106039407380c71dfe0194047807f022200bc01680d125924a9444f8ee90e523c04373937686a703d478581ef1e1a020c0908ef9011e048c03f802f0d6a5bfc23a922d08fa4e8424e849f1e223c4c7848f0f08be386207ac0891e2a031401380210106039407380c71dfe048477c807f0d6e145c07a41ef81123c5406280270042020c07280e7018e3bfc0908ef900fe144c0f78f0b0d6e03d61a98efb03a203d21a9c0e7001a4a8439291371c31) (ReplayFast.packedGroup 6 0x3470c806100ca3c3c9578f0d0126028478580730a1e101413a82790e963bf47828f1529664a9c891836b05ae1ad47838ef703be214c95f95a308b502860328f0f00da1474072802b0d9212749d9407380ca3c3c03684ab00e63c4c28f900701ca3c043a58f150dd61d2c3a8870512a101ce0068e192b46143c04980651e1e003cbdb800d1c321d2c78a82d705aa1e7c3e186b500760efa032c00f001a38640328f0b0a1201cc35a86c71e2a0b5c005803504ea3bf41868726806b5edc0068e1901a200d4002803d0076233c7848efd10ae1abc10a882125c60912005c509001a386424397b70f5e1edc427887b001501ce0328f0b001e0bec0068e1929663bf401d827501a21ed4410930b04be08244c6404785a2011a032c6c908021b24295898c801f003470c8f03001e5eec78780651dfe0b9c36483cc80cb5eec7878f03001e01bc0c380650a1a141c78a8f0d05d6026c07240659e065f1c781806502963c0416c97bb1e1e5ed40068e1900c201cc04888530ff2281c1a58187001e01bc00480a11e1a026c07282e91e0e03361aa97a481433c0c032814b1e020b64bdd8f0f2f6a003470c8061014201ce0c3814b1e02083c16c800d1c3201cc1388f051e06003c0378065019a3cbc17483ed01ca1d3418e809b1e2a0a9c78686eb1359061e0a58f0105b2003470c807304e23c14bdd8f0f2f6a3c0c007806500c2141429485230a563c4c7868f15014221d40f08ef681431bac04880a08297003470c807304e23c141358efd2f763c3cbda8f03001e01bc03092fd03a2419429485230a560fcc1f68f091e263c3478a8efb1e0e123404982e125b501cebdd8f0f2f6a3c0c007806f00ca052c782818725fa01cc28285290a4614ac77e8f131e1a3c5410580931ce20b8494b824704a5061e0a58f052f763c3cbda8f03001e01bc032800d1c320184780809105b21fd43fc9297031e061c07285050a524b24789824790ea285c77b41879e02026c4a781871e19063e78080912f6a003470c806105d60ba478a8f070a1a3cbc90c41878d821b143848f150dd625420a5c00d26d63862039d7bb1e1e3c0c007806f001a386497e90650a463c24786803d091a2962007c75702963c2c032800d1c323c3cbda84870a12003c78692eb257e21dc0398f0101324bcc77f874d0a763c549d482e1048e41941358efc80e73c2c032800d1c323c3c0078f0d25d6215c94b850904aa061c77f82d9140e1fd403987a1069609c477b818d831a3c120c3c25505063c2c032800d1c323c3c0078f0d25d62144431814b00da245c173891d031e4bcc38483cf1e2a025c16e86eb11ba3be43d0818713610956141800f1e1a3c2c0068e191e1e121c0a582551dfe245c173898d031e4bcc38486db2e463c5212ac28300ca003470c92eb10ae4a5c42892a90a12083c16c87f50f4209c43a68f051e2a3cbcb4182e925b908761a583550fe501ce284800d1c32121cbda806105060b6479282711e0a0fb47838f2f06aa0b6c3fc8a06801f052c04d92f31dfe3c3c7858065001a38643a68f1505c2091c13582711dfa3c14007831724920fb4011801500d63c1c1228ef706aa1b4c1ca898e801f1d3478a8f0f0ea61e0c0068e1905c2091c1358efd03a23c040078f1304e23c1424389991e120ffc039949083a30b947ae414b9e16019428293950f02074410e874d0eae3c54787814b1dfe520c36d86d304aa3c34292878684ab003470c84872f6a4bac95f88770a7a5bac29d864f1e12136422386231e220814bc48efa82970a9c282800d1c320b84123826b1dfa0ae4780800f041e052a123c00d1c325ed450f421d862e07460328505001a38643a6953b1e2a1d5c78797b5090e08743cc90950d563bfc0e88efd00760d8406887af109e4bac786852510c108760068e190eae3c3ca9d8009043a3bfc0e88efd04ee3c141f98efb07965e9a10ec00d1c32121c28282e104e23c141f983ed1df63c1c0ea87a11e1a149478987fd25de21e20e8d4bf250e1b4cb7e414b935a3c4c375825481a3121c41140659196052c3a68f1500ca3bfc35b8f0b0d6a0344a248f0d0a2601bc0068e192f6a074417292fd063a14a415c8f131dfa09ac01d8f11092219449cb882283a35ed40a5874d1e2a019477f86b71e161ad406894491e1a003470c8f010dd605dc7848407274211dcb3b80e31e263f7438291ed1e2105de289848d2f01034623e80651dfe052c3a68f1505c201bc24e84991e1e3c240bb92fd01a23c0478980910245034603792fd1e02003470c8f110d6a03441f496fe81a33c3c9d8864f0cbe03420bbc5290a463c4c78680930245052e0068e191e224dac0ba8f0507e63bea091c4991e123c4423e800d1c3218c422f40658d6a0b9c4c6875300ca520ca9d4065a97e500488b404785520c22006c00d00ca3bda006c00d25823c3a006c1f5001a3bec004804703ae07540e88f131e0e3be42db8f0b0f363c3429287bf0c0a133c0d083b11419011e0fa800d1df6048c78193d7020a129c0a5821d008e3c5478985250b6e3c4429c946723e23bf20a5c00d1df63c343cd81771e15011e31481231e064f5c784800d1df6129c0a58531043a3c54023849f22be103c788867528e2122c5ad974d1dfd011e0918f0327ae3c24082800d1df6011c043421d8a4e0bacb8941f5801205320bbc1231e06)))) (q (q (ReplayFast.packedGroup 6 0xdcc43b80051e1e142c328853c800b226c0fa80011e1616dc7898f111e06001c77f82d3001a38642ce800301ce01840858efb03ae19540888f0d0c6e18cc28c849d0bd63c54a24873b244d000678180071dfe0b4c0068e1904de07d42ce80010f5e213c9518005001200d4128801108b900260fa859d00021ebc42780051e06001c77f82d3001a386413792a300123c3c284845900220d5c1274005801a568c70c400180124b540068e191e06001c77f826f03ea167400180e701aa034c004834b00023c4c2d98f1109120e8c03e8efd007a0484907946b1e110006169800d1c3209bc00185150002075c77d92a10e4a0344044800527721ffa000c00301ce003470c8061018e00d47878487267200040684007801a386400492d506d64dac7824003801a3864a4881f5001a3864a4880071e1e01cc0018f0b00163bfc007800d1c3216dc7888f13092219441b9887706a5001e3a580031e161474037800d1c32003c0058eff04de011c050809129023c0400388650ff200ec9474007808e000c785851d01861ad423a83fd2e52001c7868f1500de028404894811e021bac03984b709b24d143a880c51e26075c8f48efa818b16dc33590be8187001c7868f1500063c2c28e806f008e028404894811e021bac0058eff00e6003c169800d1c3209bc9af40a1800e3c3404980031e161474039806f001e002c77f82d3001a386413797b701863ba405080c48187003c0058eff05a65edc0038f0d0126003470c807300063c2c28e826f01861ad41478f10814301cc007800b1dfe0b4c0068e1904de5edc00480eb06960332048cf0703be078c77b8f1324fe4d52023c003008d001e0018f0b0122000c78586b5093a002c0018f0b001e028478380731dfe0b4cbdb920d0b3a001c77b85b70f1d04860068e19001205e496a83651e0902860018f0b0a3a01bc0068e19001e002c77f826f29023c0424e94490d6a063c3fa8f09254600f43d78a45091e3c42048c49d289101ce0068e1900e65242041c6c5293901ce0018f0b001205342db8f130a161464bdf8f0e80770d2c00481432f4900d635b97be8007003470c95a300063c3c007800b1dfe0b4c0068e1904de5edc89b97be8007114c007800b1dfe0b4c0068e1904de5edc54d8083090e142478a80351e02026417880e500d63bdc03988ff00c2214c3e193390ff2000c0a2824e806b002c77f800d1c32003c1378a9b1e2a114c04180351e0e0bdc01d80731dee4dfc04b8ef903ba47ba039c00903b207840e98ef91e263bec3a28783036e01962fe819a8077002c77f820f012214240068e19090e003c169826f2f6e0184004885326721fe42ce824f028a508201ac00b1dfe083c0488509001a3864243800f05a609bcbdb8061001200d442993390ff2167410e824e806b14240068e19090e003c0058eff05a609bc00481df1dee00d412787ff25461ebc5228005029a16749dc403583be3bdc007800b1dfe0b4c1a5834d0319002e00797b7001a386403282cf05ea0bb478a8f0101423c3c28680351e16121c01d8efd061a002c35a87268017003470c800f2f6e019416782f51e2a0bb478082f31e0e028478780351e16121c01d8efd00160244123910b1e1200f4039827905be3c12039c00d1c32121c28697b7024100d600580a11e1e01941768f0105ea3c54071800f2f6e003470c942d0d923c24a2481771e19002e03282f51e2a003c0508f0f05da3c0404882cf2f6e003470c847d00763bf4039800b02463c2a005c00b0d6a00d2090c0d10f861ed495c8821238100d6885800d1c320b8c93c400b801600d2039c00f00ca0b3c1768f0101423c3c04880db02463c2c03981208247003470c86c902460f947894121801a028422984a8814301941768f0105ea3c5400797b7001a3864050847d00763bf409082791e0a12742508f0b1e223c2413482e2824311f41768f0101220bcc78382f51e2a0b3cbdb800d1c3212742508f0b1e12145c1ff803d00fa1f0c3d781e303b6075442781211e263be477d84591e1a19ac2ce80f4808f1274785403b807609d403e87b51042011a050c06505da3c0417a8f15001e003470c80a11e161b2497493b32892104c78687090dd6052c88595f906c60dc4bd0414b9e020bec0068e191dfa0b1413a8186814301941768f0101220bcc78382f51e2a0b3c00797b7001a386403085170296028478689af081213a48f086e71c3a112c475805b25923bf44089472814301941768f0105ea3c540a580a10a2e003c12388131df9091e357910b0dca08261938397068501ce036800d1c32002413a82791dfa3c1410a80728297003470c8f090906028403282ed1e02003c17d814b22165ebc77e414b801a38647848483007a028403282f51e2a145c1768f0101220bcc78382cf001e052c13a82791dfa0b8c782414baf6e003470c87c3257244645a040a180ca0bd478a851705da0bcc78382cf01b601b400797b7001a386435a86c304b6095c0a58f0d031e3c2401e83ff090602849f6418fa7ba26ba0a5cf150a2e3c0404882fb001a386425586eb0e1202845948b6109063c240a58efd058a061e1548b1282975edc0068e1900c2002402d86af28d601cc12283291e0a0a9c59e83e3078e4a32050c00d1c32002413a82791dfa3c140398f0904d23c42039c33928d50196036800f2f6e) (q (ReplayFast.packedGroup 6 0x49c9268198901b1da4368480b8ae6191c85893df0b751ffe32382ce8d071a0c69881eb15d91ff6396976a8ff31dacbdc47f78c96522a3fac1990c1d1e9e2b387a689731a3425c4637a72218da20bc41711c51fce1cd8e948987130cbb947d5a7561f523f7c76f2f211f9e1c0896a8e5f1c2c39740b18d3202c23f0c50926d103ae09d80ea8fbf1c7493747dd8cce3eea218c621086113e638a84f88fb70c5cb7847cf8e16588a3e4c7172d191f0e30a941a83eb06fc0fa47c1836a08723dfc70b2e651ede0158c308b5f17242d747b580d2264a3d9c7172d0d1ec630f941886670cccb3547af8e16599a3d0c7172cdd1e7e84f962e8f3b1c4ca93406380c6240a27ec07109f91e6e7f692de8f331e04a79479787ae56ba394c5e72b891c9e30995648607145c181472582b25a2a391c70b2b91126624c905e8dfb0e44b2546fb8bb644ea37cc71527151bb602b92748d97187433b448f9d6e3a9471792931d99019608d81bb00c901f603e91b7091212142408ede80fb01f4365848f09163b92365d1af09223b6a03ec07d23611ade7cb91988d57186c33745118cf6171c288468383da07cc55a465f8c8e185487c950528350f2e1e5877e8cab18644f746518e2e4f0231cc3830786152a31bd04f050118d63b595a50c0648ba319c67b0d061e5a318c1f707f5182e3bb8c9e8c0b1ccc88c45b78c924eb2288c511246d09fe126827e8b4f096411345a5863e23622a5c32124d904960a68119024a42a229fd597065e0f64a0f453d8c3e496a29dc56524e217cc09696448a7305142e48fa68a5b187cbaf452b8cf658ca1a7c5d5069d148e2a4855d2d9e1d2c3c645218cf6109428895088a331874a9e4513a7b65c6a288d4e91105143e33d86b88a1710942b18131120101f603e91bc8a0b15b4abd933a8a073d1476844bb81ca19249c744b98e764fac3848711229112de8f387831f760b3225ad73f0ed9129e34686910549127611f9604893317a42ea85e11aa1119e8a3913b1aaa174c6d9430d861a4e1c78f44618212081a22fc5bd023257d222ec24d08ab05141af440f832a560a1e4c40107910dde1bb837905e65c6a1e4c3c9175225b45818bdb0db22f94126840f17ba4d842e48145205e399c81e8275222e4132207c6df17c61b645f28ba907922c0c126896d17b6103c00d802d00620bb4226845508b70d9413182f30f1111569b88bd9084a3abc8b0816325aa40da207c6d90efe0cec4af895d04c2103c09981370066047c9dd95f4881f0f243bf833b0dbe2ea458186d917ca093416f8be307362f145ed8a7f03d61154207820288ab432486285db084a2f840a58bd8881f4e6496c92bb290e19042ba9634881b1eac1b94401872e4e921e4c3c9211e2f121e4c4010efe0ceca32813914fe04ec09687130e2a1c2c36c83c917ba4d84206962118c110365d4814516062f941268bd917ce2f7c20284b1176a581caa8826320711006a2a8400880b06140f583c324f6503c1d4440197c21dfc1cd879517890ffe2c6878287d32f143ca8be087cf12c44d186ee87cb1cb438043e387aa03221e4c77f07360f245e243cf8f222f821e6c3570f150f2e2b5942f0b260164225840d080e16f47e7897087931e541b78be0877f0c9cafe42338e1a08ca1d1c32111b10e862e1950886e719ec3ba876486e30424adb43658d8e5bb21b1c64306c31d043c3435787ee0fd4a50878886a701bc79a434d9dbe137476e42e59276417216dc2db05ca2db2186c09d270e408c157903e86130e341c38c3485eb4eec23942ed803600b409e42eb85e60f7a173c0d703fd0b96a5d82db083e2d72171c13702663fe216fc05926b10b6e84994ba85af03f405f42d58a06185c26b84fa85a31cb488c42cfa65e1e2a147d1eb0952146c2674277893a4d12134c05700a60732049c0931245099606b83de840b034c102425b884a50f208fc11f2961095e64f88bb2c65095637894eb074d094e38b90a484a3507411f803a849f0144a904247a1d6137c7a9421d8236066a0fac0fd03c7014405d41df849a3d8a0edd3bb08ed075ea01877c83ab08fc030c78100c251041a341b78af615e48ef418f80620a7415182f11fc906362639382830f061c0c68e8104d643020c6c27504ce39f20c3d0bb1cf609bc85b41798e2e252a0bbc02d003209120b8c9db0d3905b6388829705950596b9e878282971c548e940c7826e031a091c72d0f1104863989366822359841a340eb8ed657c2068c4411edd033eb7d9400819b1e4c69240c9864e50041ca96cb07ea0dd402b94c0818f08f4a1b40a191ea02842f085e71b6503162f09756814323d40508de68187152c8fb40a191ea176c6dd4091865e5a5a003d6c7000e02447cd816f1cb502460b181591c7902263b5837680ff0c5c1fa407da36e12347734073ae3e3fda030c435088a1644b2b4047886e420201dc71b0d6500d62e395088023106c794400f803204ccaf3400d8e220a5c383400b827655eca1b4009847a04ec1a3400782da05940bc8170800b17b498640038c2e140a000c07f000600040848efb001a032470c400183ea003470c8f0300023c2c2db8f111e26001443980071e1e142c248865106a5001e001800d1c32042c06740059e22003470c800709220014787400783ea000478585b71e263c440068e191e06001c77f800301ce) (ReplayFast.packedGroup 6 0x3a7c74b8e6d0b460c1417f808f03b20454371839d06964ab428a85091d4e19ac751416f9372037c0358069207605bc7ed8be51863099c837416f82de058c1358f9297cb01ac034906c948f008c2bf80150cca035442389d183fe1b847e88244908f1ac40358069148e0cfc42389d0948f243c4dc806d00d601a44f9c1872e3a05d40af8a4704ce3952487c6650afe1d5c370943116521874b0946658afe26e413980d500de01b40348919040e07cc33285e70bb627445f281870ea61d5c37184a9273a2882332c273123207cc06a8207137201ac034890e8aff26e4358837f0152035403580690afe081c7c78665121f3a3c73b905717ca09ac85e457f8d620dfc054827301be0354010801513e615fc3ab8fd11fb6243c33b81eb0c3a186cb9e80bb027a2744719457f93e603542bf8c3113e63f444dc86b106fe02a4139806d00d2243c0f58187067e2742618c069186227cc358837f015209cc06a8fd103fe243c0f58e8e986326e43588c311c62055471e8e19067e3f7a71ec9b90d6201b44de826f22060cfc7e94e3180da01acb90904c986327cc4dc80d5186209bc845857f8e2e15fa618c16302de1ac40358e19067e3e624f9c9b90d620dfc13980df01aa01ac034831d2b820c04b8e89f31d0240540b190d293e730c44f94e19937201b470c8163223e09ac8a74e1980da01ac812826b206527ce4dc82730d620dfcae0830101aa037c18e80a900d601a400a8023048a27cc1178c9f9d2e40940b1911e98630354b5881fe97cb0cfc3584b6d8a12116250ac06f00da01a475c85151d61274e978835e93831dac2cc49b9937227044a949d180d601a47c889cd9ca2056471a49c18dc61ac41bf8934937b01b4034827504ce3ada36ac6e12c251ac613987930d621dfc13986d5137922ee441867b29d11ac64e689d113821dfc06a806f00d601a410381ff0c3e274c09681b51372288450a8a2f117631fca478341147a4e6c114856509521e0c20d86b10b0e577c52a4a158efe27444dc8a2113a604b450a81450daa265250ac5c903ca05f4b2a87d293af17842ea8a1493a701ac034800693a303540358069139a07fc09c8006939b01ac0348072939304e4b9a89c38ed60d0a4e0c2730efe5af436a82730f261dfc13989bd932a0e044a949b98f2609ca2bfd33103fd09ce4dc82730db62742139c57f04e6270c06f9213274a25e61ef87888aff26e4370827313ae005401182450e2e15fc3c889190aae1d622bfc015004626e437082450e2e275c3ab87830afe26f40a589c88aff275c2bf89c10c3627222bfc9b90dc213642bf961292631094288427384e62f944bc42738e5a274c33f871f1372270c00a802312620934b1986e10e9a1d1413988b5139a518412249b993ae26e45b68be593861b525b6c979071224c24ebcbe51372275c4988387211a25e24e1c37f13722f944e4837f13721b6c4e880690aae1b844e6867b16da275c3b7806f0952106c34d88ad11da1df42ea85e11386404c4e04be58dc6275a340c641291d18ce3408632976309d475b4b6d8dc626e2594c61b286123ae0ca8b29285623ac7164b298ed6248c14d83bc95db0164ad84a5980b64f3a178c7010e0e0bc4b8a4a4f85de1fe2522c6230b3528ce09889d4943f061460a824d0962425a50bc7f70b79283633696cf0f11281e1ec812293b74c0460185c717f506a6704828919b106960d281a9034e3f120d2c001034a3d4a4d8c819056126be0e3828103410016002904c935b177469185c51a2d180630085252d0100168c39183231e46248c690ad09b600124ccc8b30d79264e2de8f570ed60e3a4c7c5a90d9903de258955e81df03bc07b8f54931b12c47db496b8c36166a4aed1c90b310e3eafc9646870b0e3c1c28d2307122d1a1c2c38507022e221c7cb2118f20e3c61d4951acba1e224a7c5671a19252e3b689238af615e4019491d923a323c593838f187d247648e8b9f070234e248ec389070a2d3248bc917123a2a3c1c48ab6923b0e041c78a9c922f299453c838514d10b9649d82e51e4e138483349038b8e17645c149018efe1b64acd942f0ad60e5c9d0845e8c77184c31d881a91ff50c42ab959c91ef1e2c5d8867091eb13d49f848eb899a56f2471c55d0eb123861b38788903b083c16c828c83a7207473581d31c9d1f860b190c88f770a5c97347278e4e19ca1d8c7e10f764f32093c3b1024d237e8878f5f0556447246ec4db0ddd20ee41d920091b701a4025974a91ab00047ec82ab1fbd234658687911629233e46785c90bc231e2467cc650baa31ba466c78929421e2a465c1c7039e18640d048c78b3a570c2e78d7a91771dac03785bc91430fd4a0b83fa86af25641ea839506ad05c6180822f02e1227e212951f2a8d2276ae18d690bca379a44dc56710f706141f34879ae82193243bc0d903fd21d631e878a90e70f74b6c486b85ea1b4232dc18524f6196caf4486783da176c9344865830a204a431c81310c353643f348578f2a337a42ac7951ad51fde20387f708e9214e3708cf28f4b1e4c64d40ab81564ad43d2409d813a1402428c0172e2d213e33f963290970f0c41148479f2205ac41fc15f1c6120f63b48767029204aa41dd6771ead208e0c2856524c60ea2410d1eb2d0216f2044c08905e6442240fc56b28a5206e7a781ff0ce1204e1e183a8901f))) (q (ReplayFast.packedGroup 6 0x36042b285dd1afe12c44528d7d0e6625dc88c894d0c5231442f8889311d21dcc68048a58aca360433f876f114a1c7c88c894d18a20e8c92b48a589624354377862911822564464832118a1177639682d10dca1a344bb87bf24fe5b8c8f583d70baf00c4aae43a5874a35cc3c98cf0874b5b0c4a9896f0aca109446f8cfb19f254d42eb85dd114a25ca07bc67d0962159421280f72a12241c44183a5298d237e21288df0f26361a4b9c4b1125d254e4a9896f9aba1e4c67649538e5a254c34687bf24fe25968f5881d06d9254eb6184250e5a254c67d8cf70a2233bc3c892bb19e5254e212872d0f2a1e4c6bd8d8525764244457888509323d424a6cd8124b2171c6ba92bb1ac5178e6578ca7195632d421285e3126b243c65945e3994e159439685e31ea221f492f8791195a4aec6548511196225dc76987be92571e4c64b4925903a1db2318c0152da60c3c3184919919218a419089591891237e25888de86af00541ab490f8962109446fc9492bfe24ba452c71f25752276a738bd8908f00b4b1345e3994e178c2e392bb195106c605281b0903b5a04300938e8fb347ac1b647d19ad61e446b947cb9b021ef63c88d748f731e4465646e7aa8e0c8481346dd8eea19ec99946d58f262a9a366cd5d143a3602358c6130d0318f440d46718c2a168a332c015264d168e00a863d049223dc2bfc63d0f0d14e630b93248a5b5254a8445098e7e1e22250c6932dc510de463889c878b18f433843b18e161d621bdc6470b750d6e39d8786869b33ac145c71523ed083631e8cf2814f00fc156820d014e1ef414543058b520ec217fc015026e599213dd669029909d61a68e2884e708fc166424b8e32474a0ecc563074506264e0834681c304e4a08876b2e69037e0a282e481ab04e4a08876b0b2902a69c6828080df0c8412583c506b501b6139834680d71784098889e80d304f41a3405f9cce0d5476c402582623e52011d3fb0382410200ac015004a017c1c5802280bf0dfc3bf4023804a008c00a4025802a0dfc02f802506f61dfc4ca4025802a0dfc02f837b072624aa011c38712a500560c480e10152005413a89e700d60bfc4bd834f01520bfc4bd89e7126a17540a2805f00da01ac034903d1cce093471889f700430fb493f401584ea062407087911232005459489d70041005636d818901c21e4448c855704ea017c06f80d500de01a40fd86e1002a12a420d89d70c361aac21b863d27c6008c5158a29144a28143c190910e2e1c2c4538965249e28b445e94f71349008e0c485d501c100560c480e10f22008c48c855700de01a425486e112320054012844f03b2474a011c05f031203843c8891903f61b6c2ab827501be03540378069002a008c30d86ab0dc212a4314863d083610dc05d827b0f061c5c385875312ca091414f8f6084f7005402f818901c21e4448c81fb01aa02ec3b8877d11ce22a4448827b141628d43c195010e16294213dc05f21221a8c4a68229045e1f244b74021965201ac0348021002a39dca18861f027909d60c480e10f221a0448c4189a11e017a0b7c32924c103864fe86e114aa05bc52d867b13fa062448c80e103b2288402f806f00d2254c13a84a90836424445388b11166202417f8995049a58cc38f875928120bec4b9822f04f50bfea25805e84eb254c02f806d0a9a12843a58a11223210944ca824d0bb645820ecc7150ea21b52070c9fd03b21b843a88189202605bc52d8a2f0eea295433d8783145e246402f80e10c461854492864d147a56944ac862b0ace26cc4c4899483b327f40c48919202628bc037806909521b8421b81d904ea1e0c06a80210c46164447a8615124a066c2e78e3284eb03543c18623040107664a98a5501be035400a80230e2e1c2c3a98973017a091414f822f1ec2197446f418983121a04517418b8b9248da0c4c16f13fa017c0c486290c7a28f40ec818b0c3e07ec02f8a2100d601a42d78073072a26520c5c05f2896062a0ecca5b03b2186c02f81fb2861076602f81d928962652139c76b2151076606f80d527c6249431e8a3d0ace18a43ba855700be01bc03484a9083610e452a867b2eba262418f922f136506264fe805f12b226542ab8188831724944ca8a210b9201ac0108015028a04c409e8fa68313017c296892500d6008400a86ab144204f4098853882df1b6c4fe41478c264e32047c6152875017e35880d500d601a400a80230afe199402f808f067e274473b4115ac763f7a047c05f13721ac406f8069011e3a944de81151d99023e04789b90d62037c1378e19022b4414487408f80be26e406f806d20ae440c7ed89bd229d017e4dc80df108e291c7ed805f1c3209bc13a8e9280bf037c42389b9148e3f6c036806b00d2017c72c8e5504ce394a02fc0df108e26e4523816f1fb603540ff81bf036a068c332827300de01b4034805f022a3aac7588e6f1c423a4c18282ff011e076498f87b9114a142450a866b1e71045606f88471372291c0b78fdb01aa07fc0df81b5034615fc358806f00d22f941338ec91ce6168c08a834b049a0d541ce8ec50dba3ff45154115822a0764034806f1d9226e4358837f0152051c0c486cd0f961f441cf8ea125521f6442c818b237e17ac76794af284e1b9c70f881d1d792f9606f88471372291c0b78fdb0d6203540ff81b50cca15fc139806f00d2) (q (ReplayFast.packedGroup 6 0x178c2e888c128ca23a24e8c79516b527063ca8ac091d31b6442a8565041623a467b8c3516822a9c4dec67b06421ddc12689892bfe4c12474c8e913631e546bb48e98aca19ec4d8818511d226e6190877713674ccc40949b194d62a44190877725e21f9a4b2c18510c5215642a8cf0923330d4474c795189d230664b87d18f2a32b22e8c0130ba235740a588de8ba3005446080130e2a17443e8923d2eb224642ec8a0111d1246600a87d1247a5d6438a89f111d328342aa831b11d21d623e8c0150c3a12cc42184988ba3178c3e8894d0bc6004c46085d1123226c44b28ac893630f8c3de897b030a15944ca83210ee61e445f089b11af219f4144845910620eb24d8c1850aca04c4938887d105a1e8c1d6867905061f3a4d2c7690656048c91f87ce932b1e44627494da6e2004a495cd770c0a313a48cccb502961ee2318c7850eb1174646080130ba2357449588de8ba3004c46085d1209e25343188d73125622da2e8c0150456174491e9759141a155448c46318c622b240a5896590ce35ea318c63112c923ee00a822b062e1c5439687590aaa150cb6781228c6324ac2b2822b06ae18c44bd8791189e35e419087730cfa23ec4e3497b8f222b024b2cd8102961ef24a9c67f11f5253600988c1196a1ee4495c55112335024474c7330dc923062f186d4916f1e446b547b1854a5cac17787888dab1b5467d87951af51b563c9879119e518c69fd87150e5a18c43ac84eb0d771efc3724631802a0c64372897724fe1efc9ee85252901178e0a580128bbb007490545698e2a1cb47f292bb0ad2190c23986e50baf1a34b6245d18c3a15449df849888a31b5456443a5925632d21ccd4290751095646094e28417145467a4013802a082c12a83a5002635346a289dd194a35046a484510732311a228c565116e177433e84510eee175c38f87890782178a009c20b04aa0e94aa885d11aa6329c6ab8d5b0cfa18c44ac91190db218a438f8d5921aa1d6c0094631802a12c45aa89e5189218c42b085671aa25d6450680d7070e28e43d8824d0736454a318c4b108a21ec22e8c015041609541d29551088e174435d863113da23a41ccc39907aa0f32474c0150d7618c46b8867d16b227b42128c4d0db235bc452824d212215842b188a728a2357c459915d2eb22834b1980d70dd65ee489e4631884a243c318927718a918c62b288a511d117466b68caf1afe159425885d10c5254bc33f845121aa448462845d192ee25646be8c5108a319fc48c43a58e5a1c2c49681230f0e0f5c25083e708a250242dc86270a3e0e6c318425584160e946a28d411a9215942e88d4d0cfa519412a4935a9ce08bc18088c1936222c212acceb194a311c12a88b78db2352a12ac3c3064209543bb89190dd64cd212ac3210eee1d9412a8795106e0a246a3881317b23f440c28ab88ba333ac4ee872d0e16048c3c384a105de0f9c2dc87951a8d16e600a96d527fe528a1f3c2ef044a2074b8843a584160e946a98d570ba2356c3d88ca719da0f9c2b38d510eb6158425889350cfa1e1c38f8f77118222dcaa185b8926b190446243e787ce1ec636c8d5887cf005433e84b113ca2d541f386290be21e5444988951aaa22ac46196d529ce538c37a8bdb04520a0c38b92f9058d0f9e00a867d13ca1e1c38f83e7030a1e5455d87b11aa92466190877711924ebc4609584918b1e546aa43a584160e942e886bb118a246436c8d6e9233174435d88c51232158c6af946519e20b3c320885492331094452946518992316212890f118a23a636c8d82918b1594452946518a91aee49a8caa8ba31cb4091878709420bbca3283de874b1b6400a8caf19ea35b42b289f51afa0e946bf84b10cfe17443c487870c5217c43ca88951aea230c95d96d50dea358c144877517c64ebc38b92f90642238cbb38c508ba300544fa871f21aa0f9c314818515861e543d88d74874b35f467a8d6d0e5a0e943ba8d63257614563ca8d74874b1cb43c3862902461594a3283a489434e0c25087ce874b0f046578c5107be0c8417783a50cf21f3a105c20b1a8a353c6528d411a92159428a8ceb0bba1744399897724fe109c88c862907823534623867d0ee64ebc2f1c67d119220c42f185d68ba317742b28d491a9e352c33d876f0ba2353446485d710621c7c3c387890c520f049d785e38dd60e9a2eec9dd06420d5c62345d791921e8c46088a72c72538c141828904521f6c5ec45d19a9e352c3b78d490cf6159438582d1188e15a4314898915724cc43c88d468ad31cb43c345158f26353a213d27f0e661a344b287be874b23249d7883109560e9c14193828417178c1d285dd0dca1ccc4bb927f22320f5c10584271ae2354c6b99599189a19f419087730f225d746b585631ed6357a213c9770c521ccc88c84271ab6357462484b10cfa0c843b993af0ace35447b588de884f109c474445986421dcc4644427802a49fc1eb873312ee243c4fc87911af23dac9ff85d12812582c5f3822f16c1082e385868d0f7e5d048f585d7099d004e00a8d5b0cfa12c44ef89e513c60f8438f873712e63ddc269841d084e230446288ab116e21c4a2f86b90d76082c48c85670ad2004c5068859063611645b6851509ca53fc0c28abb252620543c2918a9233246486a48e9921e361a46fc7911aa9229633d83210eee5d722eecd6d1aae) (ReplayFast.packedGroup 6 0x548ef40e5802a03921c6c015239900ce00a803283f300548e4418b8e5a0a5c46b417d8e3e0f043c440f58e5a503414b876927060ef407a878682d317fc9c140b1802607e40be8cf501624aec1d2814b0c761cb44218cea816305f4677856319ea07e4009961901622a9c0988585110622b40c5861d23e61b645e2816919ed062e0be801319ea07e4b0c80b1154e04c467785630b0a220c4568ceb084a424436c8cf682fb00540be801303f219a4b6a960706524eac0a580e5088e15740c5864125763daca8790a10f3219d431d871f0e5a153c9fa8103071a14845a98d4b188e353433d9633116a22a4a30889c8a43109413a853f0262148229fcd6f121e360a290c4250cf6424444f88af02c62214172858725aa1584926438d95721f2c55f418b82961b640c58d65157a350c33d813103d6109434d88af0fd622140d68587030615842b296ef1abd062e36c814b071a1484314863d03160e5c29f418b831646cc623418b884a46cc0c588bb18a514862b183290f0e543c38f872d0a422d4c6a58c471a9a172433d8e650faf22d4b194521884a04c40f5818b1106221c45688c30fda06b40c183bd050658e48488d82871b2ae456a8521158905f600981f90cd22b0c0a58b5d1a920e3409881eb02fa358c32092bb1ed6543c31d871f0e5a35f46288d6d1afe19fc25886efac661bbc45f88b482fb172484488870fae05f409f8145114a3142334d6070c3e4d0c9d5809c83f3004c3348cf519f607e4553814b19d610942f081310b12220c45688df19de3dac8488cf691bf144467b897724fe18a41ec91b318690ade180867d056d235e25087868163187c7e8938d01611ac61ec93988cd358a4009814b088e07e43c98d4f0d9a2b2409881eb0cd24aec38f872d0d62361c6b984b10aca3ddc95e85868cd304c46b484990a1643947f58be918864fec8308669028a543c62b41f9802a4eac30f8fd1271a02c424c81f929a5229619483d92899210e67c890f19e11f2e4878ac68b471a4cafc44bb9af2243c6b54417802a031c9d583290e220a5ca1588eb032219944928706874b1904a878942856b185c858409d802a509201ad50509a2170401792d4802700d4847809d19da004c15a861311890ad604e8ced0026168c462409d8976004c2db809d0c2e0ad42b986470ffa5dac3c5897713be184420b950509a212d42e0802f29490ad6009809d0c2e111c30988d7074a12ec01a86d9056a210c4958013074a00d425d88d7013a184c30b84470db20ad44f38842856b005430b86130f0216dc396892d02461e1c2fc85fd0bf622949c187012e22520433c92f90eb248a4080892b0b861e546758aa7084a3cec44f409d8976004c40588d7074a004c01a88df0b46210c3e586d91256170c2b187150f2a33e45a08cf70cfa54d420d87df178a0a2411794e7114e22c445e88190dea0ad4255809c93ef360c9fd94e717cd1f2e00983a5006a235c46f85a30f96210a4f3c5c30ac61e544228cea908733cc6bc89e70db235dc5ad89351085279e36c88a493bf06642bd880e92af18f4b77960f0c19237e46b83a5002600d40a3818d0db2229446f892b8f2a33ba46fd3fb07d21e546758b4119ee0e84a4a94e6914b358424a8d770ac62294a328c4e91af004c67a83eb0a2912ee00980350976423c67689df11891f462b184c78b86554a25dc035211e00d400983a513be082c263937113be12ec30c87cb0ae6191cbb58ec30f1625dc16788fd26ae255a3e5c79519d633bc67c92451209131e3aa8012897718649fd8cf317c21d546bc8b5b126a1b646bb4035806a1c549378012831b005438a872d125a06344fe822505264be493584ba844b1c5439684c7031a0894291c2ef024500d600980351aba25bc46f801513ca18f429140358026235c4fb80350ae6191c4bb880f0c22541487c40358fa227dc4f383a5247a1f2c01a8d4f1ad224146c340358f22351c24a8d611af214442b180350ee219f4495887d06421e8a3e8c01513ce004c31e82490a47184c29187d093ef235c4f3844700261cb4385892d0ffa27f44fb923d0f96285450e8a250f22353c3668be914422b22512cd47092a2b045f08a21814a3e1250ed0fd017e03fc3ac4a15802a1ff4496870b0e5a5024914855f0202048ca9887c9254e1b94508d7330d1a281690686d093ef0054496863d0c264b3c3e8855d2d9d235e4f380130c32235c323897712b231dc96a895691af004c4f387550a920e9491e8a0514220f8c50a8d691b0e27dc62b85630cfa2214190877911ad28563c884951ac235e462795ad0ac619f419089069423004c505c61927f528162a487ca8eab18649c64549802a186431e824912c21e0c3aa855d0a925b3c96349e793ce1b524fec01501c6036425d49f79a9e35a41d08d7a93cf0fac00949e3802a55c24efc015049218f4ab849d7978a1e4c5f449b986d205424a6d3cb0c192116aa98cf890871f7c5f047d18c7a19ba2f1d5551b79174630b9362874b0e948478013192e1f441f5c6130b450e960098cb5074a1ee431e9140874b004c65783a5196a32943dc8015194e109465a899f0c7a184c4bb8cb10a22210c65440138ba2423c2e880130bc6329c6ab8ced118a2d549b88abb0db2356430e93fb17b607ac1c6830129ce24d44588d5b108a048c1e083ea91d319ec4dc45e3929a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e220eeccf919e233ac2588cef136e26ec61a95d102fe33dc4bb8151073a57ec828417f8ace12c433e87710baa1df447388ef115221b444888bf11b21ea4a71909109ca4744a8086f51eee0c8c1928231083a05fc28681dd050a4a6a0ebd6c303ae004c22881a30756051c2b696ef0c7a277a1d5c01308a232d4560836f1ad22fa46b985670ad2361c4d1814b1a9d075eb6184510346004c1b7864f13ae075c1c88cef192e15a41d5856d041a5bbc4efc97713bd0eae67c8cf1030a159c4d1814b19d5075e009836f2d86275c327879319de325c2ea87710756051c1068cf90f8619f414484ab03ae1bd21d5c01306de1144b61879319de1dc42ea8c9713ae33c40c285670ad233e41448dbd105e41241e083aa9347268ca7b4d53a53a1d92228c4510da921ae3118139271a4fec3c182810e2a21aa6a8c139013a42a22b4c72d0e16051c2b481230f0e0f9e1f384a088a311440098d4d829625a26a5c30d02c6387a6a2c1852c6127d64fa835718a13506488835715212b060c18185158235ca680c99f07160d5c6124ced914e22f4b1c4ca7a21a50ca624c01318920dbc30d8caf13ea358c6288d6d118a0c841e18567030a18a49324c498c3615b4a1f96ef0c7a4f425f2c18523a12db61c98b4095db358462781eb24a12b062b696ee957756a41ef4a458e761e3a506d7b90591279632580e4931f5b6407248cd87e2233226dc98f02c6057c7458e8709b63a324c7c98f02b63b8477784db1dd9263e87292c321d9228e172827502c2263c45184dd09b63dea451d19309c23df213ac2751146136c2708e2a931f3dfc8ce84df232925be1ea8ebb14510d863258360839b06840e6486b8c4650fc2ca859b0ae215bc0d0886a83c35ae4b9a94bd01ae03640f047d58e7a1f524b4c6230272035452290a900b625a24aecd730baa357a47bc6232c7e50bc2b588e38fee117a462c8f70f0d0e0e6568c4f1ac20e0c1e1881329b2152a435caed0895211639d91da813b04e404e480984f60df2377c7670ed621aa0f0c62327861bbc33496b50391044e0f08113131d1f564d3866901ca04049f446ef8c46165204ec76b2c21004e009809d0faa1bba19bc3372d9a19b237dc2ed068d0cde18d83368ddf004c2c3809c8cab066c10e8177286d161e1e9852da4fe1b9225dd759141912561e995c72b3e19b43c443378a4219b4af142b783fa19da07ad3db03360cdcad340b18c7a569204ec0b119da231407a80130162355cb6a86d91ab219ec5aa960719da27940a5946501ca3504624855d013a2aec24a81711ab62f6c15b93fb0962184c6a9409d8c3e027205fc0ff017d12566a08ced028e062c36c8bdb1ab22d541f4c67b02e302940b842b7adaa279438b88430db2238c6ac871f0ddd03d64b780b1856e33d40588cf312ba176c009960716820fa4553813101ea4d8c36c861719ee33c49388883115a517c1149213072e30d41318203049a07b486440f5856e004c0588cf519e6176c5a083e9154e04c467580f5178a08bc24a85ab19f11256675842517ca33bc296894481eb0adc6758013016233d44ae8b4107d22db467780f50ac621121f4c63707d212ec7ac43e999d61094678890f1ea233e4441818b115a25145e242b792ba004c0588495056e1b64b0393ab28ca19549b186fb0c2e5d640728ac10f2a0fa46bb8b5b189e08bca7383012c1912564ae82b70db202c43ca8d75092a35dc5ad8ca70cf6229c4578825116622143bf837f28ca313c37d824d2c661c7c3c4976b078235ac1ac856502b2161a32ac5db1ae9105eb03872d125a105a25dc70b0ca90ade009895d2c0e02c49d582b726c61b6430b84bb2eb2039456083e90f2a35d45ad8d77045e0c04a7388b1101251948e18c4e9583155438a93ab0652210c0598759059a1eec2a7823d26b213ea25dc2b712ba004c9b1861727561c5436c80b10652581cad583c107b214543ca8b5b1aee35ac6b08c4f0aca12ec6bc872d082f03d43c384170c9912ee1c0824d1cca209c0a28358882f0364a9d8a34856f257400980b10f2a35d45ad8d47092a340420b8b6d17ca2b041f48d79014a08bc15b44179a8e2d6c8c284bb1ad6105cb1283e89a0312546b09237110622b436c8ca7892a42446bb4be58ffa189c9c64b6daeb24eac194871727f6210c36c86270c8e1ff42b9976b0f16543c3b6924711fa5dd41d982c7046e1a5c9dd954e897712ec6a3495d81621b5200ac01512b9264e00a899296bb0054b69494b802a252a491c015124523de00a88f6871f00541c746ed802a1bb2466c0151199228600a88a0879b00541e641d5802a0752088c015022106de00a81b684a30054128411f802a047a4d3c015134d296e00a8ff894ab0054a6f42e3802a0b8a030c01500c1294600a924a824300540904a0d802a2832523c01528d528f600a96ac946b005498b4a2f802a507202ec01500b928b600a93728fab00543ea4a2b802a572a187c015061d28a600a96ce944b0054a0b466d802a19b2510c01522d9072e00a81ca942b0054b0043bf802a0efa4fec0152cc1279e00a9658897f005425f492b802a40aa475c0152cad205600a881491bf0054a9848d7802a56f2452c0151ff51ede00a87b6913b0054a464843802a4be23e5c01527e919a600a94148c7700549ff45ff802a4c3a29fc0152621148600a9248874b) (ReplayFast.packedGroup 6 0x581c00986d904c64fec310818b2aa2186c3288151041a0c246788cf7168230d467c95d119d6093425890388613080c142c7951aee2d6c6b08c4f049a05144a3420d850a2afa0f0c0f528ca11440f080f500260c2c2b687ff0a0a054436c9451041a33dc5a08c352ba22f14126822f2041083600980f506161ffc36c81e108a211642828461041a06344e8879517c235dc49a8d78841b1164009830b09461ffc0a885b70c2a15b41c18203041a203c4e8860f2dce0c248a2876d06760f3a251c2cf0e5a1c2c09183df01ae0ba4b2f87588707185409c95b303060e0a230c151192e32b46128b2f176a32a4117830103e60514807846120490c2e22c84a301ea004cbac830b0c422402185c01308a2116446080f524e60c2a251c2cf157656aa22cc0f528ca11621f3c72d0e160f9c09144598026246c009861b12d21e0c9a1897f0cee0b9c1ef41719522314c58d8c4720e605c2228ccf50a2a03d43bf8397002633d46248d4d15850d664bb8abb24fd078600980f503c2094c1ac43cf8f2a2bb21c1c79507050eae32682ce86b305fc32893fb0c422304a32830b8db20b7442a9551041a06141d5830b0ad65144101891929aa218c1268ceb19f233cc25881ed218d0c2e0c2830b06b224621d5c9b119ed0d660c28863137a159c677430b96822c6c5ab8b5f0ace23a216ec72d02461e1c1ef82ef094108364e08aa683d31e1c3a586aa83c333d428a801302ff186c9fd40f581ea161c0bf41d7863649aa0bfc013123605fa0d7c62b0ace26220bfc17f03c22fa40f48ac91a9e02940eb8d7b196a360407a801307c60d6462b81ed1ae6061444681af1ad21fa429688c329ee361a0f4c1d710d6004a0f0c17f03ae35ec65a8d81140203d400982530e2e0c5c32881e91ae6246c5648c571a9e0c841068d850cf6078497081231b0e12c416e8d69097615ac06b80fd14190b761908eca83c332d46b98ac9064208346c2818507820ea40ce8831106620d445588c3112e0782106c427041907865008d7325a635a425d80e71a9e0c5c38b82a713f627fc1f0867b03c2361cb3884b11eee1bd485585f505ba1c84316830a83c30c5c38b872d28121e1c25184b683af05fc65a8d8101ea004c30d81e927f6315c5f4832103c22b24560836f1ad2186c0a5938d1a9e361c1448391075a35cc419863d1186075a142cab9158a2a445638abd14d6068e2588145049a40e20bfc0f50b0e05fc14284e50346004c48d88b706b315b430a943f2b0204d43fa428581ea07a4142420da7f60c5c38b820c850b03d405182850bd605fc009886b06b20f3c4ca8451030a143400980f512360eac142817f08a211640c2886b0bd6139cbac84bb0ad6134c06b97b9033a1e446a3907b1af1152614490a288b3061419087730ace1162286c72d0e1641a450e852d0a1a139a296c72d0ad6048c3c39711094114362ce88c70f22351c0a280a51e5651bc7a1445188a2004a1acc0f5050a17ac0bf80130e2e0c5c9fd9069132a0c8427283590dca0836399897724fe0834a0483d70ac21f7450644e78f223582272c01302fe1146435897a86b3109c37242858f7205fe1d581e102fe004c07a861b27f60dbc1f1814b271a0a141ac84e5064214342738d5f1a8611446b344e78642186c9fd83e3271a0d641b7970f0a5a0a24273832112ba0e2c2a48d6f24fe0f0493694d9074d15263be88e71152539c5ac452d86de186c9fd83e32e1e4e346b885d5071618f44bb877d11ce22a44fb8b608a1b2b1c55f828909cf15b431e96ef0f86060c25583ad29d64ff2272c61b1a82311c62a8c4d08a30a242b6863d2dde1f0c0c184ab09ce4ff21acc36f2e1e2f7c5ee8be7175217541c5856d0c7a5bbc3e1818309561df4473882f117e0ea4a8a8f76850b4fec1f1970f050a0d642288abd1a86359c0c294f7134612c42b084e688a30c842b38451030a116610684590cfa0a246a944599b0617541c5867b21e9114655c8451158d1076144935086b335046258c4718aa0a1e0c2856713450a1653f8bdd17b22f9c5d481850ace474433e8459112505fe0f080f5075605fc54f41e987aa14b20bfc0130c364fec5da836f19521dc44cd899d07c6052c9c68d01184a329465985d5028a029433e817f195615b431e96ef12ee1f0c0c18cb10956139c9fe8f770efa0a1c142871f11ce23943c688a90fca21b441288890782539c34d81af09ca0d64936841d03d22974b9285ac82ff05142ea8771133626742b384b102fe32c44bb86292b2617c20f0c01303c203d2228d1cf29ed0eae07a87bd195e27d419080130c360dbc0a5938d27f6358c6a48d7f17c60a240f08ac3072235b42b6863d2dde25dc3e181831afa12ac33f84e70de90e462588567030a535c2fb41e18c364fec0a5854903f604e40f096a5039108c63288230864b14a417a432380b607e2118c623015108360c2897724fe18a41e0926483bb21e44bb40f581ea1b520ebc85b0f8503d6b61801306de186c22881a327f6075c0a59455271a03d467d970b03d61a046c38d4f1ad2068c6b98567096208340c1959703ba051462b420d911e17da0eec3292b06054401884d51e4e0b5c80d40f581ea0e445b640f586de186c9fd81a30296275c9c6864f0f2633ac05280f50ada0834b77800b2a1e5c0c06095d1073a3c8a07ac9d703ba0f64a87959701ea)) (q (ReplayFast.packedGroup 6 0x5ba2076c0ed139621b429b425199d62a3a01dc91f04a200ec3b48008949f33c40f594e11a59279e3b58c9e8e8709243a147b78d0a1eda0ebc71503ad25be1e9896e8fef1fdc9ae42c393ce1f1c161428b8aa20a2a06ac62301a90ed619391dc875f0ebc527425787660ed2049c77704ad01763b5805c80cf019c0494d0b864e5e5a680c217270133de3888da68d031a04b984cf585c244da0eac0e903a9094607482509457571c5154a15942a2972678cab103e62ba2675c1f3152d32fe02c936e99734d84b6b814e93cf1f1c4f34cb38bc2175465f44318ed60cec218460d8bea1344a27860c93631dac4d896ee996313dc657c059089d32b600496208e831d045ae443b8876514a008c011139132ae2b1832121e917ae52d85ea995353342b98a54994f0d4c52a44318862327a652c5670745327e195833301a227f264bc677014122761ed889c98eb05146dc494f929e342a21dc43b085a0ccc0fc90a898ab1e243258a2898a749c46ed49c18bce55324b4c23b0df50b0e09c80e12e6a090c4e040af8c4604e46a880d512d607ecb5c89690f0602bc16147438c7a0d8c3c38743134d0d3e1c5834e98a3053c9b08571215111ae2b5846b14fe117c1a14c4f805e1342626c64127320fbc33a4c4ba7b61db25eec1fd131d2b062f38ac08b9b17345ee8c688b9b17642e68c648a8b15142ac8a292db20e32624c77b188f1e4c90148f985a623e2612d0e121ba3d2c86b90d9060a405a5f0d1592c8203925efc7730ede322a0ecc67f03b12f762e38c70815b08f405682cc976b19fc578439183520e425d4d759097607dc46f4b6dab6a4bdcba44b5f814a061479f4b5baf1e34525a9ca77162602945b74aed9f563cc4712907695bf19fc258841c958f19b43c648d58262235228ad52d0a292b1610b86fa866f1e1419b4ac3879a5b5451288de93eb1dbc4fa4ac18bc231a255fc5e11a252af62b28be480d300c4017801d048a01a2093c127289e0d0a55dc43b085a27f255cccb9199e540466a4a9f8ae631dcaa74a91805e15d4afa4a7f8ed60cb4afa4a5d86820d2409b89fc94970bfc1a34a3985fe27f41a14a1d873a10a2506c1852bc928161448b0093ff0d041a181772f2927ee2f08ad68df70cac37d49f78f265d6a20ec321083927d63b8877318e92656052899493bf1e4470649d78f222baa4e8c31709291f0e3e182c6938308ec0fc49bd888a10d401949bb8bea50fa4dbc71d20d126c631e81270f15268e21a832b066526765e88d37051232724cdc7911905265609880009327068431e82ce92f715dc1d249698a7a4bb4b5c4091ae0602441be495d90ee19d24a3d7010092073a49dc79312331e445e749039cea4e8c3c341e385960b1c07f81e291ef38749a9873d8e7a133a230c3d92b2a530c230411d823a04f2477c30f2d9923a60298057039d231e5348b2d030a2d22460d4b306f922de1b4878a912f225c47e976a87bb0f74af548978c8e4f82447c1f90b2521e608d923284e71c6c139486d8d121a2c19945139206144a435c8a316a5216e33f889a90ab0ccc2cc48358b1204c456f48338f2229ca3f4ccbf0b9a33023e1d52505911ef67b08a628f730e9434483be8f6f1a2441d47a98aaa150c0724721a48e0472365c5d50bc236d2340c5e10baa36da338d2472ca1193e018801d048918eea6194b3058d18b66f48e0728ba3732307c56b0b81183652585250beb15b430a85f18fea046c3074451adfa11441bc45eb83f21db22e5c1f7039116b61ee852c8b0f15b43b645698f222ce2296c5470ab6039228ad54b1b89144e5b985cd16ed139e00d84e68a1b05dc2be44e7847a0d1c272c0510f4112de2bc857b09a2066430644a3803a1eda230c32706fa1166b81910088a30c9c1b4814d02320d0a199c13b0665105e38b80ad047a0b2a1ffc2ff039d0f3e3b386cf0b810f2eb9c8594856f0e3415b80e48793046c0cf4383af2e0bb40a48992869b19044624333826a00ca197c3d90b950c2e199967e861315d452a4285823604f2118c5510d95083611782548417416476c815b21c507a650293ea83c30c840c5c289072105c63859068824b18ac4c440f5a43e1932005c00b211e03d2009d4b90545002e00981e12c0e002c1ec832f2a1e1e2493f812302e2062c09281e90ad6569a0f4c32f07b256ac2b69573248e0534b8d837c824b0cbc1ec836f024a0df428983b8831725fc9e04171865e1c5c32883b707724294a6180dfa7ce0df2005c01303c203d406f8671046218549fd8fff0ada581c194800b0a0a28e448d876d068e080c48f83cb26c20f2452d820b02e22d0467995d1154e08bc0f6900e82e30a144e040df83c203d4009818b01be5d6436c856b11ee0ca432a94b70b4623cc22f95f5194e16f206fc18b03c203d400983291236054406f82310caa0ef4105970503d255449199583296e50dc00d933f07fe0f2406086d90ea208341848b412ba205c467541e98e16105a06fc1e101ea0544009891b27560ca40c596070c3607a431d8783271a1b643bf89690cee25fc3a995510caa482416b92332b0650dc99f83c90616037c5a095d1069a05c6117893b2059037e185817101be08bc1808c9e81bf2d5c06f8b52861731446b180df1a91062e0f080f500264fec36c862103160c2cbac856b06521db492395f5277623ca185c0f503c2) (q (ReplayFast.packedGroup 6 0x442f385e90baa214c1b786e119dd004e3c980110bd217540d6877b0016004c59496e9013a0b9c43b81ff0f96040c1b78aab1796314431e814b1a32134c67f84b1014a3c9c0b18e2a802700442f4800b0baa179c1c581ad0ef6346cbac856b26da340c32f8d2509a612c493982b5179e326c0098289073a45c215ad36d0cbe15ac1948655296d0ace212897284ff0d4c53f41ad84fe06b400885e107161dec3c98c4903b34aec7b5975902965bb41f5839d09a6076213fc17f035b00442f0877b29a21e4c00885e70bd217541c5877b1a3633cc2b5936d1a06197c36d97591a4a34bc26984b1073a2d2ca2881b081ff08fc21c803a813b188c09c809d0b29004607f96c90f26004407f838b0ee61df4473887f105e2ad40d68ca104fe345451989c71a4234a49688c7f030636241d4427f81fe06b46508321169e0e2c3b9877d11ca209413f836f2b9a0d7c1ae824d078249fc69d427f81fe4b420d6c0ff0716004415987730efa239c3f2877b073a0ca49098429246604b40c182b504fe2ad434181ac856b03fc1c58b4f00220acc3b9877d11ce1dec1ce84292426015c1949233023604f41148bd511ca20944548d37203a25143c8869d22b2106c69887610782207cae6835c85671e4c008838b0ee61df4473887f0fca03fc3bd839d156a0acc15a8d15026228cc4e385891a4234a420d8f371a6e55542118d0719f21c5c0a5864509861534341953f05a90c561b88f36856b1dec0bf951a856703fc1c587730efa239c0088ab510fe1dec1ce9213085208fc11e8d370566345409e8a33138e555408d8d211a520ad468342b381fe0e2c008877b073a1c5ca2a86830406437a008c79307161dcc07f877b073a1dec00896b12a3500460088d3685630c542ee40118efa239c45480111a2a55549b88d0680230044b2940ff8f2603fc27286bd151e2c641c98ba70f2230f43bd839d0eb630fc13f871318460a243698c410ede19fc3be88e711da205c43f88bf10ba1bc438f92bb187628cc61c82b105f61d643708531186a01ec24942b185120ac41598229014a03b461b475b845e538c45688ed0efa1dbcadd8f6b18811af63c984e501fe1dec1ce8b19072627dc9b8861f105630dc2ee8c3f1872178c3ad955289cb1e4c07f86bd151e1dec1ce871709ca30fc33e88ff28aa30e403591d3186d23fe07f975a8d7b03fc7e889f686e3268c1a0431593921f1c21a8a1481ff1e4c07f427f8e26515440340ff926603fc18a877b073a13941b8877307161df447688b904fe1af4473887f0da623fc36992bb2dda5d64125882b0c26134c0ec8131138e576c2c448ff87161dec1ce80ff062a13941b88919126623fc4b48d1f04c209348ab49338ef60e7407f831506e213943fb827e92331dcc1c5877d11da22e413f86bd0e26239c43f893328aa2d144e38a3316922d1c309834c8d7b2a9c53486bd0da62aca35ec67f049a58cc35e871f08ae4aec555480792d20ca49098429140a560a13fc38b0ef60e741018b2d04fe437c52c81ed19e6343c03d81311dae25b47f0427f87161dec1ce95230ee61df4596871311da22e440389190f2233cc03d8bd11a0602943698d2f0cfe58cc13f871f05f61d6487e92c11c4d2f4607682290da609f41268d2e965b1e445a54a598f222aba502c24305091396074823f093a3cdc9098341134613924e7c43513f91fde3899454862b03fc389838b0ef60e744e783150fee5a7c8b986d32216455c3c98bd3049a281459647f78e261dec1ce96630da6262cb02832d026e1b84042882b0fee070453f814f00e5273e1ce80e9047e127450a886f105600c44cec1c50f41247688b96ed0eb121b6190845c86e31b8407f41d9968a344c68681b1849a454a07fc7730ef60e7407f891d0efa239c41781d910da0dc40d88793156232744ce8321074e0eb41e0818510ea349a0d8c7730efa239c3f28329242610a40a59233025a060c3c98ab117a206c4682486d83b203fc3c9886c89cb581437d84e526dd2556944970522b121b638b87730ef624743be88e710fe2ac4ab094551a22271c69386b78c264fea1ddc24d218507663c987730ef603fc48e877d11ce21fc417839d0776177468886b7193a267419083a70782273c93f8d1d03b234d235bc5dd1a2221bc1948429246604b40ca92711a4d1776b29813914b227221ddc71726620dc6ab080ff8f26351c6a0877307161df447388a9117e538c4b1841b0f22352435b8d430e2a0a2c2a884f909563ddc38f875901fe0dc405c85190776177235bc77307161df447388a929c61dec1ce87911a92258c20d881f10da002c4aa828b0aa213e43fd920d0d6e11fc2418ed490db207c36d886c92ab002c6718955045e2f1a6a4cbcf045e2d2a6a3cd410ee61dec1ce838b0efa239c45494e3045258141a0921306561e84028936f0ff226dc05d47f98e2e035c18c87f9058d35063c987730ef60e741c5877d1a82239c45494e30452594c9b88d439a8608bc5e485e3178d350e5a285e3168535063bd87730efa239c45494e30452598cb02886f06561e840e293fa99c72d0c4aa8b408e431c8409e4cbb99c6178c65d4d0d99fa12c468649cfaeb2273cab093992576190499882f70e8e269a678c61f069933ae127875888cb29fc23289fc993f1e4c69048ff82a20d3a436c61b28a625ac2b788ff2746) (ReplayFast.packedGroup 6 0x450a010c06907ee0e6c25686e5001600841fc81e7088e1c543c1875909ea1cd4087896e83cf0fe44dc839b093201f4bbc8a6305e900861fb839b00421b92034c75707f20f4c03481e528021bec3ab83f92e5e0fdc4dc839b09324d0c3a587510a620dfc25682a307a21acc0f387690d120d1c13c91511ec22c0c5f38f3d0dd50f4627789911ced079e369972909324d0c3ab874b0ea250041f086b3194219e43b48689068e09e48a88f6103ce059658a8b0915fe2bf458389f5195501a60f294010df61d5c1fc972f07ee0e6c24c93430ea2027c1bf84ad07c22034194943719c6560c1e8851d00d2454408d83b302ca1ea47b0848f144a2f645f18a6b17b520361fb875707f226e41cd8499095a203428e8a63867639da406c3f707361b940f294010df61d5c1fc972f0e9620341fb839b03ca500400584ad0df60a8c3ab83f92e5e12649a183e1068e01a48a8848f0fcb0164226448f8eae3d8413c874b19421ecc0f3c07b030e350c0f3848e8f672c3c5898a6314b22c1a1fbc1e528020fec1fb834106921f9418d87530e9a2f543b5876926de262c00e908f0dca1b4401c8472895b079437d87db0e2e1f243d980fd075e0fbc9fd8d3128125caca1b9101023612b21d7c7db00fe0ebc1a047b383ca1bec3d983d325c1079607c81e48a3b4d2428e84790da601a25acc6d32939079668a8d351a820ce46a381e50f021c4c38a8069088e25a469b4b558cfa01aa535d70f0bc525a62399281243d07966a38d41067234d48478d291a2a1d646a886e512d207949a08a0e83cb351c69487591aa2350469a908f0dca1abc3538243072a0d9419c833f013e3454b4f8759293a25a43c1815103ca29ac4a5862694d707f433641e580fa12640f2824b24de487c64f864d0f960aac08a8b2f16b229ac9348b5485573bbc7668ee11cce38bc7608ee705563bca08acd5304de04526a9cfd302aa40f26a8cd471a521d646a083391a6a1b4c36294f102ee01a42be926f1a9b002c6a4c44700f9351e68a8d4107de1d443a5810b1a3d350e03d96991d9a3b0477a83031dcd350669a8c91000e015c17682450d4e047269dc7511a6134d66948d15047e08dc11e8717211e1b9469894090d7e1b1408e8d3506724d6469bc07d001534d61fa84290e8134c68f492e49a53345418d83f10ea61d3468fd1e50f193476ba1918c8e831c5c00596850e820b2468c807d0d8a502268cca272a41345668c839b1a2a5b2c24c81511ced346668a8c9102ad345619f8c9100e5344e33e889a8c2313243084d0d89d65ada271c4e31d6d341e7b088d093f3015c907876d0dda1a2412249dd93f227744cf895f12223ccc4f644e3a2c212348b444df89be2b42182c6af09c50aae155830484f34d0c275951084e309c475a84851d6109c6244849122c509b6b3d827904da09c476642799d6e09e48a74ca199423ada67fceb722ca121c8b44cf995f6375c67488231c09138e271844c99e74a1c94483f499df00bc00e813c99c70ca4a1b958300b20a1265fc12d067637e2650d1610906459264fc0d70401324665c8327128931fe239807c98db1b1403e4c49a776484417a4741888e47cc27a80fa807303743a087870a520db201bc039006e0002375cec11dea1bac7764c4188f201f261fcea91d6530f6246848320c530ee02c805b0691027e1ca93ab013d30e62f285d31bcd26ee3c3878907a626ea475c39511d650dc04f4c3792da03e41a449bba41a14a44dd864c986b25b407c8c23ad422f761a3876b0b2d2f56943974525951146a00832708a12f4e3b4841897a31da43478691179f0ccc1a14ba7a8da52743c34b47828a2e22596c145191d2c666dd814518dd2a3e5b884b11721205e40b919694b304c44b3c4232a3e259a512c4671ad22b246ae8d7b18ae07b425781312a7128160a28c8893930a24600495395ea339464788231bfd253ea2e85630ef20c844a9494d8a5211cc261864c928b0d041a1805723f124ceb168a248d9f1b3c1bc491986c6151433b83ef17b9244e1b18545079a23fe512867690eb0f04489963290bb32440a28dee90a731b45be824d1ba5205e76b848323351fe679b823f0fcb32fc1a445378d8659e228cc67b113d10fea099430847313e426b920b10ee146200ac537139610fc31087192d5e53940298015047202e406c810109ae48ea118c231268e12f23b8c5d519fd1d862ea8d188a4f184c3b0863d0afe253429384d112ae00bc0cc476187b221d225ec551097a45023adc76f0ee2347a378cd03084a343a35ec5e70bc2343a341d1850ffd02ee3fc80bb0f41154e94580b90aa619da32fc79118590f1630983c486f715cc1bd4645a8be38322eec099012a0b2a120c23f0e3a0d1c12087692bad090611f80e9068e04443b482408b4b1df4473867d0b4a3992272d1a10eae45f2249d37510865d4407244398712178a1d4c9d51bc10dc6a03878c866b5cac1d7878885cf19f445488d929c60c7cb1e42b59b46253a127c67d2eb9076621f808e83ab0754074823f007650e4b57844513f906b63ab824f0599027619a8295002708741de4011802600442f09579013a00442f3879300260dbc698409d8022175464f8013802600442f0809d0f2630e204ec0110bce1754009879318760dbc61e40138f26004c00885e10bce343c3bd920307160762009c7930026)))) (q (q (ReplayFast.packedGroup 6 0xdb40e183f880db423c372809f0042188c30c813305c60cec036800b00fa4eec771406d838a1f240e0812d0dca188c30f84670c4a18643c0874b0eae0fe40ee82812bee002c9488f610aa62c1c5878967162500860108c3500d901fe4dc812a80d301a464f825c80db01fc04f802100da0cfc16883ae886b15bc02d83cb9236112a168c23b0d5e090c16843af80fe01b419c809f073600841d783cb27f6008403683af123642ba1e5c05b0dca18842c591d711490ebe010807f00da0cfc1cd86e50b3601fc036833f0042186c2cb876724fe1ccc4dd92a70da101b61d78021123e01fc04f806d088a10d41e58032875f01fc010809f06ca01b6036800a86cb1a2c1d7406d8042247c03f809f073619641b2843700da04ec19d858f086e186c41588a50dc90d9632c807f00420d941e5c91b003600c499f88eb0b2220aa1b2c6590042247c03f809f137a008403f809f097a196448f836507961654019833b09ed0d9603f839b0dca008432c8395123e053c3c0861b0b220d1c3b4896f092e0d947d28473243e39da24bc49712d125be20389691f4a0d9696583650eb125a63a586d11a7601a235dcb471655196632c86bb0d171c4c34586b28d77196400d802100fe00c4475832b07361aec2c6934300fa1baebbc84728d775624372465980fe0e6c010809f075e1b9425e891f0b2e04ec19d85ea875f1c4c35987690d120eba2f6c1450619154e03d8ee11d821bac7768e2f17e63a9225ec76b0ade0ebe199834685a307e42cb407f986e01fa0f4c491090e3e2203fc07f00420b44a00834106921dac3b4938d097a164484782330dca1c2c39581e885a301fc010938d05a2016c2c896cb08520d0c051832d065627f43bf8a3d086a1aea168c02100fe1c2ca2a86590efe12b409d8135075e0b4447886650e46154c11d87cf16da0a722a9c6e5203a4f721d7c6590e5a502203fc3af28020d24010807f11e20d042a989a3211e17b430d878302760cac2d484070ed21dac25e87452f15154e01085ed075e0d043b59452897b2f54ba783f488a30b945698cbd17ea3674144818520090ebe03f845111e200842f6896900b60ebc02d861b215e4f3c2a984bc92d317b42288cf30042186ca2987670ade1dfca2a882b0e8a1b949a186d112d219da278ce5f187a13c225ec715214a12f2228c0210bda186c415807f08a20322451c8a31b5d23c69d5808a919b4aac96245ed80fe00842f694010682484c1a48cb90ed60cac045813b0b52233420484070b2217d43c187450ea60fec90f921d0f0d23362f68341211e1da43b580210b261e04359800b0cb201f437286c5137520364518b1c8f67303c5d98bc3182e301c6a28a8c89e313c473045ed8042246c03f86590f661c4c36986af214a12b409a880d08ee0e9403e85ec901b00843d986a70d5e12b4415858d123601fc38990a50da60f8c65c88cd101a11e2466c41909a6203690f80728f67008448d807f0c9e1ecc02d844a8f671dfc372807f00423184256813b048a1ecc1fd921f0c9a25da3d9c7530f06163490746598ea21d5c69883fa8bdb4eac4ee454ba756028a21bc54b086d0ebe11d84350b5101fe1d7802102fe08dc18b8717208201fc64f921f04021f2c08582c926561d622d4c9fd179d152eae18c38895b270c2cb4459a19240f48b2916722d6426c32c85a90bda3762156cee11c5e13847774065a04240c41568f1c804300840328a0301f225b404386fb0f920d1ca1b80d70ed20a743e740658042019422c870b0f65116603284590df6008418b83f30e9a484c84796a30e690196010872d0042116437d84ad00ca0fe44dc839b09324e3438587590e6a39dc8a887c907a648fa032c02108b21bec256839b271a0c5c3a683ed0e6a5a8ca1b910100ca4b3a256c70b20820fec1a092130e9a5a8c2a5445980423454256839b07e61cb49c6870b0eb2042c8f484591a1a455437244ad9a2a008438587b3095a10a4010874d29361dfc39a44ad9a2a008438584ad0f6734c47d744ad862e12b239ad3dd1c3a1b922a5c7690e0512b61768057067a091409e969b023648bca4d44598e161cac3df8d0d0eb10fde90686c522a90d3e4dc845881371c0c382809b0cc907961268aec804307940108a030f921beca008c3712da021c1bf839b068e50dc18d810309324f6415183f91c663d841e08a8d14f62a1453e87730efa23c42a5402183ca1bec2568021069e0ca490994372b06283c3e0829f0162327a1a7c021095a079437d94010546423c24c834f06fe0fcc1fb893d0e6a1c4c369882b02ca3d8494580fd068e23d4a2047358932002c3d98f6101fa0b5c05c814b144e007402a921f18fd0fde130825d0d921b4c64f800b1a76052c6a4434f83ca423c24c84ad0df60a8c010940119220d2494583f71ec20fd4b97826d162a2bf41a78b0887ef500405188cc804312b40f286fb07ee00841948f5b06270c4c1f6829f076d01a6965972f07f1008603483f70736126425681e50df6500415180210e261b4c130873507f21d644dc8b59101a24f458d8b2f16c22d5c5818289028a410a49ec96f127a3a94137911e92df453c5d89102901b01f435283d11ced1cd61fb85318e9a14761f68788891f1a941e8c059023905960b28b130cfe2c4213ccea52266121c89841e783ce09ac71782ad1d81079e8818f69055a) (q (ReplayFast.packedGroup 6 0xe202fc05f011a00e41f79398811b00e404f8061011a090c11f80c100be0ab40f7415b82b613c2156c55d097507be08784ba811b10d402fc1ef00c20ce41cd8039011a327c90f92290606575402f86a70d5a0ab43c1405f80c20c0c19f8339013e0e6c1ca80390dca017c11b823d28121afc184405f888e448c1f781770c9e0b5c96a84d100be002c271849504de3472181c339007215ac9a780390ad60cfc19c839b0dca50bc0e9c78129e21d62046c061067200e404686a703a620ac156d6a70c4d074e030808d0d4e0ce44b8803882b7056c2998153089902360f78061067e0e6c37283f9011a57540e98237047a0f4c3a041d382ee0d92046c0610672027c0468167a3ae4cfc523408d807215ac1ca806107360fe494486e503de0cfc19c859d011e16643c0967112e253c436082ad0032014c11e9295033648c40058167011a01ec4198a78811b074c04683031d5e3acc7108c3f09bd0c0e24b81531d023a247458e91060639fa24bce611cb2398c73483031cad0ab62b585990f021b94a788759241e0fe41228d1905920f4cb4241679272386c2418f3b0002059c0d38fb080bf3adc1568e4900be2a4c0988c58892b0bd4271849509fa05541918b1c892b0ab402f8b1c83df07bc0308339073600e424a870d0f061ff43134309a76e0c2401944958dca1efc346872f096907be01c856b00c20ce40f784738d0e1db20adc15502b6059a226c9811c8d0c8e7fa8fe91fcd023671d80011c7239347208e430a2e1f3442c808c82cf3f042418fc282b7059c0ad8f9f09063e820f7c06100720ce4034839b0dc901a6346897080c30184034824b00d201841ca80390da61c4c19186b30fee26441a38a7f03de478c3ac443587361b947b58038860f1c2c395875882333b848c1912d060e45e2034c03907361b947b5806180c201a407686fb0e32027c1ca80390da60c8c3598433088627f401983470aee046450b43238ed21edc96b834680d30e5401c8069068e018453f832306ab1c543c184ef03de1d62034c32300b201a409e802f08990c8e1cd8061013e00e438a86e5001609cc636875884e7155425d406992360186191834706560cb4a1b839b072a0184aea8355086a327c90f8069127a1f2c139829d1a0d10d61cd8323068e0cb403095d507f20fbc1b2d2951ced0d56aea844700d224f496a82db1dc23fac0aa906080c30e5401c8323068e29fc195832d0ed21daca1b809f073650fc2ca8597033e47ac3c0806106a6101c034800b00aa0b3417882a306aa0fe490f927f08e90d561f7929506aa24f40c385e92172387c2f28c1686ab0d9471987bc864710d490f922903ea0e5496b8c9f07de0e6c19195d50df62644034893d06aa09cc119829f1ec22c1c5868b050a6a2c0a1aac93d05b6469c830916106aa2c943c88b2a886b0fe41ca83230df601a41cd95d513224b6401c83af0f6e106638986b2875f24f416d90611dc2056c87243238276247c01c856b0676027c1cd8a5506450d962f485e517310c8e372882b0b220d9201cc039004203e44b68085010e280ca1b801903ee232a17ad06b2912399a0e1c1c3088e214499f813901aa0c8c2ca42e19d9a4634243918685a304cc09b833b05ea312407182a1044d00e684780388387188c3128446807300e401081c310560b4409c80d5086a1652168c82b00724d8c22341c3807200843c086230c321894af08447038608fc18b87db2d2a12543cb94970549070e01086230072189422386af00720084311862507c6070c91a814f075e0d220e1c0210c4600e431284470d5e008401c83e30a621e04311861909321894af084470da60dfc16886a504c248d40a796950eb2125449e87af1d5a05947b081c5038639da168c6a504c24bb43a5875723c2125449e87011d5a3d840b2403985c200e416893fb1056193c37542e180724d0c4158d3685a300e401083e101c2423c24c882b0f064d0c3a987450e2a002c078c07d0dca1ad4364893d09c60b6c8968ee12376460c73882e101e2489201cc039004201b411f86d30f020f8c168841916b25ca4a3687590f1a0fc40a880728833008401c806d047e0f8c478824304760b4451c86a70c4a186423983e311e20d0c3b58419079a34043e7955088e7008401c806d047e0f8c0a882d1075f070403942d1804200e436f806d047e0f8c478833f02a20b421b6c3ed0f190b4630f8623247a0b441b683f31ced0db630f8623247a1e043ac8e7703ee19b2168c61f0c4648f430c874b1cee0fbc8ff878c80db189431187812166262c359809f0ed21a24525403980da00e493c8cb9000d00e60368039004218643118133026e0704820864f048a15f4907406d8072008430c862307360ce4372806d001601f436086c50eda4eeca04850c80db0084312861f0eae1d2c1cd86e500720cfc30c878100da0b4411b823d092a0db4acf83f90abe45dc07182a505910db630f86250f025a14b0f965f0f0d0b46312861f0c3205dcb9d89af04bb0fbc93f406d83ba1b9201cd08f280200843c0806d0682484c1a4876b0ed2028c0e0946307f60c6c372803916b901b684780210c46187c23387810dca01b4005812b00fa1b1428e875882570d1c3b4876b211e1b9430f874b0eae04ac1b6805d2b3e3432095c61f0c4a188c3648277127a07dc16d968880bb1da43b5809f00ba) (ReplayFast.packedGroup 6 0x2ada25ec425293e551a25ac1ff0ce9125e24b817502be397224bce8502c6406224acabb031112363c085950ed60d1a245c32304ea0554172447b99ae33242d78cd088e310b4199444d9ba237fc6728af52dbe34e2224d0e521de1234747412b825638ba222ccef0fc910d62ac8676883307fc33b42ad82760ab2203c13b111d0fee22289ce87eb33941448c1a87e3540c1f891a5090a468a1f8c481091646a21cdc39b19790f3e9dd92112c290f3634088cf0eee51621dcc3b9076e06ec37b8782875f21745ff828919890e6e6848c6317ea05046d743958cf61ae4a2d869c8707375c4e48cc886ef1dac5e94365a6120b2a1aac1850fc50d4ebb782c686a30d446e8841f084636a21a8c4210846364a187c1ed03d634ca156c1f9087505860b08ad282e746b476c84872355058665e8c631b3a1014684415d8a0605840b9815d1cb9058680c81611d09063e19489fd031e0ab2184c7af0e010c1e56e8cc91802364c6e18b19014a061478b4127879a2d7409386490c210c0e26685f485f311ec25442f599122bbc4118dfa85b7254c6e842ad8ed203244fe422b95ba370c6648d93113636ea064c4c5272501b66ea85db1c1d00e62ea85e71b2d008e01c802300da30dc07c896d010a021c1ca83470032007406c876b25aa4aec320937d0b8101b6011803900da0e6c07c96a1010e280c4b6808501ae040c0828107286e0d1c00d8019003a1dac3b488cb27b2032414e841900161b9439981d72dca165caea8f611c662a048da8a8281930b1416687112f7101b661b802280bb4eec2de402381925b2c036805d00460f8a10fc095013224dc4af8a0107265a42064c06d00ba00e4064822b1751070e52e8237047a28e2067ce0d172e093464340c991e201b402e8ba9007101b60e1805d0072087ca0096cb019e01b419391d5047e032468589450aee16f417a8376819332b440f406d8386017403683f50072087c19380cf2d9650040648379042a0ab4b3c868512e20472156c21f2802017419381c301925bf41bc40c98072500419380cf128a15ac40f8971241e1aa4122406d8072087c19394010386017403683f1055a032440f91d5047e32b2036c21f0386017401c806d055b0c9c06796cb2802342c08e8945004e0de4a5f8685079e0ab431f830e843f070c02e8039043e0be41fd81fd097501b630d806c85870bb408e89452d7614dc1bc41c3838601743bf427f964629945928b1f10ce2c5a0e1c1c300ba00e413f94012d96033c16d823f0456246c37282f505850b6e01c827f019e5b2ca0081c300ba0c9c18182ad128a0b6a181c56b026a483c4fc89cb04890ab619389fe84ff070c15682f9007209fc1aa805d07f60c0ca2484bb0aaa03f427d43038072070c02e82ad07ea0be4183897685f34eac7d9808a855b09fc0e1805d062e23c41819449055a0d241a192ab04ee1d5c27d42ad86060c5c0e1827f05f2561c15680570eae512418284fa855b0c0c13f803905f201741564303862e23c413f803908e21482156c3410ed60ab213fc1c300ba00e42a5821f07ea0c1c13f8302860f1e140eb8c54860729fc1a142f99236070a17ac327023a251436742ada6de0074b3b92d70b7509ce3c292d50c1d070e02e877f00ba00e40e1831704e65004b6580cf064e0ab44a289ff05b71edc08e42c3864e0e0a156c3270ad625c4907933c84ff4b5c2df427798760d4a139c1c3043f0c6c01c831711e212ea100c79118b907de3c88b6a838701741fd820101a60d5c02e83fb0402034c01c81e9038630ec0fb827f068507de4c8856b026a117c6538a16838700e402e83f507f6327c0f4921f24521f2c0fb95d5043e070a0fbc56b0b2616ec3c08630838709b40e141e9a5ae4c620e1c37b104221ac40682f509c60d449d3412b83d23e2a02fc1a12015017602e937100bd03c6517876c80db4dec33b405d8a6201b402e86af00da017402f809f072a00e4161923501e20d1c53f840725aa5b84b3b803900be01741618395013e01b40788347246a50dc53f835300aa232c0fb83ef08e2263a078c2c3246a04dc19d8449145e57e2036c05f00ba027c01c882b00da0ce4046405d80be070c01c805f24e60e6c02e853d2baa027c1f086e5060e04acacf8d370d9211c436280e517c2502417c800b2d3e03c2095c39b00ba1b94183803900be49cc29e95d507c20fbc69b86c50eb250243c08281001603c419c833f02ee23a40e48ca90341017602f894100be027c1cd839500720174acf93452cbe508c2df92d5005a006419683090dc90466a3d81c680bb0fbc139805f073600e49a186e50e961d4430c87bf00ba1b2413b86c10202046419c833f276e071c4659127135d046601c805f24e60e6caea839502564b5c1d7405d8f7e0fbc02f83950072017408c833f25121b447ab942327ca1f740e341198072017c939839b2baa0f841a39151059a0a04948800b0232154c16d427380be0e5401c851b2e7e4d0c30c84cf23d600bcafa425daa6e00bc26a41ef9592353c6ae899517d1017e298805e834f2a3c5d240ef9cf23b647778e2f1d823a9474780ef034e029a0e9d07904d6414a030d21508bd017e01c809f00c20ce402f808d8d4e1db4afc897a80bf0e6c372825d0736017c38a87830dca018419c803907f202343ac81d30d8a1e142bb92950b7d023602f809f04e6))) (q (ReplayFast.packedGroup 6 0xdb205cc7fb00a60be405c46458c8a3d4435188358f223712322c9cb246e20d22f7c54d27065bfc27687b509511626114851b0c890c8e4fa82290296155ca99851b09aa5e0c1918bf7119e1b2c3408db11966580c190867d28be0a24453882d117a1e8c1d685ef27f90c8e4fa877d11ce22a443f83230b12271c2b2877d11ce21fc7a888a920e21ca4a718aa3159e2bc456f8a98939f19fc20e472995e6178c56845898b12538cb0d82e51b1d16260c08d9118ea0b92191c77d11ce21fc45489cb0e5204c42c4841b06451ca657285e315950c8e191872893973704a718dbe93930e744e1c6e100451d765d6824d18191ca66c589d51b2912f60128307223617246f68ae31b3219ec09884bc856f1d743f487750eee31e2012cdc3172232047018ddf15ce09340a2802482e30d0c1ce8023068e442c114837f056e05c448d86e102ee193c0cf84d5134600e440589bb0e52173c5c48df118f22b8c668914d049a26f60c2909693770a1c60b403993821e444d394e3114e22f401c85d518063334a7b8dd8934f17546f249a38c8a1ecc4058287131e264cb268995904a26546408e0319ae377c190877708b9265645e8889132a53dc63192411b312656619924119a1264e6748df3192a2bec6a28e04850f379c66f8dfb1c222bbc1438da48c8b27d43be88e70f2222a4448898b29c619124c5cd9f1bc238246fa8cd913162ba24c7cb9117122cac53c8d45167d262e0c2907e82e305c428d498181b2485a4bdcb991912383c0f28aee918b1e5ca4c42b78c36231432182b707ae0cdc3c4496f8a9a1b924b4c6870a36150e2a187cf0e4652624b3cdcb084a369225fc4bf09f5257e25890da880b33a40c08afb080a381231ccce9030218e46f948eb9912379c66f8d330ef223aa42fccd110be30ca4abcc451a12348c6518d2b1a7e480c68b80f78ef203da4a9cd25155e343c6969541138d24de5278d27156232749348d10922b34947db8d0e91e328146f348eb8c72158c19092f0919755b468b40c380b20144061455999de0bb42ac47e59a7233947098dd1191e1f9470a95690eee0c849ad481f903e34e2452c5c70d65223e57c8df11c062904707488d95ea37fc6f68a411c1521de56e8ae328ba2bba435cddf28ba37ea432cdbb1b8629046e5485999923344a2e8cde85b734e440f82da87332ecc5e18a8d17ae2fa46008c07181e0f0c91c81850731113635e844c90a334fc57d8ce91c0a5b7c6eb45238d4a148c419480da5764e6439c83de8f5f2adc0988d168dbb4aec9cc86412eb21ce43a38ebb134d0e6e3d786dd2ad21614441887d115a20b43f2880d07351b36223849906a245e41c183f52a3e1a8232cc61f0686579c196865903410d461a886cc8fd31fa4673484199ce2be46f88e03192636b40f08c1e90670f7c09143a19be237546d683a11c1d208e6f68dd128ba382a410cce715f2380c4328c92903f33941e18c8e87eb0fd470a480d884a1a823f2c7e5191d202e6d48e1519ca2bd46478dff183607846f647e995f237c47018dad0316307a3f2ce1519ca050460d422b9baa19fc11547e39be237542e18e0e86ab36a46728af5191e382c6ff8c1b014a0d522fac60d141217d23e6ca61124e26d44ba8a131e6628fa37bc6eb0dee18423e5d505153d1efe17684de8f7b34e46228d3d1a12345c6518d2b1a66109433d8777064215942ed89068aef15dc92640019e763ee400047b78c3206541de96e7052a252a3bdcc33191e2ecc64094f719291b766378dc31b7637546e88cc90ef6446c19086dc80bf187c64b944300bd1ebe5eb8c451a7a342465182b51a5634fc3bb8ade8ef731bc6eb8c010282332232cc63d18ee1dac32c4741aa2e1094a6846a18d42524c33d8e168e7b19ec2b189148e4f0edc49587268e57080c5eb8ab7188a342469184c5014a3c6237bc161040655f40f980a51e5a56343ca818519bd12de2128840878b051c1e2863d0c2621dc25b89570c12313c0cc46eb97ae2adc6228d091a46328c69581e11a7d1b3e5968dec8d935d5469e46bfa7f61c5c0e282cc8d7b37442ed8e0a8d7333bc4c8847700f91a968ed92910f111a2e7058e111b96574caa94689abaa39da0f7c07d03dd19664c996ee8c93382c6ff8ded111a323a31fc29d247e1422308cbd717862ecc5468405181d183e2bb85b3252a1e2a2fdc329286e50ac0dc816c8be333dc028816c85f3036417c45e98e220d4c3838703003a1cf22eccf8d1ef238bc7c58f8915363da20aace2f1e56055400045c789ee3b8a178c76b05e226c452182ce8b3b1deca68951b2a6a5e4a2ccc5950ef61e443c9951b29a25e4c681867d113d16563c986bc8a231dec3c8879329a25e4c68d86f10a2234ba2c9d67f248e0c2a2c7c12d2a3653444b397928b171d5c03e45598d2e4f4a2aad3830aa317ec3c345438e5a15442a185538c9a1e1a2a5c9d518a514f6b71878686070c0c19943098cca00cc5048308899b3ffc266453798fa14d65208c728a671fa42e385d9199914c62b68615027217c228ec61510150f9e39687fd07cd146e39683e787ce1e1a28bc67b09dd140e33d83a289fb1c3c8e944f18bc234420f9c1f303d62bba277c5e10aca43d2187c30f098a07cc57744e38aae186c20c44df843a560a266c6650b0d120e74790d321e2432487490e52322120c67a44c5861e) (q (ReplayFast.packedGroup 6 0x2fc55240f59eda03d48b84147a2f63dd407ac4b11449027e05c86870e1a051c4c087cf28d24b3cb71945519dd001605c89c9060e0e7404f802305e600142e880f5080e0fcc0508c61085a18321f9d747067e4d8409685f505da0a8c1f9853100ca30045fa8c072f0e3082032c22f00ca4444144862c8caf08bc316867d00ca0a2494c406599ce30cc0328cd08c5b2bec6f98c951b5e02940a28f1a8a63384c6f68c8f07ea09340a2903087e71aec5d28b7117322c5459f8a79061a029414481ed07e63d1a203c39d000a174404f802301ea0cfc9b0837f025a27d420380a10efa239c47288a910fe20944e783a9081321742a343a98c5a1e441d49574880f0e7404f8023000a174407a86150a6218340188409080d17fe14785478f220fb66098c03175e21b45de428f8efa239c454822f29ce538c4ef40f58e161cb42ff828f0a8e156c514875707f100161ce8023067e4d841bf812d000a246c38a854d01420a3c1f687b3122e1164117902f226623c432b8663226a03d485e44598c9237fc672818515e90fb605089f50efa239c454887f07da116442e8791181249c45fd485d845e539c81794e310b91166316854b0f2255d21f6c9f50efa239c43f879116ee27545c1428f8e5a1d641f68122800b0e741798023067e0dfc14780a10c4e146c3c1872f13ea0014381804b0ea624f2147c39d0046027c19f837f123e04ec22c828f1016078439789bb1f7e173c6f88df329ce2654453472f8f66202c0f0822f1345116609d839d067e247c1798023013e0dfc4fa828f0e0600140e9c039138208bc077c5e70baa300a002c37f13ea1c0cba383c926c2268c00283f307da4ac43ab96a903a603ba002c93d259a4d2c8fd849f094a0364269864d000a099c22c91688e072344267c5e70baa2e0a147c70b0e5a4e3433287010e0616443cb829d0062133c14792b10e5d262e3c8898a91a31df447388bf11a25e143c88b9716d62ce4a7b8b8a922f263c5cc42f3a22e098c179817087df19cc48b43e999ce2a9465e83e919450c1e4e480b9073a027c011814b060e0fbc28d8558940308bc50086a0948708bc12690f294772fb42f18bf894732ccca7b8b7487df0e7404f80232dd22ca419b83ef0f11289657380a51b39285e4548891142e258cb0e4a1798322fc460595011809283e2ea8a0e94275114a7b4a0f970229c45c38b6716be2cd2500d4e7210510d6966843523f501960a2824d00c927ae00889eb0ca5245e00894d113265e4c3f4862b94022f5a2a1c6e1247a5a7c88585430c56245c0088a0d1a562f5c6518d3f030a429a506c381222518ae008862b22ae31141268d3c8a87150c0088ba516a22e8c5c48b2b162a2cfc5bf867f0eea0c840a095692665150e343854283c3078458a46458c8a2d42502d4d10ca65e4c4c989eb1403311469e8d2319460c843bb867b1b1a539a37cc7950df2305a4f5c79519be1be637c8e108aa31cb42a8938c93bb144c5cc8b890b862dfa4e7c79113972e4c5b585e316ed26062919382918b01f436a44cb8e5a1a1c70e9155118a132c4c048639912383c4318cde93270044ac8498181ae1c8c370855e918b5264859829c911b170c6cc4861904a182a425c67b02491fa6008862a8e53095442b46f99c1e24d470546738e2a1cb4372854d0aa71d64a9d855286ab146c00886eb06aa1e544dd462b8c5655f442b87951bf632244b28e0e8c572e445cc8b890c5619120f0cb91174a29e45c48b2b167e07845b844f98e261acca5484f88bdf17bc674464597222dfc53c8b2b10962cfa20fc71321665a4c130841e8b8b2b9c5698ae3154a2be454e8afb223612c43ba89ce883f0d0c1808251017e107c19085ef028221843f4441f98ae318c63c8c81192a107c2e28a0c8bdf38144b28e16817f339c6198cd7197a33a412684b1014a452c05f8f6686872c5417ccbb3183e2f0c5468965181d09466e18c6f1baa2dfc4b28cc883572b9c57d950115c502e605c834282af080c7c091571fc2437c74181ab04a20934b8440b982ae02e41ce8023068e50fc4e1864f05f21744bc185ef2dfe54442688981095117bea99943f02ae0e74011830701420be44e1817704520dfc32286730bde2b4c57a8afb15c6241456e46738ce61fd43c4878707de28ec71946738f0217fc0cc8e328bff0fcc1f78c9f0eb217fc3c646458c9e5e0ca9981770452008c1bf874b1cea12a498a804d048a06649078e330ac217bc5698af515f6554c56e45ef93ea1df447388a908a2538c2c4c79115d111463948ada860f18f430985570ce607f41f78ac685f3051c9c6872d0aaa0b56a4c949b07ae05c664f83f882af005c069939f014607fc8fd839d02ad02e61a1834706fe0e74114910b004605c417c89c902ee193c0a7857d060e2314050832326c615342f7836d004a11442c4841b01720b52228c0a108a10b5638a82d48b133d444f584bd90fa339492f888c88a3372c6648c6f1b76351456e436d93263842191c2290a36268a183c177033e053c327910b0452052c2ab95330a365e0cb4f84d5004a446c183880b06461144b869553097a1a02191c307004a202c70b8daf097a582a115c22b1bad0be61ce802304520dfc4fa89c902ee193c0a7857d06462314050858926c61c542a685ef0efa239c454887f0c8a106c05c82d585aa13ec37c87370a4a) (ReplayFast.packedGroup 6 0x22c011876b28a20cb418f8abb029e07640f98fbf0b9e12b48a6833d2e8e195a0f9c80b137607841b6872f0cfa0adc1c38c6318f232042588bcc83b3008c0458abb0ed60cec2cb40c1804a001405f80c3018206cc0ec80a107e627d44e7877d11ce2394454887f104a17fc0efc3a90f2237140988ae883b3022c0118abb18c1051e19585050c2a0c0c24a40c18366009405f80c103a6133a060c1b3004a02fc0608393017e00940d980c1000a0c7c4fa814703b21df447288250a8d07664fa818f87e60a3a0a3c7911b3e37845748c111bea33641c88e08818327d41f98702804b052c061808b158600144d880c10366078405f880b0186022c011832b0ed610eca28832d063e0cec0a78025223605945008147079a229a0b2cc0117ea243c6104147901628042e2822f115e22c44428819138e0e0a060c0051362030c0458023017e1daca2881b32daa155c269814706560a8c4fa808b00461dac21d832d033e0c7c1bf833901820594b0186cb1966233c3408bf70512290a0b2c77d11ce2394454887f02ca063c51d912f0f4619f460e418f845e539ca718af71c02271c6e94165831605945fe418b8a96062c2b287a3138e2ed4579418b82622b920b2cdbf1b1e2b646da8cc30316373a060c16517ee283c02484ff05ae03042548675003a4e8a0b2c9f50efa0594473887f117e055c0c785e316d2271c536418f96fa28e45b2415796f22e344e38a74818702fc002876b018606cc0088157031e185c26196c113ce28120c7c0bf0186055c48d83ee82af052c061c0bf000a030c0d9801102ae16dc5028011065a1dac30a87f5228a0cecb2481f282af030c05f8354818702fc00289b10366004440586eb03c20d0c1838301045e09541f440bf9386001419680bf01860ce419e82430496055c00a882b0c2e067c2a1401583b200520abd771031d030e38c832d06561da43b586b3088610cc51089fd2422025c25993f3075502fe002876b28a202fc0619533036600440ef833d06721b8491e964902ad077e389832d214a1b843e696b3074a0fec1bb8b5928da1e1a061c0bf000a269406181df025a0cec202840683bf0e741a440c380221da438986b307f63ffc3e640bf800a0cb44d8819f01860ce419e9533036600443e681e10dd60e9405f81df0dfa1b842e284992989077e30d96ae8367269400240c3800a26c43b480c300221f340f086eb0dc21c4c05f86b307f6107c2e240c38ed21c341788232813f5dc41fd8232800b00140618023013e246c37089fe824b229c457925f110a21dc42c886524e221aa07ac4bd104502e65cc8ba316562cfc5c48b7f14f22e945c8867f0ac6049204fc0c3000a02e41a088cd00ae08a4679809f025a03d44e1864f203a0914657821b0f9e080416a89dd03be0584a7188af11621fac442881910ee0e0c274866128ba06cc60380a51b3113a66f397871b490b5616a81df085b0c8ca7188af1162221440c8877070616ac2c285631b310e0e60083832a52364a0efc3f51b522bd47098c8f183602940ef43239bae385c28c8dae85ab2dc45cf8b7f0b562e92100c9f50402277428a85cd13b614cc1c483210f220b5433e94e30512229c89c916f0f461604b47420193ea1e44191842d071208046438c690b56320a216c7910efa239c454887f07520a3ca718c1486472dac5cb8b770b562e4a16ad4f51b9103d6061800501720d0446680570046027c16a86e10c9e091410d87cf0c1a1354216845903c226ec1918fbf0b9e31e46cc8cd11be60e1c14480f4864700140618341004602e402b86e10c9e027c16a824504361f3c306842d03c2116419187b306da0e1c4208c6309971deca2294e6885b00140618341004602e402b86e10c9e027c16a824504361f3c30682290072030c04f800506820b5405c805700461b84122821b0f9e193c306832307e71e44112c393281505866f98e110b86375a061c09f018605841f9842d099a132c11289eb1325132e0b083f30172001404f80c3085a132c266cd3916a218ac68b44cbab1e28340f9442d8022089428843f382c2030c04f8005017204b41f980111326101c20284c30dc211dc506923d080e00448cd87950daa383c22b8de6880f00446998c451a7a348c6518d17129e34fa202c011132628340089747132655f420283012a2e1e540528c891c1e3dd412691171ec91016008865287e708942654161813e001405c81612c92246c0f942f9ac92080c74186bb202d07ce329820326c25d1ca8b872b2afa07cc0528f4a82c302e4061813b026a133400840c3813e058406183ef06a9030e0b0809f017204b406182f900221b8491e958d29a249c443e888724be1fb43f48d33156e196c65143078022325469f85ef15f50be6343898112d208cc3e784e90e460bb414e40c3813e030c05c4161813e02e448d80c3879204b4ba3851b00221bda04fc09f000a030c045802313fe5ba432181478a422282061c09f0172051c31e81610c2618f4b9b83c5027a1b9438a80c282c35ba43724147813e001405c812d05f2193c4ff945502961c2cba3801109aa1b94b2481610c221bac0f084e31652101418080d71fb6051a17cc0050681027e4e1809e84a3094456e40bf85f22f5a04fc24b000a02e40969747013e1c4ca8980112c92058437581e10c225acc2028301028e445cb5480f50512))))) (q (q (q (ReplayFast.packedGroup 6 0x2414613431587121df447688b9060e44ac4278ce0860f32ec66342b796762ccc59e8a6716aa2cc2120c67f10ea182a0f9c85318ea0d7a0d7c565138904460108007000a04440d780112ea506be00280070042044400881f30fbe07841208459019a0c840d74241800a001c0108111002207cc3ef81e1048204b43ca840683e7004401281a3070a0f0c40f8d171a1234cc69187d11a7d068e6688ce919ca337c66487d11979044600881b323aa1adc128956703460c1c012811103e630cc54e8c63190206148c0954883e719f40d981f3062a0c8415b88c91a7a20c44104315884a19f46738cd119ae093484895531292229c2cf8998856f0c8433f83a31192209c44987e71a562af455b41f3997a2b4c6d68d0912ca36720d1c011174a2e8c5958b3f14f22d445c8867f064206144d94025873a1fe2010c007000a008401293fb0e2e246ca2a86150346028c18b80ff08b21c7c0f98211049631e46498a9d192a318c64090731135092e108824b056e07548958895111d0ade6f985cf06d9092e70881d51c1d08466738c3303aa33a20f9cb9903e62cfa0d1c00527f6185438b9455004a00841258111856e3392074c26122165d12012c0050042001c00889f5014626dc0bf82f30e2e094c18b967102a203fc38f80e9004a04440d1879118f6321c6388a971a2631720d1c3210f220e240d188ed0efa269c33e87f103aa37dc2b38de283ab19f4a3087d6834722e4895852b1c1904464fa8111191a31f462f8a991916216c639411193820e243be88e71122262a012c4cf004a1e445c58b9714e62dac6898b8281d315a432f879101d103fe38b802328120e442ad8d1f25c103a66698cdd19b633340d18cb6804303a40ea80ff047e00841ce8314800f001438880070222544c496872d031a084409183c107220ea40669753070b06cc19097930756232c1e683d7084a1f8c33d9091114e209430583852eb90f5e4468da4879b06cc19083ab1196545c3a09555104e1b24190867b0c16241c1c2c56307090eae5d18b8916fe277439e8b7087530014496872d0e2204440918391000e063410895130a210e4604f802286ef1e4459243738f222dac5c1893117290d563c88b7686932ce421c8cb6851b1e4466042118e5a08fc34391550dc23dcc01082d5287104bea868dd080df06ccab38dd51b962b746378dbb1096370a022c51513ea1df4bc288e711ca21fc4488825049e152c2c4887f29f2160c0228891025e01bc29b8c8280df0c8403796f3064221fc41785830746100c215884d10220d240c283ad04220a321a4cdfd146e18ca127cdc51b7e2b645208db48223044400380050e224fec396862711f60d24372854d049d0d2611f915509da08ca1a1c79115410cf62b28cca861b1e4466c4303836637546dd8b7f16320dcc12683870f560d7a178c1b31ba22e7c57a8e131bda323c1268321095e0e1c367887d104a0d7a128c2511a2d044600280c102210b9e578845d15c10b563b4883305261f3a088c111000a1b9439687110aae093e3ac83111065044600284fd000e03a411f8687046617a41498833004610f421783d1022106be0f9958d049e06cc0d741f383662cac0f98b90856f37fc5cf8af51c26323c4b28d3883c3078466f4007800a1c448528006818700241a082370b51001e00280070e22515406184590182092e06681e1288e07840d983212b1a07cc125824f956e2b8c57c8567081a1f9a125c1b303c256340d7c7951a7a06bc691420183e213120f9cba3171229e40d7c67b035d07866998dfb17322bbc0c28862819b215c65140c3800a030c060871128aa27dc0ef8791071227d40f087a5064203343c98d2f155e346c33d824d0ace1d944c487ab0b420d7a0f0c3890efa239c472882f104a1e940f081f31a5e346c33d8ca483e7204c3f3818515d5078669287e71bed077e3c887931695030e00280070e225154bc980c18046028c05fc1230e5a027e1eb852d2811012666a9241199d00965c68a7516762e145938d451725001e07f823f00420e7404f8340800b001405f80c30116009402489a5123617440608006836706cc63c8775192506ce3bb87791be1062664487771c1d049eae981271c1d001e19582a30ed65144196814f014211641b689170f6608bc0c48339067a001a0c4d10322220a24673824d1865049e92a94e68183001405f8025009226944fa891b0ed6514418f80a103120304093818f072627d48ab877d0eba239c89788d905ce3072093c9f50726049a060c3f301810626050832d029e27d41bf83390efa239c47288a9104a030420481278efa239c43f88a903bd03064fa80a10efa239c43f879116ee2e2c4e38a7280930094061808b017e001406081b3024e0cac151876b28a20cb418f814f0142062429881d9045e10b409680490672001e32787b5000d07666008bf51766307c6038c21084a1ddc032c563049d01261178065205e3f2c02482d70e4906265cc8b71162a2e245bf8a79173e07b42854127800a0cac0ec81b3054602fc06080c30116008c3b59451065a141430a8abb029e06243fa833b2e8e183425584c9024e0c6c46f810303c214c432b8e99070e2eca0f0cb150d760c320ecc025018202fc002831f036607640f0416582ca303a0f0c0a103e507660608025036602fc40589bb03c2001419582a30186) (q (ReplayFast.packedGroup 6 0x6742b5836f28a20b9c01184bb000e4db42ad80bf04ba0bc4139838d08a6033c19b834314f22be454e8afb151a2bd433f83a886870d0c1aa83851926318c64784cb17650e161a1839107322fd46108c1f070a303a1ccc3990cfa0a241d48dad1c06061480043a98eee09344c394e68733385c702824d030a426c32e9098872336a47098dff1c2a0fd412684b1227d0d566448e0f1b4a37ec7088c17049a12c4144913e8687069c5c88ba506aa2c5219bccbd19ce2cfc6198aa519ae33a467283371785033e2b5825d06de0d0c1c4879114e62a1c5748a970642033a1c4c19d0f220db40d4838907150e3653f85772be90e2e62e8c7b190e541c5d743898642033c6098bef143e30221c2c24d096226f2067c22f019e0a24a7188a7105a22f41d3817d2c71033e0678e0d0fde0dcea2d94e68353367c6fa8c111c1212c40c281a921450db65b58b8b172e541c5864355830a1522139c4bb0636008c003856b27f603fc20b87db01f6119411b80fd0eda15dc01983f9082609ca1a1c34304ba1e4419eccdb167232dc6698cd9185a2ef466e8337814a12c4126822f1ece54cc87f40bf817e146a173c91b05cd0be66518ce7167e30cc55281f107750b9e002836f04060e742b5819d05b6004412e964903c2080417342f1a9721ec2173cca3197a2a9466b8ce903e2257a100d5190406080483e81852b150b6e28d883302461cb40a393fa83db07b45bf42b797822eec5df8bb90aca16920f6cb990bb607b2159c38b07262c5a120c62904810a365738a79153a2b742b28321127d07a60f48c8883db2e645c881ed24d1093e5be8a77171e219c5cb422b84562bd2125ccaf2f060d1a115ce0b1bfe219c6e842118bce27ea0f9cc8918de07a64338c80835f380c6ea8af910ce383a0c5c02325764e6432082f7071a313433a81e9126503c65d18b2b167e2e945bf8b91034e2c543bb867f0aca1072003c0230ad650d409d813508ca03c2002c005000e49fc39993fb028e0f7c05180fe828f1c5c06b831105de1f0c16484f30eb10506ab38e051bbe37ec6e184c71b3903de5d28b2b17122dfc5c880f716e104468ea868d0e221cec1ad97332a261e2430087d881733ffc6308471287d001e0028021000d01be13683391279001e00380050a464f74369806f29a21b6c0089793247a002c211951b12c619f4ab588a70ec6158c416885f18f2301c0a08d2280df49fc4bb852327ba004436983c10c5218f416d864500de1b6cab3800b01720444117830129c609544578cd11992221498e41119802108c1cc40b99a2e26b4ab5406f99f20602003c0050042001c002927f0da625dc17583df01c60ba4037864d0a0a0e74b24815105f23a64a1f86db12d901be00289770c7a067430d927f07be0ba407180d705d63aec3698733000e0e74b24815109c61bbc043806f1d32193c0bb920f0dda499c019406f967e29e45c886bb030a4022022c0cb0f11001e00280070022008636d8022800f0014010868d0e762924003804500461e1c037864d08d2149425c86d080df051c2c34045800a148c9ee40218c36008400880230116246448940218e761e2401083df0db60bbc39a40218e7629243c4861b06c6008c2a288fe800f1c348aa85d70dae4832002c005000e008408880a30e2e0c5c4e180ff0e3e01140f980a10172062c17881af0ba20db4037912b0496220c10841af836606bc6378c79192a241463141af864206bc89581d511060e820d7cdd71be6385c2b181ae817306cc5cf80b916562cfc3ef8321075507ce02281b3000e008400281111386028c18b80ff0e3e1c5c8ea86b72ace055c0c582f1045607cc895867d11061fc4190821198f212bc54e41f38302385c19081af849a19ec982418b842233920abcb7117222e7c5d282b316fd011608880a3000a0c5c07f871f13861c5c011847d0042001c4fa82b702ae02840d7831511ce23b4448828d0ba20114173912b18fa320c29a8a98808b0a3426c89f5062a239441288ed1172239c448887f054e0c84022912b0316093a022c389064227d40f980450a56275c2578dee851b27d418a88ed051a0b9c895899a862b0fcc3be42e78f22321a146c9f506420e243be88e711da239443f88b9104a0a3489582e7106a213c5198de8851b27d41c4877d11ca209447688b911ce21fc22881f3072212bc6f541af93ea028c18b80ff0e3e270c38b81af051a0c542e8830d067a0e4c2d24315862a197a0d7c79119b9055e15b800713ea001408889c3062e1c5c011802113ba0cdc1d1856906aa0dcc2e8854d035e502438f8157064209fa1b9c3732f090cde3c88b96856f001c4fa800502220c5c38b80a3004600848ea86b701fe1b8438f8337056e0e141d483cd119e0fa41f7912b11da1df41bf8ac287df53e462f8a99191631f433f887a87d331ac6338c5918ca344c54a43cd86420e241f4877d11ce23b447283cd10fe44ac0c543e98d96075434043cd91da239445c912b104a09046e643a993ea0604b01832107121df447388ed11ca21fc45c882503e6062c1c8c52b0bc636aa1c2c9f5070a0e440d783a307520c8458e8a651642226c59143a98fe2055c89586ca874719f433f8b9a82af1e8c3f8887d2256055a1c8cb7b16e629bc5b2885b16e90e165be8b9d16de2e844988b86856f27d465982b7062a06046158c29185e) (ReplayFast.packedGroup 6 0xc400280af004608b4678861f03f6012405f862901d230cc6318c6f19022ecc63c88cf024e325414484b12a023edc44a8899025a230c41b81c90dea060c989412780922ecc6408005015e31bc59593310e1a589464740e9800a00c401180bf0c8618a4024822d19e202bcab393310c3e07ec074847b064220ac2ab8a5111be1c2c0a28c9707820dfc36d81d903660c0c50088a7115e497c41288850a76049a0a2cdff1ba216bc6f640e996fe2e442d78b88817f155c4b04049800a4dc401880230db603a40678031000a028c0a2804917520dfc05f8ac113361e440d440bf8f2202fa062c717092502fe00280310146012425d831b2b3e0f045d4837f004602fc06781b1028a03a40b28181018a19ec0c4860b0126209c38f88a9013e539c82d41898bc233020c0c773062a06240c7886111c905960f48cd88093033c0d8814501d202841c989f500921e440c08c82809327d418a88e5111220943c8804903120c840b2404980920576190815c8363033c074814506ee1dcc01880a3000a06c45d4837f0f222ddc2f089ca83630ddc3b98513035f1e4411289ca835332143b78180831f371c2f18da082fb182c0be852a83131dcc1a48cc0830331a42f18c5c82cb05942f18da10a2e366a0b2cdb32d1e11520aecde108ba381a024c04919b1051606780050272188c9e0871701e603de0e681a12bce5774070c05301c103ce0bb891e81d300c401186db000a3f440028031019e02bc07b8023045a33c44fa861f03f6155c9c68961192e18a432188df14a20dfc1e0877d11ce2394454887f1122209407480f30a76049c0c08c7d2a92316a093c3210c160d740a28ddc81e720bc454812701e62eaa093c1270302542c63541278642182c1ae83af074d03a6074853b171e2da4aa48b8c81ef008c1168cf113ea187c2ab938d056632cc4b083070efa18a447388a9112203dc55c950b056d03de59d8b331662243c59b40f397fa2fe45ff912f0a0503a65b98b7d16ca54045ba40cf938600c201ec67b0aca1b9a01accbd1992335c672890f19d100c6002839d26e200c401e927f06b20d841ef80d705d2081c01a8179034251ec87b40358e6600d201ec0cf000a00449b8803d00620e740b2964901d21ef4079975909a6563ca8d95172b1a1e542588c890362383a079c7bd11965324ab1867d0f2a23aa031c6f9034500c601e8005073a05949b880cf00223f4499886dd01ee00c493f83df05d60ba436d8c37093209b2018c0051fa200f406780110062018c0148099002e02549cf8a31132e5aac4ba82450bd900c6067800500220e740b29371007a049c7e887e501e203a4b2480310c9e0a8cb31831f03b25b54500822f09a6229c883815d104a0a2431c4063819e0014008839d02ca4dc401e81271fa21f9407880e92662187cb248a5d09aa5e0c11481772d3e32e40ae8063025a04dc1cd86cd17ee1a0402f8557086a24d40df88a280c7187c32c8053039900f6002839d02ca4dc406780110e2620ac99894cb0da628540748031005e00741fe86e12baa30dc01e849d047e267201ed649073a3b5c8ab96b301e20a8c8cf826b04de45cc89284e5041e0b640d092d5060a03cc28390b520aa465c01e806282cb1944158412792ae34e207bcb3f17122dfc5cf85c901ed033e1ce800526e224b4385872d0a36070c16a869314121c0201ac6db2d39001e0c286f2800b0014bac80070ae6191c3fe8977019e008c2e886e1101e00d4bba40cf800a1ffc003c0cf004200140678f6b000e49fc4bb83df05de4f7400883c10c520334a6881f105e9033e06780a3019e008c00380050976062c370831b0ab604c4102816528ea075c38f818f035206bc115867b051a07b4093818929ce229c459852b03e506266008867181d049e6448189182e0c8409341a99786339c59f8c3319ca0dcc295418f835207843c8822503d208045608c85175e1dbc0c74201844a07a43b983210402304c604851717f508063b9818f045e0314a2f945b0a5507a65ef8dc51c0e37d46418e090cfe0c8427741e1835209fc127877306420e8c3c8822516ee13bc5c541a98f2215a46608cdb19b22ef43b785e1031d0596067800509760c6c011855b0262001c370818b05e65d64269862727f607840d480f1035e08ac33d8165140208bc45388b1117a206410081e915a653dc57d41e9870607a42b283212a8908067028a252ce506a6067800500461b84003818b035208443c8822515ae2b345758ae90ede178a0d4c791000a033c0c582f3004612ec370831b0ab604c4bac84d3000e081431393fb03c20e24229819d044a06a41b6838b0ee60c8410080c520b60e3433d94e70ac24952100c28f14762fbc60a890f17f5078619b8791067a2a82098c70b1f5d033e0038005019e0044128880d0406078409881f1802259241ce819d040104c6b24839d19462a9417c81f1026209841768fbc840b2b143d8415d997a339c59f8c3319ae33a412684b122a5033e385883302461cb416d82e905de38744b78758800f00141b780cf0a3a001a067c01701a6036c9cf892d014608148fd8011073a0f7c4ec89b5132e0f0c0ae4007800a15ac1b7800712ee49fc399974f00420e741ef846b01ae0ba406787591236597a12ecb991a66384411783010e51033e2b5878117a225c4368832b04ee11bc42a4007800a))) (q (ReplayFast.packedGroup 6 0x96002800d0652008ca1b9261004a18d4a5c80b881472e242e78b98813f24f42ec8a7916e2029458a402586520874917402193c23ac41338ec8802348bc058821c801b001419493ab001a0044b3181950c320ef410c82691296248c5f58e2d0dfe18dc3db840e8023003404f87df019e030c002802500220084194839d0852028c36d8cb1247a0d44b2491968147027c002839d0852033c051823d004a008439040cf813e094c00640c3813e1adc00640c186e2456204fc021013e0014194839d13fd027e00680210a0a028a031c74b021e19b2012c021001a0014194806328561c440cb8539013e08f4012409f8be250da031c00d0a721c2c002800d0042028c0bb953312aa0ca49d59513214a009402b938d02460f6c04f809d24ba1444ac8806302d20ef2031c3b300c625ea04fc72d0db6284204ec72d0eb214b43724025800a0ca49d596d10cca181c38340218e26001400680a3047e0084852839d100d008600283292756003405181b708e5003600283290042598c1148025013e0304006801126e21c5c328809d057259c41ce8151014259248cf842920aa03a4096970d2ab616ac58c409d80420304328871727f600149b883292cc600940068237018e027c4aa822927560ef41db8183032206f41ed803305920bec18c88430cda027452d846d0da102760089567013a1b94296846301e2030c0678161025e0f5c25b814081e3559c255852f0c5203a40a085f3112622ac440945f074103a66d48dff09623852067c0110116559c06180e90282582c2fb8c631a12033c6d640e99a7237b46ff8c8f1c264714067d1c3100a224a061cdd71ba2370ca7196170bed003611b8005018e0ca49d5942b032200cc3328a090019030604f8025000a008414093ab0e161cb409181dd07b61b942968552813f009400283290042598c9d58fd10c9e027c09c82ff240a483a04ecba516e22e7c5bf84b71721009600283290042598c41586e1143a4d8419f81c1186e01ca010c00506524eac010809f0026052c38a891b004a0304148809d12ee1ccc36d82df0f5219343ac8525057613ea04ec09f000a008448d80250652004c04e83290ab1030601080051236027c1948013004a02743df40bfa9a2546ca1e9792804b008448d8025000a008448d8329013e1efc00280210e2a1e0c194809f00261cb414c91550dc213ac27693610eb208cc92e91f1067e01ca04ec005073a5da2033cdd7015e3742031c79500cd008600283292756018c010809f0026027414880bf27f649fc4bb808f0c4d02fe19493ab001204d42f540af99da538a051c86f0009027e50e8004811f1c5c3c285b880ef342412d8d1680eb2dfc58a8a7916e2069c5cf80a5084a3e0a033cab71a7a079462240659a1234fc2588d2a80c70014194839d0852004c01082970022592490982b9057e0a4415e823f27f60a9c10b936100ae4eac37285590186164415681f92776080c2968a3524460c3c6124021800a0ca41ce92130852004c10b84df00ae4074343872d124a4552002c00526e20082024d20f278900c613495e6801f18640c9800e804300140188a0b004100f611b823d0672252a010c031000a00f4010864706b6018a010c03d0062001404f80cf018201240508021073a0044b2488cb2ac6545c3299591084a08bc8cb91250c9e5e0a024d3310e861d1c2bf403d800a00c401e80af014601240678063017e02840d1806518c631bc6478c95120a31e2032c1b30642019c70b8e13210637c40328dd480cf0e1c19081b3049a023c33f80e903b219fc126838706420a245009115045e0ea4453807700ea09541098825117a1e8c17e860b06be4ff408b83c700cd03a66e88ded0d9e158c4e9408f9b5e38546f9873d1bad022e6e58e0b1c22379c4b3888a8093028c0578049000a00c430c808b004600f45958b3f162a2e8c5cf83210eee033c0318ba507560a2409c808f0836577455d818328220eb4114883111561a82067c0050eaa00c2057c005006200f4051875500c6030405080cf01d20e4c4fa831511ca209447388a90f2202ba074c9f5062a239c45482b3060e0c34a858963176e10945dc40cf814227d40d740c1800a00c405fc139287d02be4fa83ed015e539c0c740af82ba320a051c9c30091018e76186470f95012601e8005006218641ce82b10092027c9c686832b22018c266409f800a57bc0184049800a00c430c938d002100f61f58031800a4dc401880230db600140188049015e02fc06089c300461944051803d006a1c5c18b80cf01d236b46318da9013e36ba074c0e90aca03c421281272a6a160c45d8e16824f243cbc640f1991e384c70a83210eee0e1c33f84b111b24ebc41388b50481033e18b871718de37446ea8dd7013f075438f809f0f11030601880c1017d00f65958b3f16e22dfc5c88b9f007a2e8a05fc049015e00c400280bf0a36033c0788bf51802303c610905b2aae306a078c0cf0a36001401880af017e012401186db01e200d407081271b5a318c6ce8d931b522614a7387770642159492a412781c20a2407484b101e6323c7098dd1064219fc3bb856526a103ce5098a0081d337fc6408e031b8637ec1c385db2aaa209c45a817c81c336bc6eb8e151c0a5e34b1240bf8272188cad080f3039a02fc0d085ca817f02f4a5e80e0815f02bc7e88004815f) (q (ReplayFast.packedGroup 6 0x1b8491a4065800a0fac01296d52d020c9cb0a83dd001a1d9c13d814d2d9615842b8861b0152206c2cd862908361fdc0088229296642bcb3f837d087e155c1bf80810f0a05740b2816902261a8c45388af1162497c438881903560584a9580a5034e1ba40324169983638546d48af507ea3ea40528e2282cb059435188a724be17543c987610ee232646908be5155505962ea976082bb17640ae80e902261a8c453925f035602940b0cc21181e540460340e9973e03a4b4c415d82ba1e4c3ad877d11ce22a43518d05014a2ac20aec793142e1d6c6de41558f262f120a8c64f0a1905361f587672d960c9c40e87070e121e0439f881b068e1e1446040898ece0c9c185808904bd044e5fa8dad1b5e2dc468489351979023e49d87910f2655843ad828f169500de3e285c6804b0014193876d006e023c012868d2b1251dc008814d02a249e411e87330fbe044a0a8c005006e023c01283270eda1a34ac4947700220534b6583dd12ee1c549b18617022105361f5887306c6475426b8245002e014c02d84be804b023c01b8005064e1db400696cb0022483c0a69279047a1c7409787df004a491c02483cf09ee1b942a684a8804b1a4c496872d004a00ca0a6c64f048a1a5c029805b0516045a08fc0a1040624f4741811f217a432c15490d2822f0634339408f800a0034b65808f0022045c0a88203014249fc0a692790e2e26e40978e76829b001404780370022045c0a880a12d96080c193958902ee09140a6804d1ced05460028327011e51dc01b8011001a045cbc1836302a24fec38b8977025e199c0a24151811e0d8c0028873064e51dc01b8011022e5e0cac48245002e0134072855d028b1b6c093cc7f0015045e19394772b1249e4a1f90a90b2e016c08b4111ab7e193418e80dd1469023e01b8005064e1db4006808f0022483c088812727f61c5c313812f0b6e58540a28049028200ac37284a90e9616b43c441458e5a1552093c64f024e1a5c0a1c551270504460028011241e00dc193876d001a50fc2cb84f702221a5a097c7fb025d050627b844f00361a5a047c037000a0c9c3b6800d07d6004490781270222491c024814d00560f749fd87172daa210c31d80e501f60df42ae80fd011e19d2097d22b0591049e327851b0d2d047e58087931629046e00288e10689045ea7881138f0e0094908864c82231a4c396853d270503fe9fd824481e3032cb2e404384063a0c7e390bd2192010c86540cf96821e4c5b140c38b2e1aa4b0240c1acf21e2205cd6ab220a14fc33b40a985ae43f433b404385b2010c11a4081809e47f4040407f937e1f32030caab156a2ab45538ab315521d6c22b87a6808b1e4c5804037800a0c9c3b686a7068d0036002800d2b2e0f6401b93db0f1500de0028327001a0f6493c834f06fa0114230400d800a0c9c1a382170f6200340028327068e0afc11e8217013200dc491806102220772030c00d052600141938347057e0ae4a1c8099013900de0068293000a0c9c1a382bf057250e404c876d094e0272012c789033a01fa006c005064e003423083d92b2e5c0c1be8fef0d1a312c522400d8d4a45240028327001a1d9c0088217247e2022008c0052d965812006d7110a125c52002c00500220ca401b8025077a06ec9fd800500220ca40128037077a06ec0548005004a003401b801102660ca41db83db077a06d43208726804b009400880052756003401b8137052a047c19482ff277604ccafa4025806e0044006800506524eac012839d03160f4c14083b90f1100de006800500224eac214839d07a656943c4864b1029004e2d884a88023001400680110c8e56942b983290eda0e7421492d7240100460028329002605bc0084013806e00140098291052a0a5c006832927564b5cbac8717043a210c072922f015a0e7408f9213047e018402e804881631ea427d403780260014214832928720a5c006839d245e0f4c0cd91cb0f1253c42bb4013800a0ca49d5803702de0ef41ce92130852015c009811b050a15b44fc4037801a00141948025073a48bc1e995a504ae1e22012c3292756484c2148057042e047c80e876d13f21a1c43c401180262872006c005001a00444e88005001a00441e9802502460a02012c005001a1d24008c0050652003491783d3002200943ef80370f824b8201bd1d5065249843ef83d3286e0ae41fc921f0c9a5692012c3d30652498448d85d102461e5c3df9405286d00460028329001a48bc93083d32756004401282bf0f0603fc39b866d11de00dc31385fd2b4900de00293ab001a0044012823f0652498415f82b92e920f4c1fc931501fe19b4073873711de34c491780230db618bc38f833f057a08a414b82a728de060cb82828308fa0f841cf8253033619340178e75006e02c432480af1c22173c6f940b19382179c05789a68147133c0514037ac1202e401b80b116e102e6b4c81151c923b9c7668e671de6044c0a18838816307dc01bc155006e3bbc26e8eec806f00dc7d18d5309ba23e48c640258022001400683d3286e4b840fa87c880230044006800507a60ca4930802502462122012c00500220ca40069261042e0f4c1fc8025193e048c14f4025865248bc05881fd0caa009435691e4804b0f4c9d580c102421e32008c005001a0f4c1949261242650dc0088123004a1bec1898171053d) (ReplayFast.packedGroup 6 0xcfc161833f00ae0f741938135123659fc05294b3042a17d44bb84a32422193430d86d301fd000e00283dd001a0c9c01282ed0006097c027927e803f1b4c36d858f0015000e006802505da00141ee8327006e000c4bb86d300721a34253801f27f61e8403087fb0166454447a86db0016253403e401f801a00144bb940107ba007c06c95bf0ba21b4c6778caf0db625b40938757023d007e18e92b7023d000e012803701420034677800528020f74096832700061c5c9d2837f003e1f7c902876d0cf2018c2ac892d0e5a1e1c372852d013a4e8c95884a9083601dc07a81250d3501de3c9875b1faa24da031c003001a009401b801f000a4fec1769401064e1b84023896d03b61e84059915111ea231200fc71727f60014a00820307ba0c9c31385b7003e018402388430139018638b820509ce0d4a001c037001a0094176800528020c9c04080610e2a018c2a686e1022e1c842ac805900a2000a031c715000a500410183dd001a25b408f96ab2b0e4d8c30b811100761e1a030c005064e003401282ed010200dc0318077001a33bc657800528020f7419387210ab2012c2db811f2c2a0c74086806080ef050c28d4063804a00dc0028327001a0bb4040940107ba1b844b6811f063a043435c86d4806f00340128cef2daa00dc369814b195e018c36d875112da049a035cb45169a2d0c0358a6880c71ccc4bb91e70eb21b6c9588126806f0014a008025001a0c9c0a583c52daa0f7401b8559125a1c2c04e851b0632039201bc025006e1b8424c4037800a5b541ee8025001a50041938c4302960f1467792050eda1a1c102807700c604f401380e50aba5d1c370896d0d72033c49e925d006e35cc65a8ac919f65b7c6ae408fadbe2a32031d747188604b400b804b01ca157437084990d72033c49e90a124ba18a401b88511ae6353c4c68d5c806f05540f39078804b246c0028327006e49fc0278005006e49fc193800d014a17d409d8135280200e452d80a9004900de0068005064e0f7401b825f24fa1634a77804f86ce0d0201dc74d00c500de0028327001a02942fa83c9026a500401b89a1015200ec21b80a3009e1b840e99793013e0a1a01dc005001a0c9c05281352cfe2684054803706fe17d41e494010076023a054c13b27f61c5c1a9858d29725a12047c08f2f2626ec04fc2030f2a03345eb8ab716a21314695822f030a41d2032c0650ed900ee0028327014a17d409d8135280220ac2c685910eda00ec022c07f145d00de0068135000a0c9cb3f80a50bea0f24a0083dd2daa515430d8c432c2a134c38b97470542027c0228799017202a46a58c2117ea2c546078bc3006e2a32054c7931a9617545e5409fa59a2ca44b640458e2e5d1c00294010e2e1d4c3a887451ec2027c49e8044814b04ec09a892d0e1619943c1858d0ed9020691f808081170b1c162871b00a21c82040cc4306f901de17685270f62156438d81e2808f1a1c1e88232806f06142588ea1212d00964ad87930f990056014802b0d2d0036002800d2b2a003400296cb064e00943b38037002a1c741a3812f23a6080c13d891b014239da021c71d058202cc51a4015806e00943b3800d000a5b2c19383dd0f9e052c38a801512ee1ccc01c849b0db6096408d81110b0e130c30b86d3048a55640298500802b00dc01280150086004432781770ba215f2021c015006e011c3724015800a5b2c0128767001a1f3c01b814b04061b8400a804301f209ec3444043804a1d9c00687cf006e00140a580150dc25b2c101871507ba0c9c1a286b308865a84021836b0d11010e3b38227023e5aac18e874d124656fc3c3403d804e00ac2be4037804a1d9c0028327006e49e493f836700731ccc4bb86d10db60c9201bc0250ece00340028327007249e4a1c8347047a08dc01b804327f61c5c313812f007a15ec2bc85f91f660f3c22787870e9e018625486e4808708dc11e856f0ada15c40fc92110c9a24847d94037800a0c9c01c8347287200943b3800d07d605fc01b96d50e2e585409786e50aae12a201cc0052d9601840218039004a1d9c00687cf0ac20284288808b0f2a34e469f87af00ed00e60218061000a5b2c0128767001a0c9c2b6857107ba1f3c00882292a6652cc185837f010200e4bc989bb0b9e5d8a040c19f040638cc047951880cb089c0fc404f81de3efa021c061000a5b2c0128043009e06dc4df94ec809f1c4c0028061004a1d9c19380430b0e02842bc96cb04061e74359804f04f639da021c0610086189c4154043800a5b2c0308025001a15bc2b888f70dc210dc021807f0749010e07587670dc2021434c80052d96080c193834b00ca089c021893d2d5607e2032c005068a0dac73b4061804a001419383eb00ca01840a8834680c3019400280250ece09ec1f58327010208ec0448005014a0194b658c4700c102960028327004a1d9c1f580650102090ca9996d52c2a0f74006827b029a1f34072855d0dc2001419393b5010a07ba030c005004a1d9c13d832707ba0fac03280812a6600340a6819d2d960294882831d21421e4c3708e330c520182052c005064e00943b383eb00ca0204415827b07ba52cc1be87130dc202943338630814b00143c383dd064e00943b383eb00ca0204a5982432a665b54b0a800d04f65b2c9da80850e9601f41558115019d020638988a50d66)))) (q (q (ReplayFast.packedGroup 6 0xee3c895610b3a1e4c3784037af261d0405f40258daa007e3a5807c801b025449e8036800f1c340034009945e252a003d7710611000e00283270006001c1ec95972b2a49fc3c594c30c8e037a003c003000a0c9c003800924fe0d9c01d801f068208f400686c30239007e003800500060024012914927ba00ec7b583270d861b6c4b895d5003d00ee0028007001249fc1b39278804b0c9c88c8959076a16cc065400d8d8625c2004c003000a0c9c0038a190012003411b823f047a3dac4bb93fb0db603e40058025067e0de484e8149128a00cc48d859101a6597c03e40258012003411f8003000e1ccc36d800b01f225dc00280110c8e18147b5820324fe08f411b8327143249e401283690d12034c101891b2cbe32b4360815a801b00240018005000e0f8c7b5897724fe1ccc10180110db61d9c34280f9267605dc02b805b2866342c1b48688801300240068005000e0c9c01d86db1306001400189770e6600443b38f6b24fe0c9c00595d512da111402192d9242a3d5a021d09d102d00ee002800700060d144bb927f0e660da400886c11ead0046b3a85b10da10026002800700060c9c4b880690d220044004891f0bd602543d04011800a5004001836f000e0c9c4b8869100d22864008833329ba246c03f40379ec224a2009c9bf299500363698007800e003410a928512a10036002800d000e0f7437d825e801b001c0018005064e25c42b5822101e20302003c003000a0c9c00683dd2eb2001c19f837506f225144b8891b0436029415280130e2e08fc34b80152776210ca1182c90f0a33aa009c21b00ae4cf2003c0032eb200141ee800d006e001c17682a500261c5c165808b012a210a009c00d000e0bb46778037000a5004001832700861c8434b80170096016402896752d4e01dc0098239008d004e10186e5007616b40098786808f000c95d800507ba5d640068007006e010c390801701ca157419382ed19de1a5cb3a96a727aa014402c804b054a5004372874d095216d40238075127a0134089827502c60b92026cd4b1835011e3c98047127a352c2f08bc8808f01ac5a6867d169d010e0068007006e0014a0080032eb21c4c02186e124de25b40238203274a5d6467784750e26123c359883b2d7e4b6409e8789002e014401d4047891e13e2021c00d000e33bc01b8003289e5d6426880431056536c31340459d06120a021c00507ba0bb4152940100064aec9cc8641274a1e6c3898cef0dc23fc44c8967d0b81001e01b800d000615ac09d82f1000e1c5c4db8352800f003400293a5000e4b6400183dd2eb200dc1938971008600540728045021a5c4c17d891b2e8e50041b782030a3a52a43a987830b22011cbc9811309b60b92023c7931276011c0ef40078006001401b832712e2010c00a8006808b00dc0028003064e25c4021801512360034ba393a528020dbc101800725b20f74bac80e50dca16b47ab849f021d001e002878b0c52000c3c4871f064e0df409f80370086246c0069747274a0dfca00836f04061474bac8971295219e4096803b0e9601c40039793061e044c0bd87d3115222fc34d951b11ba091a003c0451276001c3c980478f225584a8d820d1935001e18087912a36548c6818c9b1a4a0a2400340458f262d0c5a78b49118e53fa021c0052802000c1b780370a3a003409d8135064e25c40768044806f0014a0080032eb20f74006812d064e168c496870b0e5a1ff407292bb0f0e18a402182ed008e027418c96a327061f3c2558679006e416c2ca844d00da564404794e6806f0134226809f006e08bcac8404d8f261e4448a4043864e25c434a8332806f018c5eb400d8006001419396cb001a00dc1a3823d046e01341ee975927f60184027862727aa020401584f7008602c2040c025137e02e2030c5a3125a1ff4012c033004a0e3a026c037000a0c9c1a38237047a49e4b658003273219041b497590b7e48049dd838f08ea034c2ab84b4806f003400296cb00060c9c0088229009e00dc3278061009a01242b08081089a026c82d825d0bb6534204dc85129c622bca6888850b0a1ebc3ca825d00c502062ca80a280ef573c307837c809b0014001804f00c25b2c101817707ba5264114870b02461cb49c187cf01361e1c2558679009a18a493c836900ee113473b806d011e517a03bc5950101018632780050006013c1ee949904525d64b65832725764e6432080610e3e1cb42a792790f3654ccbc185bf08a611d42ab867524ba07fc08180770152122c08940a9891636a203bc0770f262afc278876f072901de3c9848b178e33f446a8aa8806f000c002804f033a0044b65800d006e034c0ff80a900ee02e64da8a23124e28fc4338a4c80ef0254a6780771c6502a695d86410e9619d2051c793126e1e44a8d867d12a5027e34e808fa9a2563445385650f59018e0318c0e81031e4c3c88952806b055c01a80e1045e0a2405740778dc25752031cbc3011e3002030c6410c3a206a027c64706f622dc93c40378f7200941df400d8006001419389710a3a15ac0069439068e086c012943309ee28f4523804901324e0a012c19d10790036001856b000a0c9c4b8801104360034122864f009203441f3400d8ad6001419389712d96030a001c00500060c9c23083d92b2e5c0c1be86c7294e4f6c7f94003801a0014193800300ae) (q (ReplayFast.packedGroup 6 0x461938a7e801f519400140098d260322003c9e100423a7a002c1050599000e00280071356000c9b880030012282c0048015000e00140018327001e286400883dd0c0a5d644bb87170ca2109c249824b046e1ec4097802501a6004c103833f00e6488436d800b0abe01f2012c7172eb22794421962a8027025cb65803c80230c9caf9871b047e0092007c009002a001c0028003064e25dc32884272b7e193427391fb0a52147c36d86d300164ed403e4009802a001c0028003064e0f8c0088619001e56e4009802d00120f7401a864f2f0600c409b82e3263600e2018c64f0c3256e42db80e512ee00c44a38603267623a40858144806b49fc1938341068e0d9c1718038805b000c30c8007000a0c9c65496a71d86191c09b88fd0f1e48041b4927880130c9caf995d90d0a00242bc81b704b228541a385a7108a0cc436b83f705a1004ea0895a10a0900460088015000a0f8c0094025abb21a1420586b28023001c0018005064e009450c89770e6600b417182ff04b20042016c007004a1ccc4bb975924fe00141938a1924f20da41b380110db61d9c47985bc804b00141f18015000e000c1ee89770e6656fc088864d040e1e0429481790662068400c802f017a072a00ac007000a000c00a83d92b2e0cbc35887890d8e024200ac0031fa200140018007002a4dc430f80250c9e05dc02389771ed618f42be81a104d24cea012c3630c3e0c9c1a09411068e04dc658927f12ee3dac1b380390d220b8c347809501a6072c95b86db0cd6049a00ac6d3000f00140018327008608a4003801527560f64acb832f2b2a11841ab81910506085c35887b9148e0a04b1f80c7071e547405b87890e3e00942ca978d015e1af2012c02500ce00b43ca8d391a56582c684402d8d163692012c7912ac253443c98d032c16349200ac00326e2001c021800500060c9c1ee94b3002a04cc19f83792cfe5d64012802d046e4fec3d881c501f6210c01580490b662482016c015000604e40028327004a010c1ee94b3067e0dd41ea8137025a001c028933b0ac2166401b4025800a010c00a833f000604dc09c8133000e0144026800501a647ec193804307ba52cc1ba83d5299608fcb55802b047659fcbac86af0dc2596c529855f00fa087a00ac0050006010c00383dd004a00540168027005e19c40bb87b10ca21c5c09787c50dca14b448184a8802b0014001804b0f02010c01a8007046e1ec4097823d0c46186401296cb00a20f74a5983270dca00ec0d080150ece0e3c01ec09501a6590a00ac76d009200540a093bb0a5a12a201dc9a1079e013c3b685c7007a00ea027c015028200ee2d684a8806b000c02586230c321e0401280052d96010c003805107ba52cc193864f2d660124125857d009e00ec372852d006900ee3fd9701135d00d63728561095216c43c3871f0e9a00ec82d8595006900ee01d80e90226546cac697930e8225ca025c025000a000c0218007064e4fec3c180310096193c024860310510096002804300b200943539650804b000c0028043000e0144b65823f0e2620ac30c83dd064e1abc370802480b3000c4158619008608fc00296cb000e014402780052d96010c11f8713000e000c415861904760c9c02883dd148e1b843dc802581f2076c08880250f0d01461ee94b3064e187c7e8882b0c9e05dc0248051026e0cfc1228593005233c2028c61f278600c4025860313c5013619f823b047e0c9c3dc804d13f1013e04a80d3040e26ba026cc430111001e0028a070086000c002800707ba4dc49c6870b125a1cb430c8787013a526c250404b834200c2003c04b064e57cc11f823b0d0e5dc41f1800712961db40178133025218fcad9862511ed012e193861f266213f4388870d02ee012c09b833f048a4c6c014834d2cfd012e30f93c30062068431e857f0e7e1f52023c1770c3e04e428280f6808700140018327068e010cacb959508c206ec0da81b90d6227bc9d5829b0b460ffa021c003000a0c9c1a394110086011c1ee86bf26ea4fec38b8365063218643d882f1108e5d6407240478086000c0028327068e04dc099871126e24dd43968f590cca1c043b684150a79010e0018005064e0d1c09694112802010c02393710d4a0134025804f00a218647ac88972dce028432981b90ea63d82028c03729a21594ac6404f800a0c9c3b6856100860134025800328224dc40238347025a500401b4035806a5e4a025c00326e200141938347026e04cca0894010096532c517404d800a000c9b88043064e0d1c09694112802013402786790b2a1e44ab094d10f26227c681404f800a0c9c3b6856100064dc4023804d00860d1c096941128021e44ab087930de202fa026c00500064dc40218327068e04dc09994112802012c4df8a2e80971c4c370964f0d65011e0019371271a186428d40438006001419394110c3e010c9c68047049200543b68a5f0079011e0218003000a0c9c1a3941126e2187c9c683dd2daa4cc409b8133025a0d041bf940119e2278c33486290c7a017c02886790ebe011c025804d197e220c43e88ad24be013c0899549064501460239567009601342c2887d24be013c44f8112809f37b46ff8e152a0236a2026cdc31ba230046c98cc901e6375a025cb71173e2e94aa98b7e808f1e4c15a875b0efa239c43f88910b0a2d6a021d6b10005) (ReplayFast.packedGroup 6 0xc4417782c680130ca4909800900061504007871709265d6401440098d321ad456b94370652343c50d80030a820024200826325ae31a437d820319de5a3c0f586972022236c3f08e7c801350dc00485fb0be1013e36c845a809b2ddcaea8d550db2371ca32867b18d209343bb827d1006200445488b30d3e1204bc8404982f21e0a023c77f000500be017803d007100be35591410cea11f401d91c708fa111c017847d088e1b94362801e805f007c0418ff10efe00bc2ba85bb277a4b52022c045008e3a342428e8e808f121c24490ee808b439c744849121d1010e1cb800c807300ec005402781f2011a012c025072e01143718042804b1b641cb8e83067e009c3fd896d25ae4adc95880d7020e098c24f84a5004a45fc894826722b500960af8039004a099c81a4027872e4b5c0134045808a515c7f1404582d605d471f4043810a25b400c92d50086054c0af8fe280873e740b5905880830a041504001800200f637180028003000c36f901d00a6015c00080410086035ca0294990262042401e40438046085c04c81d100860a74b4f87310761010e140870b02421d62020c61f271a5a7cb03940480034074020894100ae006410b8001053a5a7c071870b1c6d0006104937108521b649a2965f00024b542df4041a03a015c02980d702165014a4c803d838e0ecc091403982be05ac81492d71f9100d673b8f91006a1c940b58e50806b3e4441f8e3480531b8c0064025804a411c8258f2100824112012c15f0049009e24b820a804b43447a490cd0082433a010c9f31279005601c8b78801b008c1ce86d9000100165a28b4d16862d3c4878b4880030004011839d000a1fcc19f87c72756036c1ef8017010a00a413080dd01320314b55800d08ce25fc998400580024eac01180db07be009c0a78017010a034c04a809703fe001473b84971f22386c484890b07862432002c00100460e749d58017010a001406d83df00421b7c00a402192fe515200ac02300024eac00b8085000a246c7ff80dd01a6157c01e897d13d227b44cf89f1002a2442002c0d303fe009c0a78017027a010a000c04d00020cfc0129371000a194431190af0b350016000802526e20134223833901f2013c024800500421d2c7ac8050804b000419c804d004a246c0b38001067e0094a1f891b067203e40268a5712d611dc0058045009100960008339009a015401a834f00020cfc07c8023004a080c021403580020ce4026803500aa246c0b3405580b64d6201ac001067e0ce407c8023009a015448d943f12d6002c01a804880ab000419c80f900460134012800b00924d0c3a587870a3e193430b8060804b000419c80f900460134005800500b1000600080d5000200944b68c2280631d3c5164025800201545ee8031287e47842469437004a008c01a8621088210c48f9934d0ece1d2c380845b0d4a019201ac035059d0156018800100aa16449a140558062000448d80252e52013c6308045803e0142018c023004a0004027804d007a50dc5ee848d0062188422091f3269a07e448e85231d7d00c65ee935d287e50dc011820323ae4cfc0a7819f1cee09845ee820304e200fc01884ff17ba0154bb69437068e04c405d403f8bca5c1a01ec33b0276012448d9620804b0094000861b2685009601180010c364fec6288045009e013403e84190cee106c06b80fd0212098c0129437287e12341ef87590a4604c438f8231007e04ac49e803d1ec22d4c49793f9161500fe2e9803f1a962c22012c33b027613dc0a5844a8003013c026800126e2011c223802500be5ca400f93430c3201463c38035ab7e597a012c04d00024dc42238047009e008630f933100460014196832906764d0c012807c800b1d440244001809e013401a9437000a014404381070206234c3fd96a1010a00640cc80d700360a74082800100c63d84010406380022b52028c03500a2008c1018347065a053c0214061888e01849a1805f974e01f2028c04f009a008c022814b088e01643a8807c800b00d4a1b804f004601349fd8717000a1bec1a3876900be01845d3805100fa13d427683e50f41014638b805080c3111c3138ba70b6e01f400f855f04ca1e2202fc717004601348ea844700b3011403e801f00bd0116a3684792e52257201ac04f009a008c19d896d088a33bc176847704c20164030820308ce012400f80352686454449e804480c3013c026844519de11dc4b6833b0092007c434405fa3ce1e1a02cc96d06761c5c024805900a3289c02840598e2e06b402440518eae0b32002c7170009013e026800a808f25b43fd8087008e50dc1a381030c320462010ca89150a2a2c0108a82800b1fec0028086809b008c36f839c807b24f401e4025a8da009433781a12b65012e06b93788093076c03e40478ff658dc04340439cee58647c88ad503d6273201fc93d00f609c46188e3b02b25c6201eccff05c209e4095817305a60abc01f823516020f0c57f40319c3600c4243893880771b7c0014039969a29d459d96df171900de36c8002806b54ec3ab8c408003000449c847f0063069484281a51e823ed2016c0011c66120449c4025a8da5bfc23b84110c11008621184570eea48dc92988830c5222e43c3871f0a1d0026387829702da02d40598009012a235c515889d0242130438240158b9e3512009c2230669))) (q (ReplayFast.packedGroup 5 0x5c01580d301b64eac8fd89790e961b8c7f88d4c80131c2c3c0800926e2000c0238397211e1b8c3a88745001a009c02693bf12fe35343c3828104ca018ca3e8207009100169b880010006011c1cb908f26621e0c7ac804f0c46003ca1b834705ba1b8c03080270016001402b806e801f4dc4023833b00061e0c3118cb1026e0e5c96b804f2662002400086e30052018c042800b15223d5cbac801f1a9a0bfc3cf8701009601041134009a6e2000402380030e2e4f042ee86df00120cec35f803125621b8c0318d4c8013000c000871727f6011c1cb937100be423ca1b8347106625e400993ee800b001401c879500122e2c5c9890f172d00060018047072e423c19f803526e21fcc01e800d2eb2250c007855f245204040e786d90002016411f874b005d0006007803d006a4dc40018047072e00344a197590abe0404914908f0d060cfc000803b0c9e05dc3cf9383135d003e0018035008e00f407c800f067e1fcc01b400f808e0ce40078002806b000c02380350672003e27b86e300b61b7c007403580aa00d201bc0470672000c1cb800d00c600da02ac0470672000c847931503fe042c01d86e30016018c03e4035806a00f40018047072e4f9419c800d00c626a4b6d819a806b011c19c833f00060e5c01a96072756440401e800d00c6015449587a9268650cc87c862680ab011c19c8003072e4eac01e800d00c603e401bc07d006d00d600186e3006900e63ca8b6a806b011c19c833f00060e5c84780f900c600e403e801f0dbe4d0c3c4897900aa05dc94a803480c7000c0238397001a5d649dd86d908e901863a6878905d225e202fc71701ae5b7418887390eb2199c371965e80bb18847eb856b11c6566a029d0fb12da50ca019c33b09ee0b7c48d957e805f4fec38b87890f0e00cc4bc948505de1d64371802e80674fec3c0960706521e1c371800d0aee5d644f292d5108602b43ac80530fba00cc11b82cc80b31b8c38b97590e5a048c3c388430eb21f7407d87bb05de20ca02bc5e50bbe0022021c56b00861dfa02ac2f7028d014e2ba805c80a3177c52c404da4e6194400682b0806f0234005402f8fba0b22011c74b005d003e1e595588013000c0048327072e0d04114800e8013008c00186d91b8e00ec6e2805117f60024114804c801f00dc011800f009b343c634805322165a3c0288bfb047e08f401e8b771b8a3554042807b009a3ada011c03d004501460018051211e343a028c3e129a22ddc180805118d2014c15386df0db237146e3968f045e55dcaba405387022dda028d4652add002633d800919822ddc68794d108021c5c63483810786024c38f878912f2) (q (ReplayFast.packedGroup 4 0x190401192ba800f00ec00186e30016011c1cb80050002423c10180090026001c3ab8061065250dc031803300f9001e0018047072e1b6422d8001211e00141018009002624f4371800d2eb200ec00580072742018c23a833b14ae015a003c93d072e00340088007090212241a380331d8e3abc1338e9c8027000c02383970dc60034bac803b00161b640028001211e280c4b680852d4250dc00e87ff033a11d401640098006011c847800504060e5c371800d2eb21b6422d803b00160004004800f030e4b04501896d010a021cb508053026250dc00d801d01ce099402b87ff033a1ec423a83f11eaa42f484380a72195003e01d80030dc6002c0238397211e1d5c0308f71008a0ca403140098006011c847800504060e5c36c845b0dc600340008009025a05ac0a994370ffe01840ce893d2582280c04280870262006c00c80e704ca1ec496a802520863cac81780a7201900260018047211e001410183970db2116c01d86e300160034000800905f6003c96b896d0041003e03d800f1f96099c7e9400f80ae179402997071c7100260018047072e1b6422d803b0dc6002c0028001211e0024a1b80611fbe00fc7e640098076000c371800b008e0e5c19d92d712da00cc031858b2e39001600186df26e2000c0238397211e00243c180050c46) (ReplayFast.packedGroup 3 0xc8478047072e0004002803b0dc61b64006800b08b65d640048203000e3a0c00780110262004c02b85e5120201745b58b93172e1e042108759214a2e2c38f8972802743bc85e90d321920b4c0098a032d423d5487284e10155004e02293a1089100460018047211e00141cb86e3001a002410180071d06003c36c845b0076002c00092c10e961e24bb58011033a25e402582ef12364c8402b8e8f217a434c8649087002a432c03c88c725660aa43ca8b0700a25c1a008c003008e0e5c371800d0e965dac3a88009000a0004b038329275650dc3c180630f52117c02186268013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40410 : (runProg 6 (evenMask 217) (s40410,get4 s40410 0) p40410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h79 h84 h90 h94 h108 h116 h120 h123 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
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
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40410 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3508,Z7174,(R u1 Z4 1)⟩,⟨(R (R Z806 u76 76) u79 79),Z4508,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u1 Z1666 1),Z5275,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2332,Z5828,Z2332,Z2332⟩⟩,⟨⟨(R Z189 u76 76),Z3710,Z7299,(R Z189 u76 76)⟩,⟨(R Z996 u52 52),Z4926,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1820,Z5486,Z1820,Z1820⟩,⟨(R u57 Z2521 57),Z6782,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3918,Z7496,(R u71 Z364 71)⟩,⟨Z1193,(R Z5060 u84 84),Z1193,Z1193⟩,⟨Z1975,Z5600,Z1975,Z1975⟩,⟨(R Z2766 u125 125),Z6889,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u12 Z572 12),Z4330,Z7706,(R u12 Z572 12)⟩,⟨Z1399,(R Z5157 u84 84),Z1399,Z1399⟩,⟨Z2138,Z5696,Z2138,Z2138⟩,⟨(R u126 Z3207 126),(R Z6997 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,Z7202,(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z4582,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,Z5308,Z1724,Z1724⟩,⟨(R u126 Z2391 126),Z6718,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z263,Z3757,Z7334,Z263⟩,⟨Z1073,Z4972,Z1073,Z1073⟩,⟨(R u116 Z1856 116),Z5517,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6800,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z424 65),Z4104,Z7523,(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z5093 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2013 71),Z5621,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2837,Z6906,Z2837,Z2837⟩⟩,⟨⟨(R Z651 u79 79),Z4380,(R Z7759 u108 108),(R Z651 u79 79)⟩,⟨Z1458,(R Z5183 u84 84),Z1458,Z1458⟩,⟨Z2196,Z5733,Z2196,Z2196⟩,⟨Z3326,Z7046,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,Z7232,(R u1 Z42 1)⟩,⟨Z909,Z4650,Z909,Z909⟩,⟨Z1756,Z5438,Z1756,Z1756⟩,⟨(R u127 Z2433 127),Z6740,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z298,Z3805,Z7412,Z298⟩,⟨Z1114,Z4995,Z1114,Z1114⟩,⟨Z1900,Z5544,Z1900,Z1900⟩,⟨(R u116 Z2642 116),(R Z6825 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4154 u84 84),Z7573,(R u12 Z496 12)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5115 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2058,Z5653,Z2058,Z2058⟩,⟨(R u127 Z2868 127),Z6927,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z691,Z4430,(R Z7827 u108 108),Z691⟩,⟨Z1553,Z5231,Z1553,Z1553⟩,⟨(R Z2241 u123 123),Z5764,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3384,Z7074,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3661,(R Z7268 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),Z4716,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1791,Z5460,Z1791,Z1791⟩,⟨(R u64 Z2473 64),Z6757,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u71 Z329 71),Z3841,Z7450,(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z5023,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1937,Z5572,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6859 u108 108),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u12 Z554 12),Z4212,(R Z7608 u108 108),(R u12 Z554 12)⟩,⟨Z1366,(R Z5134 u84 84),Z1366,Z1366⟩,⟨Z2083,Z5673,Z2083,Z2083⟩,⟨(R u57 Z2946 57),(R Z6955 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4474,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,Z5251,Z1606,Z1606⟩,⟨(R u12 Z2258 12),Z5796,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3449,(R Z7133 u108 108),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3515,Z7178,(R u1 Z13 1)⟩,⟨Z811,Z4528,Z811,Z811⟩,⟨(R u65 Z1692 65),Z5285,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2342 u125 125),Z5839,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3716,Z7307,(R (R Z193 u76 76) u84 84)⟩,⟨Z1032,Z4931,Z1032,Z1032⟩,⟨Z1827,Z5492,Z1827,Z1827⟩,⟨(R u121 Z2541 121),Z6786,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4064,Z7503,(R u71 Z368 71)⟩,⟨(R Z1205 u56 56),(R Z5064 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u7 Z1984 7),Z5606,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2771 u125 125),Z6893,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z620,Z4344,(R Z7719 u108 108),Z620⟩,⟨Z1403,(R Z5163 u84 84),Z1403,Z1403⟩,⟨(R (R Z2162 u46 46) u58 58),Z5708,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7018 u108 108),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z7206,(R u65 Z29 65)⟩,⟨Z864,Z4598,Z864,Z864⟩,⟨Z1734,Z5421,Z1734,Z1734⟩,⟨Z2401,Z6723,Z2401,Z2401⟩⟩,⟨⟨Z269,Z3776,Z7342,Z269⟩,⟨Z1077,Z4980,Z1077,Z1077⟩,⟨(R Z1866 u108 108),Z5523,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2596,Z6806,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z431 65),(R Z4124 u84 84),(R Z7535 u108 108),(R u65 Z431 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5098 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u71 Z2021 71),Z5628,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2851 u63 63),Z6912,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z657,Z4394,Z7777,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),Z5210,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2207,Z5741,Z2207,Z2207⟩,⟨Z3337,Z7052,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,Z7242,(R u65 Z62 65)⟩,⟨Z919,Z4660,Z919,Z919⟩,⟨Z1760,Z5444,Z1760,Z1760⟩,⟨(R u127 Z2441 127),(R Z6744 u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z312 7),Z3818,(R Z7419 u108 108),(R u7 Z312 7)⟩,⟨(R Z1126 u94 94),Z5000,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1908,Z5549,Z1908,Z1908⟩,⟨(R u116 Z2649 116),Z6832,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z535,(R Z4164 u84 84),Z7581,Z535⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5119 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u120 Z2064 120),Z5657,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 Z2908 120),Z6935,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z701 u94 94),Z4442,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1574,Z5237,Z1574,Z1574⟩,⟨(R u12 Z2246 12),Z5770,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3390,Z7086,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3668,(R Z7279 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z972,(R Z4908 u84 84),Z972,Z972⟩,⟨Z1797,Z5466,Z1797,Z1797⟩,⟨Z2484,Z6763,Z2484,Z2484⟩⟩,⟨⟨(R u7 Z335 7),Z3860,(R Z7470 u108 108),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5036,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1951,Z5582,Z1951,Z1951⟩,⟨Z2731,Z6866,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z558 12),Z4224,(R Z7623 u108 108),(R u12 Z558 12)⟩,⟨Z1373,(R Z5140 u84 84),Z1373,Z1373⟩,⟨(R u57 Z2102 57),Z5678,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2962 121),(R Z6967 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z769 12),Z4480,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u64 Z1616 64),Z5256,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u12 Z2262 12),Z5802,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3455,Z7147,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,Z7189,(R u1 Z17 1)⟩,⟨(R u1 Z830 1),Z4546,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1700 65),Z5292,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2347 u125 125),Z5848,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3735,Z7311,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z4954,Z1051,Z1051⟩,⟨Z1836,Z5499,Z1836,Z1836⟩,⟨(R u121 Z2548 121),Z6792,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z387,Z4076,(R Z7508 u108 108),Z387⟩,⟨(R u120 Z1212 120),(R Z5068 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1992 7),Z5611,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2807 126),(R Z6897 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z631,Z4354,Z7741,Z631⟩,⟨(R u12 Z1413 12),(R Z5170 u84 84),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2180,Z5713,Z2180,Z2180⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7038,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,Z7215,(R u65 Z33 65)⟩,⟨Z883,Z4616,Z883,Z883⟩,⟨Z1743,Z5427,Z1743,Z1743⟩,⟨Z2423,Z6731,Z2423,Z2423⟩⟩,⟨⟨Z288,Z3783,Z7356,Z288⟩,⟨(R (R Z1098 u30 30) u54 54),Z4985,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1879,Z5527,Z1879,Z1879⟩,⟨Z2605,Z6811,Z2605,Z2605⟩⟩,⟨⟨(R u12 Z453 12),(R Z4138 u84 84),(R Z7548 u108 108),(R u12 Z453 12)⟩,⟨(R u121 Z1276 121),(R Z5104 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2030,Z5634,Z2030,Z2030⟩,⟨(R u120 Z2855 120),Z6919,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4408,(R Z7799 u108 108),(R (R Z677 u30 30) u46 46)⟩,⟨Z1485,Z5218,Z1485,Z1485⟩,⟨Z2226,Z5753,Z2226,Z2226⟩,⟨Z3352,Z7060,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,Z7251,(R u65 Z66 65)⟩,⟨Z940,Z4678,Z940,Z940⟩,⟨Z1764,Z5448,Z1764,Z1764⟩,⟨Z2459,Z6749,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z317 7),Z3824,Z7439,(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5008,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1920,Z5557,Z1920,Z1920⟩,⟨(R Z2665 u123 123),Z6839,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4176 u84 84),Z7589,(R (R Z544 u76 76) u79 79)⟩,⟨Z1349,(R Z5125 u84 84),Z1349,Z1349⟩,⟨(R u120 Z2070 120),Z5663,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6939,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u7 Z707 7),Z4450,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1581,Z5241,Z1581,Z1581⟩,⟨Z2250,Z5777,Z2250,Z2250⟩,⟨Z3430,Z7100,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z141,Z3677,(R Z7287 u108 108),Z141⟩,⟨Z978,(R Z4912 u84 84),Z978,Z978⟩,⟨Z1808,Z5474,Z1808,Z1808⟩,⟨(R (R Z2503 u108 108) u128 128),Z6767,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z3864,(R Z7485 u108 108),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),Z5042,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1963,Z5590,Z1963,Z1963⟩,⟨(R (R Z2741 u54 54) u61 61),Z6875,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z562 12),Z4240,Z7646,(R u12 Z562 12)⟩,⟨Z1381,(R Z5146 u84 84),Z1381,Z1381⟩,⟨(R u121 Z2119 121),Z5683,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z6976,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z774,Z4488,Z774,Z774⟩,⟨Z1640,Z5262,Z1640,Z1640⟩,⟨(R (R Z2316 u46 46) u61 61),Z5809,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3477,(R Z7154 u108 108),Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,Z7193,(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z4562,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5299,Z1706,Z1706⟩,⟨(R u126 Z2384 126),Z6713,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3741,Z7327,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1064,Z4960,Z1064,Z1064⟩,⟨(R u116 Z1847 116),Z5512,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2560,Z6796,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z415 65),Z4088,Z7515,(R u65 Z415 65)⟩,⟨(R u120 Z1224 120),(R Z5089 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u7 Z1997 7),Z5617,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2815 126),Z6902,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z646 u79 79),Z4372,Z7749,(R Z646 u79 79)⟩,⟨Z1427,(R Z5176 u84 84),Z1427,Z1427⟩,⟨(R Z2187 u122 122),Z5723,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3318,Z7042,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3606,Z7221,(R u1 Z37 1)⟩,⟨Z897,Z4628,Z897,Z897⟩,⟨Z1752,Z5433,Z1752,Z1752⟩,⟨(R Z2427 u63 63),Z6735,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z294,Z3789,Z7399,Z294⟩,⟨Z1103,Z4991,Z1103,Z1103⟩,⟨Z1895,Z5536,Z1895,Z1895⟩,⟨(R Z2634 u52 52),Z6815,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4146 u84 84),Z7568,(R u90 Z485 90)⟩,⟨(R u90 Z1316 90),(R Z5108 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2052,Z5641,Z2052,Z2052⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6923,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z683,Z4422,(R Z7812 u108 108),Z683⟩,⟨(R (R Z1496 u94 94) u125 125),Z5225,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2236 u108 108) u123 123),Z5757,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3372,Z7069,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R Z7261 u108 108),(R u65 Z70 65)⟩,⟨Z958,Z4696,Z958,Z958⟩,⟨Z1787,Z5454,Z1787,Z1787⟩,⟨Z2463,Z6753,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z322 71),Z3835,Z7446,(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z5015,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,Z5566,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6852 u108 108),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u12 Z550 12),Z4200,Z7600,(R u12 Z550 12)⟩,⟨Z1362,(R Z5130 u84 84),Z1362,Z1362⟩,⟨Z2074,Z5667,Z2074,Z2074⟩,⟨(R (R u120 Z2928 120) u128 128),Z6949,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4464,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1592 127),Z5247,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2254,Z5789,Z2254,Z2254⟩,⟨Z3443,(R Z7114 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3694,Z7295,(R u12 Z159 12)⟩,⟨Z987,(R Z4919 u84 84),Z987,Z987⟩,⟨Z1816,Z5479,Z1816,Z1816⟩,⟨Z2507,(R Z6775 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z344 7),Z3881,Z7492,(R u7 Z344 7)⟩,⟨Z1177,Z5049,Z1177,Z1177⟩,⟨Z1971,Z5594,Z1971,Z1971⟩,⟨Z2757,Z6885,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z566 12),Z4318,(R Z7663 u108 108),(R u12 Z566 12)⟩,⟨(R Z1391 u123 123),(R Z5151 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u121 Z2126 121),Z5689,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),(R Z6988 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z799,Z4500,Z799,Z799⟩,⟨(R (R Z1656 u94 94) u128 128),Z5269,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2322,Z5819,Z2322,Z2322⟩,⟨Z3501,(R Z7163 u108 108),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3509,Z7175,(R u1 Z6 1)⟩,⟨(R (R Z807 u76 76) u79 79),Z4516,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u1 Z1669 1),Z5278,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2334,Z5830,Z2334,Z2334⟩⟩,⟨⟨(R Z190 u84 84),Z3712,Z7300,(R Z190 u84 84)⟩,⟨Z1023,Z4927,Z1023,Z1023⟩,⟨Z1822,Z5488,Z1822,Z1822⟩,⟨(R u57 Z2522 57),Z6783,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z365 71),Z3939,(R Z7497 u108 108),(R u71 Z365 71)⟩,⟨Z1194,(R Z5061 u84 84),Z1194,Z1194⟩,⟨Z1976,Z5601,Z1976,Z1976⟩,⟨(R Z2767 u125 125),Z6890,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z599,Z4338,(R Z7708 u108 108),Z599⟩,⟨(R u12 Z1400 12),(R Z5158 u84 84),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5698,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7010,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3551,Z7203,(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z4584,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,Z5418,Z1726,Z1726⟩,⟨(R u126 Z2393 126),Z6719,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z266,Z3759,Z7337,Z266⟩,⟨Z1074,Z4973,Z1074,Z1074⟩,⟨Z1857,Z5519,Z1857,Z1857⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6801,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z427 65),Z4108,Z7525,(R u65 Z427 65)⟩,⟨(R u57 Z1250 57),(R Z5094 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2016 71),Z5623,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2848 u56 56),Z6907,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z652,Z4384,Z7769,Z652⟩,⟨Z1461,(R Z5185 u84 84),Z1461,Z1461⟩,⟨Z2198,Z5734,Z2198,Z2198⟩,⟨Z3327,Z7047,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R Z7234 u108 108),(R u1 Z43 1)⟩,⟨(R u90 Z910 90),Z4652,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1757,Z5439,Z1757,Z1757⟩,⟨(R u127 Z2435 127),Z6741,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3806,Z7413,(R u7 Z304 7)⟩,⟨Z1121,Z4996,Z1121,Z1121⟩,⟨Z1902,Z5545,Z1902,Z1902⟩,⟨(R u116 Z2643 116),Z6829,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4156 u84 84),(R Z7574 u108 108),(R u12 Z499 12)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5116 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u120 Z2059 120),Z5654,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u127 Z2869 127),(R Z6928 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z693,Z4434,Z693,Z693⟩,⟨Z1554,Z5233,Z1554,Z1554⟩,⟨Z2243,Z5766,Z2243,Z2243⟩,⟨Z3385,Z7075,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,Z7273,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R Z4904 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1792,Z5462,Z1792,Z1792⟩,⟨(R u64 Z2474 64),Z6758,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u71 Z332 71),Z3854,(R Z7457 u108 108),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5027,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5573,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6860,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u12 Z555 12),Z4216,Z7613,(R u12 Z555 12)⟩,⟨Z1369,(R Z5136 u84 84),Z1369,Z1369⟩,⟨(R u57 Z2086 57),Z5674,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),Z6959,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4475,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1611,Z5252,Z1611,Z1611⟩,⟨Z2259,Z5797,Z2259,Z2259⟩,⟨Z3451,(R Z7141 u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,Z7179,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z4530,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5286,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2344 u125 125),Z5841,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z194,Z3718,Z7308,Z194⟩,⟨Z1044,Z4932,Z1044,Z1044⟩,⟨Z1829,Z5494,Z1829,Z1829⟩,⟨(R u121 Z2542 121),Z6787,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4068,Z7504,(R u71 Z369 71)⟩,⟨(R Z1206 u56 56),(R Z5065 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1986 7),Z5608,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6894,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z621,Z4346,Z7720,Z621⟩,⟨(R u12 Z1404 12),(R Z5165 u84 84),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2167,Z5709,Z2167,Z2167⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z7027 u108 108),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,Z7207,(R u65 Z30 65)⟩,⟨Z871,Z4602,Z871,Z871⟩,⟨Z1735,Z5422,Z1735,Z1735⟩,⟨Z2402,Z6725,Z2402,Z2402⟩⟩,⟨⟨Z270,Z3778,Z7347,Z270⟩,⟨Z1079,Z4982,Z1079,Z1079⟩,⟨Z1871,Z5524,Z1871,Z1871⟩,⟨(R u116 Z2598 116),Z6807,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z436,(R Z4130 u84 84),Z7540,Z436⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5100 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u71 Z2022 71),Z5630,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 Z2852 120),(R Z6913 u108 108),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z663,Z4396,(R Z7778 u108 108),Z663⟩,⟨(R (R Z1471 u30 30) u61 61),Z5212,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2209,Z5743,Z2209,Z2209⟩,⟨Z3339,Z7055,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,Z7243,(R u65 Z63 65)⟩,⟨Z922,Z4666,Z922,Z922⟩,⟨Z1761,Z5445,Z1761,Z1761⟩,⟨(R u127 Z2444 127),Z6745,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z314 7),Z3821,(R Z7430 u108 108),(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),Z5004,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1911,Z5551,Z1911,Z1911⟩,⟨Z2651,Z6833,Z2651,Z2651⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4168 u84 84),Z7582,(R (R Z540 u76 76) u79 79)⟩,⟨Z1341,(R Z5120 u84 84),Z1341,Z1341⟩,⟨Z2067,Z5658,Z2067,Z2067⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6936,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R Z702 u94 94),Z4444,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1577 u63 63),Z5238,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2247,Z5772,Z2247,Z2247⟩,⟨Z3424,(R Z7091 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3670,(R Z7283 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R Z4909 u84 84),Z973,Z973⟩,⟨Z1799,Z5467,Z1799,Z1799⟩,⟨Z2489,Z6764,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z336 7),Z3861,Z7474,(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5037,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1952,Z5587,Z1952,Z1952⟩,⟨Z2735,Z6869,Z2735,Z2735⟩⟩,⟨⟨(R u12 Z559 12),Z4226,(R Z7627 u108 108),(R u12 Z559 12)⟩,⟨Z1375,(R Z5141 u84 84),Z1375,Z1375⟩,⟨(R u121 Z2112 121),Z5680,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),Z6971,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z770 12),Z4482,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1627 u30 30),Z5258,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2295,Z5803,Z2295,Z2295⟩,⟨Z3456,(R Z7148 u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,Z7190,(R u1 Z18 1)⟩,⟨Z833,Z4548,Z833,Z833⟩,⟨(R u65 Z1701 65),Z5293,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2377 126),Z5855,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3737,Z7314,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z4955,Z1053,Z1053⟩,⟨(R Z1843 u52 52),Z5501,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z2550 121),Z6793,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4080,Z7511,(R u1 Z389 1)⟩,⟨(R u120 Z1217 120),(R Z5069 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u7 Z1993 7),Z5612,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6898,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z632,Z4356,Z7742,Z632⟩,⟨(R u12 Z1414 12),(R Z5172 u84 84),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5715,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7039,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,Z7216,(R u65 Z34 65)⟩,⟨(R Z885 u26 26),Z4624,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1744,Z5429,Z1744,Z1744⟩,⟨(R Z2424 u63 63),Z6732,(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨Z289,Z3784,Z7357,Z289⟩,⟨(R (R Z1100 u30 30) u54 54),Z4986,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1888,Z5528,Z1888,Z1888⟩,⟨(R Z2611 u122 122),Z6812,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4140 u84 84),(R Z7557 u108 108),(R u90 Z472 90)⟩,⟨(R u121 Z1277 121),(R Z5105 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2035,Z5636,Z2035,Z2035⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6920,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4414,Z7800,(R (R Z678 u30 30) u46 46)⟩,⟨Z1487,Z5220,Z1487,Z1487⟩,⟨Z2228,Z5754,Z2228,Z2228⟩,⟨Z3353,Z7061,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,Z7252,(R u65 Z67 65)⟩,⟨Z942,Z4680,Z942,Z942⟩,⟨Z1765,Z5449,Z1765,Z1765⟩,⟨(R u64 Z2460 64),Z6750,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u71 Z318 71),Z3825,(R Z7440 u108 108),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z5010,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1921,Z5559,Z1921,Z1921⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6841,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4182 u84 84),Z7591,(R u12 Z547 12)⟩,⟨Z1352,(R Z5127 u84 84),Z1352,Z1352⟩,⟨Z2071,Z5664,Z2071,Z2071⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6941,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z710 7),Z4454,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1583 127),Z5242,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u12 Z2251 12),Z5779,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3433,(R Z7103 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z153,Z3689,(R Z7289 u108 108),Z153⟩,⟨Z981,(R Z4914 u84 84),Z981,Z981⟩,⟨Z1813,Z5475,Z1813,Z1813⟩,⟨(R Z2504 u128 128),Z6768,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z3866,Z7489,(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),Z5043,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1965,Z5591,Z1965,Z1965⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6878 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z563 12),Z4246,(R Z7648 u108 108),(R u12 Z563 12)⟩,⟨Z1384,(R Z5148 u84 84),Z1384,Z1384⟩,⟨(R u121 Z2121 121),Z5685,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),(R Z6978 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z777 12),Z4490,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1649,Z5264,Z1649,Z1649⟩,⟨(R (R Z2318 u46 46) u61 61),Z5812,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3489,Z7155,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,Z7196,(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z4564,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z5301,Z1712,Z1712⟩,⟨(R u126 Z2386 126),Z6715,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3750,(R Z7328 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1067,Z4962,Z1067,Z1067⟩,⟨Z1848,Z5514,Z1848,Z1848⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6797,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),Z4092,Z7516,(R u65 Z418 65)⟩,⟨(R u120 Z1228 120),(R Z5090 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u71 Z2007 71),Z5618,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2816 126),Z6903,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z647 u79 79),Z4373,(R Z7750 u108 108),(R Z647 u79 79)⟩,⟨(R u90 Z1433 90),(R Z5178 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5725,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3319,Z7043,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3610,Z7222,(R u1 Z38 1)⟩,⟨(R u90 Z899 90),Z4636,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1753,Z5434,Z1753,Z1753⟩,⟨Z2428,Z6737,Z2428,Z2428⟩⟩,⟨⟨Z295,Z3792,Z7400,Z295⟩,⟨Z1105,Z4992,Z1105,Z1105⟩,⟨Z1897,Z5538,Z1897,Z1897⟩,⟨(R Z2635 u52 52),Z6817,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4148 u84 84),Z7569,(R u90 Z486 90)⟩,⟨(R u90 Z1317 90),(R Z5109 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2053 u56 56),Z5643,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u127 Z2862 127),Z6924,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z685,Z4423,(R Z7814 u108 108),Z685⟩,⟨(R (R Z1497 u94 94) u125 125),Z5227,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2238 u108 108) u123 123),Z5759,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3373,Z7070,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,Z7265,(R u65 Z71 65)⟩,⟨Z961,Z4702,Z961,Z961⟩,⟨Z1788,Z5456,Z1788,Z1788⟩,⟨(R u64 Z2464 64),Z6754,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u71 Z325 71),Z3837,Z7447,(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z5017,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1925,Z5567,Z1925,Z1925⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6856,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u12 Z551 12),Z4204,(R Z7601 u108 108),(R u12 Z551 12)⟩,⟨Z1363,(R Z5131 u84 84),Z1363,Z1363⟩,⟨(R u120 Z2075 120),Z5668,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z2940 57),Z6950,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4470,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1594 127),Z5248,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u12 Z2255 12),Z5790,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3445,Z7120,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3696,Z7296,(R u12 Z161 12)⟩,⟨(R Z992 u52 52),Z4922,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1817,Z5481,Z1817,Z1817⟩,⟨(R u57 Z2509 57),Z6779,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z361 71),Z3898,Z7493,(R u71 Z361 71)⟩,⟨Z1182,Z5052,Z1182,Z1182⟩,⟨Z1972,Z5596,Z1972,Z1972⟩,⟨Z2758,Z6886,Z2758,Z2758⟩⟩,⟨⟨(R u12 Z567 12),Z4322,Z7691,(R u12 Z567 12)⟩,⟨(R Z1392 u123 123),(R Z5152 u84 84),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u121 Z2128 121),Z5691,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z6993,Z3071,Z3071⟩⟩,⟨⟨Z800,Z4505,Z800,Z800⟩,⟨(R (R Z1658 u94 94) u128 128),Z5270,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2323,Z5821,Z2323,Z2323⟩,⟨Z3503,(R Z7167 u108 108),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3510,Z7176,(R u1 Z7 1)⟩,⟨(R Z808 u79 79),Z4518,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u1 Z1672 1),Z5279,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2336,Z5833,Z2336,Z2336⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3713,Z7302,(R (R Z191 u76 76) u84 84)⟩,⟨Z1027,Z4928,Z1027,Z1027⟩,⟨Z1823,Z5489,Z1823,Z1823⟩,⟨(R u121 Z2535 121),Z6784,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4052 u84 84),Z7501,(R u71 Z366 71)⟩,⟨Z1199,(R Z5062 u84 84),Z1199,Z1199⟩,⟨Z1977,Z5602,Z1977,Z1977⟩,⟨(R Z2769 u125 125),Z6891,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z609,Z4340,Z7713,Z609⟩,⟨Z1401,(R Z5159 u84 84),Z1401,Z1401⟩,⟨(R (R Z2159 u46 46) u58 58),Z5700,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u127 Z3257 127),(R Z7012 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,Z7204,(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z4590,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z5419,Z1729,Z1729⟩,⟨(R u126 Z2394 126),Z6720,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z267,Z3763,Z7338,Z267⟩,⟨Z1075,Z4977,Z1075,Z1075⟩,⟨(R u116 Z1860 116),Z5521,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2589 116),(R Z6802 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4114,(R Z7527 u108 108),(R u65 Z428 65)⟩,⟨(R u57 Z1251 57),(R Z5095 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u71 Z2018 71),Z5625,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2849 u56 56) u63 63),Z6909,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z653,Z4386,Z7771,Z653⟩,⟨Z1464,(R Z5188 u84 84),Z1464,Z1464⟩,⟨Z2200,Z5736,Z2200,Z2200⟩,⟨Z3328,Z7048,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7240,(R u1 Z44 1)⟩,⟨(R Z913 u84 84),Z4654,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1758,Z5441,Z1758,Z1758⟩,⟨Z2438,Z6742,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z306 7),Z3808,Z7415,(R u7 Z306 7)⟩,⟨(R Z1123 u94 94),Z4997,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1903,Z5546,Z1903,Z1903⟩,⟨(R u116 Z2645 116),Z6830,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4160 u84 84),Z7577,(R u12 Z503 12)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5117 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2061,Z5655,Z2061,Z2061⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6933,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z696,Z4438,Z696,Z696⟩,⟨Z1564,Z5235,Z1564,Z1564⟩,⟨Z2244,Z5768,Z2244,Z2244⟩,⟨Z3386,Z7077,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3665,(R Z7274 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z4906 u84 84),Z969,Z969⟩,⟨Z1793,Z5464,Z1793,Z1793⟩,⟨(R Z2476 u46 46),Z6759,(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3858,(R Z7464 u108 108),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1158 71),Z5030,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5575,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6864,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u12 Z556 12),Z4218,(R Z7614 u108 108),(R u12 Z556 12)⟩,⟨Z1370,(R Z5138 u84 84),Z1370,Z1370⟩,⟨(R u57 Z2089 57),Z5675,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6961,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z758,Z4476,Z758,Z758⟩,⟨Z1612,Z5253,Z1612,Z1612⟩,⟨(R u12 Z2260 12),Z5798,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3452,Z7145,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R Z7184 u108 108),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z4532,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5287,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2345 u125 125),Z5843,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3719,Z7309,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,Z4935,Z1046,Z1046⟩,⟨Z1831,Z5495,Z1831,Z1831⟩,⟨(R u121 Z2544 121),Z6788,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4072,Z7506,(R u71 Z370 71)⟩,⟨(R Z1207 u56 56),(R Z5066 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u7 Z1987 7),Z5609,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2803 126),Z6895,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z624,Z4348,(R Z7723 u108 108),Z624⟩,⟨(R u12 Z1411 12),(R Z5166 u84 84),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2169,Z5710,Z2169,Z2169⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7033 u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7209,(R u65 Z31 65)⟩,⟨Z876,Z4606,Z876,Z876⟩,⟨Z1740,Z5424,Z1740,Z1740⟩,⟨Z2405,Z6726,Z2405,Z2405⟩⟩,⟨⟨Z285,Z3780,(R Z7349 u108 108),Z285⟩,⟨Z1082,Z4983,Z1082,Z1082⟩,⟨Z1874,Z5525,Z1874,Z1874⟩,⟨(R u116 Z2599 116),Z6808,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z440,(R Z4132 u84 84),(R Z7542 u108 108),Z440⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5102 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u71 Z2023 71),Z5632,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6917,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4400,(R Z7787 u108 108),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5214,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2210,Z5745,Z2210,Z2210⟩,⟨Z3341,Z7056,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R Z7244 u108 108),(R u65 Z64 65)⟩,⟨Z926,Z4668,Z926,Z926⟩,⟨Z1762,Z5446,Z1762,Z1762⟩,⟨(R Z2449 u79 79),Z6747,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u7 Z315 7),Z3822,Z7436,(R u7 Z315 7)⟩,⟨(R Z1128 u94 94),Z5005,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1914,Z5552,Z1914,Z1914⟩,⟨Z2652,(R Z6835 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4170 u84 84),Z7583,(R (R Z541 u76 76) u79 79)⟩,⟨Z1346,(R Z5121 u84 84),Z1346,Z1346⟩,⟨(R u120 Z2068 120),Z5659,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6937,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R Z703 u94 94),Z4446,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1579 u63 63),Z5239,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2248,Z5774,Z2248,Z2248⟩,⟨Z3425,Z7096,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3672,Z7284,(R u71 (R u65 Z126 65) 71)⟩,⟨Z975,(R Z4910 u84 84),Z975,Z975⟩,⟨Z1803,Z5469,Z1803,Z1803⟩,⟨Z2495,Z6765,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z337 7),Z3862,(R Z7475 u108 108),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5038,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1955,Z5588,Z1955,Z1955⟩,⟨Z2738,(R Z6870 u108 108),Z2738,Z2738⟩⟩,⟨⟨(R u12 Z560 12),Z4228,(R Z7639 u108 108),(R u12 Z560 12)⟩,⟨Z1378,(R Z5142 u84 84),Z1378,Z1378⟩,⟨(R u121 Z2115 121),Z5681,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6972,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u12 Z771 12),Z4484,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1637,Z5260,Z1637,Z1637⟩,⟨Z2310,Z5805,Z2310,Z2310⟩,⟨Z3458,Z7151,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,Z7191,(R u65 Z19 65)⟩,⟨(R u65 Z840 65),Z4554,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5294,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2380 126),Z5858,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3738,Z7320,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,Z4956,Z1054,Z1054⟩,⟨(R Z1844 u52 52),Z5504,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2551 121),Z6794,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4084,Z7512,(R u1 Z398 1)⟩,⟨Z1222,(R Z5071 u84 84),Z1222,Z1222⟩,⟨(R u7 Z1995 7),Z5613,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6900,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z635,Z4362,Z7743,Z635⟩,⟨(R u90 Z1421 90),(R Z5173 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5717,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7040,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z7218,Z35⟩,⟨(R Z888 u26 26),Z4626,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1746,Z5431,Z1746,Z1746⟩,⟨(R Z2425 u63 63),Z6733,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z292,Z3786,(R Z7358 u108 108),Z292⟩,⟨(R (R Z1101 u30 30) u54 54),Z4987,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1893,Z5530,Z1893,Z1893⟩,⟨Z2613,Z6813,Z2613,Z2613⟩⟩,⟨⟨(R u90 Z476 90),(R Z4142 u84 84),(R Z7561 u108 108),(R u90 Z476 90)⟩,⟨(R u121 Z1279 121),(R Z5106 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2041,Z5638,Z2041,Z2041⟩,⟨(R u120 Z2857 120),Z6921,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z679,Z4416,(R Z7804 u108 108),Z679⟩,⟨Z1490,Z5223,Z1490,Z1490⟩,⟨Z2230,Z5755,Z2230,Z2230⟩,⟨Z3357,Z7063,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R Z7253 u108 108),(R u65 Z68 65)⟩,⟨Z943,Z4686,Z943,Z943⟩,⟨Z1771,Z5450,Z1771,Z1771⟩,⟨Z2461,Z6751,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z319 71),Z3830,Z7444,(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z5012,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1922,Z5560,Z1922,Z1922⟩,⟨(R u116 Z2694 116),Z6843,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4184 u84 84),Z7592,(R u12 Z548 12)⟩,⟨Z1358,(R Z5128 u84 84),Z1358,Z1358⟩,⟨(R u120 Z2072 120),Z5665,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2920 120),(R Z6942 u108 108),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z713 7),Z4456,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1586 127),Z5243,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u12 Z2252 12),Z5781,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3437,Z7107,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3690,Z7293,(R u12 Z155 12)⟩,⟨Z982,(R Z4915 u84 84),Z982,Z982⟩,⟨Z1814,Z5476,Z1814,Z1814⟩,⟨(R (R Z2505 u108 108) u128 128),Z6769,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z3868,Z7490,(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z5045,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1968,Z5592,Z1968,Z1968⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6880 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z564 12),Z4248,Z7654,(R u12 Z564 12)⟩,⟨(R Z1389 u123 123),(R Z5149 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u121 Z2123 121),Z5687,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),Z6982,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z782,Z4492,Z782,Z782⟩,⟨(R (R Z1654 u94 94) u128 128),Z5266,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5817,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3498,Z7158,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,Z7197,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4574,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,Z5303,Z1718,Z1718⟩,⟨(R u126 Z2388 126),Z6716,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z247,Z3754,Z7332,Z247⟩,⟨Z1070,Z4964,Z1070,Z1070⟩,⟨(R u116 Z1850 116),Z5515,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6798,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z421 65),Z4096,Z7517,(R u65 Z421 65)⟩,⟨(R Z1229 u84 84),(R Z5091 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2010 71),Z5619,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2818 126),Z6904,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z649 u79 79),Z4375,Z7754,(R Z649 u79 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5179 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2189,Z5730,Z2189,Z2189⟩,⟨Z3321,Z7044,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3611,(R Z7223 u108 108),(R u1 Z39 1)⟩,⟨(R u90 Z907 90),Z4642,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1754,Z5436,Z1754,Z1754⟩,⟨(R u127 Z2430 127),Z6738,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z296,Z3801,(R Z7407 u108 108),Z296⟩,⟨Z1108,Z4993,Z1108,Z1108⟩,⟨Z1898,Z5540,Z1898,Z1898⟩,⟨(R Z2637 u52 52),Z6818,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4150 u84 84),Z7570,(R Z488 u76 76)⟩,⟨(R u90 Z1322 90),(R Z5111 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2055 u56 56),Z5645,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 Z2865 127),Z6925,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z687,Z4426,(R Z7823 u108 108),Z687⟩,⟨(R (R Z1498 u94 94) u125 125),Z5228,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5761,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3378,Z7072,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z87,Z3656,Z7266,Z87⟩,⟨(R Z964 u84 84),Z4704,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1789,Z5457,Z1789,Z1789⟩,⟨(R u64 Z2471 64),Z6755,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u71 Z326 71),Z3839,Z7448,(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),Z5019,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1928,Z5568,Z1928,Z1928⟩,⟨(R u116 Z2700 116),Z6857,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u12 Z552 12),Z4206,Z7606,(R u12 Z552 12)⟩,⟨Z1364,(R Z5132 u84 84),Z1364,Z1364⟩,⟨(R u120 Z2076 120),Z5670,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2941 57),Z6953,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4472,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1597 127),Z5249,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2256,Z5791,Z2256,Z2256⟩,⟨Z3446,Z7121,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z164,Z3707,Z7297,Z164⟩,⟨(R Z994 u52 52),Z4923,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1818,Z5482,Z1818,Z1818⟩,⟨(R u57 Z2512 57),Z6780,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z3902 u84 84),Z7494,(R u71 Z362 71)⟩,⟨Z1183,(R Z5058 u84 84),Z1183,Z1183⟩,⟨Z1973,Z5598,Z1973,Z1973⟩,⟨Z2761,Z6887,Z2761,Z2761⟩⟩,⟨⟨(R u12 Z569 12),Z4324,(R Z7693 u108 108),(R u12 Z569 12)⟩,⟨(R Z1393 u123 123),(R Z5153 u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2131,Z5693,Z2131,Z2131⟩,⟨(R (R Z3095 u52 52) u58 58),Z6995,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z804,Z4506,Z804,Z804⟩,⟨Z1659,Z5271,Z1659,Z1659⟩,⟨Z2325,Z5823,Z2325,Z2325⟩,⟨Z3505,(R Z7169 u108 108),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3512,Z7177,(R u1 Z12 1)⟩,⟨(R (R Z809 u76 76) u79 79),Z4524,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u65 Z1689 65),Z5283,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2339,Z5838,Z2339,Z2339⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3715,(R Z7303 u108 108),(R (R Z192 u76 76) u84 84)⟩,⟨Z1030,Z4930,Z1030,Z1030⟩,⟨Z1825,Z5490,Z1825,Z1825⟩,⟨(R u121 Z2538 121),Z6785,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4056,Z7502,(R u71 Z367 71)⟩,⟨Z1203,(R Z5063 u84 84),Z1203,Z1203⟩,⟨(R u7 Z1981 7),Z5604,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2770 u125 125),Z6892,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z615,Z4342,(R Z7714 u108 108),Z615⟩,⟨(R u12 Z1402 12),(R Z5161 u84 84),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5703,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7017,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,Z7205,(R u65 Z28 65)⟩,⟨Z859,Z4594,Z859,Z859⟩,⟨Z1731,Z5420,Z1731,Z1731⟩,⟨Z2396,Z6721,Z2396,Z2396⟩⟩,⟨⟨Z268,Z3775,(R Z7339 u108 108),Z268⟩,⟨Z1076,Z4979,Z1076,Z1076⟩,⟨(R u116 Z1863 116),Z5522,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2590 116),Z6803,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4116,Z7530,(R u65 Z430 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5096 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u71 Z2019 71),Z5626,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6911,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z654,Z4392,(R Z7772 u108 108),Z654⟩,⟨(R (R Z1469 u30 30) u61 61),Z5209,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2206,Z5738,Z2206,Z2206⟩,⟨Z3333,(R Z7049 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,Z7241,(R u1 Z45 1)⟩,⟨Z917,Z4658,Z917,Z917⟩,⟨Z1759,Z5443,Z1759,Z1759⟩,⟨(R u127 Z2439 127),Z6743,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z309 7),Z3809,Z7417,(R u7 Z309 7)⟩,⟨(R Z1124 u94 94),Z4998,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1905,Z5547,Z1905,Z1905⟩,⟨(R u116 Z2646 116),Z6831,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z519,(R Z4162 u84 84),Z7578,Z519⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5118 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u120 Z2062 120),Z5656,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2907 120),Z6934,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z699 u94 94),Z4440,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1565,Z5236,Z1565,Z1565⟩,⟨Z2245,Z5769,Z2245,Z2245⟩,⟨Z3388,(R Z7078 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3666,Z7278,(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R Z4907 u84 84),Z971,Z971⟩,⟨Z1796,Z5465,Z1796,Z1796⟩,⟨Z2482,(R Z6760 u108 108),Z2482,Z2482⟩⟩,⟨⟨Z334,Z3859,Z7469,Z334⟩,⟨(R u71 Z1161 71),Z5034,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5579,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2719,(R Z6865 u108 108),Z2719,Z2719⟩⟩,⟨⟨(R u12 Z557 12),Z4220,(R Z7619 u108 108),(R u12 Z557 12)⟩,⟨Z1372,(R Z5139 u84 84),Z1372,Z1372⟩,⟨(R u57 Z2095 57),Z5676,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z6965,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z759 12),Z4478,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1614,Z5254,Z1614,Z1614⟩,⟨(R u12 Z2261 12),Z5800,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3454,Z7146,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3522,Z7188,(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z4540,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5290,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2346 u125 125),Z5845,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3733,Z7310,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,Z4953,Z1049,Z1049⟩,⟨Z1833,Z5497,Z1833,Z1833⟩,⟨(R u121 Z2547 121),(R Z6789 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z386,Z4074,Z7507,Z386⟩,⟨Z1210,(R Z5067 u84 84),Z1210,Z1210⟩,⟨(R u7 Z1990 7),Z5610,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2806 126),Z6896,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z625,Z4350,(R Z7727 u108 108),Z625⟩,⟨Z1412,(R Z5168 u84 84),Z1412,Z1412⟩,⟨Z2171,Z5711,Z2171,Z2171⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7037,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7211 u108 108),(R u65 Z32 65)⟩,⟨Z877,Z4614,Z877,Z877⟩,⟨Z1741,Z5425,Z1741,Z1741⟩,⟨Z2408,(R Z6727 u108 108),Z2408,Z2408⟩⟩,⟨⟨Z287,Z3782,Z7354,Z287⟩,⟨Z1088,Z4984,Z1088,Z1088⟩,⟨Z1877,Z5526,Z1877,Z1877⟩,⟨(R u116 Z2602 116),Z6810,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z447,(R Z4136 u84 84),Z7547,Z447⟩,⟨(R u121 Z1274 121),(R Z5103 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2024,Z5633,Z2024,Z2024⟩,⟨(R u120 Z2854 120),Z6918,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4404,Z7798,(R (R Z676 u30 30) u46 46)⟩,⟨Z1484,Z5215,Z1484,Z1484⟩,⟨Z2212,Z5748,Z2212,Z2212⟩,⟨Z3351,Z7059,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,Z7248,(R u65 Z65 65)⟩,⟨Z938,Z4676,Z938,Z938⟩,⟨Z1763,Z5447,Z1763,Z1763⟩,⟨Z2454,Z6748,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z316 7),Z3823,Z7437,(R u7 Z316 7)⟩,⟨Z1129,Z5006,Z1129,Z1129⟩,⟨Z1919,Z5553,Z1919,Z1919⟩,⟨Z2655,Z6838,Z2655,Z2655⟩⟩,⟨⟨(R Z543 u76 76),(R Z4172 u84 84),(R Z7584 u108 108),(R Z543 u76 76)⟩,⟨Z1347,(R Z5123 u84 84),Z1347,Z1347⟩,⟨Z2069,Z5661,Z2069,Z2069⟩,⟨(R u120 Z2914 120),Z6938,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z704 u94 94),Z4448,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1580,Z5240,Z1580,Z1580⟩,⟨(R u12 Z2249 12),Z5775,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3427,Z7099,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3675,Z7286,(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,(R Z4911 u84 84),Z976,Z976⟩,⟨Z1805,Z5471,Z1805,Z1805⟩,⟨(R (R Z2501 u108 108) u128 128),Z6766,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z3863,(R Z7479 u108 108),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z5040,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1961,Z5589,Z1961,Z1961⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6874 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z561 12),Z4234,Z7644,(R u12 Z561 12)⟩,⟨Z1379,(R Z5144 u84 84),Z1379,Z1379⟩,⟨(R u121 Z2117 121),Z5682,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z6974,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z773,Z4486,Z773,Z773⟩,⟨Z1638,Z5261,Z1638,Z1638⟩,⟨Z2313,Z5807,Z2313,Z2313⟩,⟨Z3472,Z7153,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,Z7192,(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z4560,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),Z5296,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2382 126),Z5864,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3739,Z7326,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1058,Z4959,Z1058,Z1058⟩,⟨Z1845,Z5509,Z1845,Z1845⟩,⟨Z2556,Z6795,Z2556,Z2556⟩⟩,⟨⟨(R u1 Z402 1),Z4086,Z7513,(R u1 Z402 1)⟩,⟨(R u120 Z1223 120),(R Z5088 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u7 Z1996 7),Z5615,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6901,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z644,Z4364,(R Z7744 u108 108),Z644⟩,⟨(R u90 Z1424 90),(R Z5174 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5718,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3317,Z7041,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,Z7219,(R u1 Z36 1)⟩,⟨(R u90 Z895 90),Z4627,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1749,Z5432,Z1749,Z1749⟩,⟨(R Z2426 u63 63),Z6734,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z293,Z3787,Z7398,Z293⟩,⟨(R (R Z1102 u30 30) u54 54),Z4989,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1894,Z5535,Z1894,Z1894⟩,⟨Z2632,(R Z6814 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u90 Z483 90),(R Z4144 u84 84),Z7567,(R u90 Z483 90)⟩,⟨(R u121 Z1280 121),(R Z5107 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2048,Z5639,Z2048,Z2048⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6922,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z682,Z4421,(R Z7808 u108 108),Z682⟩,⟨(R (R Z1495 u94 94) u125 125),Z5224,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2233,Z5756,Z2233,Z2233⟩,⟨Z3359,(R Z7064 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,Z7260,(R u65 Z69 65)⟩,⟨Z956,Z4688,Z956,Z956⟩,⟨Z1773,Z5452,Z1773,Z1773⟩,⟨(R u64 Z2462 64),Z6752,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u71 Z321 71),Z3833,Z7445,(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z5014,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1923,Z5564,Z1923,Z1923⟩,⟨(R u116 Z2695 116),(R Z6844 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u12 Z549 12),Z4196,(R Z7593 u108 108),(R u12 Z549 12)⟩,⟨Z1359,(R Z5129 u84 84),Z1359,Z1359⟩,⟨(R u120 Z2073 120),Z5666,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6947,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z714 7),Z4462,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1588 127),Z5245,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2253,Z5784,Z2253,Z2253⟩,⟨Z3439,Z7110,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3691,Z7294,(R u12 Z158 12)⟩,⟨Z984,(R Z4917 u84 84),Z984,Z984⟩,⟨Z1815,Z5477,Z1815,Z1815⟩,⟨(R (R Z2506 u108 108) u128 128),Z6770,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z3875,Z7491,(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),Z5047,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1969,Z5593,Z1969,Z1969⟩,⟨Z2749,Z6884,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z565 12),Z4316,Z7661,(R u12 Z565 12)⟩,⟨(R Z1390 u123 123),(R Z5150 u84 84),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u121 Z2125 121),Z5688,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),Z6983,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z798,Z4494,Z798,Z798⟩,⟨(R (R Z1655 u94 94) u128 128),Z5268,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5818,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3500,(R Z7159 u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3548,(R Z7198 u108 108),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),Z4576,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,Z5305,Z1723,Z1723⟩,⟨(R u126 Z2390 126),Z6717,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z261,Z3756,Z7333,Z261⟩,⟨Z1072,Z4967,Z1072,Z1072⟩,⟨(R u116 Z1854 116),Z5516,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6799,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z422 65),Z4100,(R Z7518 u108 108),(R u65 Z422 65)⟩,⟨Z1235,(R Z5092 u84 84),Z1235,Z1235⟩,⟨(R u71 Z2012 71),Z5620,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2825,Z6905,Z2825,Z2825⟩⟩,⟨⟨Z650,Z4376,(R Z7755 u108 108),Z650⟩,⟨Z1447,(R Z5181 u84 84),Z1447,Z1447⟩,⟨Z2194,Z5732,Z2194,Z2194⟩,⟨Z3322,Z7045,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,Z7227,(R u1 Z41 1)⟩,⟨(R u90 Z908 90),Z4644,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1755,Z5437,Z1755,Z1755⟩,⟨Z2432,Z6739,Z2432,Z2432⟩⟩,⟨⟨Z297,Z3803,Z7411,Z297⟩,⟨Z1109,Z4994,Z1109,Z1109⟩,⟨Z1899,Z5542,Z1899,Z1899⟩,⟨(R u116 Z2640 116),Z6820,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z493,(R Z4152 u84 84),Z7572,Z493⟩,⟨(R u90 Z1328 90),(R Z5113 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2057,Z5648,Z2057,Z2057⟩,⟨(R u127 Z2866 127),Z6926,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z689,Z4428,Z7824,Z689⟩,⟨(R Z1499 u125 125),Z5229,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5762,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3382,Z7073,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3658,Z7267,Z88⟩,⟨(R Z966 u84 84),Z4714,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1790,Z5458,Z1790,Z1790⟩,⟨Z2472,Z6756,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z328 71),Z3840,(R Z7449 u108 108),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z5021,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1931,Z5570,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6858,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u12 Z553 12),Z4208,Z7607,(R u12 Z553 12)⟩,⟨Z1365,(R Z5133 u84 84),Z1365,Z1365⟩,⟨Z2078,Z5672,Z2078,Z2078⟩,⟨(R u57 Z2945 57),Z6954,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4473,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1600 u79 79),Z5250,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u12 Z2257 12),Z5794,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3447,(R Z7124 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3708,Z7298,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z995 u52 52),Z4925,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1819,Z5484,Z1819,Z1819⟩,⟨(R u57 Z2518 57),Z6781,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z3903 u84 84),Z7495,(R u71 Z363 71)⟩,⟨Z1187,(R Z5059 u84 84),Z1187,Z1187⟩,⟨Z1974,Z5599,Z1974,Z1974⟩,⟨Z2764,Z6888,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z571 12),Z4328,(R Z7701 u108 108),(R u12 Z571 12)⟩,⟨Z1394,(R Z5155 u84 84),Z1394,Z1394⟩,⟨Z2136,Z5694,Z2136,Z2136⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z6996,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4507,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u1 Z1663 1),Z5272,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2330,Z5826,Z2330,Z2330⟩,⟨Z3506,Z7173,Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40410 ok40410)

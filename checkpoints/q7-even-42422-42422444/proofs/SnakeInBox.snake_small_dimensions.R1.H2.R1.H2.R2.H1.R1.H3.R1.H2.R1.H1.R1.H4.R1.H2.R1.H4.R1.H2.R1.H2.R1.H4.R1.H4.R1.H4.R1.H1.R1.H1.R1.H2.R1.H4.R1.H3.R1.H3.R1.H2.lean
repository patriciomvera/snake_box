import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s31949 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001419) (lf 57349) (lf 57349)) (node (lf 15369281669) (lf 136353804124246) (lf 15369281669) (lf 15369281669)) (node (lf 14698569875) (lf 693631314334793740) (lf 14698569875) (lf 14698569875)) (node (lf 132506789224625) (lf 8781532989073698357310) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 614411) (lf 954846689523630104) (lf 614411) (lf 614411)) (node (lf 1515685) (lf 8412679184486756958292) (lf 1515685) (lf 1515685)) (node (lf 6510321755) (lf 8781587009179482718228) (lf 6510321755) (lf 6510321755)) (lf 140204243271902)) (node (node (lf 10403111059) (lf 9150666008041444212760) (lf 10403111059) (lf 10403111059)) (node (lf 15369543813) (lf 8855464095949909688410) (lf 15369543813) (lf 15369543813)) (node (lf 15772459235) (lf 6051252716781923729434) (lf 15772459235) (lf 15772459235)) (lf 3457325)) (node (node (lf 120407194820755) (lf 1117021358502264860) (lf 120407194820755) (lf 120407194820755)) (node (lf 112713566560397) (lf 1044916486537379848) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133265261609002) (lf 855785095410728998) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3441003))) (node (node (node (lf 1597573) (lf 16107044875) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 128658162139236) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 1044928581433901068) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 1044949476315889738) (lf 2023635) (lf 2023635))) (node (node (lf 385035) (lf 117657945423896) (lf 385035) (lf 385035)) (node (lf 135252682408086) (lf 8855446078252865290324) (lf 135252682408086) (lf 135252682408086)) (node (lf 69825364418591) (lf 8191075027137100775446) (lf 69825364418591) (lf 69825364418591)) (lf 3195149)) (node (node (lf 954846693886673028) (lf 16643981340) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8486466157489704943750) (lf 9371981940512506298464) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909316706469) (lf 6125057710773940551712) (lf 125909316706469) (lf 125909316706469)) (lf 3260743)) (node (node (lf 2214846491) (lf 1053958868151468090) (lf 2214846491) (lf 2214846491)) (node (lf 7449731143) (lf 1044925282630533128) (lf 7449731143) (lf 7449731143)) (node (lf 7584194637) (lf 1044931881982099498) (lf 7584194637) (lf 7584194637)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 981901276328181844) (lf 1409392645) (lf 1409392645)) (node (lf 1351139264657915916) (lf 8855392030659290234956) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1108007568553951382) (lf 828744804740546580) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2040055)) (node (node (lf 1695903) (lf 8412670144302153367576) (lf 1695903) (lf 1695903)) (node (lf 4765294659) (lf 9372026969911710318676) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 792716003695263766) (lf 140202699612375) (lf 140202699612375)) (lf 3277079)) (node (node (lf 18143619768341) (lf 1035944469373550620) (lf 18143619768341) (lf 18143619768341)) (node (lf 127557309071496) (lf 9150666050922397696102) (lf 127557309071496) (lf 127557309071496)) (node (lf 131407277777095) (lf 127555698163744) (lf 131407277777095) (lf 131407277777095)) (lf 3490133)) (node (node (lf 14966579355) (lf 1117018059967332410) (lf 14966579355) (lf 14966579355)) (node (lf 12396644407632502292496) (lf 1071957875511640072) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 110620845065368920025317422) (lf 1071957878195994672) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3473791))) (node (node (node (lf 581639) (lf 1008926169741606919) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 8486511192379956658252) (lf 16040468655) (lf 16040468655)) (node (lf 12691900407449987498008) (lf 828753600833699860) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 1040507)) (node (node (lf 11879456909) (lf 9371927857734559154200) (lf 11879456909) (lf 11879456909)) (node (lf 55531042086981) (lf 9150611998930776129622) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517712) (lf 7674728322658879438870) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244321)) (node (node (lf 101715631349911) (lf 1117012562409111580) (lf 101715631349911) (lf 101715631349911)) (node (lf 8634004080183119200394) (lf 101166210785318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 1044931881579446308) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342687)) (node (node (lf 123156108132496) (lf 139651667968076) (lf 123156108132496) (lf 123156108132496)) (node (lf 16174948497) (lf 7305577262904345001996) (lf 16174948497) (lf 16174948497)) (node (lf 140203773452495) (lf 104465953390654) (lf 140203773452495) (lf 140203773452495)) (lf 123154631229468)))) (node (node (node (node (lf 155655) (lf 14630871130) (lf 155655) (lf 155655)) (node (lf 10847144907794593103878) (lf 126458467762266) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51133264076821) (lf 7305631306099873546252) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507124760752) (lf 127556100227134) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1663115) (lf 1026904284635299864) (lf 1663115) (lf 1663115)) (node (lf 12349374612) (lf 9150548947436481200212) (lf 12349374612) (lf 12349374612)) (node (lf 6510321749) (lf 5903651740395191353366) (lf 6510321749) (lf 6510321749)) (lf 1148553160883421374)) (node (node (lf 1220629) (lf 123151745237020) (lf 1220629) (lf 1220629)) (node (lf 8412670172895966150788) (lf 9150621008329054142554) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 720660608680460314) (lf 15504007363) (lf 15504007363)) (lf 3309887)) (node (node (lf 119857170497674) (lf 14227767354) (lf 119857170497674) (lf 119857170497674)) (node (lf 114362968260748) (lf 675614716802023432) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407411962027) (lf 936849888703545382) (lf 131407411962027) (lf 131407411962027)) (lf 3285391))) (node (node (node (lf 1204363) (lf 17046757502) (lf 1204363) (lf 1204363)) (node (lf 95668988559498) (lf 128658296356966) (lf 95668988559498) (lf 95668988559498)) (node (lf 52232641372183) (lf 891813890684928012) (lf 52232641372183) (lf 52232641372183)) (node (lf 958565) (lf 127558247759960) (lf 958565) (lf 958565))) (node (node (lf 1187979) (lf 128653061865496) (lf 1187979) (lf 1187979)) (node (lf 2039993) (lf 8634103163766457532500) (lf 2039993) (lf 2039993)) (node (lf 105785658228184424395685918) (lf 738672808166719510) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211535)) (node (node (lf 84023517438318590189256710) (lf 981896874993221660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15638077639) (lf 9372063005305799114848) (lf 15638077639) (lf 15638077639)) (node (lf 1044961022799544484) (lf 1044925284241145888) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3195211)) (node (node (lf 2080595991) (lf 1026938369496236090) (lf 2080595991) (lf 2080595991)) (node (lf 14966989007) (lf 1044926382142177288) (lf 14966989007) (lf 14966989007)) (node (lf 893005) (lf 1044943976610185258) (lf 893005) (lf 893005)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 1026937269984591883) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 8265105227498765598796) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348821) (lf 1044917586854330388) (lf 53332287348821) (lf 53332287348821)) (lf 16577781975)) (node (node (lf 1140957193) (lf 9150539907251877609496) (lf 1140957193) (lf 1140957193)) (node (lf 6644359235) (lf 8634058128869695373398) (lf 6644359235) (lf 6644359235)) (node (lf 9371954918371161194702) (lf 891813891356016662) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3162395)) (node (node (lf 48930482233367) (lf 1144030862041055260) (lf 48930482233367) (lf 48930482233367)) (node (lf 99739700883462732043010058) (lf 9372063010803357253738) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608413863) (lf 127554086961184) (lf 128108608413863) (lf 128108608413863)) (lf 3227993)) (node (node (lf 8191210140627843104918) (lf 1117021358502264890) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 123709085573325) (lf 1071931485487562760) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192090855) (lf 8781541988576371720240) (lf 132507192090855) (lf 132507192090855)) (lf 10200743947))) (node (node (node (lf 1630343) (lf 1026943869671735392) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 8855464088253328293964) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825608357357961242) (lf 1044931880505704468) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1007725)) (node (node (lf 14026940553) (lf 8855446045267516456984) (lf 14026940553) (lf 14026940553)) (node (lf 11953940565911115702276) (lf 8855491115348650704982) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15101313232) (lf 909809594007109654) (lf 15101313232) (lf 15101313232)) (lf 3162407)) (node (node (lf 101715094446217) (lf 1053965465221333020) (lf 101715094446217) (lf 101715094446217)) (node (lf 1679437) (lf 96764875702320) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 127555698196516) (lf 136905372803303) (lf 136905372803303)) (lf 3514795)) (node (node (lf 2617548835) (lf 125358553464916) (lf 2617548835) (lf 2617548835)) (node (lf 5839167571) (lf 8191020978444014092300) (lf 5839167571) (lf 5839167571)) (node (lf 8855513644349823500462) (lf 909834889216999492) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1138746)))) (node (node (node (node (lf 286739) (lf 15301927012) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 139652607492186) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102762974726246480931749908) (lf 738667310608580620) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007735) (lf 1044946177512521798) (lf 1007735) (lf 1007735))) (node (node (lf 112709673787525) (lf 981868287690752024) (lf 112709673787525) (lf 112709673787525)) (node (lf 16577405095) (lf 8486484175180238897236) (lf 16577405095) (lf 16577405095)) (node (lf 6241820701) (lf 1044919786011836438) (lf 6241820701) (lf 6241820701)) (lf 3482023)) (node (node (lf 10182981044251920580612) (lf 14227767324) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12027736550504384708614) (lf 9150666044325327929434) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8634112179769926238370) (lf 6494019610548032061466) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178821)) (node (node (lf 15944730714125) (lf 15704342586) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436465227) (lf 6493974564656153624584) (lf 5436465227) (lf 5436465227)) (node (lf 130857656139946) (lf 1071957877524906022) (lf 130857656139946) (lf 130857656139946)) (lf 3408241))) (node (node (node (lf 1597587) (lf 1008918476045942860) (lf 1597587) (lf 1597587)) (node (lf 1053937981793255562) (lf 136355548954736) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 122609976631447) (lf 1044939576550342668) (lf 122609976631447) (lf 122609976631447)) (lf 8121147495)) (node (node (lf 1695889) (lf 8043699234030272217112) (lf 1695889) (lf 1695889)) (node (lf 1564735) (lf 8634112170965712289876) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 7010528442413815775254) (lf 140202833862875) (lf 140202833862875)) (lf 3326223)) (node (node (lf 10268893331) (lf 1053954470104891420) (lf 10268893331) (lf 10268893331)) (node (lf 14027366537) (lf 8855491123045232099428) (lf 14027366537) (lf 14027366537)) (node (lf 65428391780423) (lf 1044926383752790048) (lf 65428391780423) (lf 65428391780423)) (lf 3490125)) (node (node (lf 6375596055) (lf 1026940568519524410) (lf 6375596055) (lf 6375596055)) (node (lf 16040714443) (lf 828759097586614280) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574823) (lf 127554758049834) (lf 69826572574823) (lf 69826572574823)) (lf 3441021))) (node (node (node (lf 11074117765) (lf 1053958870366240852) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 9371909871923351961676) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348761) (lf 7305604288900155785236) (lf 53332287348761) (lf 53332287348761)) (lf 1693419988264583256)) (node (node (lf 2214731785) (lf 8412679151501408124952) (lf 2214731785) (lf 2214731785)) (node (lf 15235326147) (lf 8486511197877514797142) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918370892693662) (lf 1071957876451164182) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293467)) (node (node (lf 48929945329673) (lf 1053959967663112220) (lf 48929945329673) (lf 48929945329673)) (node (lf 120410416455883) (lf 693631316683603980) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726941383) (lf 747687704002871332) (lf 135805726941383) (lf 135805726941383)) (lf 3391835)) (node (node (lf 87046200935750735069642768) (lf 117661435084876) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15101206733) (lf 5903624713299868942348) (lf 15101206733) (lf 15101206733)) (node (lf 140203907735783) (lf 1044949474571059248) (lf 140203907735783) (lf 140203907735783)) (lf 1053925885017407512))) (node (node (node (lf 9739988966106397196292) (lf 1080989263955099748) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450033) (lf 9371981929517390020684) (lf 1450033) (lf 1450033)) (node (lf 122610245066907) (lf 127555698065428) (lf 122610245066907) (lf 122610245066907)) (lf 2089087)) (node (node (lf 7674638256168252833928) (lf 8855464059666025971736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 117111747289283) (lf 9372026971011221946454) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101198496) (lf 1044949472826228758) (lf 15101198496) (lf 15101198496)) (lf 3309863)) (node (node (lf 828746454143238280) (lf 1035953265466703900) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 44535388872717) (lf 5460866824533992112136) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145189) (lf 127554355396644) (lf 16175145189) (lf 16175145189)) (lf 3457381)) (node (node (lf 15235063971) (lf 136353669906516) (lf 15235063971) (lf 15235063971)) (node (lf 14430150867) (lf 6272568601973985820684) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 127556906319946) (lf 1974385) (lf 1974385)) (lf 139647305891898)))) (node (node (node (node (lf 1106053) (lf 15704580202) (lf 1106053) (lf 1106053)) (node (lf 3288637449) (lf 131956428636256) (lf 3288637449) (lf 3288637449)) (node (lf 14295908500) (lf 1044926382410612748) (lf 14295908500) (lf 14295908500)) (node (lf 1007715) (lf 127556637098054) (lf 1007715) (lf 1007715))) (node (node (lf 112159649513604) (lf 1053925882802421784) (lf 112159649513604) (lf 112159649513604)) (node (lf 16577454231) (lf 9371927890719907987540) (lf 16577454231) (lf 16577454231)) (node (lf 69825498701915) (lf 7231844335302459260950) (lf 69825498701915) (lf 69825498701915)) (lf 3227913)) (node (node (lf 10268876933) (lf 15301640220) (lf 10268876933) (lf 10268876933)) (node (lf 15503777987) (lf 8855464099248444571744) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076771388835266596) (lf 127555698114586) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342661)) (node (node (lf 10478164982626875817996) (lf 1053954470104891450) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5302214727) (lf 6272631650169745866760) (lf 5302214727) (lf 5302214727)) (node (lf 7315742821) (lf 1071947978161979430) (lf 7315742821) (lf 7315742821)) (lf 3252619))) (node (node (node (lf 872488965) (lf 1117004867103031372) (lf 872488965) (lf 872488965)) (node (lf 3288637453) (lf 8265096220299510841420) (lf 3288637453) (lf 3288637453)) (node (lf 135804653068439) (lf 1044949472155140108) (lf 135804653068439) (lf 135804653068439)) (lf 7986798679)) (node (node (lf 1302663) (lf 9150503878454858579992) (lf 1302663) (lf 1302663)) (node (lf 17114325167) (lf 8855491114249139077204) (lf 17114325167) (lf 17114325167)) (node (lf 123710025162911) (lf 8781415873493153955862) (lf 123710025162911) (lf 123710025162911)) (lf 3277077)) (node (node (lf 14429642899) (lf 963886874261880860) (lf 14429642899) (lf 14429642899)) (node (lf 114362498449544) (lf 9372026978707803340900) (lf 114362498449544) (lf 114362498449544)) (node (lf 131407277777123) (lf 1044931881311010848) (lf 131407277777123) (lf 131407277777123)) (lf 3260753)) (node (node (lf 12819112095) (lf 1026943867054456890) (lf 12819112095) (lf 12819112095)) (node (lf 1712209) (lf 909828288926007304) (lf 1712209) (lf 1712209)) (node (lf 69826438324327) (lf 909828291610361904) (lf 69826438324327) (lf 69826438324327)) (lf 3359103))) (node (node (node (lf 13221798021) (lf 1053959969877868630) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 8634058123372137234508) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865689) (lf 828750302298767380) (lf 66526426865689) (lf 66526426865689)) (lf 16712122600)) (node (node (lf 5436088337) (lf 9371909843336049639448) (lf 5436088337) (lf 5436088337)) (node (lf 14161633475) (lf 9371954913417183887446) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 855766398478565398) (lf 53332690018385) (lf 53332690018385)) (lf 3490077)) (node (node (lf 10330573015638421438472) (lf 1026940568519524380) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 129207314784459) (lf 127552745070604) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076870068535266394310) (lf 1044928583044513828) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162463)) (node (node (lf 123705863905425) (lf 126457528238156) (lf 123705863905425) (lf 123705863905425)) (node (lf 123709085556881) (lf 6493920523659648335884) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735727) (lf 1071984266475061296) (lf 140203907735727) (lf 140203907735727)) (lf 1138716))) (node (node (node (lf 1138699) (lf 1080992562758418538) (lf 1138699) (lf 1138699)) (node (lf 16107577518) (lf 9150666036628746534988) (lf 16107577518) (lf 16107577518)) (node (lf 122060489244826) (lf 8781541973183208931348) (lf 122060489244826) (lf 122060489244826)) (lf 14093884496544902398014)) (node (node (lf 1812127763) (lf 9371981900930087698456) (lf 1812127763) (lf 1812127763)) (node (lf 15369609413) (lf 8634085152666482901082) (lf 15369609413) (lf 15369609413)) (node (lf 6778806339) (lf 1071939182068957206) (lf 6778806339) (lf 6778806339)) (lf 3260715)) (node (node (lf 50031738724379) (lf 1144039658134208540) (lf 50031738724379) (lf 50031738724379)) (node (lf 100344827939107644646129676) (lf 630578720528236552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 828759099599880230) (lf 1925227) (lf 1925227)) (lf 3424615)) (node (node (lf 1017906985415508131) (lf 125358687682646) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14698602707) (lf 6272586616372495335436) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792527724592) (lf 1071971072872398928) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 14227767303))))) (node (node (node (node (node (lf 90117) (lf 14362435670) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 139652339056726) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043744303020015894674) (lf 1044919785340747788) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124957392) (lf 1044943977952362558) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1155211) (lf 963853888912588824) (lf 1155211) (lf 1155211)) (node (lf 1515669) (lf 8486466160781729382484) (lf 1515669) (lf 1515669)) (node (lf 6241869909) (lf 127553281654804) (lf 6241869909) (lf 6241869909)) (lf 140204243271870)) (node (node (lf 14161207443) (lf 9372026936926361485336) (lf 14161207443) (lf 14161207443)) (node (lf 125908377247941) (lf 9150612001129799385178) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 828750302701420570) (lf 15369789635) (lf 15369789635)) (lf 3522861)) (node (node (lf 86871821664394) (lf 1144042956669141020) (lf 86871821664394) (lf 86871821664394)) (node (lf 114912724033677) (lf 6051207670890045292552) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133265261412394) (lf 882806693175001126) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3457387))) (node (node (node (lf 1204359) (lf 16644104312) (lf 1204359) (lf 1204359)) (node (lf 7181131819) (lf 131956697071716) (lf 7181131819) (lf 7181131819)) (node (lf 52232775721031) (lf 792710506137124876) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 127556905533514) (lf 1859795) (lf 1859795))) (node (node (lf 385055) (lf 119856968712216) (lf 385055) (lf 385055)) (node (lf 135252279607446) (lf 9150593983432754987092) (lf 135252279607446) (lf 135252279607446)) (node (lf 105785658228184424664186958) (lf 8781370837496880168982) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3244301)) (node (node (lf 1237015) (lf 17046683676) (lf 1237015) (lf 1237015)) (node (lf 14027382981) (lf 9150639026026098540640) (lf 14027382981) (lf 14027382981)) (node (lf 128108474179749) (lf 6493992592248802672672) (lf 128108474179749) (lf 128108474179749)) (lf 3293511)) (node (node (lf 2214846487) (lf 1117009263874179130) (lf 2214846487) (lf 2214846487)) (node (lf 7449862223) (lf 828753600028393480) (lf 7449862223) (lf 7449862223)) (node (lf 925805) (lf 936849888971980842) (lf 925805) (lf 925805)) (lf 3473785))) (node (node (node (lf 4630618117) (lf 1008922871206674443) (lf 4630618117) (lf 4630618117)) (node (lf 1351139265060569100) (lf 9150539935839179931724) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 1108003719927611542) (lf 7453160227091591118868) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114783975)) (node (node (lf 1695919) (lf 8486457120597125791768) (lf 1695919) (lf 1695919)) (node (lf 5033730115) (lf 8265123247394833252438) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612367) (lf 8191147084731138834454) (lf 140202699612367) (lf 140202699612367)) (lf 3293463)) (node (node (lf 13745439023113) (lf 1053958868151468060) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663051) (lf 9372063008604333998182) (lf 1663051) (lf 1663051)) (node (lf 131407277777063) (lf 855771896036704288) (lf 131407277777063) (lf 131407277777063)) (lf 3359063)) (node (node (lf 12819095703) (lf 1144039658134208570) (lf 12819095703) (lf 12819095703)) (node (lf 12396716465226540220432) (lf 1044943974328483848) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 110621361578709332567638062) (lf 1044939578966261808) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 83572212072472))) (node (node (node (lf 1122439) (lf 1008926169741606923) (lf 1122439) (lf 1122439)) (node (lf 11745452199) (lf 8634085144969901506636) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 1044926382947483668) (lf 1794139) (lf 1794139)) (lf 1007723)) (node (node (lf 14026940557) (lf 8412724187497681911832) (lf 14026940557) (lf 14026940557)) (node (lf 11953868503918561476612) (lf 9371972927815693402198) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 12986944728738600517664) (lf 891795195497594902) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277089)) (node (node (lf 101715094462601) (lf 1144034160575987740) (lf 101715094462601) (lf 101715094462601)) (node (lf 8634058124478226456714) (lf 101166210834470) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9076870067985174806694) (lf 891813892295540772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408225)) (node (node (lf 1008894837821472912) (lf 117661971955796) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 132506252353681) (lf 7453151215494289850380) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773452463) (lf 127556101013566) (lf 140203773452463) (lf 140203773452463)) (lf 126453166161948)))) (node (node (node (node (lf 155659) (lf 15033491552) (lf 155659) (lf 155659)) (node (lf 11745419427) (lf 128657491050586) (lf 11745419427) (lf 11745419427)) (node (lf 48933972254741) (lf 720652912099065868) (lf 48933972254741) (lf 48933972254741)) (node (lf 132506722107568) (lf 1071961172301512766) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1155085) (lf 1053925882802176024) (lf 1155085) (lf 1155085)) (node (lf 12819308711) (lf 9371909876321398472788) (lf 12819308711) (lf 12819308711)) (node (lf 6510321741) (lf 7010456384819777716246) (lf 6510321741) (lf 6510321741)) (lf 3195139)) (node (node (lf 46731190542357) (lf 128649974464540) (lf 46731190542357) (lf 46731190542357)) (node (lf 1630279) (lf 8855491117547673960538) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 6272631660065350516762) (lf 15504007331) (lf 15504007331)) (lf 3326271)) (node (node (lf 981871590588432522) (lf 14362001466) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 112713499443340) (lf 1044917586049024008) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407411765419) (lf 101166210547750) (lf 131407411765419) (lf 131407411765419)) (lf 3309935))) (node (node (node (lf 1335435) (lf 17046683659) (lf 1335435) (lf 1335435)) (node (lf 1053937981793255562) (lf 136354877866086) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 103367511432038939215151126) (lf 909828289194442764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958549) (lf 1071978764487606360) (lf 958549) (lf 958549))) (node (node (lf 1187975) (lf 136349643374616) (lf 1187975) (lf 1187975)) (node (lf 16711622809) (lf 8855464092651374805076) (lf 16711622809) (lf 16711622809)) (node (lf 105785658223678075989245982) (lf 1044925283570057238) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244303)) (node (node (lf 10256777027746147745798) (lf 1008918473160097820) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14027382921) (lf 8855473108646722584676) (lf 14027382921) (lf 14027382921)) (node (lf 125909249589412) (lf 6494001599448057430048) (lf 125909249589412) (lf 125909249589412)) (lf 3244363)) (node (node (lf 4228112411) (lf 1053959967663112250) (lf 4228112411) (lf 4228112411)) (node (lf 16040730831) (lf 6494019600652427411464) (lf 16040730831) (lf 16040730831)) (node (lf 1957999) (lf 8781541985277836836906) (lf 1957999) (lf 1957999)) (lf 3375485))) (node (node (node (lf 11074084997) (lf 1035944469373550599) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 8412679180088710447180) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882133) (lf 8781325800401094754324) (lf 66526426882133) (lf 66526426882133)) (lf 2023655)) (node (node (lf 2214731789) (lf 9371900836136794882072) (lf 2214731789) (lf 2214731789)) (node (lf 13356277955) (lf 8855419057754612645974) (lf 13356277955) (lf 13356277955)) (node (lf 8265145767599913156766) (lf 936849887629803542) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195163)) (node (node (lf 48929945346057) (lf 981902372551442460) (lf 48929945346057) (lf 48929945346057)) (node (lf 99740291179273090748661770) (lf 9372063014101892137072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143526599) (lf 1071944679627096096) (lf 131407143526599) (lf 131407143526599)) (lf 3277145)) (node (node (lf 1318945) (lf 1144042956669141050) (lf 1318945) (lf 1318945)) (node (lf 132505178595533) (lf 1071984263790706696) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735787) (lf 909823887658270768) (lf 140203907735787) (lf 140203907735787)) (lf 918817896196046872))) (node (node (node (lf 1122313) (lf 1053965467436007520) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 9150611993433217990732) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357895706) (lf 855785094202769428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007709)) (node (node (lf 11879587985) (lf 9150593950447406153752) (lf 11879587985) (lf 11879587985)) (node (lf 13758931139) (lf 9150639020528540401750) (lf 13758931139) (lf 13758931139)) (node (lf 15101313184) (lf 1044946174291296278) (lf 15101313184) (lf 15101313184)) (lf 3211559)) (node (node (lf 101715631349897) (lf 1080987063388209180) (lf 101715631349897) (lf 101715631349897)) (node (lf 44535388921925) (lf 127555160989744) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145191) (lf 1071957877390688292) (lf 16175145191) (lf 16175145191)) (lf 3375461)) (node (node (lf 2886000675) (lf 126458065109076) (lf 2886000675) (lf 2886000675)) (node (lf 6107603027) (lf 1044916486805815308) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762365821102) (lf 936856486981271620) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 119856096297018)))) (node (node (node (node (lf 548883) (lf 15301640203) (lf 548883) (lf 548883)) (node (lf 3288653861) (lf 125359358771296) (lf 3288653861) (lf 3288653861)) (node (lf 102762974726248130400518164) (lf 1044925282898968588) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974947) (lf 8781560015069509140550) (lf 974947) (lf 974947))) (node (node (lf 79174300680324) (lf 1008889885857628184) (lf 79174300680324) (lf 79174300680324)) (node (lf 16577405079) (lf 8634058127770183745620) (lf 16577405079) (lf 16577405079)) (node (lf 6241755165) (lf 6493974572352735019030) (lf 6241755165) (lf 6241755165)) (lf 3514795)) (node (node (lf 10268876947) (lf 14362001436) (lf 10268876947) (lf 10268876947)) (node (lf 12027736550504854511622) (lf 9372026973210245202010) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1876069) (lf 792718202718519322) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 18143888187405) (lf 16643981370) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436465223) (lf 828750301493461000) (lf 5436465223) (lf 5436465223)) (node (lf 130857655943338) (lf 909818390100131878) (lf 130857655943338) (lf 130857655943338)) (lf 3457393))) (node (node (node (lf 1597603) (lf 1026932874555457612) (lf 1597603) (lf 1597603)) (node (lf 3288686629) (lf 139654083887216) (lf 3288686629) (lf 3288686629)) (node (lf 118211661586583) (lf 7674737324360576057356) (lf 118211661586583) (lf 118211661586583)) (lf 8121147479)) (node (node (lf 1302667) (lf 8265060162915189489688) (lf 1302667) (lf 1302667)) (node (lf 1432179320012783646) (lf 8855473099850629562452) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 123710025195679) (lf 7674611229068567592982) (lf 123710025195679) (lf 123710025195679)) (lf 3178773)) (node (node (lf 118207768879251) (lf 1080976068271767580) (lf 118207768879251) (lf 118207768879251)) (node (lf 15637979273) (lf 9150639028225121796196) (lf 15637979273) (lf 15637979273)) (node (lf 61029808136231) (lf 765699903489130528) (lf 61029808136231) (lf 61029808136231)) (lf 3178833)) (node (node (lf 6375858207) (lf 1035947767908483130) (lf 6375858207) (lf 6375858207)) (node (lf 14966972615) (lf 792708307113869320) (lf 14966972615) (lf 14966972615)) (node (lf 62129856897071) (lf 1071950177185234986) (lf 62129856897071) (lf 62129856897071)) (lf 3473789))) (node (node (node (lf 13221601413) (lf 1117009265149542484) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 8265123241897275113548) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882073) (lf 693635712381304852) (lf 66526426882073) (lf 66526426882073)) (lf 206716307161204)) (node (node (lf 3288473609) (lf 8634040080386325397528) (lf 3288473609) (lf 3288473609)) (node (lf 13624729795) (lf 8634085150467459645526) (lf 13624729795) (lf 13624729795)) (node (lf 9371950412022486253726) (lf 7231979443291280621590) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3375389)) (node (node (lf 48930482233353) (lf 1117010363385823260) (lf 48930482233353) (lf 48930482233353)) (node (lf 129206509478091) (lf 720652914045222924) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805726941351) (lf 1044926384021225508) (lf 135805726941351) (lf 135805726941351)) (lf 3440987)) (node (node (lf 10625756950164884652048) (lf 119860458373196) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 16174948557) (lf 6051198665889813790732) (lf 16174948557) (lf 16174948557)) (node (lf 132507192058063) (lf 999895880608448560) (lf 132507192058063) (lf 132507192058063)) (lf 1116976279800709144))) (node (node (node (lf 10268778629) (lf 1053968765970890854) (lf 10268778629) (lf 10268778629)) (node (lf 401455) (lf 8855491109851092566092) (lf 401455) (lf 401455)) (node (lf 122610245001371) (lf 1044939577087213588) (lf 122610245001371) (lf 122610245001371)) (lf 69826438225983)) (node (node (lf 1204243) (lf 9150611964845915668504) (lf 1204243) (lf 1204243)) (node (lf 125907840311491) (lf 9372062999808240975958) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 8781587010278994346006) (lf 1859683) (lf 1859683)) (lf 3424553)) (node (node (lf 828750302635278472) (lf 1053967664244621340) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 51132727140365) (lf 6051162634893771505672) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712016101) (lf 1071984265669754916) (lf 16712016101) (lf 16712016101)) (lf 3506533)) (node (node (lf 11476983971) (lf 139652204838996) (lf 11476983971) (lf 11476983971)) (node (lf 14698586323) (lf 6493929530858903093260) (lf 14698586323) (lf 14698586323)) (node (lf 62129856716849) (lf 114361558040656) (lf 62129856716849) (lf 62129856716849)) (lf 13691314252)))) (node (node (node (node (lf 1138821) (lf 15704342539) (lf 1138821) (lf 1138821)) (node (lf 162730942447652) (lf 136354475212896) (lf 162730942447652) (lf 162730942447652)) (node (lf 117112082825364) (lf 7305676342096147333132) (lf 117112082825364) (lf 117112082825364)) (node (lf 1007699) (lf 1071965570348023878) (lf 1007699) (lf 1007699))) (node (node (lf 253969) (lf 1116976278525132824) (lf 253969) (lf 253969)) (node (lf 16577257623) (lf 8412724220483030745172) (lf 16577257623) (lf 16577257623)) (node (lf 69825498701911) (lf 7305631311597431685142) (lf 69825498701911) (lf 69825498701911)) (lf 3260681)) (node (node (lf 117108257235077) (lf 15435874332) (lf 117108257235077) (lf 117108257235077)) (node (lf 14430101703) (lf 9150612004428334268512) (lf 14430101703) (lf 14430101703)) (node (lf 13134604257418382180388) (lf 8191210137324945391642) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3162439)) (node (node (lf 10478164980977407000588) (lf 1117004865827602490) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6375989323) (lf 6493992579054663139336) (lf 6375989323) (lf 6375989323)) (node (lf 7315742797) (lf 1071984265803972646) (lf 7315742797) (lf 7315742797)) (lf 3375481))) (node (node (node (lf 1409359877) (lf 963886874261880839) (lf 1409359877) (lf 1409359877)) (node (lf 1351139265060618276) (lf 8412670172889455689804) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 135804116066455) (lf 127552744783884) (lf 135804116066455) (lf 135804116066455)) (lf 17114800375)) (node (node (lf 1433735) (lf 9371864807339775852568) (lf 1433735) (lf 1433735)) (node (lf 17114325151) (lf 9150639019429028773972) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862863) (lf 828759098526138390) (lf 140202833862863) (lf 140202833862863)) (lf 3162391)) (node (node (lf 14429708439) (lf 981901273039798300) (lf 14429708439) (lf 14429708439)) (node (lf 1044949476048404616) (lf 8855491124144743727206) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 128108608643271) (lf 936849888300892192) (lf 128108608643271) (lf 128108608643271)) (lf 3342673)) (node (node (lf 14966595743) (lf 1117015860944044090) (lf 14966595743) (lf 14966595743)) (node (lf 62127843434573) (lf 936849886690279432) (lf 62127843434573) (lf 62127843434573)) (node (lf 61030076833839) (lf 936849889374634032) (lf 61030076833839) (lf 61030076833839)) (lf 3383707))) (node (node (node (lf 73735) (lf 1117010364661170262) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 8855419052257054507084) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769369) (lf 720657310145576980) (lf 66526963769369) (lf 66526963769369)) (lf 16712122552)) (node (node (lf 5436219409) (lf 8265123213309972791320) (lf 5436219409) (lf 5436219409)) (node (lf 15235375299) (lf 8486529212276024311894) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 8191210135125922136086) (lf 53332690018337) (lf 53332690018337)) (lf 3522845)) (node (node (lf 88520954929301) (lf 1035947767908483100) (lf 88520954929301) (lf 88520954929301)) (node (lf 129207314800843) (lf 720660610626617370) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266394278) (lf 828759099465662500) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244383)) (node (node (lf 88521290481808) (lf 128656551526476) (lf 88521290481808) (lf 88521290481808)) (node (lf 132505178579089) (lf 828743704692031500) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773485287) (lf 882809992917844030) (lf 140203773485287) (lf 140203773485287)) (lf 112159514787868))) (node (node (node (lf 106507) (lf 1117021359777448042) (lf 106507) (lf 106507)) (node (lf 131953275027600) (lf 9372026965513663807564) (lf 131953275027600) (lf 131953275027600)) (node (lf 122060489179290) (lf 7674755343157132083220) (lf 122060489179290) (lf 122060489179290)) (lf 140204310388959)) (node (node (lf 10134659219) (lf 8855491081263790243864) (lf 10134659219) (lf 10134659219)) (node (lf 13758931077) (lf 8855446081551400173658) (lf 13758931077) (lf 13758931077)) (node (lf 6778806307) (lf 1044957169407737878) (lf 6778806307) (lf 6778806307)) (lf 3375405)) (node (node (lf 85231410240267290920763402) (lf 1117019159478976540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 100344827939109294114897932) (lf 1044912088490803208) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61030211084363) (lf 7305703377987562766374) (lf 61030211084363) (lf 61030211084363)) (lf 3457383)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (node (lf 14430134467) (lf 6493947545257412608012) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074449) (lf 15570763864) (lf 132507192074449) (lf 132507192074449)) (lf 14228185172))))) (node (node (node (node (node (lf 155653) (lf 14630838362) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 123159932829786) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 6051252709085342334988) (lf 1744981) (lf 1744981)) (node (lf 132507124957360) (lf 8781541996272953114686) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1269899) (lf 981868287690506264) (lf 1269899) (lf 1269899)) (node (lf 12416491669) (lf 8634040113371674230868) (lf 12416491669) (lf 12416491669)) (node (lf 6241869901) (lf 1071938082557329428) (lf 6241869901) (lf 6241869901)) (lf 140204243140798)) (node (node (lf 14161240211) (lf 475164) (lf 14161240211) (lf 14161240211)) (node (lf 117111747289221) (lf 9371972930014716657754) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 7010483408616565243930) (lf 15369789603) (lf 15369789603)) (lf 3359035)) (node (node (lf 981871590588432522) (lf 1117024657037197340) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 114362968260804) (lf 6124994647185017716744) (lf 114362968260804) (lf 114362968260804)) (node (lf 109412288167125515646877738) (lf 891813892429758502) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3162479))) (node (node (node (lf 1335431) (lf 16643981323) (lf 1335431) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 136354743648356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 52232775720983) (lf 1044931879968833548) (lf 52232775720983) (lf 52232775720983)) (node (lf 16510632146) (lf 127557308186704) (lf 16510632146) (lf 16510632146))) (node (node (lf 647199) (lf 123155503644696) (lf 647199) (lf 647199)) (node (lf 135252682260630) (lf 9371954912317672259668) (lf 135252682260630) (lf 135252682260630)) (node (lf 105784551419033653416149022) (lf 6272631657866327261206) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326221)) (node (node (lf 47830836371475) (lf 954875276826345500) (lf 47830836371475) (lf 47830836371475)) (node (lf 15637995717) (lf 9150666047623862812768) (lf 15637995717) (lf 15637995717)) (node (lf 127558718603460) (lf 828752502127362080) (lf 127558718603460) (lf 127558718603460)) (lf 3342663)) (node (node (lf 4228128799) (lf 1144030862041055290) (lf 4228128799) (lf 4228128799)) (node (lf 14027448523) (lf 7305658325498614562824) (lf 14027448523) (lf 14027448523)) (node (lf 7315693645) (lf 127555698245674) (lf 7315693645) (lf 7315693645)) (lf 3506553))) (node (node (node (lf 4630683653) (lf 1008922874092453972) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 9371900864724097204300) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 7674521155976508391444) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17114783959)) (node (node (lf 7600842271574581133446) (lf 8634031073187070640152) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 5033746499) (lf 8412697199984778100822) (lf 5033746499) (lf 5033746499)) (node (lf 140202699579599) (lf 1044931880639922198) (lf 140202699579599) (lf 140202699579599)) (lf 3326231)) (node (node (lf 48929945346069) (lf 1080980466318344220) (lf 48929945346069) (lf 48929945346069)) (node (lf 50033081294923) (lf 9150666053121420951658) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805324288199) (lf 1044943975939096608) (lf 135805324288199) (lf 135805324288199)) (lf 3490135)) (node (node (lf 14966579351) (lf 1053968763756265530) (lf 14966579351) (lf 14966579351)) (node (lf 12396716473473078771728) (lf 909801897425715208) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 110621361578709332299202606) (lf 8781532981377116962864) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 83572212318232))) (node (node (node (lf 1237127) (lf 1008926172627337306) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 9150593979034708475980) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 765693306419363860) (lf 52232909840411) (lf 52232909840411)) (lf 1007707)) (node (node (lf 10805715081) (lf 8486511163792654336024) (lf 10805715081) (lf 10805715081)) (node (lf 11953940561512599404548) (lf 9150621006130030886998) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12986944727638820388896) (lf 1044943975268007958) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3293473)) (node (node (lf 88520954912905) (lf 1026943867054456860) (lf 88520954912905) (lf 88520954912905)) (node (lf 8634058123378647646346) (lf 101166881923120) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132506789404901) (lf 936849888569327652) (lf 132506789404901) (lf 132506789404901)) (lf 3440993)) (node (node (lf 123156108083344) (lf 119860995244116) (lf 123156108083344) (lf 123156108083344)) (node (lf 8855446076609906966672) (lf 7674512144379207122956) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9372026984762366017742) (lf 1071961177267748926) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 128652189450268)))) (node (node (node (node (lf 286731) (lf 15033171979) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 131956025983066) (lf 15503515811) (lf 15503515811)) (node (lf 102762974726248130400632900) (lf 7453223273088327909388) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958563) (lf 8781541999571487998020) (lf 958563) (lf 958563))) (node (node (lf 5167620109) (lf 1080947480969052184) (lf 5167620109) (lf 5167620109)) (node (lf 12819308695) (lf 8265123246295321624660) (lf 12819308695) (lf 12819308695)) (node (lf 6510321693) (lf 7674539171474529533974) (lf 6510321693) (lf 6510321693)) (lf 3318163)) (node (node (lf 10182728842672787832836) (lf 136347495383068) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12027664488512300269574) (lf 9150639022727563657306) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772442819) (lf 6493992588950267789338) (lf 15772442819) (lf 15772442819)) (lf 3350935)) (node (node (lf 18143888236565) (lf 14630469690) (lf 18143888236565) (lf 18143888236565)) (node (lf 114362968211596) (lf 6051252706886319079432) (lf 114362968211596) (lf 114362968211596)) (node (lf 129207851638955) (lf 999900283486847014) (lf 129207851638955) (lf 129207851638955)) (lf 3342703))) (node (node (node (lf 1597579) (lf 954875280517398604) (lf 1597579) (lf 1597579)) (node (lf 128654538793098) (lf 131957099724906) (lf 128654538793098) (lf 128654538793098)) (node (lf 103367511432038389123694614) (lf 936849886958714892) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 130857453863000) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 139648178307096) (lf 1302673) (lf 1302673)) (node (lf 34638576050203) (lf 9150611997831264501844) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195735) (lf 828753600967917590) (lf 123710025195735) (lf 123710025195735)) (lf 3260687)) (node (node (lf 10256777031044749778950) (lf 1026932871938015260) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 15637995657) (lf 9150621013826612281444) (lf 15637995657) (lf 15637995657)) (node (lf 127558718357668) (lf 828753601639006240) (lf 127558718357668) (lf 127558718357668)) (lf 3342667)) (node (node (lf 6375596059) (lf 1117010363385823290) (lf 6375596059) (lf 6375596059)) (node (lf 13893198023) (lf 828755799051681800) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929895) (lf 1044946175633473578) (lf 62129856929895) (lf 62129856929895)) (lf 3391869))) (node (node (node (lf 13221568645) (lf 1053958868151468039) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 8634040108973627719756) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603545) (lf 6051225691885624573972) (lf 48934106603545) (lf 48934106603545)) (lf 2023639)) (node (node (lf 3288473613) (lf 8043744270026546003992) (lf 3288473613) (lf 3288473613)) (node (lf 13624713411) (lf 9150566962934502342742) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161194654) (lf 101165136805910) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3244315)) (node (node (lf 18143619751945) (lf 1008923970718318620) (lf 18143619751945) (lf 18143619751945)) (node (lf 99740291233317385788735498) (lf 666609718516678668) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143526567) (lf 828753601907441700) (lf 131407143526567) (lf 131407143526567)) (lf 3342681)) (node (node (lf 53328528777241) (lf 1117024657037197370) (lf 53328528777241) (lf 53328528777241)) (node (lf 15101206735) (lf 5534689831825006821388) (lf 15101206735) (lf 15101206735)) (node (lf 132507192090831) (lf 1044946176036126768) (lf 132507192090831) (lf 132507192090831)) (lf 981868290979348504))) (node (node (node (lf 1677795333) (lf 1117015862219309152) (lf 1677795333) (lf 1677795333)) (node (lf 16040583343) (lf 9371972922318135263308) (lf 16040583343) (lf 16040583343)) (node (lf 104576584816600607743361050) (lf 936849887495585812) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 893021)) (node (node (lf 14027071633) (lf 9371954879332323426328) (lf 14027071633) (lf 14027071633)) (node (lf 14295802051) (lf 9371999949413457674326) (lf 14295802051) (lf 14295802051)) (node (lf 123709957996704) (lf 936831191771381782) (lf 123709957996704) (lf 123709957996704)) (lf 3227943)) (node (node (lf 720660063086346376) (lf 1117015860944044060) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 44535388921869) (lf 15570763899) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712016103) (lf 1044946175230820388) (lf 16712016103) (lf 16712016103)) (lf 3391845)) (node (node (lf 11208532131) (lf 128657088397396) (lf 11208532131) (lf 11208532131)) (node (lf 5704933443) (lf 8781316788803793485836) (lf 5704933443) (lf 5704933443)) (node (lf 9372026984762097385646) (lf 127556637884486) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 128652189450298)))) (node (node (node (node (lf 548899) (lf 15436144742) (lf 548899) (lf 548899)) (node (lf 2617548809) (lf 126458870415456) (lf 2617548809) (lf 2617548809)) (node (lf 117112149942421) (lf 828753600296828940) (lf 117112149942421) (lf 117112149942421)) (node (lf 974931) (lf 1044949476047454278) (lf 974931) (lf 974931))) (node (node (lf 918813498284261508) (lf 1026904284635545624) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819161239) (lf 8855419056655101018196) (lf 12819161239) (lf 12819161239)) (node (lf 1826911) (lf 828750302432985110) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 117108257235091) (lf 14630469660) (lf 117108257235091) (lf 117108257235091)) (node (lf 98531217821735768159698950) (lf 9372063002007264231514) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604257418382426180) (lf 1044931880908357658) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3227973)) (node (node (lf 51129237020685) (lf 17046683706) (lf 51129237020685) (lf 51129237020685)) (node (lf 6376005711) (lf 720650713075810312) (lf 6376005711) (lf 6376005711)) (node (lf 129207784521898) (lf 999890383050309670) (lf 129207784521898) (lf 129207784521898)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 1035940073810214988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288686605) (lf 139654620758136) (lf 3288686605) (lf 3288686605)) (node (lf 135804653068487) (lf 1044943974596919308) (lf 135804653068487) (lf 135804653068487)) (lf 8523800679)) (node (node (lf 1433739) (lf 8412634115505134338072) (lf 1433739) (lf 1433739)) (node (lf 1432213954964602910) (lf 9150621005030519259220) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 123710025162959) (lf 765694405930991638) (lf 123710025162959) (lf 123710025162959)) (lf 3195157)) (node (node (lf 10671562903) (lf 1117004865827602460) (lf 10671562903) (lf 10671562903)) (node (lf 15638077577) (lf 9371999957110039068772) (lf 15638077577) (lf 15638077577)) (node (lf 13208400242012121219142) (lf 792721501253402656) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3211601)) (node (node (lf 10805829787) (lf 1117012562409111610) (lf 10805829787) (lf 10805829787)) (node (lf 16040714439) (lf 1044931879700398088) (lf 16040714439) (lf 16040714439)) (node (lf 69826572574799) (lf 855785096081817648) (lf 69826572574799) (lf 69826572574799)) (lf 3506557))) (node (node (node (lf 11074183301) (lf 1008923970718318603) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 8412697194487219961932) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 1044919785877618708) (lf 66526963769429) (lf 66526963769429)) (lf 1693419988264583256)) (node (node (lf 5435957257) (lf 8855401009271242670104) (lf 5435957257) (lf 5435957257)) (node (lf 14161600707) (lf 8855446079352376918102) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 7453340372176197894166) (lf 1843297) (lf 1843297)) (lf 3440925)) (node (node (lf 10330573015638421454868) (lf 1144031961552699420) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 120410282221763) (lf 720652914447876108) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143297191) (lf 7674611236765148987428) (lf 131407143297191) (lf 131407143297191)) (lf 3473755)) (node (node (lf 10625756950164884619280) (lf 123158993305676) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14027432081) (lf 6124985642184786214924) (lf 14027432081) (lf 14027432081)) (node (lf 132507192058031) (lf 127555160703024) (lf 132507192058031) (lf 132507192058031)) (lf 1105948))) (node (node (node (lf 10268844169) (lf 1144040758518464614) (lf 10268844169) (lf 10268844169)) (node (lf 925745) (lf 9150639015030982262860) (lf 925745) (lf 925745)) (node (lf 120410684874907) (lf 8781505944386189901844) (lf 120410684874907) (lf 120410684874907)) (lf 14093884496544902529118)) (node (node (lf 1543675923) (lf 9371972893730832941080) (lf 1543675923) (lf 1543675923)) (node (lf 125908377182403) (lf 8412724223781565628506) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 999881586957287446) (lf 6913040483) (lf 6913040483)) (lf 3457321)) (node (node (lf 828750302635262088) (lf 1080989262411497500) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 59928820162573) (lf 6272523563778688778248) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712081641) (lf 828755801064947750) (lf 16712081641) (lf 16712081641)) (lf 3539301)) (node (node (lf 15235080355) (lf 119861129461846) (lf 15235080355) (lf 15235080355)) (node (lf 14295916739) (lf 1044917586317459468) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792662171728) (lf 999913478834339920) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 13690830859)))) (node (node (node (node (lf 1204357) (lf 15704612970) (lf 1204357) (lf 1204357)) (node (lf 162730271342600) (lf 139653010145376) (lf 162730271342600) (lf 162730271342600)) (node (lf 117112082825364) (lf 7453250294686092181516) (lf 117112082825364) (lf 117112082825364)) (node (lf 811091) (lf 1044957172628963398) (lf 811091) (lf 811091))) (node (node (lf 385041) (lf 112160387203096) (lf 385041) (lf 385041)) (node (lf 104465954029718) (lf 8486511196778003169364) (lf 104465954029718) (lf 104465954029718)) (node (lf 53332690001951) (lf 7674566193072293806102) (lf 53332690001951) (lf 53332690001951)) (lf 3326217)) (node (node (lf 14295441557) (lf 15704342556) (lf 14295441557) (lf 14295441557)) (node (lf 15503843527) (lf 9371972933313251541088) (lf 15503843527) (lf 15503843527)) (node (lf 128108474425541) (lf 1044943975536443418) (lf 128108474425541) (lf 128108474425541)) (lf 3211591)) (node (node (lf 10478164982626875768844) (lf 1144026463994478650) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 7449731147) (lf 828752500516749320) (lf 7449731147) (lf 7449731147)) (node (lf 893035) (lf 828759099868315690) (lf 893035) (lf 893035)) (lf 3408249))) (node (node (node (lf 2483101701) (lf 963886874261880843) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376584917004) (lf 8486457149184428113996) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 1108007568553951430) (lf 5903633724897170210836) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16712130791)) (node (node (lf 1695879) (lf 7896161310237346398232) (lf 1695879) (lf 1695879)) (node (lf 139650795946142) (lf 9371999948313946046548) (lf 139650795946142) (lf 139650795946142)) (node (lf 140202833862815) (lf 7010555464011580047382) (lf 140202833862815) (lf 140202833862815)) (lf 3211543)) (node (node (lf 7895918115861830975622) (lf 1008922871206674460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 127556637982856) (lf 9150639029324633423974) (lf 127556637982856) (lf 127556637982856)) (node (lf 128108608643239) (lf 101165807894560) (lf 128108608643239) (lf 128108608643239)) (lf 3391829)) (node (node (lf 10671579287) (lf 1053967664244621370) (lf 10671579287) (lf 10671579287)) (node (lf 62128917192781) (lf 101164197281800) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291535) (lf 101166881636400) (lf 69826438291535) (lf 69826438291535)) (lf 3408255))) (node (node (node (lf 188423) (lf 1144031961552699403) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 9150566957436944203852) (lf 11879702695) (lf 11879702695)) (node (lf 12691792317210438565912) (lf 1044923084412551188) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 136905708339384)) (node (node (lf 9731940489) (lf 8634058094784834912280) (lf 9731940489) (lf 9731940489)) (node (lf 8338874188302428700867) (lf 8634103164865969160278) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 1044939577221431318) (lf 53332689952801) (lf 53332689952801)) (lf 3178785)) (node (node (lf 84122774184073) (lf 1053962166686400540) (lf 84122774184073) (lf 84122774184073)) (node (lf 129207314768067) (lf 909815093511405600) (lf 129207314768067) (lf 129207314768067)) (node (lf 8781695141208057757862) (lf 7674638258362913259556) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277151)) (node (node (lf 1008894837821472912) (lf 131955086458956) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 16175079633) (lf 7010429357724455305228) (lf 16175079633) (lf 16175079633)) (node (lf 140203773485263) (lf 891817192172601406) (lf 140203773485263) (lf 140203773485263)) (lf 116557561364508))) (node (node (node (lf 221195) (lf 10200776728) (lf 221195) (lf 221195)) (node (lf 131953275027600) (lf 8043744303011894837332) (lf 131953275027600) (lf 131953275027600)) (node (lf 120410617757850) (lf 909808494495481876) (lf 120410617757850) (lf 120410617757850)) (lf 140204310388927)) (node (node (lf 10403094675) (lf 9150638986443679940632) (lf 10403094675) (lf 10403094675)) (node (lf 15369674949) (lf 9150593986731289870426) (lf 15369674949) (lf 15369674949)) (node (lf 7181492323) (lf 8781650060673777647638) (lf 7181492323) (lf 7181492323)) (lf 3391789)) (node (node (lf 85232590831888008332066826) (lf 1144040757645852700) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 114912724082885) (lf 828743704423596040) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076604459) (lf 792724799788285990) (lf 61030076604459) (lf 61030076604459)) (lf 3359083)) (node (node (lf 827429) (lf 128657222615126) (lf 827429) (lf 827429)) (node (lf 14430134419) (lf 828747003226963980) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 127558248497246) (lf 132507192074417) (lf 132507192074417)) (lf 14227767307))))) (node (node (node (node (node (lf 548869) (lf 14630469643) (lf 548869) (lf 548869)) (node (lf 6912598055) (lf 125358956118106) (lf 6912598055) (lf 6912598055)) (node (lf 51133264076869) (lf 828750301761896460) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085498367650955440) (lf 1044946176975650878) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1400971) (lf 1008889885857382424) (lf 1400971) (lf 1400971)) (node (lf 1351829) (lf 8855401042256591503444) (lf 1351829) (lf 1351829)) (node (lf 6241869853) (lf 1044957169273520148) (lf 6241869853) (lf 6241869853)) (lf 140203706269886)) (node (node (lf 945840594210685075) (lf 119852807700508) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 125907840311429) (lf 8634112174264247173210) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772475619) (lf 7305631313796454940698) (lf 15772475619) (lf 15772475619)) (lf 3277119)) (node (node (lf 119857371897994) (lf 1144046255204073500) (lf 119857371897994) (lf 119857371897994)) (node (lf 936861435992506508) (lf 828744803935240200) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411962059) (lf 909828290939273254) (lf 131407411962059) (lf 131407411962059)) (lf 3244399))) (node (node (node (lf 1597575) (lf 16644137080) (lf 1597575) (lf 1597575)) (node (lf 129204361715875) (lf 139653278580836) (lf 129204361715875) (lf 129204361715875)) (node (lf 48934106488855) (lf 882806691430170636) (lf 48934106488855) (lf 48934106488855)) (node (lf 991349) (lf 1071971067906162768) (lf 991349) (lf 991349))) (node (node (lf 81605370723245044590002182) (lf 125354526933016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1515673) (lf 8486529211176512684116) (lf 1515673) (lf 1515673)) (node (lf 105785658228184424664121374) (lf 6493992586751244533782) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162383)) (node (node (lf 10256524826167014998022) (lf 963882476215304220) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13356277897) (lf 9372026976508780085344) (lf 13356277897) (lf 13356277897)) (node (lf 127558718603428) (lf 8191093047033168429088) (lf 127558718603428) (lf 127558718603428)) (lf 3162443)) (node (node (lf 6375612447) (lf 1008923970718318650) (lf 6375612447) (lf 6375612447)) (node (lf 14027448519) (lf 747672310840082440) (lf 14027448519) (lf 14027448519)) (node (lf 893029) (lf 8781532978078582079530) (lf 893029) (lf 893029)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 1026937269984591879) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 8043744298613848326220) (lf 3288719403) (lf 3288719403)) (node (lf 9076798001593970114710) (lf 675621313871790100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089207)) (node (node (lf 1187857) (lf 8855392002071987912728) (lf 1187857) (lf 1187857)) (node (lf 5570617411) (lf 8486484176279750525014) (lf 5570617411) (lf 5570617411)) (node (lf 140202699579551) (lf 882806692101259286) (lf 140202699579551) (lf 140202699579551)) (lf 3490073)) (node (node (lf 18143619768329) (lf 1117009263874179100) (lf 18143619768329) (lf 18143619768329)) (node (lf 58829979623499) (lf 9372026982006338224234) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805324288167) (lf 909815091565248544) (lf 135805324288167) (lf 135805324288167)) (lf 3178841)) (node (node (lf 14966841503) (lf 1144040757645852730) (lf 14966841503) (lf 14966841503)) (node (lf 14027448525) (lf 999873890375893000) (lf 14027448525) (lf 14027448525)) (node (lf 110621361574202983892762670) (lf 1044943977012838448) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 10201653272))) (node (node (node (lf 1368199) (lf 1117012563684425818) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 8634103159368411021388) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357961290) (lf 792714904183635988) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1007675)) (node (node (lf 11879456905) (lf 8634085116382599184408) (lf 11879456905) (lf 11879456905)) (node (lf 11953940565910645915652) (lf 9371981935014948159574) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123710025113761) (lf 8781541974282720559126) (lf 123710025113761) (lf 123710025113761)) (lf 3326241)) (node (node (lf 101715631349909) (lf 1035951066443415580) (lf 101715631349909) (lf 101715631349909)) (node (lf 8634058124478159274122) (lf 936845487368699952) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257893) (lf 101166076330020) (lf 15638257893) (lf 15638257893)) (lf 3490145)) (node (node (lf 1335331) (lf 123159530176596) (lf 1335331) (lf 1335331)) (node (lf 1728595) (lf 666609716570521612) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 891820490707484740) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 136348770959388)))) (node (node (node (node (lf 548875) (lf 15301640199) (lf 548875) (lf 548875)) (node (lf 15503581351) (lf 136354072559706) (lf 15503581351) (lf 15503581351)) (node (lf 102762974726248130400632852) (lf 7674584201973245181964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958547) (lf 8781587035567761784900) (lf 958547) (lf 958547))) (node (node (lf 81000833945388945089052676) (lf 1116976278524887064) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508055) (lf 8412697198885266473044) (lf 12416508055) (lf 12416508055)) (node (lf 6241820749) (lf 8191048005539336503318) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 83418980732527781374738436) (lf 13690830876) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12027736546106338197510) (lf 9371999951612480929882) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772442787) (lf 828753601236353050) (lf 15772442787) (lf 15772442787)) (lf 3547567)) (node (node (lf 18143888236557) (lf 15301640250) (lf 18143888236557) (lf 18143888236557)) (node (lf 1695823) (lf 6125039683181291503624) (lf 1695823) (lf 1695823)) (node (lf 130857656139978) (lf 127555698212902) (lf 130857656139978) (lf 130857656139978)) (lf 3375473))) (node (node (node (lf 1335443) (lf 981896878281670732) (lf 1335443) (lf 1335443)) (node (lf 128654337392778) (lf 136355146301546) (lf 128654337392778) (lf 128654337392778)) (node (lf 122609976631495) (lf 127555697999884) (lf 122609976631495) (lf 122609976631495)) (lf 8523817079)) (node (node (lf 1433745) (lf 7896125281440327368728) (lf 1433745) (lf 1433745)) (node (lf 11585104751532957909034) (lf 9371972926716181774420) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025195727) (lf 6494019608349008805910) (lf 123710025195727) (lf 123710025195727)) (lf 3293455)) (node (node (lf 10256777031044682629126) (lf 1035940071326973980) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15638077637) (lf 9371981942711529554020) (lf 15638077637) (lf 15638077637)) (node (lf 1892455) (lf 7674593220167616217120) (lf 1892455) (lf 1892455)) (lf 3457357)) (node (node (lf 4228112407) (lf 1008926169741606970) (lf 4228112407) (lf 4228112407)) (node (lf 14966972619) (lf 765686709349597192) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574827) (lf 1044949474168406058) (lf 69826572574827) (lf 69826572574827)) (lf 3416479))) (node (node (node (lf 10000375941) (lf 1053958868151468043) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 8855401037858544992332) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 828747003763834900) (lf 66526963769431) (lf 66526963769431)) (lf 2039929)) (node (node (lf 5435957261) (lf 8265105198911463276568) (lf 5435957261) (lf 5435957261)) (node (lf 14161584323) (lf 8412724221582542372950) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918371161129118) (lf 127555698081814) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277083)) (node (node (lf 48930482233365) (lf 1026938369496236060) (lf 48930482233365) (lf 48930482233365)) (node (lf 113813212455107) (lf 666609718919331852) (lf 113813212455107) (lf 113813212455107)) (node (lf 127008828350631) (lf 7305658340891777351716) (lf 127008828350631) (lf 127008828350631)) (lf 3359067)) (node (node (lf 10625473221738958618640) (lf 116561923440716) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 16174948559) (lf 5682263784414951669772) (lf 16174948559) (lf 16174948559)) (node (lf 132507192090799) (lf 936845485422542896) (lf 132507192090799) (lf 132507192090799)) (lf 1026904287253135384))) (node (node (node (lf 1677860873) (lf 1053967666190827620) (lf 1677860873) (lf 1677860873)) (node (lf 8781505959783715651750) (lf 9150621000632472748108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610245066955) (lf 101165002588180) (lf 122610245066955) (lf 122610245066955)) (lf 1711434936395595868)) (node (node (lf 14027202705) (lf 8634103130781108699160) (lf 14027202705) (lf 14027202705)) (node (lf 15369543875) (lf 9150666042126304673878) (lf 15369543875) (lf 15369543875)) (node (lf 123709957996704) (lf 8191291199919214952470) (lf 123709957996704) (lf 123709957996704)) (lf 3260711)) (node (node (lf 828750302635278484) (lf 1144037459110920220) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 42336231399437) (lf 15570264152) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803301) (lf 1044949473765752868) (lf 136905372803301) (lf 136905372803301)) (lf 3424613)) (node (node (lf 11476967587) (lf 131955623329876) (lf 11476967587) (lf 11476967587)) (node (lf 6107619411) (lf 6051207673089068548108) (lf 6107619411) (lf 6107619411)) (node (lf 9372022478413690945710) (lf 936859785516154954) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 136348770959418)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15435874315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 128657893703776) (lf 3288653833) (lf 3288653833)) (node (lf 14295908548) (lf 747674509863337996) (lf 14295908548) (lf 14295908548)) (node (lf 974899) (lf 8781587036667273412678) (lf 974899) (lf 974899))) (node (node (lf 112159850864778) (lf 1035911484024504344) (lf 112159850864778) (lf 112159850864778)) (node (lf 16577454247) (lf 9150566961834990714964) (lf 16577454247) (lf 16577454247)) (node (lf 53332690034775) (lf 7010483406417541988374) (lf 53332690034775) (lf 53332690034775)) (lf 3211529)) (node (node (lf 14295408787) (lf 15033171996) (lf 14295408787) (lf 14295408787)) (node (lf 14430036163) (lf 8634103170363527299168) (lf 14430036163) (lf 14430036163)) (node (lf 13134604257418382426148) (lf 936849887898239002) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3260741)) (node (node (lf 10478164982626875818004) (lf 981896874993221690) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7449747535) (lf 1044923083607244808) (lf 7449747535) (lf 7449747535)) (node (lf 7584194667) (lf 127554489614374) (lf 7584194667) (lf 7584194667)) (lf 3539313))) (node (node (node (lf 1089541) (lf 1053954472319729740) (lf 1089541) (lf 1089541)) (node (lf 2885984269) (lf 8043735291414593568844) (lf 2885984269) (lf 2885984269)) (node (lf 122609976533143) (lf 909804096448970764) (lf 122609976533143) (lf 122609976533143)) (lf 8523800663)) (node (node (lf 1695883) (lf 8633995044390051610648) (lf 1695883) (lf 1695883)) (node (lf 11732696719070832476190) (lf 9371981933915436531796) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 140202833862871) (lf 1044928582104989718) (lf 140202833862871) (lf 140202833862871)) (lf 3227925)) (node (node (lf 14429659287) (lf 1144026463994478620) (lf 14429659287) (lf 14429659287)) (node (lf 127557309087940) (lf 9150666049822886068324) (lf 127557309087940) (lf 127557309087940)) (node (lf 13208400242012121219110) (lf 8191147090228696973344) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244369)) (node (node (lf 10805829783) (lf 1144034160575987770) (lf 10805829783) (lf 10805829783)) (node (lf 16040845519) (lf 891813890416492552) (lf 16040845519) (lf 16040845519)) (node (lf 69826572574767) (lf 891813893100847152) (lf 69826572574767) (lf 69826572574767)) (lf 3539325))) (node (node (node (lf 13221666949) (lf 1008923973604081750) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 8486484170782192386124) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332377) (lf 6051252713483388846100) (lf 53332287332377) (lf 53332287332377)) (lf 206716307144792)) (node (node (lf 3288604689) (lf 9150548914451132366872) (lf 3288604689) (lf 3288604689)) (node (lf 15235342531) (lf 9150593984532266614870) (lf 15235342531) (lf 15235342531)) (node (lf 53332690051161) (lf 7674701301061115166742) (lf 53332690051161) (lf 53332690051161)) (lf 3473693)) (node (node (lf 10330573015638421454856) (lf 1008926169741606940) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 129206375243971) (lf 909804098797781004) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805189808295) (lf 765702102512386084) (lf 135805189808295) (lf 135805189808295)) (lf 3490139)) (node (node (lf 123705863954585) (lf 125358016593996) (lf 123705863954585) (lf 123705863954585)) (node (lf 132506252353741) (lf 6272559594774731063308) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735759) (lf 1071953475720118320) (lf 140203907735759) (lf 140203907735759)) (lf 229387))) (node (node (node (lf 684626317392527492) (lf 1080992562489983082) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879694480) (lf 9371999943915899535436) (lf 11879694480) (lf 11879694480)) (node (lf 122060489244874) (lf 1044943975133790228) (lf 122060489244874) (lf 122060489244874)) (lf 14093884496544902529086)) (node (node (lf 1812111379) (lf 9150620972045170425880) (lf 1812111379) (lf 1812111379)) (node (lf 14295867589) (lf 8486511200076538052698) (lf 14295867589) (lf 14295867589)) (node (lf 7181475939) (lf 127553415872534) (lf 7181475939) (lf 7181475939)) (lf 3195179)) (node (node (lf 1269787) (lf 1117018059967332380) (lf 1269787) (lf 1269787)) (node (lf 100344827939109294114947140) (lf 6493884492663606050824) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117024664621465828) (lf 765703202024013862) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359079)) (node (node (lf 15235113123) (lf 123159664394326) (lf 15235113123) (lf 15235113123)) (node (lf 14295916691) (lf 6051225687487578062860) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662171696) (lf 127557308973136) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 13691347020)))) (node (node (node (node (lf 1335429) (lf 16107233392) (lf 1335429) (lf 1335429)) (node (lf 162730942431240) (lf 126459138850916) (lf 162730942431240) (lf 162730942431240)) (node (lf 14295793812) (lf 765688908372852748) (lf 14295793812) (lf 14295793812)) (node (lf 2023651) (lf 1071984267951456326) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 116558433779736) (lf 647185) (lf 647185)) (node (lf 135252682408102) (lf 8634085149367948017748) (lf 135252682408102) (lf 135252682408102)) (node (lf 69825364451415) (lf 720658409657204758) (lf 69825364451415) (lf 69825364451415)) (lf 3178765)) (node (node (lf 14295408773) (lf 16107044892) (lf 14295408773) (lf 14295408773)) (node (lf 15503909063) (lf 9150621011627589025888) (lf 15503909063) (lf 15503909063)) (node (lf 128108474425509) (lf 127553684307994) (lf 128108474425509) (lf 128108474425509)) (lf 3227975)) (node (node (lf 1302559) (lf 981901273039798330) (lf 1302559) (lf 1302559)) (node (lf 6375989319) (lf 738665111585325064) (lf 6375989319) (lf 6375989319)) (node (lf 7584194661) (lf 792726998811541546) (lf 7584194661) (lf 7584194661)) (lf 3424633))) (node (node (node (lf 4630585349) (lf 963886877818667092) (lf 4630585349) (lf 4630585349)) (node (lf 1351139265060618252) (lf 8634031101774372962380) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 999917328870719638) (lf 6272568606372032331796) (lf 999917328870719638) (lf 999917328870719638)) (lf 16712130775)) (node (node (lf 1433759) (lf 8265096191712208519192) (lf 1433759) (lf 1433759)) (node (lf 1597507) (lf 9150666041026793046100) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 7674638250666331865110) (lf 122610245099727) (lf 122610245099727)) (lf 3227927)) (node (node (lf 1253401) (lf 1026937269984591900) (lf 1253401) (lf 1253401)) (node (lf 127557309087880) (lf 9371999958209550696550) (lf 127557309087880) (lf 127557309087880)) (node (lf 135805726957799) (lf 999900283084193824) (lf 135805726957799) (lf 135805726957799)) (lf 3424597)) (node (node (lf 12819095707) (lf 1080989262411497530) (lf 12819095707) (lf 12819095707)) (node (lf 62127843418129) (lf 127555697967112) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438291503) (lf 127555698294832) (lf 69826438291503) (lf 69826438291503)) (lf 3441023))) (node (node (node (lf 319495) (lf 1144031962425442390) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 8412724216084984234060) (lf 12819243183) (lf 12819243183)) (node (lf 12691900403601495457816) (lf 1044925283435839508) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 16712007864)) (node (node (lf 10805715085) (lf 9150566928849641881624) (lf 10805715085) (lf 10805715085)) (node (lf 1613893) (lf 8855464093750886432854) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 8781505945485701529622) (lf 53332287299617) (lf 53332287299617)) (lf 3211553)) (node (node (lf 88520954929289) (lf 1080983764853276700) (lf 88520954929289) (lf 88520954929289)) (node (lf 8043708269824413548682) (lf 127554087198752) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076843046387410583718) (lf 792723700276658212) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163)) (node (node (lf 123156108132504) (lf 136353133035596) (lf 123156108132504) (lf 123156108132504)) (node (lf 15101206673) (lf 7231790286609372577804) (lf 15101206673) (lf 15101206673)) (node (lf 140203773485231) (lf 936853188446388286) (lf 140203773485231) (lf 140203773485231)) (lf 119856096296988))) (node (node (node (lf 352267) (lf 918817891967795224) (lf 352267) (lf 352267)) (node (lf 16107577488) (lf 8265105231896812109908) (lf 16107577488) (lf 16107577488)) (node (lf 999919527894007962) (lf 1044949472692011028) (lf 999919527894007962) (lf 999919527894007962)) (lf 140203773386943)) (node (node (lf 14161191059) (lf 9371999915328597213208) (lf 14161191059) (lf 14161191059)) (node (lf 14295801989) (lf 9371954915616207143002) (lf 14295801989) (lf 14295801989)) (node (lf 15504023779) (lf 1071984264730230806) (lf 15504023779) (lf 15504023779)) (lf 3440941)) (node (node (lf 85232590957989897410068490) (lf 1080992560946429980) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 114912724082829) (lf 666607517547266056) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133265261609034) (lf 1044931881713664038) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3391851)) (node (node (lf 15369281699) (lf 131955757547606) (lf 15369281699) (lf 15369281699)) (node (lf 14698569923) (lf 7305604284502109274124) (lf 14698569923) (lf 14698569923)) (node (lf 132507191877809) (lf 130857454469230) (lf 132507191877809) (lf 132507191877809)) (lf 14362402902))))))
set_option maxRecDepth 524288 in
private def p31949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ac12882b29db703e402e8eda9f0706847c14f2181ba011c76c4f0b8cca3c8233cc6610cf13c0e0318f0a9d6706e4781463d8c7a3aca74bc0871d2d3a660438e989d1f021c747435f81120d7a04cc08301310d86044836086cb02241b2421180ce0842114c087045108ae043822a845b021c1164e4b810e392a117c087045d02560418094812f020c04b413d80ca04f20c2c0850309060e0428182831302140c44ea38c7a3a8a7c3c26d1e113e160a981d09f0701f407b818d02f53e0628680349eff06dc0ed40938106024a32cc63f0cb139b62738e6c9efb01447bdc08301be024a190c06906413de60dd84d29eef0fe423e4f758b961a1a384c75f0e111cb6386872c9d17012c7454077809201da7b9c3d307091b263d386c89ee303d40a081269edf00c41844f6d810a07047b14f6b836e03127b4c1ed0405393618f84428def1bdc11246ad810e3932053c6ad014d3d9e0258e649ecb03bc1d380c49ec703bc7b0c3a901893d7e0af8065027a0074785407782ba01da35cc7890d713d762f983c29eb701fc77e4f598e361a527abc05b01021a3c7a64f559e3607527a9c71d0e531ea43944ee3810e096c062436381120d8a38fc67309551aae0538ee302511a9e05386a70d561e9c3cc86950e3e01c4003830c86cf02241b34f5180ce09740624eff9dfe07527a7c1ab00fa03e477e4f479e8e0d9a7a6c39100b60b141874f4b80b60c3a7a4c73307853d1e01380c48d631ac40534f45850a0a827a1c05b028e04a27a0c57d06993ca626e8f289e7f1a6439b4f3d8d4e029a79dc2a705413ce602d803f00e13cde26e83c49e6b17c413e4f338ce60ad2383c7890e0d3cc6300827a9da7029c76981d48463021c1184f2f84c217ba38ac7990e293cb62fe8e5e8e4b1c343924f2b8bfa09f2354c6a9014d396e0538e5b07813ca605383c51cb7396c3534f2784c2180a792c6b502193c8e34c86a29e4312041f7849708d13c7e24b8b1c9e3b3c3c10d86f50f453c3e3138f0e9e371afc3704f198e761c343524f1781c209da77cc08301c23be278ac6531e2719bc3ce87af0f591bd63ca86f49d8f029c76380708cab189c1f5845909061952349c6930e813c463b284e29e1f18bc32947518f5e1d423cfc7a10f3d1abe35780a68e7b1ebc39e46798c6e126c33c4f0d81be3b7a3dcc7bb0f723aa235ac6b50f521a5a785c0e502be01da784c3ab01893c1e1db84ce9e0b037477a4ec5815a02cc7624f0382d63b5e07281da8def029c76b86f69e0307ac29982088ddb1e643764eff8dc21a663cc86989dfb01740538ee3025d1c163dd87048d431ea43504efb8cf2393e3378e4f0f713be602880929def1ea437b4ef58106011c049468f8e4a029c34786b09de71aac0534ef185823bbe053830f0d563bb63cc871e8de31bc43af87229dd70ebc2694ee9858a10a418a4ee781120e940624ee59dc6029a770cee1014d1afe3cc86be9dc71afc3cc86aa9dc31ab474181269dbf020c76246bb8f4e1aea76ec0a71d8f3b1c34a46cf8f121b3a76dc1a9024d1ba63d386e89db3018c03b46cb8f521b2a118c1ef04611c6e3d3871a9daf1ea43544ed5814e3b4e76386dc830f02140c346ef815a09da360c6c10f121bba768c6bb0f4e1a52767c1cf021a3b3636f8ecb8f521ad2764c0871d9139d60448e748d1b1a34378477f8f5e1dfa764c2650459062e042810103153b1e3d386a69d8b013c0494ec380ce09a40f682108f2717dc348c6910f2538ee71d86509d830bf420b4ebf87720e1275ec08503153aee1d984d29c7b18bc71e4eb98ba21a0a75bc2f7082d3ad60fa86249d6715b432c4655881e1d0432a86938d261e92758c48d039a138a757c1370545065e0bc81969d5318bc7544ead8c820aa432d4eab9cee00d2754c6610cf13a9e36a873f8f421cfa363c6930d8d1d3e3dd874e9d4b1d3c3dd879a9d4715a432c4ea181d609da74fc5750cb11d0e3dd87429d3b189474dc02f0062144274cc26504513a5e131822a9d2b0d641c24e938ca213843b2c79f0f421d92748c08703de09941154e8f83de08a2746c437085e041a745c06301ce01da222c2d308893a2604483ad05a60d9a743c3b3038a10dc2654e819cd63a042214001800e00140008393084e0c340948e858e423a0e3c486c08a8b14ec2a286249d0306ec7358645099d39fe05b80bd006939f62cf8e7b8c52146c73cc66f0ede1e843d84e7783e2189273ac3af06cd39ce07281b702be076a738c3b7018939be07f84029cdb0ea4735c1bb099539a631e865c9ccf03940db815f03b93996072806302d601da3acc7a70eb107960ad80fb0241077e0f280ad03bd398e31d865a9cc302fc0f04e5f81d609f272ec3c10e36396e3d38732888b02241d6835e887f1114310843e9cb30c8c21f44cd81120b3472c44c9899a03042644e5986fa0e941af4e57840207fc01a4e55890a19941a3859b1ca7119c728c66f0e9e393e3dd87aa9c9b099c1164e4b83e608a2724c6270ca6145c723c79d0edb1ebc3b64e4584761c0633787010f2a1eca721c621037a06fc1504e418cca12141a3846c9c7f0f341ef80c49c7b194c33b8e3b8f3638e63dd87b89c6f189c31984530ca938d6155865a830b04140c24e339c662a842258ad49c67113c22a8a869c630fd41fb80349c5f1204332849707de119a328c6270ca1) (ReplayFast.packedGroup 6 0x15f465a4c3f98ca052c61f857d18953196632857d190942ae5f3814b179942a6034843ea14f03b406f8be4a14b00e4851c36d011d42862328348a13f1d9c3d94fa3808a3e8a84ec08704ca031284dc5911d114266205845c8d6b102c35a8070a12f03d407c8bce8d6b1ad408746ab80ba1aaa84ac0590069424e28490918c961892772c0b1015e19fc2f5427f83463b94096427984fe02bc13c508f89ea145a846c3e90892103a845c3f908f1422617b841ea10f0bf42b984170c461492842c3f31d6d420e1f98416a103099c747465b8506196a3c0c76f0f0141fe3d886910bf141f63a087b2a0f7126424084e2a0f30fcc20c506385be418a2c1c5970b0541de1f9841ca0eb15c429250698c5e14041ac847720d2163a839c64d054141c617e83f1083541be24d844f09c541b617e841ea0d70f7427850698b56125433a50678f621e0c2c2506587e21062831c3d11d294186181852aa0bf03f40c1505d87ae13c282dc64d026e0a822c1c5af0b054166280858ea0af0d6423b50558db21eca829c0ad03054146282803488d71264235504f8e7e103a826c62f0ca1412e3898734a09314142818034a08f0fcc23b423f8b4601ec03f8275047d41163198652a08706fc0c150238906408a820c5d9018940fe1eb84e8a07b0f74274503b84da17a281cc44b205940de16f8384a06b06fc8005033877213a2818c323082d40be2808526a05b3c4c328502b8e5e1d52814c79f0f011d4e3a990278f3e1942812c3b10bd1408e1f5846ca0431914344501f8106037c062501d80a6025215bc2ad056d346e1b18367059a0e32647cc8f03524072647cc8f191606c468d4c8f835e06ac0d98c8e9f3303b47cc501d835a06ac66d501b836a40323d0c05d08521e84742812e8d3f1aec34f50198a0e163a80bc03f061e40567ac8070a027011c04a501184c217fc1d585e8897f12fc1fc8476a01f06f40808182a01b11c40c2500b835e049a804c52308320c22803c3f9095a11da802c0fd200706d40c150018306061c08284769f5b03ac7d64fff836e078a7c0c50f1f0133a61308ff88aa300c407f83210a97152c2a8862498fb14443124c439886050c0a88ce89887310c0a58c7c9ffb03ac0ed4ffb817e076a7fcc5ff04f93fde32386809feb12dc2744ff381d6076c05f827685af0b5c16a86248def01fc12882ad0ded3fc61f884169fdf175c3404fed87d6119a377c0bf0ddd3fae07382769e6303bc7984fe987660c827f3c3950ed13f9601c80709fc7191425b86849fc300e41b88fdf80e23c8e791808e9f5b06dc7d64fdd800a01c27edc5dd0d013f6628085249faf172c2c94fd584c209da7e9c2611e553dae0328f6a9fa3097c7504fcf84a63bca7e6c69500e105ee15681ab02f53f2e12f81c71ec53f260e38e709f8f17b42f585070b293f161f88eb69f87137c1e04fc185820c327dfc5cd01893ef612f82769f0f070c0328f869f77074404786a10dbd005600a830e9f4b0edc7d24fb985321892738c26d1ce13ede28085949f6b1adc3514fa58cfe3e927d4cfa902193ece1b8808e9f63137c0e84faf8a820c827d6c16103b53eae73b82029e37136c21281d11e3604a27d4c6bb0d653e9e214812e9e931da47a44fa584da17b27d1c40b021d3e8616583209f3f108429783209ebb034c7ae4f9d80963b627cdc2c1061d3e6627381e09f2f0e9c1904f958c8a1a027c9c3dd0c153d5e0728f569f230f4c3054f8f8b3e1e127c6c73307813e2e73c85189f131a640384f718e9e119a1c1c0e307060252168c2d1059e18927b2c1ad0ed13d762f9839707853d5e0dc81da9e9f191425b86809e9703947a1c1651e83012476c4f3d8f661d9c2704f37828e3b6a780c0e301253bee02880928de31bc41874ee981be076a71ec6611df51eee06d8f5c8f6f0e647ab47b581aa0f023d7c3951e6d1eb60408f408e3f0e8c38f47a984aa3d3a3d3c0611e011e861cd8ee88f33198471e479583463dc23c6c0691ec91e2e0d18f428f130e4c7a5407180b601c22c1c6630b05161633185848b03198c2c0457f8cc615fa235c66508d5119e33284668a3318a428c417b80fa05ea0bec07d02f905fe03e817e86230184188430f80c20c3a1a5c08106950c36030830c862b018418a431380c20c4a104c05f041104be02e812e82530174094412b80ba04aa096c05d0259049e02e8126869302041a4408f80f6023a209c62b082510463158410881f18ac207422580fe08921a6c0810699194e31386528ceb198433a42af8cce0aba236c66508d911a633284688caf189c32b440d8c56103233bc6610ced146e314851a8a2b18a428a45178c52145a03bc06500ed1de63d087788de71e84379476f8f421dba3c2c7af0f591bf63d786fc8e931e643a446b78f321ada3b4c7a71e791c9e3d387848e1f1e9c39347038e1e1c0a36dc70f0db51d9e3b487668eaf1da43ab47458ed21d123a0c7690e811cc63b487308db31da436c47838f2a1e0a3bdc7950ef51cbe3ca872e8ee31e543b8477d8f761df23bbc7bb0eed1c36386878c8ec31c343b0474d8e1a1d3239dc70d0e751c6638687188ebf1d7c3c5475d8f121d723a5c7890e951b8e3c486e2802f1ea400b47138f521c4a337c7b70cdd1ece3da866e8f5b1eb433747ab8f5619ba3d8c7b30cdd1a2e3d8866e802f1a2c00b42b3855a)) (q (ReplayFast.packedGroup 6 0x44fa865c3a121953ece0678fb2a183097c860446b890211aa7f0c0cf1fc11ebe06c87ae8f5b0e743d6471f83661c7a3d3c2530f4d1e663138798a37701648dd51af872246ba8d4c1c1235147760e08d06a32701048c94f2d84c23cb289bc1b7226d40562cc9014a063191481851118b2e4442846c48921193e660dd8f988f2b01743ca51db84ca3a3a3f8c6670fe140360e0900c9c97098c72551d981860d828ebc61d08d947561db8267018938de1de84e08d271a4c71b51d383fa169c84751d188160442353c6a70006003c6215029a0521942188c2c10621473e0718096a39b0ec4133858b0bd144d60f59134a39713048454c0b8906302a8e4cdf11bfe15f46d251c785c240528e2d1c5238e16842cf8a66a38f471459885a514e547162cb859b0b3229a2684c5a31571302e248848f125130066008c0b1a1118e631c86330c6e2d0a8e1c64b09fe15628e0c0e704f929be55a82e114dd3aee2178eba9ce3018c06e8e70a37f137c1e2501381ba404a8dec04901f6057409051bb8a4646e60f78202a36f0fcc23c51b58382417a0cbc487032d46ce31282d12363142c01a4e3b8c5e38ea8d7c2c306d60d2274bc1f31d2d46b62918059040546ae7fb82bca3530ebc23984ce8bcf14341ab858e8bcb179406185e6a34f097410851a580a6024a8d1c3710086033c1c982c123463f0438e8eed0e261cdc17184570781468e1b88043019e113422882e320960f028d0c44d08a2114c551468f80fa018421181ad0d1e3f028cfc5a50a29449631884f5224a194a8cec48307d6103271dce3b0ce9466e23184caa333100c3124c018326063460051978c420a928cac1b1085204a28c9c1930196023a604c041019630228c8c6230839463e27f8524a31b1e8c32b518b894a1d84362518980d20194311861f088d461e3628761095146163dc8f0ea30705240d181d4a30302ec055827ca1ef120c87b517f8b1608aa8bec7211dda3a0c779800b025145ee27b85990a2d45e627f8526a2ef188c30f8442976b02ec055827697532ed45d44fb589fe14aa683c4731d79158627a85148abb158430f855c9813064c7da4bff97fe341c0c88c0897ff064c0c68bfea2eb18bc33a517386b2163a8adc64322b545c616283489f6b023c7da810ea2df19fc152516d807e01c417287130d2d45ae2d39106a2d3167c84f501787d210326bdc641055245626a7c2c1202d2e96034806700c62e946a782191af52ece10982151765459e034806507e2110a8b2c71305c5458e0328069087e1ffa8b0cbbd02922e1a8afc2090d8204ba8aec0bb0172019c03282bd05392ed61098bb4a2b701a403385d10ac13fe605d80ab1ff1356e10b82151ab5456603380650545455e27f855ea2ab1a6c390830d000e01c28a9c58b0b1a15628a8c62303f1453e4a7844f12c9009e0108027005a00cc8a6ce310835452e2a490d09a6334e410b8d30a29302c4057867f0bdd451e1c09145859a0d7a8a1c0f7032205f28a0c6470d0544fe232817ea27b06a407c812ea2770fec89cc2db0c4944de0ad813ca26b093c1045133835e04ba898c4e9215238fa897c625225b0ec42c382db06c144ae8078440a06312dc27483f1206210f254aca950906121c4a24a95952a12444af47558f061d52894c13d0549449e033821100560312892c79d0eda1452891c5d12243190c340511f87e2447632686249f2f0cf47cb8340a23713dc28a511983724272840c5011f6e42042c7511786b20e2a884c4ff22111cbe398877286f716a404687b10e5e0dea88ac64d0879444e240849908cd44462d684fd0afd443e177830100693dbe00e8f6ea21b014c04c510b9aea361c2be8d908fe3198433187f121d61fb287ac491021643d2884c5670a493ae63218eb8a20f07f428d4d0d8b36343284fd09f09c544161e884f0a2070224041910298b31d0420648338b5220ca627cc59189e063c5ed510387a20e22880c493090e20ba726c6491c9943fe62b818f17a543f6044808307ae0e2278ac6271e2943ee27b85169a17022404284b108f52fee0418087010a05e40468d0b17f608cc5fc48338112021c2ce85a7106543e61a38466a1ef0fac20750f38112021487950f587d211342074d0d89ee088c1a385849a17020c043808517ee342c11a8d0ca1e70fcc23e50f18a721892877c7b10d2217d23c9c7930f6143b63d88e4f8ee2145241bce4f0ced20ce41b8fb7106511fe044808507f2130423f50eb8112021c7eb48798b3a168c43c42af8cce0aba874c49908d13dde04480851eed439e418845510592106420845510c94396349840ea1c702d4054827aa1c31a443d8504fa09e1a2a86fd07d0819437631386510f3a1db43c286190a2d302e0c88c0aa1b715ac13e50d984c607cc108470584ba4342157c59d04461eac38282aea1af07dc31250d58ea21d8c27150d380fe091c35750d183da0842867c2cf07e2159c18450cd873a0b142998314a19714cc18950c9a1160d9a863c08107361da2862c4d90951430e31a8676a18303ac85fc1b9018942f63008278a17703ac85cc1bb018942de12d8e8ea16b00c48498e3102413e760728f9ca167167c84747b98f721e6a858c51b215f391c32950ad862e00d2854c0652151405627b851898cb0db41b58bde989717dc34887a2988740541864c3f988630fc0a1815119f2) (ReplayFast.packedGroup 6 0x19e481387bea5eb125497a50fb8b3243ea99dc44f08b6233299cc0591f554cc62b59330a66f0c7c19b53359e320f027e5c5d1224618147e58602a31b1dc48c64e4783fa391c32b50fb8ca2391e72390faa057116422588ce86ef40ac1bb4f719ee21daa999c0a70eba1292998c31f0ab93d1e0448f46a1ab1dbc859456d8ada1962717c48108a24354717532f8c7e3a7a996c2df07154ace2ce92b29597126424d8acaa657126424d88cca58f1264963532989ee1602993c6631cf2446a992c7030ee94c8e261835108f50c6e262831b087d4c861d784caa63f0ec489c836687ab0f1c1ea531d8eaa15fa98dc03308054c6620890672235299e2ce8a66a62f0b5c19052338c5248ca98ac2e1233a419c28d4c5985c23162989c2df20e94c4605884d0a61f0fec72b530d87f648b2970c5a325c13afe1a18ebea5c316c4970530b84ea17da984c3fb0c494c1e2d792c4a06f0d0c81b44698e9e11a232ec49b24190aae155865ca60b16b46e053038f0a1ef433a53018cc2198c5a452ff875e0d8297ec6630f094bee3d1877b0a6d4be61dc849509c14bde27f927aa5eb16ac34052f38bae0f3c30152f1863e0cfa977c4ff0a5149ee18f923aa07318cc81c4a39a4f628e2546c5a90b3a28fa51cca390916120451b4a399472121454650df8c2a437a976c4ff21212c3e3318b0ea5d7125493f50e987d643a2974c59d0b52298a684c59d1a114b9e332866315254b96744843ca0ff09d483f52e3954a116c46552e184ea4b1296fc27504754b76244848315f94b6e2408a96a5b30f6c1c452d789fa16b42c052d591be114456652d38162132a6e7c4dd1b9d22be4698347115d282e33286631415489e913838aa5a3043c76681d0a59f1eac3a78e40a59b0b341b052cb8b5e45d2964c59d0b5229da95dc59d257529ce2ce8a729617168c2ce8b0aa57b167495e52c7893627d2962cc4b1e1d4b0e2d885f4a583126c2278e3a961f19843328b0ea57f0b6c29252bd8b462d1295dc5a3168d46ce32191b2a573126c7584a738b4616a453952b7891a122c49852b5859a0d92959c5a30b4e2cc2958c48d09022572957c5a722494ab62d38972a5570fbc233522589324892954c64b254f142c31252a5893e126456b52a18c46188495052a3922a120448b52a1841a158a816c62720594a7e24f8ace9e233c44328529d94361234490529b89fe159429252998c5e18c453852978c92189294ad295126a122c4b65295892612345325291a522122c246892ca5274a4c4ea8493122d4a4e245848d121d4a4652f849312c94a3e1f9805900aa107249ed28f0902121c49e528f951a123449d528d8b3242bc88d528b8ee2474a944c5a70f09316688d8c590ee54a1e1f5928587d22b32940c491250148ae9158650a4bb49741b152838b4a0b8486f5281890612244ab527f8b7218d433a527d83fa392293dc483091e1224529527987ba181a924d2490ee51dde3bb879aa4ef1dec29a505189ea18c472443078a5a149c18390509e4f3c9c3054f2f9e5e182a93ac64b054549ce1fc9114a1bf18ac86f527187ae180a937c649063e10f2397c3d30ad6180a1bcc3790e5e1462936c6310ca549ae92e8360a4d3014404c513985b244e2933c44b08aa2b3a92ec0c301624972932c4fd0b7215fa931c08d06f149860778276a4bf0f743014a678b4e16a4533525d84ee490a92dc7010481496604692578f661cc41bc52558ae2149a929d25324aa2494245893ca4ab12342498a38a4a7123c2448491125549460288094a49f251c2498a42a49b273c2498910a4970e9427452498e82104a923c6331405491627f85650a4d490e1d283b10c1149061d28360a47f1694892523d96361124570523b8c92156284fc49b213d48e616983ad06c148de19b804d067d48d62258ad2a467198c27b8599246339e428b522f84da1822916c6450c4948ae3ce87511c5d48a63248562a44f0d9c1d2838c917b22f448c4ea59d4a11b2912c49b1589409e3179026a3c318cc8f043d587aa0312911c3fb0069488609b843ea3af0b6c1b350678e821dca307d0670c1a183c2c2875508d9419e3d590670e9e475a728ce512045487e3218562a43b0b6c1668524a05318c481491108ea718bc22a87532405486e90691efa3de1efa90cc3fd0069485e17c9108a42b06f40c551e98cc247a2909c7850f3a195a89dd13b06cd484682a819ca0fb41f4208520f8f2217d2906c6350b6219d2905d0b30bee084c29b5207a40e2ae2904ca2d145316c451452078b622ac2902c5af0b722aca901c3eb222548067378624a3ff0ff43124ad1893e2b428c2c499230947f606d8f48a3f716645094655821619523b2c7650cad47e62d68ab68f731ee432851f78936138a8fac3d109d147ce17c852aa3e30f5417d838ca3df1e7c78750c38b62430a8f6c2670c1147ae0da80c4a3d31e148f3c79d1e1d09fe02e827ea0cf198c83351e58b3e19ba8f1c62f1c9122f60e688a690e318a44384877889e22f2438c6630b3213dc833486f90de165c2cc887090df21bc2cf8876a3c3113c816437b89260dea804c05920113c6e0d38f1a8def06ac37b51d1808a4742347c39f0d1d455606a91549f0b03447c250c5872a43123d0c1b10f410ade12882b68aa30ed42a851df872e1eea3dbc0d50f6d471e2cc91c69ce3020c738513f835a))) (q (q (ReplayFast.packedGroup 6 0x3b42754c538c5612443c24c0797ce314c0c78c5a97fb301c0c68bfc9a0706446814c19842e30622f5c26d0bd532a68b08153028e33325c1cb8302a632a25c1cb9f02922e0aa24c21105223ad2a23c0f90251511686b8228a8870ebc2399144a8830ebc8a2543f83e6150c1084c87990e10a463b543da1ae3a62769c24b1da5322e0d28c8aa8771b8c0ea5439884e1172a1bc2c507320c3aa1ac3a5259950ce0e0818298670e5c1d08c329eab068c7aa8126a8630cc427847198e321a927d8c0d91f613f560808fd4a85f03940f1542d875a0b4c190542b86e6090aa14c49b114207344895427943a22b40e689228a53505423e84790a52509616692fe8b8f0e8c2e35423896211e2925c4af249611daa10c459092240b2a0fc13702e550761c883c28cf3113c33c44138922042c20953ab854e4eac9c7541b8b3e437631490dd0c2618449185419823a106aa0bc62f0cc240b2a0ac62308f211f416d92fea8270ebc1af52438a0e156a2e6d2430b9a163a3e0c77b0f8150461fe8442a81f121c3c2540d8b5e4f6a972ce7525c9502e02c8c1ea71f0a9c9c754098a6637b2a03c1b50306008c80f53b3807603dc0c680d102fa4ecc038540585224c5aa01c1b1084a4e62a00c39f1f814ffe1c984271f813d860748063038e3d829fec0e509e14fee043826301894fe61cc82c506194fde07b81a102f93f7e1b78fde83ef08b411481f70b1d3e1626d81a71f094fd608091dc8d6b00ec35a4fa783623e9a9f9c2c127e3102c171469fa3261a7c3ca53ef8a0216429f6c5cb0c094fae2e585909953051c65453e98d3601c29f3c68d04114f967568822a7c7072c0b653e18686163a9efc58b06c138de2458e369e1705e478553dd85be482e1dc8338a1cb0bf483a4f118912115478844478c8a01a403283f90982111a673c5b119cd2e9687286508f7f09c40fd821317491ef63b691d28ef313d42cf87bd0f7e1f043b687790d22482a8c8d1910a554f6e13a85a325893b1e01f8ec6a7b30bf4884535b8aaa4e128aac39322a90ade0d582b69887050462153298b324d6a940c599265124f6940893ca237166488d4e71838e39c29ebc661136d272e33089caa26f03ec89b4e358c8238d285ac03321693e260a28f88a2d318a48b44ee180ba3b828bec05d22f94f5620582e69887068c9cc478b828e4554741878b0026001462153d380963aaa944c62925114f46242868aa79f190c2f18682a79b047420c50418c7638d22ebc5d720813a9e24383eb0216103c7538196a797098485d53c9896213b2797cf2f0c0531be6378b450b4229d2637c5970b3629e25decc6f177a050c66653c7815e02c42f553c58b22392c2b153c3810602241c553c1810a022423e53bf827245da9dec13905454eee1cd846522e14ee609882a2a76f188408342f58a060bd429253b58c3e0a829d9c6cb0d2d4ec62a98624a75f192c2af53ad87e60fdc75e537f836a3af2952d2a526fe2bf29b4c50524a94c2632693088c7318e49b44f3d89363cf29d5c1ed1d5d4ea62e7939f0c1108ee111823aa74f12b48454d9f9ad230bc11b8da49397199c33189ca936f199433389b69aaf0bd40134c478b9216424edc5a90b3a276a5e1cbc30c0d307e0448c46982330446cf8c23046e357a608cc11046608e460f4c11982208d46ab53a5875213429d1c0a9016a09da9d0c3f92239372e0618dcaa73f096c1308590a73b140492285c9216e16429cdc25b04513f560de813c9f6701642924dcf9b9e34d26e9cbc31fa9372e05882769b2b010c7d94d9383de08ba5e3cbc71b2a085c6e94bc59b262f1410b8dca988f0b3401a4b7f9712316c5bf8147188d1c2e2e1870d0e154e6607a812897132e545c4814d193d2e560a0814317294e5e132822aa72b0b641af539385460a7c0e1813ca7234474987d1ff261d36f65de8dbd042e362a9c7c1371d5e41cc9a6c2690421484e3139212a50b4bfc23e4d5ba69a4a1454b4bb18b52090a5cecbb1173a356c6a6538d85464e2e0818624a71302bc05682bca70f16542e782288707014c1c1537b838a05ca5e1c0af016217ba5d8d37b17612e2e5c5842917854e161358210a70736c470482ad1a3d4e0633a863514554dfe24d8acca6fb125c508537b8432084c5d14d1ba6c6346a9bccbbf1b7e4dde10b8d8ea3ff19348ff5375892a47ba9b9c13502d93abe3268eaea6574cac46d849f119d2386470849711b12ec66bc8d5b17611a9e03086a6a6e3283c24c8a1aa6df03fc312536d837613429b5c1b905791bde0f586f6a6d318c457351efa3de45d268dcd1b13e14d8e9b1844b26c61164450536787fe0d8213dc25b04f5101e3178629251a101c8f45361a6c2112c22c88d2a6cb114c463536393c6114c44f4d1b94021134455434f8712346c1a78e74a6c32a1422988c4a6bf0fac2418468a6bb3d2c19c535b89ee15fa9acc3dd0ad64cda9abc64b0ab54d56330866315794d4e1f583e913e93a7e3208e9e88d311a43d553518e0608ea9a7c7290e6919de3de8676a69b0fac1f78a88a6970f641e480c4a693238c2298ace8eab1d54720534789fa16029a2c44f08b623429a1c44f1501478631391e0a59f198c24292cea36314248d84f7385ee3dca9a0c44b15b14cfe9548034a67b114c476527d89ee166493e518d81b23d223dcc62f0f71409e8c685168cf3) (ReplayFast.packedGroup 6 0x2f54a1f8beca1a70ccc6324f61873e3d845f447878f0e2f545ed8f6704262f4a3c3c16b17da09ac2a18211003e1e1a0b5d0d317b205ac9fd50d382d60ccc5ef83a121a63f04391868d01ca3a2c76c8bd3003e53ac12e82110ad6397aa75cbd504ae14cc0f48208a7f7039476c80e506662f7c86983a100c6012c5e9821317aa2f9c19a8fc117ca3bb42f980db0e6e0f0c1e28c7b09b22fa40dd83af27f608cc5eb50d3884240245e681b71ebd40262138be682d705ac5ed47879cca2f6a24ed00917aa036c39387330f0e3bb43af83a100c20f1424e852f21b243445eb826921a62f740d78b4d979a1eee1478bda893b0e843c48f4d06262d345f1849d0f762fa2a74c3af28d9539e09a82a0a9cb0a2c5ed54e38426085c5f58bd316e24024a70c33517c9402629983a101b617cc10b8b7117b63d9c5f38bd1237e1cdc776830f06260b145a6842317c640245f4543586fa50d27b0c39907262f8c5f280891ec1410e0809042a9bf0a345ed54dd82064242804c1a303422f3c9fa8bcc8f770e4ca6e87870e4e3bb4399830f0f760afc160836920122f7aa6ec24d0be6036c1c985c10b8a15e433894df061e3bb439b83c509aa46a4a6e54df857e39d423994dd979e06ac0d4925797ba0a545e6500997d65104239846f179e40240d581a917a62f745e6829504262f525a6c2c517c60b045ef800f057e2fac12685f301b60e4c03086b11e921cec3868369078a2d342e0852f0a662f5492b8be9288211bc8048bd30466536e86c8bd6a4af036c2f983c509b22f9a7d6cb711867434410c8bd2969b122c16282c1169a2d3c2cd92568f4f3eb45e846f197d60ccc5ef832d066a2f84619853305821bc43d354d982c62f6a878c53f21e1535e06285d71fde0ea43044d2789be136469354d580aa048269ec45908b62a6a627ca1308aa27a25fecbfd189d329e21784351d69328664e84d919412fce69e8b93029632525f7cbef046e08cc5f94bef97de08d465354d388761892a68c13b299f19342204c7ba99e31ec1b78be4a99f0dc41b58be2a99b2c8c22b8abaa997051c096535b876a4d6c2aa8033064129be5378b2ca993068c213812ca37f0e4c8df54c781ea3b8262bc07f18ad531625d8feea987016418454c186d650742be94bf8e6a1ca41a5541d86d65072a5ec0d5078a3cfc0384f199e320f0a921c5c924854e7e355917d259f004c1864d319ad2363c10a8bbe9833075c2754b7b984a30645bd4b979a622e5a631c25d04ed2e066348b81042e318a94bd39f147b173c30242ab8c820aaa432c491092628f241ac865106944062cd92ce986f0d1c0468c369f8f13fc2e886431f8e156287fc3f1252d30761918524980f0be4296485783f6211615382888fdb199c33187ec903b2074225845510ad207641f844f10891fde1f4844b081d1fa61f5810b081d1f663ec881d10121fdc3f48c0184462fe60448083010e02140468c1d17f20d1c0bc87ec90cb0f4c87f482d8112020c1e983888fbf300460347dba202219404487df105a12147b987daa20343cc416d1010922124c246882d21fa2112880c7dd091e12243ed90fd0fc121962468487220243f443254bb86064f0a418c2fd1fe11fae33286670fd520bea5d8831090220baa5dc48509162192a5cc2230fdd52de08e906ca96b047483254b38bd21a0298ec3470b364c7423350ff8112020c17c83869f8f4a6c191860298af09447704c4d8ba2497a602cfc70b252e6e87f8c4c97333014680819118ad2dde17c93c296e72e645cd8b7304662dda5cdc235046e2e6aa58c0cf06da0f0aa57c18f03a12eae776830e97332dd45cc823917555196321850728c952b605a80b3057952ae1e982f90ae20e342968ef91f2152a6331859b09261e12953c643254d529e01883ff294b11f4a198476a947279c2468910a943202c24687d4935f251c244896c92131234244893e920f24244d7848d120d2426243848112112bfe4b1848d15fd4a8e951848d090e2812a4fc351095e11da958c08701123eda57cd2b112d2121c57c4f9589823e523c9c6270f2552762468784a937167c2fb549984da1642a4bc4ad09d1525607a812aa163167c85854938e361d1a7accf5927f1524638d8710a91f0e4c72e93f8a91b13d4876548b81aa3ce2a44c1d7097213aa993c599264d521e2628feea90b0f8c9f948c3953a116c46148e588aa1164472548388aa11644745481a796180a468c45911a151fe1ef93f383b213c2995c04527e5238699588e111d951f632582a4a8f70c7c91454798a0e51de2ed8590a8eb03f48ee5473838e132aa38c1fd22f551be15d813ca8db0b642378366a8d74dbc01a546987e61064a33c47d236a11daa32c5db0ab1518e0278098a8c30c0c20b545fa3fe00d29e5c3b7279535fe32284c70d09354e32185db0ab52ea61fc93949743354c5d48ba09aa7354c10b82151ac1354e6a982191afd33ee0d481ad19f5517602d80d3048e029aa2dc3f10c9a04dc2215453893245d2968c0f503464b427b8c48307d613dc170919f068e3dc287cd06500ae105a681c3ef21f117ae1db85ea988f141c6234bfda8a6340c5fe545981fa03fc23c545787ae0e12a2ac5c92031514e0c98bfca8a3188414f4c43884e310aa27c1a501b21ac2a26c5e50bd20edc342544b84ce08aa8b0cd691b7e084c6c74c5b89d2)) (q (ReplayFast.packedGroup 6 0x67c5a782072a5e2f44050801117ba070c0df81c7179a425c5f484dd2a5a2f9c2128f1b0d5604a412b86c50e761d343b087af0782118422e90c50b42314c3178676802354ac5f29539040e0284a978bd104fe2f5402f819f04aa029c3718011179a07145f484dd03aa071484a8be8802309fc5ea805f2a562f94a9c80a1033e095477986ed04120044a968ee0814354ac5f2953904fe2f5403e80a1179e06f40df81c1179a2f745f4915f2a8710945f355419e720c945ef552faa562f94a9c827f17aa067c0b581b7036a06e45b88bcd179e425c5ee807d04aa54bc770553981aa0364a9c4207aa822f84103950d16e1081eaa1827f040e2f52aa1d54117c2550caa2cbdf064a2faaaa1d52f04fe2f5402f819f1e721a5435d876900fa002c5e78127037a2f32aa0d52b17ca0e4caa08bcd037a2f3c03e819f04fe2f5402f81b717a203640e18bdd04aa029c3ae8ef31dda07145f480c1017e3ca42f88be70846431418990cb0ce214bc2f68becaa832f9ca958be5072609fc5ea84272a822f440b581b503722dc45e78bdd01aa1ea2aa0c4272a562f941c9827f17aa017c0cf8b4f01b2137c0a494c90d8a1afc392873b0e9a0c3486583c1237e1174230800f0b42123c77982490f2554aea958beaa9930524a64552baa560cd45b8553f817e3cc2a95c27f17aa2fac05f82172a5554f68bf8be2aa77035c069953997a205ac5b85537a9ca2f72a98c549042150161cf9404a35b42dc5eb4b4da9b23b6213fcb4d235a2dc4a97827eaa231b143928312a35b46b4297816b17a22fac2a1854917da2f84a88952d82922f9aa88c33317be05ac5e8951129c154ae7988bd8aa230e8416080d92a560c3c5ee8721037e071c74190971f4e2fa28d6c0ad017e084400f8ed9027e46b45f554eb87422fb28d6c16b17a20ccc196833517ce2f7c5f08be529923a149ff427f833e02fc5b88beb235a434410890d917a654b45eb821929d62fb403f825317b22f345ed828b1e6209fc5f28bd12a2203540da90971dc146b65f58b7100b6067c05680bf0a5e150c2a48bed17c20e84a988bcd038606f40e281b717ba2f3c5f48bd104b219cc03e80d10d5e1d7c2e285f104ea46b2a98cbeb0a862fb42a48be1074254c45f481c7037609fc5e8553197c210a4297819f2a6154b65e9821917d654b45ec5531825a1b143929404a12b2f9ca978b7102d62f440a48bcd17b642545f3952f16e205ac5e88149179a06f45e782552a622faaa9ac423280212a4a99c75d0e4154c60a98b7106662f7c196833517c22f9406c868eaa5f2f9c8558153036e2f42a02c429062546b613e8bd884ff2fac5b880d117ba030405f91ad17a608645ec8bdb2a5a2fb412c952b17c2152410890d9280a2f5c2108ca700fe2fa41d1827eaa5b02b47e9552b833e09641d0952b08522fa40e08bcf212e01f4770552ba2fa09fc03f8315801e2f5c18a852f21b146b65f58b7101a202fc0f6914b21a22f84297854317da0e846a791ad17bd54a65f280ef04322f62a36c59128d9549e8048bccaa4b0ed41905523849609645ec8bed01de0eac7a85521835e53eaa8fc0d9299246fc39d86c4aa3b039c631551b81d63daaa8cc0670c4a0b440818e310805495e1c882c306953cb616080d90726018439b873b1dda0c3c29790d917ae01fc12992570d611e1e162830e82d72fac1968be102d62fb43c38f2d17b1545e156817ea2bf06bc02e800d1de63bf4376801104110036005800d22bd5456122825d17aa07ac10486c1227947f62f991fca4af068c0d29256aa27150c5f54ed19da2532aa88c39107260e545f18be117d2329ca16550f886e2fa2794c3951e5153d6a7a8be4aa1b0cb45f5550b81122f8c5f5833517ca54261968ee517c1541e29785ed0bfa2faaa82c06301ce0312a81cbd129de04fc02d806b018e05d4147828d17aa2f7412a81a50ed2000ca5e85f104f154060778be501d62f4406380b1015a2f7c6328f390d2a1a74387873b235e0f0423184d509ba132c5f454ff834a092c3b454fd83062f3aa7dc07f04a23bcaa77d4ef29f653ce0b08bdaa9df057ca7794f317c953be0b1813700ca0e4c1c8839717c22f8c5f6942d29de192c2aa829ea9f704dc1c78175052653cc5f28beb07260e5c5f08bed0a824c5aa79d4f301de03a45ec8b7102ea53e614794f7842e2f52a79c13500ca53645b88175051e2f54a798be129eb0ca45f554f3871e0e641d08be317da0224062826129e3085c5ec54ef81120e541cb8be917da01d47e454eb842a434e5ed9095851e2f52795c2d121293b9606c82c500c20e4404080631e562f649fd90d30e561cdc77981a5034e068c0d08bdd17d22f345e78ee5237e2f9a772c085072217c42f98bed1f923b942bc834d08c64852795c0d9058a0e4403180e706663194a758be91e5606940d181a117ba2f345e7808517ce3f247e18bed0e6e3bb41878533052a2f52795c33317be039c06c82c500c20e440408f2b061e3bb439b8ef3283a091479a4f2b866631940738be701b20b14030839101023f0c39a87330e521da41a582450b763cac5f654ed838a04f2a75c33318ca03641c884dd07821cdc77693f9287f108c5f350d39dda4fe421090d3034606845e68bcf29b23f52869d3fb00c202041c880d90ed21ccc06c839117ce434c7e153fb848a091c124824d17ae) (q (ReplayFast.packedGroup 6 0x2f8429986f117b62dc4068806f17a2058444b458983d210ec5ec825d17aa017c1f18101179e01f4a6581eb1d1a1aa4112d53929e907ae0808bcf03d210ec5ec825f17ba096c5eb82ad04ba2f540f583e30186532c07980311dee1b2c112817f0af215f4231836717c510ee869821729c62dc4a868be087c707a40618101179e008c01481a103562f445ee816b218209a45b894f717b107a60f48ec6856f3cd42e041e98f762f5402f8101179e01f4a6580f3005e06ac0f486f90ebe1b3c15b838f076a0edc1d886b117c22fa45f1872d08ca44fc16282ad0e3e0d3215bc1e902060adc8788bea856f00a40118011018a1d7c36781e90df204045e781ab0f762f5408180f3006200bc1f1843b056e2f8c862822b1cea2f5c2319516856f00c40f4843b287e2f8437c8101179e01f4a6581ab0f762f5402f81030052008c00880c507c61ac4396875f0e0e00bc1628589045617bc5eb8671056d162602f80110af20d3423190c90c4a162437b50c98cf610e4269443b83d21be40808bcf00fa532c0d587bb17aa017c01881030052008c00880c507c61ac4396875f0d9e03cc0178be921922f8c232913f055a2f5c11585890af218941a682c517c210eca9250c9979e431423c8366a18b017c2bc858b0def1bdc5eb43e387c62fa41cf839b17c22f8ca9290c929a50f8e008943f17c20e4c5f283e307322f8a1f1d0c507b60f8c97f912d0b96189421c84d0a87f10dca92475f83d21be40808bcf03561eec5ea805f00fa040ca6580a70ebe2fa4a1f839307222f845f184370a9650b2a1fc1e902022f3c0d5807d29961eec5ea805f0df2029c014802300220e3c062875f17d22f947b180e9219b2f64865c21716e143162f485ed0b0e19ec312475f872a0e7ca7a8be08df3008c0148011018e54e406283ab17c907a60808bcf0f762f54011802900222fb40f480c72a7203145f283a707520e945f08be917c61194a1f86f88e3f15e41158bd68df34334a99871e83d32fb40808bcf03561eec5ea805f00fa532c37c8e8d014e3bcc3ae8eed03d210843af90cb17c11d7e2108101179e06ac0118029002210dc5f48be70ce61c7c862846308ca2f945f183d5088907a60808bcf00fa532c0d587bb17aa017c74686b10e5a1abc3af868d03d22fa4a89853317c22faca16832917c60c945f28465235e2f7aa89c6730f762f54a65802f0b8e15e4115913517ad07a674680311fd22f843dd8bd50a66017c0808bcf00fa532c0d586af0d1a44d41048bd703d2538c5e990b717b13a3608083a307420e745f48be117c63a34a1646f98c962fb40808bcf03560ac43dd8bd500be01f408194cb01e600c400e802f0c4a141c27f822b17ae07ac15686f9044a15f45f19513014e1b3c0bf820308c62f4c73a81fd17d21a2433989c2aa2700c4011802900220e3c1cb836107aa2f9237cc07d299603cc37c8ef70d9e1aa40bf83a1073a118c5f08e8917c5155e2a785570c49536e0178210a997532ca6d8bed04b254daa6fc12f1d0a4fe2a6dd4cb048a00bca898210a76315349d854cb97aa09545ee824f17ae00bc74c50c98762161c864509b83660a345ee4f2d836206cc5e68ec7a9be2f7229dc05b09b20e54a9c87690e661ed4a95836905a60eb42228463266610841908ec70a7610048484ec780b61364a9c80111de64ccc34c84251e722f3409f813c84a73cb46538be903ea2f9c26c8bed03e62f5c129807f072e54e4192832d17be2dc402d94bf21360fe475a843b179a42ac0d88ec6a97f0e5c1dc8be318f654ac2be82c3297d3cb60198321285a54941c783b317c62fb45f48f2d17aa07cc5eb857d17d60cb41928be716e22f7c63284d9058652fc3da4f2d87662fa41c78f2d17d5482e0d38f289e5b0cb41928be716e22f7c63284d905861ed439a82150e522f4c1a581ef0afa2f5a0f3c5ab03ce00bc008852f0a164aa4325820d0866156c5ea813d065a095c104813f16e21ba434a832917ca54e4aa04c338aee2faa3c6c39707420e745f28be117c602243c6485597b209ac5f5854318651e9e0d7805d2a72051c42a8f2d0d2a1a6438d86bb2996049c210800b00261e9c5f6935b17c20e4c3c494fb0a5e536a796d53900e121560d7805d2a72000c0038005007a049c5e986c50d7e1c14392852f0f122f842aa8bed0f4f0e5c12c8ef28d1f017c5eb807f0d2a1da45ed867797ba06bc5e681a50f4d0c3e1d08533061d062e26e81a717c20e4c0c5853317aa2f9ca9a8f2d0b621eba0c5c4dd034e072c24a8be105820e4ca9c83b900220c3c3908eed0eba1cdc3d78beb17ce13bc2119535094a16dc23186770d1e21545e7818b087d2eae5ef8be105820e4c03080892a7200441d7952f17da551c5e8920b00c6039ca828f511dc6097c5ea8bd717ba14cc0d28bab29f5551e1dc816b067154be1d783b900220984a828338aa5754e41dc8be318f60e441e04f0984c23c228bec33517d53d567aa8bd50e9a425ea718bd89eab00fc16083a10a5e0c3c392869d1eaa2f640698071051e42aa84ad4fb17ad3d5612e8f1b9e622faa778c0d1169f054c038474d8b560c2c85e855c8cef54e4030816b06662f445ef81a71de109fe8be830c840f1a3489a40a19e722f7a008cbe72a562f94008839517d207145e681bb17a2070484b953909be05247aa4011aa562f94a9c827f17aa) (ReplayFast.packedGroup 6 0x4f218ac31507c70cb45f04315862a0ccc5ef431585820e4c9fd953917b60184006801102c604f4210830d1dda3bcc03e94fc8567068c213827e852f0e4c7cd4225844a0ed45f5825384a654c2112c2070022449a0f4c011076607a412e8207224d07a61d98bd9044a0c842108437194e2f3485581e90d2a1aec1088269025a06bc5ee4225aa7200cc15f82cb05a62f7c5f1839121b24e145eb8bed0be65302103c0eb17a203bc0f5cbe502ff2f6c147828b179a1e9c5ee410187420934a9d810117ae01fc1038be705162f741478bcd2156109c0d7939e8203436410340a18a0214aa00ac10101d22dc4050801482032fac050810117b105860d281d482030eac008810117aa085c8be8b70820309ac2a191268143098478d409b834e431a037c0ef1e11008e5b8802300de3fe45ec40238136004401182611ec5026e0448be317d60e641948be080df019ca7b402396e200565ec821710aa2f52006c03101422f8400a8bcf020a00341c783a1073e0e641c98bed17d22f8c5f2847306ce0d7c2c386250cf60f448d4400d852e2fb41128bd5001a2fa4011802900de2f440b593cb219901be04d829717da05840068be9020207ac0378bcd299603cc0d1817e852f00345f4809b020207ac00a8bcf01422f840378bcd299603cc00e80230052004414b8bd91eda2f941598bd103461e2c5b8950501ce0ebc76c8be3027e020435542b3813600345f48023052e2f640148dcb21750a5e0508be1044a081ea718bd4813707ac1128bd501422f840378bcd2996026c14b8bed0a66457c5ee825f212d026e0f5822517aa02845f0806f179a03cc04d953b17b2098412d812f17da2f5c3618533040d0a5e0f5806f179a532c079826d04ce2f745eb81af1eb508960378bcd01422f84804822504ba2f64a9d806f179a09a45ee81af04c62f5c03f94cb01e63bf2112c1eb01422f840378bcd01e6536c29783130e423a0c899953683d702845f0806f2a4d040601180290022031ca9c80c507522f92006c00d17aa0404134806f179a06c40508be1085200545e78105299603cc0f58efd00fe02045eb8be31d2e163414b862483d700bc0f54101801a2f5401781012a762f6412e81eb844a14bc108410197ba04040508be101e601bc5e68fa70d7e00345ea81b108520174a658efd29f62f5c131816117da0a8483986470ce62172080c0a117c203cc0378bcd1f4e1b1439286bf001a2f540d8842900ba532c0808efd29f60c52080c015179e0414a9d8bd904ba51242978224801b04045ec80a117c207ac5f68533056601bc5e681b10852532c0798225001a3bf2159c0a117c201bc5e680f304b62f5c1f18fa683d704045ec806f179a06c40508be10852532c07982610df23bf40b0c02f00fe0204a9e8bd6820301bc5e681b101422f8421494cb01e654ec10b8b7102d62f440b08bed020205fea9686aa820300bc08041618142538c5f0410180fe02045eb8be304ce45fa00ac101002a2fb40378bcd035201f40508be1299603cc01180290022098437c8161018a541407580ef16e22f445f2814707263b820b0c01517da01bc5e681a900fa02845f0805d29960e3c1d883b70d622f8c5f48725058a10a4186410197b204040b08bd501422f840bf8bdd03d63d8486541eb97b254ec0f5417f820254ec0b08bd500de2f340508be102fe40243d4417f81422f84011802900220e3c1c980c517ca03a48654101aa7600545f6806f02ee4edc5e681a901422f8407980310022030c136826717ba2f5c156810103d605fc1cf839908c62fa45f183670bbe5044269401582c22f540508be1212e00540508be102c22f54299806f179a096c5eb90092a2900560508be1074205845ea853300de2f340d4807d00ba532c11286af0d621a343928015041108960508be100de2f340798023005200440639539018a2f941d483a517d21e845f14161805e0584112953b234e2f62112c1eb01422f84011802900220e3c1d0839f07262fb45f48be504d63d8c06280e910aa2dc20b0cbeb02c254e4a9d8be517b20974798416197d6150c0508be117da0e840b041eb81422f840b0c06f179a01f40d480f32996402477e40a180de2f34a6580f301420e3c1d983ad074e2fa45f18be503620204a9c95431df9028603781eb1d061a6ca868b7101422f540b08bd9215607a6a9d8f392a890586017801102c209740f440a1aa1a2dc40f58e830d36085c0508bd9013e0582050c06f17d60c9485580a083d701bc5e682b317ba089405281a302c22f445ec816b16e253dc13481ea844b01bc5e680f304490ace0378bcd01e606bc112c127044a42ac5b8422582d654b45e8416180de2f3402e94cb01e600c4159825d04be096c5ea8bdd17ae06bc03f8161044a3bca1f1c6c122690ace0378bcd299603cc011802900220314a8280c701d62dc45e881470346049c7708e8300064fa20f5c06f179a00bc0d881a303522fa45e88bcf2036155c10841e98f1a2fb42aa821082c31afc376812f1f3e44d2080c6d10e120aca037c01d03d202bc0378bed04c22f641358bd5042e2d345b8406f87c607a40808bcf00fa040ca65843b17b209740f5806f17d605842a28be082c32f5402f83a10d5254e43a68be480df07ac0f4843b17b209745ea805f02022f3c12f8bdd04b62f5c15683e300fa532c74686a90b12))))) (q (q (q (ReplayFast.packedGroup 6 0x3647f3400b8bca17b41d88594800b00140058bd50492095c5ec8bed17d617f413c400b80162f440028015015205ac5b8801129ca2f74125952303d62f62005c01501d62f64002824b17ba0924a728bd4800b00140068be1014a00dc5e68015018e02c40b58b7100162f54011839707222fb45f182d3020203ac5e8814717d61504192832117be10847688f3882030014005810117a9008e00a816b16e22f9407794f0801700540b58b7100162f4ca94800d17c205ac5b88395072e2fa45f6855503d100360b5839307420e7c5f28bed00462fa2005c1ed002a02bc1088beb2296150ca758be0800b00145ea94e50019001601b8bcd002a031c0b58b7100b6085c10a8bd917d62f4c0758bd1028e068c00587690d2a05fc0028ee0801700dc5e6801501d62f440d1816b16e2051c005417f802a031c0b5807116e100365ee820717aa05fc03e8bcf001a00440c1417f806e2f340d78015018e02bc0b58b7100b63bcc77686bf04a605fc1128bd917be08645f58bd3229643445f0852f052d094e01b8bcd002a05ac5b8800d0022429c5e88f3729f908960b58b71002a02ac054800d02fe094c5ec417f802a05ac5b880eb02fd081e01b8bcd17ba06bc00a80c702d62dc402d8207042a2f4c5f5800b0ed23b8434a8fdc8017005401b8bcd018e05ac5b8807f00162f5c09391bb1d062f7c34d8f38840f00dc5e6801502d62dc40a38bd101d653c201bc7bb17aa00dc1038015044a03ac5e880c702d62dc402d821517a62f6c1468bdd034a09543b4807f235900de00a822501de2f9401b8393072a543c5f0425b89ba12a2103c01502d62dc4112825b040e2f5212dc695002a08940758bd101de2f9401b8421018e05ac5b8821517d62f4c5ed8be702a63ce45ef91bb17ae0c941278be107261a9c1468676844b05ac5b88bd90f7653da01bd0d3006e04060808bd8806f3b1c00a80eb17a200dc5f0800d002204f4a77813f018e02c4057816b16e2016c0d287bb17aa08545e982250a5e14cc5f68beb0bfa541c12d8bdf2a023ce45f18699239a425212dc523208230ca112c015018e05ac5b8821517a603ac5e881a500b6353c5ef8beb237616245eb4037801a004409e801502d62dc401b8be5214e03bc0ba94f917b100de0068011027a0054058816b006e2fb41128bd901d605d414993170a822faa0f3c44f08aa278a01bc037044a2f6201bc16b16e22f9c0068011027a04fc00a80c7016202ac05480eb17a205d426f82932a064c5c16b869503ce00d401b8070844b05ac1dc800d002204f400a827129e603c200ac225002a2f54080c16b219500561128015048a098c5eb810117ca01fc05a8beb071e2f8412d82b6871f05ac5b88549087607a45f442b782d604041858338820300541358bed044a05ac5b88beb17b60ca41978be117be3d54080425b80ce05ac5b8800d04a708645e98bdb03da0a44795401580ce0894a9d816b16e2016c008825317ca3b9c5f1808104b62f841cc82c5043200545e98bdb17da4344145828f049a14bc5ee8bcd035e3bba12dd4f504a72fac112816b16e200441298be10726096c29785430a8e14f45f6824d0be608645e98bdb093a0a2c14785c50b822f745e685790ce618940d78be90f6e2f8c1d7846f1e8d096e112816b1f59094e2a482530a9200441da9126844b05ac5b88bd917d60f0c29d8be504b62f5412e85490449096e29d8be517b20f0c0348011056e096c1cb839117da2f8c13080890189096e5ec83e304b62f5c127853b17ca54e40b58b7100b60e3c03f85871de50e3e5ed867b17b10ade12d8bd7049e05ac5b88bdb0a762f94a9c8bd907860f8c02d80c3071e0ecc1d683b517d22f8c5f682b7213606c45e642b78afa01fc358870d056d096e12d8bd88a7714ec5ec43c3878614ee85e8bea8787372c5f083e317d605ac5b8801117ca54e41c9853b17c63d3477687370d1a2f5c0438f5117aa16342f883c318ca46ec10a8bd28d1b14ec5f18be117ca372c5f580110d1a2f5412e90db224d1a361f1816b16e2093c3db8bdb0cf73ef433b458d802246047714589a9f6161e37691348a77372c00880891ea22f540b58b7117b608541408bd282ff05fc5e8425b84b609da1f1cbeb1fa62fb41f18bd50a662f841f18bd517d63f4c5f68257002201a4194832517ca2f7c29d8ee30b0e2f5c5f4807f0875161e00880691dc62f5c0b58b71007e2f94a9c8be707c62f5429783970b0e0224a1680c5086e097c855868f00e1161e5f283972a7205ac5b8801117c631eca5f82c30afa135426f834b17a21cac0f18699027e3ce229dc3b3075a2fa45f1808108770c945ef8be702d62dc4796853a87c714bc008825d1b96449a18aceb5042105ae0b58bea8567013476c418b849a3bca0b5c3e303162f649fd833517ca54e40b58bd1062a2f345f381498726068c0a484270566003c9cf42b382920aca0c5c16b17a2542c21d818b17d910ee19a8be502d62f44008950d0b0e2f847728be283170ccc5ef833517ca05ac5e8832d17c2062c7728be917562f8a18ad4e1087605ac5e8800d00220c540d381a117d22f3c21b8be11dca341c5f1431588760c545ec83330b1a16245f48437175516360b58bd12a122f8a2c4c31517b205ac5e8950b0022161c5f6832d06662f7c0b5818b17a1161e1d882612a0910ee006801129b2) (ReplayFast.packedGroup 6 0x136c0cb50558ad63aba81cc45521ed40ae01a850f223d406e2b39178a0132ae42cd8a40a0030ec41af44b9897253427fdc2bd04be48ba7fcc6230272041a7f3c0e91db13f4e3268fd29f7f3efc3704fe580d20cfa7eec445272a110a7e9c4431f97151c1348d289f8f01f4232839b26653efe35f8d6c9dfb0e7477e4c5b98b6076c275463f8c7e0fe46f2d3a7095a44aa6dacddf1b6a17cc6f24e9d9d3a060a7d8d4a30922122448b4fad947e165c5204fa7964a115c55f4fa18a560284a0a4f9fa3f6285a099c13322ed3e6e1fc84c1239619148954f958aae0a8a7b6cf6d11e2166447d4f6d8b3e165c477425584aa09446ba48a99152285a7b0c32322ed3d6e1fc922c9eab403c8454b158b963e521bbc3bd06ed046e9528b14822b045408d80349adf06846b7403781da00da6acc1b31ab11fa624187e897db18d45f64bbd83422ef20a4c0d902913d4606c91be8acb15947e34c4d8aca31321aac355294d08ee2ce823a9a0712146814f4d80fe5172757ceaf1d713d1e1cc91709e730dac92b4f3787263f0279ac04b1ed133a60778ce88bd719fc2f54d538a0e354a799c0c91fc93cb612f936a9e370514a014f0988465002780c18d27ed18e632786389def1914a434eef87e243e2772c02d2169101e2cc84069da3018c9e94ecda2ea4e02763c62b2071183e332860e98b3166462c43798b4a0de2758c5a526293abe8ad8fca9d574cec96a4b95828a2e5231cc62f0c713a3624190e8812302448f84e2fa3164e626d0c0df20391636239858c9b3701547554d6f819652ba6b6c1a9288d358610882451dc1356612c8f329a57099c2c582309a5318841514d2387a2348617c83848fef13d422587f6915322a40e6891c8ecb116c3b28eb0995f0f9c31193130819094e27a825320ce1e82655c4c31fdd1fde3fb901699530c7c19c4ca786823e8419f4ca58b5647ba3ddc5a10f7531ee10681f898cb18d43bcc5b10ef2483262fc62b209d312e176841688d3121c0bc84689867312c32946178c56185a610c31f0c920fc421e4c1382162e925f9c62723d12fc62d1868a806f0eac01b47f7a0ce1452349c49102161a4c3fb4bef8ae2182a5a5c3f3251e3eaa5a4c5a325bd28a62d78a2896832d245a085b916892d262d785b116792d0e5a18b4b0b5a2d225f6c4fd0b7214da3dcc1a7034a1ee25f5d00108f51c0604684930e02090a5f4c5db20312f9e323829f28de0a8a5f2c2f920e92f8e1ac94670802048402b804f222d2f86545845911b12f7e2ca858f04ce17b25eed4810c152e365c68bef17e11f062d890c30f8214da18ac2a1054609a418a4bdb9a5a32b40a38ba297b335d41568d808cb7188432d457f868e1d542bf4bd789323ac25eac3f920ad1c6602182e30e32023a0abc05d00b6055a5e9c5b9268d094e22482528d3f317c6948c13195635b46b7836d0d3d1e2e1c9878a97a3068c0e84bcf829e3ec25e6c14f1f452ef60a693b297570fcc1ac94670839081e28082250142445c0f78051040d2e4632184bb0bc21a025c7d4cf222a04e48564b8d81162fbc6528239195d2e1e00f802f02412df60578ffa96e3037c04b4b558ae240ba5a6c39f09b6108c186949308b9027e38e8697061a027c0384b29874a0d7a589c14f1f623b347d146b581ee1ad2563c39b21412a4606080ad0c020f9253fc0a901660782504c223071d281634586190a2926ce1709318935f03fc911495ba1264cfa0cbd055032d23ae07e937e91cb037c464c04f0129230e20083ff1cad225e9528b288bcf00cc114822f04ce179a43bc3591fad217622a902c90ab215442e8b91042a34aa42ec21904262e3a42acd23171a085c6904809805e007410147bb877a17d23dbcd9b1ae608545e547a98b961a0a3d3d455188e11148a945cf8b9e3efa3d0c2e1233d1e3630c8e488ebf0a9c08c82888e9b0a9c82d46cf82124f8a157ca050d9e0abc3198f4f13e91cb630a86110922413a0aac65702aa1b1c3d2471f8df2083c386c2a720b6522415e470780aa012c0b846f9854e3aba157c2af0d9d1bde18f91568de3155421f46cf8c5e2842157c2af0d9e2812368c38d07120b341b346cf8bc618cc4fa84b71fc60aec40491308c2f124437842af8da218c457b8b070c6218cc56389b31fc60ac48188a910c2e189c36782ae8de3042c82746d18c62176c50446cf8922256a353d1a10d4e116422d8a7e8d87239446146c181120ebc85c46af892e38ba008c011184a304c1198c208d4f46843538ad68d530f441c646a7a342115c544468f999631b4346c143177519ee24b8af08cef2b1c24d8af68b8b2bec5658b128b0f161c47588c90892235a2c6c1c1264116265de8589188205445c34589829605145be45878b0e40ac45f458788aa21da2a3c621054114ee9c285908a5302fc10844a996a62d549084377890a166c1a383771a051276a629485018910ee6548bf287c716a492c43c38b520234249925a871f165c96b42b785fa106c3119074852716ac9f7426d8d6e043a131d02f0a51094e1f482e1091e1032124c1c709a108961ac8594840f024c05780e31d2a08aa0f5c9af0922123455141e9a5ba4b6c551418b870a3c041c5417f8cca18ac9af416b8c3e0a7a080c39503661da201bc26d217d008e07e8ebc802b035c0c540118022368411b8d60802308e411a8d58801b)) (q (ReplayFast.packedGroup 6 0x67c67d81ab076e134c33f8cdc855754740b7810d0662012c0f680630c0e3b5c86c8211016a02bc76c82030556148417e93ef221e47fc0988cf719d6331467f8cb70afa17cc5a28ae908962ae22f5c5f3192d05be0b782cd03da012c76b90d90422030c10182f927de0d820b7c04b00c607b460f8dd105f23da20a2cce5051e37b2095c3970be60f12086c287064e0cc402581ed00c6043463f8e251c2a0514213949504061b1417782f90e4a4fe47108c1f1b4637448e193ef23b20842086c32703da012c031810d234e4364108934d270a02d405780c31db204fc10182ef05f24fbc887836101e604ac70f8dc71b52380c1cb80db025f06bc62b412b825e04ac0938427035e3822097c39300ba1b1435f872502de109c9fc8dad1b9a04bc703416f80ba37546d88e09025f036ca90410d821a018c297820f025e0e4c0b786c50e4a388ca028313084e352471480e50d8105be76b854d021a0a1c02581ed00c605bc2f58f9d027e080c3ca9495084e174c68f47958ba631522f5cc5d1a9203d40a28427025505be76d913d027e109c7ce8d48825f3b5c2a6820f0a5e04341438327009607b40318d451c3231dc0728f67028a080c17782f902de174c68e879503523b6c362873b0e4a38441c8859501ea38640a28063025e10942f5479581120ec46ef835e825f03d470c814500c61654708812f0bd738741db85eb0376407c76a80cf186917ae73885eb186a17c4a58412f828a04ba2e9c085221e0414848416f85f20bbc0a2864b0246021c6d7910f21223844150810507223f2468e8cfb1c3a1094097c46509b238ba086c287064e068c086812f21b214bc76b854d02de1e5436286bf0e4a1b842e98e19179e064c79645d38a5e0e4c71194050626162c213909129d238a20b7cc8318ee0e4ca6484272a2104be193810d0396048c14381ed00963594868852f1dae04bc745813f040605bc17782f9051647042f885d3273a0d845ff8c832a3e31da5ffc0d9034603d4742412f9aca43441988327021a3b5c2a6864b0a5e068c0e58123050e012c0f680631e6a0be48098ee11db202a49d88f2b020a03cc6e8859518d22fbc2f5812f0d8a1afc39286e11c46386463b8bff179d04be0d18795190e04ba634c0d9034631a40a08e858f2a3a1476a4ee1854e05ba76ace231b52380c708839118ad388e1c98ee09acb0cc4193810d01b2068c0e58123050e012c03180af048a09ac134825d1db231a409f8f571aca03d47118e191b6238241cc8c569acb03640d1805d09be05246d48e1f00fe0e5c76a9182821b0cc41938e151c4a109c1438c7f18861b1439293f91c42072c091804b00c63d5c7458ed91e4202bc868864b1aca04327abc1ed183e080c0b7852105f20a446d18dd10c4a4fbc20092b49e5b3c1461a4ee186261e1c2138e229daf3b5c79a4c73884e537a634cc73190631fc63b8c690496052276bd1c3064e4422767c4f1037613a2759c4151cdd38ce24284fd0b5a4c726fcd06b07ba4d7201bc68509d600dc2744d05a3561a1a64bce33164a2bbc2248abe99172c6456f849b1671322664481a9034606bc6824c89991206840d58c969913322c6444df59c963b2414f4df388964d926efc067006a084420092ec9ba30ec49c2914508024ec26ddc567238536be1d893de9b4743643258d65a2a63a5a6aec08723a9355603e8f649a7710946b64d178722036404d8f8c981f355460782351ab931b694f8b1c98733a5497c905697770dc40bd468f80c60124a35468d809a0c22257c3f9088106e66ff94091b1d05de0bb8eb31eae057c0dc8269095e187c15144af82ee06e41329498857b493c248848f126906e607281b903c203940dc8063019a031468582bc819b0d6c06643a387e61004090417b872e47f2086cdaf187208d46e840cd895e11ea053cc6d0d1e403c68b80f705121a34616804103222eec08686b30d721b2405391db1b4608d46dd825f1fa209dc69d80c72159029e0c880f700fa377c0d5817b2286368c23190b71c963a3c1338dbb1b120a7c05f80c3048a37e48a080cd00be193405384d3074637d25ddcdf3029e054469d8e731775318e21b83388d1f318c6dd868f1d9e3df47828d6504322eea631c68f1df20a22347c28918da30b40208ecf199603d476b8dbb01d6318c3478ee11bbe402c35e8ecb021a064468b9003101209e413b85711e4d3b86796864705451a3e09f8e8b0d1d3b5e6368c2d008201ec7678ccb019a42e40f78e8f1d32099c05f82451bbe37e40d78ee11a2e064476b80f51f523b6a770cecf18da332c07a81871dae3b841ce83a3216942e685c8c2ca16b37d42398dee9daf04fc76b868e9d9f31b466580f51a7605040d190b5185a01040c980cb1d9d42e611a8da2a16b0a24346c0510126037c69d8c6d01ba2eec0a6803b018e1a34665900f1a2e03dc0c690ad83423b3a346cc6d01ba2eec01d868d01ea3bec06380df00e234ec34a81a30d76049a855ce851ad92d0e03f82471de52d065a08b42983701fc03d8c1a9ea73d1c7a993f8a14f123c17092490f4142861c491a50709426e2d3859d166515fe1f781790afd425e1ee906b17ba13a284ac64709621a1280cc35920314186a30862320c1422e19a838ca0e7073422b8ea6a0cf18a4993505b8382061a827c49526e21a1451a419787d605e4333817f209e) (ReplayFast.packedGroup 6 0x1ffc99788230c5e1e1c40594a10f2a0ee485484951d26115422d87fb296a1f1a3cad32f10461e1c3178671017a02e4034806500c63f9419c90a922ee15c42b582df092a133c408881523de4a3491f85ab103245cc3f94787a65e208c034806307ba3f9419c85710ad60b7c40892af102915d61ee80630aea3f92373c81f0dce1e0615488228dcf1b9c3d287670faa02e405582a703b61f1c229906b2572202a373c2a705521f1c411845320991b1628281ed0a4d17ae15d8d7e85d3446c173c781265109fe13f8b9a856b255c4a6849f12dd0ab62be8db8853702148f5427f9732064c0c68bf6843b149410141afa73e003c13f416f81fa341a097c46f075e4e52091c4dd1a2d009e1438026821b34e4612818f1a29029e1d08312804f0a6c02581ed042202bc76c934d004e048c05386471e75029e14d804b03da080c15a8571025e029c013821d084e17ac9c290d927de280c51489fe814f029c0f6829b009608440578ed904064d340138123021a0a9c156832d1bcd029e09785eb0536012c0f68211015e3b641018245016a4e149a690d9234e009c0868063056a0cd41968571054e30d47828c1b00ba029c1738db7185206bc5dd412f843a07b414d938521b2012c10880af1db2080c9f78513027e0914061934d234e009c08682b5066a0cb43628e171b9231e47028dab1c1a036c07a840b008a06bc097812702de1af438986e505d20afc1b483608d8b109c37386c51c0237146d38e0f035e036c03f8393273d1b9ea4a812d035e31d2362c2c10d7a1b1438987250dca4ffc64042b583da0a6c0258211015e3b64101934d004e048c08682b48d8345dc2a9421d843a17ae14d804b03da084405793ab1db108760f6829b009608440578ed904064d340138123021a0ad40f6829b270a43640258211015e3b6410193ef027e469c01381fb040a01ac19a832d0ae615c410e9385269a43647138dd71c1632146d98e1b0726036c0d780f500fe358210ecb410c7219443d186f50439174e5988adf1602340c53445878c5218ac5564553a612517a1b1c6a70b0d0b9e6358de11bb636d46ee842708162a1a013c10d0096174c01382e70aa607b40258063042204c410180b520921492173c0270ba60a6c0f6934d021a012c10182b5854e0ab69da85248537043402585528523102c5a6417ba69a05a69c29140804f009c2b88f34804f07b43608211018605a426a80bf05ce191c32684d10c820a4430f8621004e091405a9385269a43648d385d3065a0cd4086817b21060a6a0bdc57727de135426885eb00620b7475e8363191e0da4a30878717ea311437382b500fe05ec7a582ac82f7136467c817b19c517ae26a80630bd60a6e5fa829b0dcf32fc26c8cc08bd7045420d429b89aa0a6a173c02703da1b049a68f3b0ba50ad66598cb90bd632d214dc7951995009e0b481ed0d82084406180bf016a4e149a690d90ba60434025806302ba0a6c09881370406412401a857327de15c4618802705561a2415a863903ce19443cd8e390e861b9c17383e90e130fbc4f246e7940627fc4fd89f50b62514a173c42b258e4df215ac4d50d122d044f88a01209e1124715416983da1b0410880c3017e02d49c2934d21b2174c19a804b00c6080c2b993ef0a3e15c40b48f03053604dc61882ab09de1a2450c8a1b142e503450e41698ba605a415a81cb1dc10ad6360804b03da05a410193850a26469c1968335021a0ad47b38c9d192630f464d8c9f1946326406d80450582102c095904b05cd0ad66658cbb01b60ad438a87370256334215accc9198e333415a8c408dcb102c02282e6856b011416093d482d307b43608211048a4e149a690d9234e174c1968335027e04347a5815d02d23f4c6248cc9192a018415a8cf3197e32cc66b83a101ae01fc0d28ed2856b03641c98061056a32f466f8cd31962336c2f9812b058201fc39994c10ed23354a3a8c88856b03640d281d50dca1b7437387090ed21cec15a807f102e0f142d88cb8989312542778c491992108c4fb4c4999da327c67c8ce319b2330406c81a500c220342f98f288d83012c3604c45892a311426d8ca0988b33b426e8c9e855b33cc6768c8d19c232cc622867308160ab44d24c359c625062618c6250e3b100438e4bff9c9a0fec90c4bf599ea33bc66185eb19f91e5666885eb19991e1e66b8cbd19b217ac66f471d87fe00d216cc2d921251b062b38f688ba7012c76c80af21a204342a9d1091ed10436199810c82f701840bd42ab8d06134a128c925126a249c6058ec682df0e4c1cb83911c2505160d48c72821b0cc4086814519e20cc41478df6828b012c7b482ab04d607b49c2854d0a5e154ca8e816f064e0a1c08681450726012c03182ef05f20944043910f23fe377c2e99519189233ac6628c910f0e036c38e86a10d82404c5fa46c180820644851425185fa0bbc155951d02de0c9c08681450d82020c1288cc5196e08d45fa4251809602a476c802903da4e142978f03052a0a3c09b93b10806118c6d28bff1a7237346e180d904a21e525ffc0db048e37c43cac08300f202141c980610f0e1c7477687291de63d1c1b68c310356300a360c2ab03da4e142a6951d02de0c9c08681450096018c88794dd221e0bbc9c2854d0a5e09ac1c9806119d6331465b91ff1bbe174c040878701b6091c6488eed1de6))) (q (q (ReplayFast.packedGroup 6 0x648d84b8f80322e3a4adc01912b5127600c849c8b9f00642e74c5780323b9a62ac0191e55312600c940a80df00640374c458032535a620c0192091175e00c85d6987b00649e54c1f8032307a61ac019261d30a600c9390984b00649a543d580320f5260dc01923650c1e00c830697ef00648874bf5803244625e4c0191dc52f1e00c8ee49777006485d4bb5803242725d3c01921812e9600c901e973700647e44b9980323d8a5cbc0191cad031600c80c4972b006471f4035803200d25c5c0191c612e26286930c90ef12c4a11936708f509962e5835910ee45cc0fb861f04ca1ea25c2c6470ffd2dee2e58ff68fef0b843fb4b3182120a2242ec48910b928a69d18604943308aca2582650d050d3e1eb903f09e20d3c06f8f7b2142008473a486f8a0e4f123e3c7c704ca07dc40f943c8f8f3f5c3e393ea85d30d1c1744829805e4c6a411d465088a2fa240fc621272a04bc7ed48198bbe08a240ac6311e29204604c910d009e1072405c625100b00647c047ff803212c468580370fe51fee0ec93c88fe712c434047c78a1a504a149c22105251efe2ed91208f7712c42754781898211023bcc6651ca51b9e17884168d9f08349ab467d81f604f233cd38b027919d616082e28aeb184430d8ba48adb0fa462f455f892e11a2223c3eb0c2d09f65cb819316f506e61c9830c82db118c0be40bb8b4e414205cc577174102ae31885970b5a30ca034c66527a1019e16f908280cb13d47274063834e0742012c4271b15006600c88151af6208c3188065103e02ec055827d017201a403385a304ea36dc6bc85331865006600c8065017202ec055806700c609f49bc401980ca02ec0558019004a159c13e82030172019c0318b9c80cb019440a80670ad602e40318bb526f1019605c806900ce01940dc816d1ac635342998d6a82db05b42b881fd1021078e1ee860883730064012816d0ae2080a0b6c0b900ca01a403381b882cf13d497d406581720194033829d22b219f48ae40b9a7ca059c41480b9103e078c40a926d0f3a1db40b68167105202e440f81e3102a111c405926d0f4a1d9c3ce873d00d201940318fe5067a0ee41e982df0fe648fc245881105fa1fec22a9017195e13843ff84951cb1111e0b388290172207c0f1881500c60f747f28571102215d4411863100d20ce416f90af22d5078e2b5915a82db15c48e98810817b165c2d685f48173157c2f880bb015609f47568823088e1ffc05c80bd1016113c0338063178d02f60b3882901723ab441184470ffe18cc32987a30d2213a41dc83d10fe616842fa85ab1fed02e605c855f1d5a208c22387ff0c66194c3ce873d0f361d0c0b388290962201405e87fb0eda1e7c3138283083e41b484482df10221fcc2cf8485140902f61f7863300d20194031844b09062e9480b842b02120b7c19c84e702da2e543e340b99d5a111c2af80bd0172202c26588230ffe18cc32987a50ece113c71b87f30f3a1cf40328063210a1fec0f1848907d22e943678f10888f3ab4411855f02ce20a403480630c8a111c40290a9096e202c24091670ff6115432b879d0f4a1cf43b3919d27ba13822afc781092a059c414856d102a19d440c855f0b56448233ac06900ce141c2ed921e8abf15b440a855f0ace204424a84f722c6167c033806500c618cc7248c330432084c3df84291709157e2b6881502ce20a432184950be201a4033806500c6354c2ae91570abe16ac408886f09e646243ff86331716392410c8c328adb12542b685ab02ce20a405d80b91a0915ce8b9862320ad078e3ff80b909aa02ac0f187c700ca018c3fd8b89211915b624a9163092a15cc227856c8ae714bc2b986310ca61e8c348879d0e7a125433a856d8ada202a33ac5f1017602f42f484950f76125c3f9880520ae0fcc3fd8489202e0b7c74a83b90b4617d22b9c49500d2019421f87ff0ada202c227806900ca28622b6c6310ca61e8c34891f50fe6168481985f482cf1b9c0b3880b00ce01942b687ff09363ab44118679089e38ec15885b128fa20520b3c6e702ce15b43ff416782ce1b9c2b988230be219c405e80bb00d2019433a87790a5e16c42f68a199c3610a467c47798c5e205450c85ab0ef128660348065143233dc2148e189433205432887a30d2201a403380630ace20442cf949b0bea0ee419c82df2162084c3eac219174d1de6034806700c615742b388110b3e1de49628bc9042e36623bcc06900ce16bc3bc467582ce1b9c2b988230c5e19443cd8e3900d2019c9068675259620542d587799032141c32585628ae717c433880bd017601a4032863d102a17b42b686350b621ffc70d8cf9085215cc71641678dce17c433880bd017601a4032856d0ffe059c411863d0ef220542f68423084a339a0b3c6e70ada1ffc22987c708961fec3ea863700d20194329879b1c72286424f8423084a201467290792106059c19784ee94331b9c034806723de483496585ab102a206428385630c424f323eac6e70ada1ffc33880bd0172125426987791046112c22987fb0f8e1e5608e90788ef31b9c2b687ff0be219c405e80bb0c7a20542f685b10c6e01a403285731c3e109c67f45738ae61de4408456d80d201948549177092a1e5441186590ada15cc40a8c6510211e563ca921b10291e560348067194a48a23c3c3f305ee1072373c81f0dce) (ReplayFast.packedGroup 6 0x19a43c646b582a21ad2715c0d729fd00360d3800c84b7069c12d4e2987263f0a62cc48f18b1389e4548599117a3e7a712d2130aea4b9a711c8b70926222a67fccfd06c2030482f8cfe9473282c51c92128c37186c9094e2185a2387e02b83089c3b385c20b4e1b9246124c4f04e198a124c3265bca9f091a250a57fcaaf092225e24b7caff0902121c4b74a7d9272121c53e4c13890212344ac490b89e20d8a44cc49112251c2638489e28c37199c308861b0cc6242c4d08c131131257665b895d090a24c265bc48709262962531d2b7196e124c5314e1785fe0bb464a8c9296b3199c3318b59121602344cc4e15a10620bc709c417083e0fd464a4e119fce0cda396c6270e5a5082707d3452691382e3218c309be70fd45cb43cd896e38341e684ec9bdf420c84283f3249651a417683609bb70fbc24f84689baf376c6e6c4931bad33ee1fc84ad24dd23566f98a8708b22352128cc0b04a2124c51bc487146d0f361e68e0b1c192a7654e84890922259a54eca9d091a2502497c481125521966f78865125d28fe51f8943091e24c251fc491092628fa128c66b181633ec1284a419b9a2902706cfe320763d3a705c3df063e3f8c25b8f4f1f0e10fa704caab08962b7a527ca4f0b362ba2703c889092622d2520ca4109262512673c2f70719312e20c8c4b022931b69128c6c947711542278a8493ef27dc22a9340925b24b451d4ad1a4ce339a33bc67709322b42702cbf720e9374e6e9925e9c072abc22c88f49c032adc22c88f8947728ec49f4def90ca25026f5cab708aa2c8269ec97d18a62ada471cd3d11c537a60e381c3087d379e6f38949091e24da6f3c491092629126f0d24d0922123c487492d8922123c4964a218b4e167451045d580aa00d22aec5d50ab9377e2ce92ac996f4adc4b446f78c921bda54dc9d709262462484c909196e2a6a6bfc3d305ee3dcc8428d7e9a2f473c68b4dd1811a37426eec48509162bda499cddd126612144af4ddd8926121c52d4ddb92b212144964dd7890e29526e8c10b00093736248848f1265372630d840c9b8f31742ad4dc581f653b26e1c5d90c8e26a424e42f385e614926dcc2bb29cd36de9f78fb71b6b17741af4d079a0e455a6d9d36f024136b608182a09b573eb42d090089b5312f425d80369b4f0bf42964b3b8b462cea6d1c6471936368c34149918cce198c4c84da384d60a922ecc2b90bb245026cdc3030a4927762d489dc99a7401c91c8cd2968f167447d4aa18cc2198c5a348c7a9062a8422d88c69b33002c9f74d7f9d120cda6bdc2850031358630f8623062a03ec09e80bf038635826b5c1391a892cee2ce8b3a985b0a9c9dc8b9689db30b427646079ec2181a6b2c5a9139d358e6e58f2e8a77436429d4d618a0a08440b54aa58c961754107855a93ef2a942278a8a83cf079c4fb844b13cd2f0e17c8fd907a6301c90b8201071a024c77c8bc29abb08043af4d398c3e34e26a2cb970a0630a2183c52d05e60c1a69cc2a31a720a826a1c5050229097612e944887970f6c1e580c49a731b149a64d1d816203040f04ccd89fe30a2643ce9b26dd26a632382bb190d22564d484531129234666688d11501345e8869013068134561f49282925f123c4974d07804e0cf2665d0791996420a471c8e308aa2302682c0330042080a51dc493147532fe3338cbe98db31b457a4cffa36e0ebc67ec3f328cd072609d81c899f7121449d4cf9815a4c4267bc2bb05720f3a67ac283054533ce2e4860299e30fcc3124cef992a1072676c179220133ae17f83410092106a1e7c3cf07c20312673d343153533966238e4b2485338e404840299c30ffc2008361200611ea5e3c021178d325608f8c94860b0c1420c841705e20452182c3f517160454182841e97c3188c217855895b352a4034893a91972f842258453119523666708ad908b62362670c44f26791cb6085872c99bf0bb401a4cdd9ed232ea66dcb91190a12f266cc0fd031123a666c8ad508a623a266cc45b089e235266bc1390d81335625b803699a712b49394cd185d60e12380c5a90e01325608b80348c2f0fa430b44bd897a2e5464a44b389e213ac2598b94999b114c22588c099970bb408a4cc98922120c4ac4cc7841a4eba662c5e10189330e38e895a998319843318b34997f198c4de4cbd81f60a8a65dd38d272532e618f945a996f24242488964996b03f40904cb38ce6350a1bdc3bd06f5304e22c8c129963050496844af895a12ba657c35d0b1d329686b822e895302342544ca38c5243b2650c1fd20a11d560bc83ef0ea930662468f14897b12f460c46af868e1aba3aac7551a19327e11192808f8f1ea43e38680993b2e340a58b72993751343414c998ed61df49404c95a7e60312649cb8b0831215e08e8856806f00dc3404c9182f23902647c64318ba1892646c11d108932260578e60985b02c406081da898b13140624c27985a32241b6836b184d32266f48371185530b66168def06de37aa643c4bd0d09321615c93ce99031ab4764868898ff19e41524c798c663c5263bc0e1012d31d60fe8eb0803300648a64c738032357214dc01905351b0600c86c098630064618471d80321c7201bc019006d154e00c855297ff00645ff4c6b803240aa634c0191b35045600c811498cb006484b4bdd80322f72461c019118526be00c89ae98bb)) (q (ReplayFast.packedGroup 6 0x206609893b9004e05c2178c805006a44e42c788190b29062e178913903152fae3138bea9f8743cc7e15017a1ba26c490950038c26237a05ec0bd12393afe8018656817b02f475f9028a01718c487d4b2b8b462caa598c93d081e27aa2bac6270eda1e1430c86670cc632fc28b89a103f62cc42ba494992923e762488f9ca013131c4f64cc98bea0ee4664500392222faa128c6570c9e189c534825117d71e7c4c6868a896342544d484b113ca0ae48128bea9caf395c1c24ff78f761ffc1448621200a508a7f3c5a316312636332866713191f1e2e58645162a1f1a7f2c5cb0f8d3f7e2d185a714452eae16f8baa9fb71724283927a9fa716a45364a558b5229527e8c3dd1f0d3f2636192af11c53f0e4028cf09eaf22ac7ab89209aef14040fc8d769f5b414451b4fa9a5121e72223c8f7088d3e9e02b833a8c2f2ccc59b88f3155a2b844bb8597089a185a7cfc5070b22392c2ad4f9d8906258a4bdc2ed192901963d8806512f53e261ef84f09f0f3b3c0ed84f09f0313cc46f4f73890612444a54f71844627027b3c2d71cfe4c5a577cabf0ada2bba4bdd0671679156655d8223134514267b39205240d0b7628482dd0ab1179e28685e712f517b605780b10bd93d9e56091f9157907660ec81729d2719849814aa395462afc1de8a4295972b2c54b8487128d2446749891091af187c46b4d15957629d468a8aea9ecb16545d9858e9ec72aac32a8974930b2bbc55f861713093d5e0e68a1a9e6b12244404e1d97163872796c0af0125294e2468a5291bf18a491848d7a70e163a44dc8fd111e235c46f889b11e61d5445c4f1fa50e317a6eec8e723c2234a6a0d31706712c063328667136926fe4df8b009363199433389b0964b2d149198b3696232c44816486ba1ce115443589b310d12c2622a8aae960b3c7c582481d903a214c436844910b52a26114800a8aff251c54b89a3148615fc544497b86ae1652476c45911d923de47b8ab508ae2c7a480cfa71201111e4bd88f7156a111c5844b11921243ec65b4147977e35040a38cce9387199c4e14a698b46169c2d48a6895e7261455f8b11139a24048398b24912f168c2d38b3682374a9444b811b092e2bca524c45308b62922580c5a30b4e23c24dfc5a30b4e25d458c89bf155641cc58042ad855a442a088c0f502212ec65bf8ddc970302345d8427d84fa2e02795d14517bd3ca628390fe9dd706ec7834d6189fe3582083c28d020d37763ef888e9b8314142954d9d83fa1c026becfd5053935ee05a90d085bb188416e414b9b16052c6564d778142307c7db4d51a3722e7a005c00b0b212ece1338228973f16442c9808910091f563ea8bb3173e085c6af47d59afa1f546a84baf80ae36ca11bcd77042a2de411b8bae9aef354460b82371aed15f66a68c15046e35d2156c2ad042e15f2156cd9d055a370247dc5a311f52c9e018802102412b6606182aa85cf0b9c8bd4005807600e40024ad581a2075233dc1ff040235ea2e2c67b0b892b2e248848312c1171656a8b27093e171233dcacb0cf6171254cc2610bd1298608584f5214d12be3268137095d295e1ee906b1d9e3ff23bbc7770ca5249e5238487124d28de6ee8a57090229824abc48b090a124c4ab492595b228dc49249499292121c54c43d7a07e0f5ca2b8ecf1dd53c461e8903f20ba15ac5ee4ee99d9e3ba229ac4fd0b7249fc2118534922b24544f44ebb883e105c1ee903d1bf23b3c75d49f595c6114c47a489d93a2114c44e48a39146114c4fa4915889627e243bc91513a6121c48747f39352191c25887f317d60ec41b088770062060a4f2c6470fe52446488848713c93c0e491849113e5226644c89e299931db43bf911b206e4ca2547ccc9151e121c49f4af7950212444a747fb93522e446428c250ff60312495c487090a24aa4b3c967090e2bda773c6310c6627ea772c6470d0927564ea82e113cd227e44f845b08b2279a771c2df07c53b86317927c87b33c3404983d909e132de65b8489092225a276bc6530f3a1e7c3b68a048f030fe432287809dab0bf48c84e9389223a4a56cc59b15b12456249848512290ba67b892f505d13b4e08e90889d672abc2258ae29d6319b41284e0b89fe382a00cc1ff04020062417d0f3105d2f0657a848712c92ee690b82f91a460f44354942d175b3c1419c457d97722f042be8bac94f7123c53d4e938906245272bd42d06711c269a98708860f198c72b42f385e62e5c1834e8b87e64a148db4e5985ee3962742c94d090e2b0a738c571180d227e44f84551149220e443844f110522d62cc859b1169391e2ce8e469cc313fc87f4e5f84ea36fa643c10b092215d46294989990e048249bc487090a24da42ec59d10b9131e4f789eb141226221e6c4c70799383666a84c7816e3832262c4c709890d461a88b7d174939661e88417070a53a42744e578b3a5272497c92f125138b61108240917b22f45094be1819238b2324c64917c133563228cd48257036c09546698c2219a212dc39504b5394e1d7946c9c530364714478b81a21e2a727c56725ed369e2b88da68def159c37b4ccba1e6332a367c50b0d9d39060df8186859f0b3c7594e3f84be397a179c50305e5161e31385869c63199c2344a058c522812717c391298126ce2d289b287c7124c1f14e2d80863f7a61ac62318691e3601d8f888cd3) (q (ReplayFast.packedGroup 6 0x1a7c5378c02806f191c4d480370cf245ba59bc647166e176c192886e966f191c2bb90891fc9267e2ef86231c96149c59b83f314b2407c13c899e966f188c323904f005e41b444b47bd8132300c534865718de1e7451b87bd1bad177e323943d288a177c8a04b23885e0ce258dc37106d63032586c1fd12ed2c0e0f58ae1144902e613c80b895fb48cc5754ae1a46628ba2ebc5fb01e2175a55fc5cb079e1822551c571079e329a54bca6b16060d1c5994a758a0e176c6a98545243d290e3158aa316cd27260898119006925b62d1896c86ef2b845818b1b092e0dda4e0cc9922f50dde5358ae1166e2c0c1bb8b1a937701d406249b393be26cc4f849ad93be28bc1a38a0e934739dc63e48fd9376268c22489ac8bbb177c2ee80c48b0323f453a8abb16662c34a668c748ab31dfc3c2862b0c1a2aec2ac858093332a5c55f8ab5148638cc55d46438c86176c3df8683133251ca174c94d1336268c4da89c11392191417082e8938b271459145199cf2146250cd0d714312b362cf89c4877b2aec53a862b077a41fa52ec3f10a0248b24b0cb3315d63452486cd5b161a2b3457e8a97121a297249acd1112c2121449a4d118926121c52e497ba1e6420c4bd907891e707ac556897715c223cc085856c9a1b1744681c56b24f131be4c6921298b328c44d0c2751242264c51789a1141d27362b5855a938b13dc4dec1fd11bd26ae27f8cf09343088c0bc8d1093330ebc5f4457f98de2ad455f85ad0afd1fde4d089bd133227143fb89aa929b26b44e489c11376268c4cd83e9121b112462c48839106116c4a641e9a47a2ab20bfcb01127a24344da89ad138226ec4d189cd092e11242cf81e922d206340bf494d88a6253263bc44f13f130cea318010953f48d454f4c13961643dc6844aeb95d62c8c2248aba94bf07fc52f4b179cbe28c257ac50117c91eee68587bb1fee4014461942295af013c1c64a6f83fa383a28cc1fd0a32474c5374ad39e963e2476c47018e0224824eec5a313b92b0e63b91cf0c1129967cc8bdc94bf31047024a598b9614049f789b10ae24a5a4d8ce8f26d208a2103c2f9040d1c064f8899313be28c431582750cce1c024cfc0a106661f524cbc5cb07a618246e586ef09963dd412f91aa90d3172c9f686031b961bbc0778fbd10d11e8613a8a308c33194c78a879d0cca186433389b10eda267c3d089968e13168c78a455f9602283c4f889211402264c50d87090c56157a524c2790fa926e64b089811a06254a4d3c8091aa125b613a8c3292cb0f8419b423b847624322bfc57f1575236e54685a90b3a467452c489391ce45ec3b5877d12ca224c4598d0d11b525965248453134e343456148e795a6114c473475595ae26ec57e8b2312da1d5453243ef94be2b3c58b8af513720fbc4b24bc198262f021f7c17907de0d1c2364fada52a3eb4948508d8c123be485b838d00b22e7a6abcd571a093f9e2bb8f969fa70ce49fe8f869f73016420f4f81851218940fd8f8091af176c46b47fb9a1627943fd85db0fe50b5628385db1f72487c16a84028d5f1abc455478787e61e1c87992a719293a9e2d38fe6914f22f44538a071232263c75389e89123199433388909f1730941c441e9960207a478f4db98c8e36e2565cb27170e3f4a0cbcacb0fce214c3f78867032e21b24a3c85b10a620742b64897a09214aa276c94712a642344b641c9818a131415d81c8888f161c44b8b0115962bcc512844721aa1a2a1b3c3671cea13b27b8d08905ee0f643544b45a1d6143c1784b2d924222ac08589f083af51fc0eb40658c52019253cc6291f150e3e2c3909714ce1eac3d8877d0ee20e3c28c8a6f21662d1453c91c7157d0e3e5998b37165a2c7c1c7460f94ce29ac59989c112ee2c0c58f8179068e183a58fcf71166515fe55a84fd0afd094e5128a2b13be280450d825313e12b965728ab508922c7a67eccff227233f284ec647054253b43424db590f61f9c3f788391802219a5afcb9f1b6a16521bdca6916be39ec5358b1b166e0dec4bb5015883e0cbc70e80a91f0d37466e888aa8a33146480a84f51679374649089df1ba227c2254c1df252a12a25afc1df0c5222f45af4c039242277c507899302f2023460146af945e277c5008f5714361abc50750978cce198c4e450958d5a3b24341505d924222ac4c98a0f13e241cc50d504f84523a6405f80c30bbe0aac34444a99242277c7ab84a894c324844558a2b13be29844f8504b8042007c2ef85dd04520d7c2ca4c1788620a3434241bf830e06fc0e08684981716a42d18a78935f00d44d780fb08812de631193c118812496313902d0ca228fc605879d0f3e249210bcc2316f2085c60b504985a2466281dcb85069d402e9098dd714c6402c51b503787ba3fd256dca6724a62c4430986330c62237c56d4b318c4e1ecc81687410c2a18c45985033a4a640b27e9c511240132be2d3851a941352b40b549078b4e3f4a46bcb9f010e201465780348fd7172c3f58fe50c12187c9cd93ea90d3132c7ba47eb9fca2ca446b47cf94161dac3b8877d0f62241c51b8af9141224ca259c6270fd63f14534882f0d161dbc28a87cf08b621a20ebc0c503ae12ca40cc11310320a22815ca03089627ca814c6470ffe0d8c26083f908fe2e3a812c9a9096e316a5f5c93d0d8626fc5f5926ca03f191c3ff8f9b06c5) (ReplayFast.packedGroup 6 0xdc0108e3320da00cc53983631472157a088cc7d0bfa3042019c0210c46191c5c28033298a4c5c088821707be0f747e942178066191c0108623135219e492a81ff1b2e00cc0108623050249520f1c5711f2504465c280210c8e00cca6293950bb200dc31189a90cf2207c1f383f716e2316c20f849505be2aec533811103f643449c982a514ae2d9c33f81e3042e24d444d846913be146c3b587730e9e1cc44dc89ad24c511a65998a6b12ee2c7c61f808d16e9085e50582170a361dac3b8874f0f464114451889d131627f46488912842f375c44a8c790c4e253c2348ac483c7299c10b81e3152e277c28d876b0e9e02344dc4a97952e2f120f1cee70ca21e743b68caf13ae023448c4111883e26a462d8b71080a191c01994c5262e176401b80210c4619e45c281bf09aa0a245cc8b6703c619fc1529127018e30445c68b73193a001403886950d2e1a6c35d8ecb0e963b6ca1c811118a12aee010862321ca00ce5c28021157600cc68a8ce39a0a338a68acabb006e2dc468a481f970a188c40f85948067191c0108623135219e401b83f718b604bc2ca8da3006626a462d86470042188c33c8037025e16546d1867f083e2aec1448c7d16ce02e255dc021170a00dc8368db724d238cc68d8e5e8aff15fc55d4e5f94e6282c75892131ba138ce40f8fb69b6f008483682790c8e188c4d48679170a00dc144852b05a22d9c6db8da30516346c3ea488d94e6282c4464e118bb64fba019cec3006538160ff82811b2f188c65d8fcb0421329e3578a63a56631bc5318e47252131165058a672016484c0fe92908fb7282c3ed92131b690f7e7b79048820f16448258b5e80430f7c65392a70042080c02c82811889008665392a70042106401b8d11020e31d46a8c5d10e5d30366068964820f329c9538d110512424c32386250a0e00845c2834f04f2041c5d08f2116ce489a688cbef18f9041e5c286470c4a329c2838021172232144d48289212643c408383d11a223e1c17d80a91835329e01083df0c8e18946538e771aa1356e81381ea9aa3341410185110096014402c86a904ca3f9a653c02107be1064128861706c61efc2ec8ca71a823fac7c887be9a833c84199908a994f191c31283df00421064128861706c61efc1328e9b0bb2077c4b286ef04ee3a7409e80e11a1925961b187d484cb09944cb47bf8aee09e43df4617806e2e144d48c5b0976185c2ec834f21fa2e6455f46178aee09e41e880111e0a329a128c6471d6a4e1463e40218042185c75c82bb22460f7c128841912ca0d8c0ef92a724d2202410194ed0306012c686cb7f0fbe21f230bc3df0c8e1894010850704a2106484981fb09e6202430b9415294a32660c180c106c131169538203009620245f38c45052a427230bceb11416471464c88df11a2185a622c6470c4a0a041518f950a7a0cf2128c0210c8e18941ef80370832259412885d922463ae415d8a6127824152530cc7f099609dc05b8c4484a30d8c283827904a250546088099012e007482949658832191c31280210a0e0f7c4d48c8518b62e64686850d970a346c128402187be191c0108e770832191c68288090406530c0258fe70bb24344019c28127250086323862507be10642868a610066144401082d71a82384419e40338a1a191c31283df083229846a88253003e00cc6a092f31f2e4c5c4b28ed89a830f7c6a884190c8e18942868a6101320a2412985d928920d8c01b8d411db2039c6084d418c8e1f547988dcb1a8129861688309003e1442286c3df1aa20a2420c82530bb20d8c0ef86470c4a00dc287850d14c24f043d485cb1fae32ac5bd82bb051a2b0c2398abf0fbe54145bf887c84a7494c1b1857714d22dbc90982529aa30f7c3238625170a10646a88e770fd7341410194c30a22012c3f58fe69aa326a45c283df0c8e189401b828918b62dc468a85d91fca2e6474d813d03c651248b74d158aee09e40084d1187a20e143548367174a4f2264cca0b238a3ac42c3921324622892530c7eb14c109465338a0b1d62161c1288a25145e39e4a384a6184a229845124c7f815a4b4a63ec289051645025f7d3b127090f7e323862525da14140bd86470c4a140c97683df0a3e14841008aa39f2e0cde76c80b101d20cda1efc3df083200dc551852d0ae231d2551c41907be00dc63a8aa3009a0cc476c80e717dd2a8e01b92ed0c8e18941ef84190a3a31d42ec8ba10dde4e8c6e58aa298eb0d8c13c87d5181b3c8460843df8c8e189428292ed08320f7c601d385166f4d3434143df8c8e140c59b851f0a4208047cb8ed901620f7c19bd317066d2cde4d48c5b166e17642b88f9317334e8c7fe8b9909e12dc65b891cf09e12cde1448279166e14b45d08b67809a3994a184b378a0626a462d8fe90a3a3f4c19a899f9a362922447c83324252236758921286ef0ddc5994869911e2224a0d888c820f1a0c0df8106806f00dc34fc647212900de72586470bbe188c01b81ef1d1e3a6405f8c7e806f177c725899f006e0fcc80f869f04f21ef42bb87bf9baa365c1098d708f7b1efc2378be88d3f17641328b7b0b9604bc0fb40378bbe191c827802f0066100c20f8b37006e21a42e592711fc900de72585df0c46191c8278033005e100c20f8b371aa6089c00f81bf010e422468b881f03ee00dc0ef87bd01723b6407480ad0cf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1894167852a828f00cc010811f022e191c282850318823d9c73f80a91db20f9417e83388067008408f8f71004200cc5c282790c8e518c0a38823212a0a1c0084147970a008432389a9022e04f40198c85178e051c10b82cf0c46047c5698c5b04f20af484a8283050e32ec63d8549192a3f4c273843b0f961f0c3e68bfb0f890af65c28021178e26a462d84bb06be2fa210bd463023e09e408b84171f56306ca2280a91f0e0cbc0084147804200cc5e38b85023e045c97682cf02fe051c1ec9226828f008408b8033178e2e1497682cf02fe0f9c08f8ad31352316c24a813d042e4bbc1428b97015236d40ed8627028e1f2c3e88e550f99085e2b380338042047c56989a918b612ec08b813d170a191c98b82170aee00cc167833c842f0af410b9460857b191c4d48c5b09764c5c0108117027a2e1476082cf07ea05fc6d182b91fa61f645ca417fa5622e5c0504111a1e6329a016c02b005a144201bcca5002100ce323828306290086019817f1aa200cc0bf85d90042044401b82bd25e63e4437793a32a090af6010817f0066044401b864725e60f4c98b833e82231764311864708d100de019817f07a60084311803727d640ec088836303be0f9c14482bd1a822dfc72b82df047721f411d88aa857b191c33c81c5051a3b9211dc6270cae1e7439e823b0922103211dc8bf060e23120bfc033006e09e411d908902fe0af41ef81fb0476191c01080330c460dec844836303be3c14028868501261594056867916fd0af61b1876a82ff00840bf84010476191c01982bd21120d8c0ef86170d0a1f7c807900d03060aec344854305491a161ef81fb0476191c01b802100660af4311947706f642241b192b303be3c140288093015a19e45bf88a5091a186c581461787be07ec11d8037004200cc15e862328ee0dec84483632566185c0f5909711e62c9456689808c2f0d8c01b80210c4651dc7d8861a8acb229479a886887bf08ec3238037004200cc15e908906c6077c1448c7518fa0a2c2a18685201a35246418d1f27060634482417f804200cc1bd908919c608ec3238037004200cc15e862328ee0dec844893d06c64acc1448c7518fa0a2c2a1861b037e4e0c0bf437b857a485c01942bd8476077c13c80330042188c01b811106c60af42bb8b6f1a92375445e837b044a4acc45484f707be07ec6ad923287bf0a243df828f0516368a1bdc363137e24f490987a0857b00cc010862323e60af45bb88c2857b0084311803323e6080411d81110c8e0af41bd803107be024c05780b118fe52ca1efc2f9244d0dee17f862323e608040ff8647080641247b39139066e19e46d182b907aa2eb41c343378c8e02fc15d8c9a857b0084311803323e607fc323853b07bd08ee01980210c4600dc5c289a918b612ec11d9477190a53a408882bd05ff00a40168402857b30947c58ba509e108ee5c280330042044410b8ce30c2e00ca10bc6470c4626a433c8e0523e504468448033806e008401994790c46191c088821722463ae42e8900d057619e415e823b03be494c1b182ff18fa009c0fd926916fe1f7c444923311150bfe2e889cc857b00cc10b8eb90576448c2ec80210c8e0fcc5308033042e08ee75c82bb0ba2448c2ec8b991a05085e0888037004200cca3c8647042e08ec0ef8363057a07ec9348d051012530c17f87df201e40340c180ad01820aec1f28689054a150c013834085ff0d8c9298a6710d2186c1b1925314ce425c4798961159a261215ec21704760d8c01b80210066188c63d82bd04f2443478291cf012e259419c8341015e54c215ec279182108ee01b803328f2085c088850c842f00dc010803328f2044431183f507e60fdc10b823b03f6329c35782539c1e09fc441848d112508ee0ef8189083e31ec8868ca705fe0dec6da8034842f008408886230c8e107c10b828100b2337210bc41f16e200843118279006e00cc63d82ff202a0042088c0330aca00cc088821704f2406c934803706c6159c3b5421780420fcc1fb83f5006e00cca3c8ed50fb22e5a088c033189a41b480d8d1b24d207ec01b803328f229cc13c8b851416191c0df8111057a28c4517827518ce2da46118d130cde0644381823a822300dc0199479170a2232019c033042e04440108623006e094c9f583e724a60d8c5338337144a28bc59689b2866f484c33386630fed044601086230c8e0cdc2ec8469022109fe5338a0b1c1e224c22d92331bb904460108623006e0cdc9f583f307ee062410b803303be107c886811106f64a5444d860f0eaa07f4228827f12a50dee537827f1105044620f910d042e00843118037066e4fac1f983f7031200cc0ef87df022235c46228b0c82230fcc20f910d0c464fac53381110fb60bfc0fc8b8a866f00841f983f5042e00cc01b864704f215dc39881fb24d21dac19b82df06f50cde7cb804b066d0dee5348fad0ee62c041bd47739c1e263473e88e88ed737546d8823518751cc610b857704f200dc20f910d0021085e01980210c46191c10b8cf124a60d8c398876b11861fc444788268ed71cc4010862324a91cc601980210c46191c10b8cf106c6494c39888c3104e20cc958861a8e6309e401086230c8e085c6788033006e0a24293852b06662594147828b1b461a140978fb6842f00843118647042e176492a8469a1a20f7e1408cba842f) (ReplayFast.packedGroup 6 0x288490940378042043477b85d90066191c7cd8037204a062c137913b141624f4138909b144a0f4c1c282df00c909c6505893d04e2238c36185a7102909c61388d4107a61b4478b87d484e3282c0ef8d491c4e484a137c033021a0a240108f9b006e40940c581df0bd6061c77b85d90c8e43ac3d485cb07962afc062828d0c0609c4a8280e1071a024416f83250d82110c8a8822104de28945d888f70b4e15843ba81fd26a109be0ef8fc91a19062e01087c70d3e4974533893d031609bc51282bb0b562b0c6e842bb85d216040fe8223138109be36186310c31062e0c58a67147100de0868e7100423e6c01b810c831728bc0ef8f571a66351c111818a806f17644d8936924aa15c468b8011006e14b49d18bf6821b00cc010810d03f609bc7cd9025037f111c44f81be84df043401082bb02f62ddc13742bb8f0211fc6b5426f821a00840bd92b10fb106fe4df8447127a405a0bdcd45006e30a2086c279006600843238f9b037e05ec2bb902503be26fc132844715e602e413a8b0d1e420432132c93d17d631ba0bdc0211f3609e4019864702f647cc31180370a02140c1e6869f14160cdc49e8b7705e6310428e8091244e3c1497287d521420ee41ea82b904de16ac44f92bd12021564907417b8c8e00847cd81bf051209e4019817b0c4614041e6869f04ca14b415d828d08860cb43ea889f1342240215dcc9b015e025c608889f1ba1099613c910d0a3a00420bdc0211f360a2413c8647223a14ac2938c17221a0cbc1998325087e0a947fa867f025e0ae40ef81f727de03c43ec84c4806f191c7fc8139030e0aec1524033a0ca0086010828700661764010817b170e00dc10882538ad617445148eae806f00840198647006e3ae415d82bc806f0c1c010817b0066191c01b83d31ce209944c4805715ad00de323802102f62e1c01b83070066094c1a787a927d60aec31182830cfa0c521a7c021164e387c2ec864713122b2c0248cab12ca4c5c13b80ef0671094e010864704a6358465d4253850600820c5c99b068e26d20bdc0330bb200843238117023e05ec141818b17ce427472582bb052a094c1a791230f0e29821a7c647023e062c14185d9062a084413283f3082a00ac91383cb04ff3c1472b42538c8e062c87e803503ea33c49f5834e82f7008408f81170066191c0bd8cfd04a6448c75c8bc705760dec1068c951cfe02a47e884ca84a70084323803302f633f466c81170bb20dec86c821100563ad420a8dc128c60e8c0ef83d9057629847f78681262e449c21d950501d209fc1298a250eaa07f46938c0e88770cf4206c5fd0bad0f66141909c8747191ca6293171bf10dee3238021022e0a0c9c9425394de094a13fcc45252a183c0ef899312423d5c50781fd02f234020bdc11f022e3f0c7f2403380420a1c019414787aa0cfa019c647004200cc0a3817b07b20dec084827f06c60e8c0f58cb71c8e24221d1c363256609e430d909711e62bbc0fe82751abd09fe13f817b028e00840198b270c8e26a482f83a31cde103431285570a7a0f444858f4b067d0e8e4d4820f170e2c9c32389e51a16508c1d1854d0a8615543478c251f4d103601089a920be05ec3238033028e0dec1ec92b304fe3a5c200437b964e141c5f1920084ff191c0108033170e051c0bd837b04fe09e4183836318190c1e18380208803161c13c8ebf18b10dee5938be31cde29d20bdc17b0066008413c94631c960dec323814702f6392ca3c802100662c9c3f98e6f0c4a4bb42ab853d1c3e0cf41efc04915a50f6627f8baf0a5505ee0a3802100662e1c323827928c600dca3c817b06f70d8c608417b964e1fcc73792ed0a1900de1148e99006d051e0108287004200cc5c3817b04f2051c0108033060e0d8c4b287bf1e42301c17c908a860f191c4d482bd8cfa33d213fd397045600de01b82a482ff14045d780a0828f00840198b8702f60084a31827900662e1c084864702fe007407f80fb054a50f413f8147205230420a3ca731a36051a13fc647004205fc07f80fb054a50f49b7946304f214042bb801082ff008401981210092267a0a3ca0b1d62389478f857e8223124c46f4037817e19f2019c021023e191c0a381111d6e188c019828519b900ce3238021006e2f1c0888787006609fc75b84150c4631ec9e18c94806700840198147006e044475b84150c462f1c3c381df04f2047c08b86470bb651dc7cf89a710de08847258329065a0e340458ec5027a05fc42a88bd0c52169c0fe824117061c0c44888a50cde1204755417f8042051c01b81111d6e188ca3b8e4b0c8e176c7cf886f065a047c4d38a488223008401b8bc7028e00cc323817f0c460fcc20a864304fe04441068c7b050a32ea088cc951c2a044213fc6ad045a3b2464080bf15b105fe01b81470066008408f81170c8e1894647850721e620bc088cdb5022229bc13f4037828e09e4010811f0c8e15dc15e8fab1d6e191ca31817f006d0af62bb811f0c8e0fd420a8aa282ff518c2ef8010828f00cc0ef8021022e191c10b8147178e4bb427f83f3082a05fc15e8285172e32ec0598027027a10ec3e587d10f861f3460087c4857b008408b8217028e4bb420a8fb4842f518483094bb1be5051e010811f022e191c0a38fc319f9051e01081170c8e051c31283f5042e0a145cb8d7b1975085e0108647028e)) (q (ReplayFast.packedGroup 6 0x21140ff8201017212c40198db90306147c61880830fda29fc40e87df05761f9a0c5c64700420a9c9dc884503fe080405c8033053e0ae46dc80bb0392147c0c5862508060bfc89c81f107aa34820f8ca730abe079c51c41c9908a08040ff821d18824f0c3ec418b8c8e147c31282ff1b5102ee290904881734ac4178403380422114323803319e22d2c2909076806700844228fb920da15dc01082a7108a09e4323829f05723a3c0fd8db92772060c1018fab03e200cc9598a0b006e02ec3408e5318fe132c04981e1075202e205dc021054e36e4323829f057221148368033006e282c959857704f23a3c0fd93b903064c7c2f480b11a3a0eac04980b9a142107c3b582df01724a54032837681734acc31387cf0a362ff48a74037840600ac3238da880670084422906d040607c432382a71aae0a7c15c8e8f277242245af4021806e094c0108f9b006608ec0278021006e386405c8e4b28f2015c91380bb256607242c38a0b04fa24f43d887710316227c5128af3138a51c41de418b839209f40108037017200cc05d818a8477008401b80b9006607243238db30242153c9df41c984f202e47258033006e08340108e19223e325411d853d02f7020c00840bb8c8e13fc7308db3175e0804295403380423e6c13e817b017202ec7b48059004e392c0198587004200dc4df893d063e51e450587b10d22072419c83b9113e2bcc13a85f8839300cc05d827d006e02e40c5ce4b28f207220bdc0b9006602ec2c38037041a00846888c7d07f216ac2ed92b3141640940e4893d21c2099205dc0b9006e008497683f91c96384405d8c35242e1f6205dcc7d0a8645e205cc021006e062c05d8037004208ec05c880929aa09f405c8021006e05ec95980bb0476161c3238f9b0502282c49e87b10d22094413285ab28f6188c7c088e31449099644f930b15e509460108037017608ec7cd80b902f64acc40481891b26100211dc6471cc20fc47778faa817700dc01080bb0317174499840bb80423e6c0c584f3004200dc05c817b141602ec959827d127a072444f89bd144907265058587127a4acc3d8877118de2894a388a2e8317062c32380bb1b66013c024801b006e008405c947b0bc2178c2d5817b1416336495982790b0e09f40ef893d039203c41dc90ef0faa231c579418b806e094c010803704f205ec34f818b002206fe7828ba08317008401b8289063e062c311853922820a34726418b804200dc1448647223a51ec60b82e90cfe10fa0bdc5070bb651ea086d2b3080102ee0109031006e447c28584f31e5202e470c8033022e047c64a8e7f015211fc9d18ed9174215ac7e280a91b6a0f9453184b305be32a205cc0370dee008201bc0210c8e00dc05c80bb03f607b48688ec3270a02d405f85d91fc640842608187037e351461481391e8a3fe205dc0b9006e43640108647017604342f585d91dee449c10880a903ea2e1c75a93a127d631f414483e7263e0a3c1458fe303160f2c36883851e0a0b7c0bd8fc9144a07f4179417b83be2dfc11d410d817602e401b90d904f215dc0868b87042202bc76f8010821b02ec05c80370042094414483f905163f8c4df826502f6111a05dc03701761764083d369042102ee05c80370042191c05d8b87180502ee86c864704a231f4144862307f20fec1fe826b051647cc0838c9a817300dc0108647223e0fc40fa8bef166d00de01b8287006e04345c38b27017602e4010864704e22624288801b0092015c027911d05d20c1c0ef833719ee0d0219bc5eb0c8e103467b8b230d010c1e0109037017109c60868037017200843238283054604e4090805702ff15c4296410d82fe02ec05c802107e23e6c77b911f23ae13cc81885d90bd600dc1418307274609dca828f1725b2105c16f81df141604347ab8d2517260854696410d94ce189c138810c860f00847e2864705060a7c010903103be0fc488f8ef70bd6518c20b830705a200ac28843078bb2031467b860b066603c20bfcda7017102ee01080b90bb217ac01b8647171243ac2e58b151e9e0c1c5c3817f127a2afc9cd93eb09e60cdc05d8a2516020d3e2d389bc8177238c0fe80ba866f417449e898d114e169c9094307a23e143c64a4271946e4494948410d8f623c543b886310a2a287a05cc037050e09e401b80210c8e02e47cd810d0aee09c45c38989045e013c008427180423f1401b80b900423e6c086864707e228642bb82791865043605c8037021a00841e68307180e09c2183c0b9141600841e6810d127a00dc66c8b87045e2c9c13c864704e247cc17c862325ca0c1c52482bd13422bca15ec8c70b460af2183cf21066a0e1a138ca0b127a0424a318a7304e212a415ec8150d85043641880208173008401b8b89021a0af45c3857704f2191c05c8f21237a004474c82a4857b045c08f8c6b01523b6405c42718212518c5398a39095105ee0fe8a24821b00843238a5d02fd00de0198021021a00dc0fd8f9b02f609f415e8271144a0bce49e8ae084e302ec13842e98c8e514460b82a4857b008440485eb0bb21f1c87585cb0796423205dc8e301761b0a13ed025004105ee010810d0bd63e6c01b8033040205ec05487f12746076c76c81e304fa1f4c3f788530fce219c839886c84fb4ac404182bb0ae209f215dc7dd0fc61f943f0863110b909c6505893d04df) (ReplayFast.packedGroup 6 0x841538091004e150c0fb409180420a9c0f88db901e205ec40481830c8e00cc02880bb0ff60a7c15c816928f2024431180ed00e60cb403a8203243e00ac66240ed854e07ec0ba81cb1efa34740f080ed071a494c67084950e024acc0f385750ec61e7427186510c26184431988df159d02463128fab08f24f04a0a84c3012203120f8c021054e36e4078817b1012060c323803300a202ec3fd81fb05be016419983251ed207c410192a1053e1ef42d5867f08f60d0c1038cb705ce2422103d2b304f2081c84b8559164a1e449854207932239ec5688dbc817726ac5a5405181e20a1c0788051004e00cc0108207276208ec6718051006600840788647054e08b411d8819017508ee8368fb91ed108b60788051004e00cc0108543050e081e15381f7a2820a540b841f1a5da3eaa028c051021b0a1c078405180420a9c32393b901e200cc028810d0176341420181f100363eaa0f8c03300420a9c32393b9021a03c402880bb1a0a100c13c8ed126f102ee27f80bb0a490436078810d0056006c8368202821b008415380f100660144323829f05724ee413c8db9021a4ebc18e825101890436311850b18aa1072028c0f100660434028802b00360bfc976820280a300cc01082a724ea191c14f93b9021a0b5450580f105723a3c13c8db9030e05ec2c38d052566100c66d92a7191e43c4768893d18aa01443408f810f561ecc913849518fe39d4307874f0ece174c0f08ad107de38dc5fe82ad126105ee2b38032821b03c4019810d0056006c2b38202821b008415380f11aae191c13c81fb006630b466d90890c86107c16f83331b7a4a4c5058a691cf6183c31387ab0e9e31dc1f740f180660084422875f022609e408680f1041a392c0f8817b198507c601080330ebe211408e81132036043413c80f1041a235c9598e4b0ff60424323853d0a8630c431286811ca6020c3f683e70392494c1c5832f0711072640e894718be40b4319883e81e300843fd82a7108a044c08e875f0c8e0a7c93a815d02d203c462e895b03f21c720b4cec90f7a177a086c021054e00cc3af8845023a044c6dc864702d2083410781f1021a07dc62e89c920920b6416b82dd0bc207220fbc0b705fe132c5f78680821b0084422811d03e224f415381691c9600cc3af81132036161c6dc905f0212191c29e85430c4a51dc82486811ca60f9c9598a0b092a31fc3d980930e820e2c08681e703d225342768e31121907c601081691c9600cc422811d04f207c40bd8021006605a45c8820f097907c6323853d0c4a0bfc66d416980420a9c0198845023a044c80d82790c8e0a7c93a815b05aa282c0b4916100420a9c422811d0c8e0a7c089927505aa4acc2c38db903e202dc17f84cb21e21a020f8c021108a047449e82a724ea057413c81130ebe191c62e895b209239bc16b8563067216ac1dc90ef192e36f20b4ccdb220a1f62066cf051e1a507a019c021054e00cca5a93ab0df243643238137062a4e3c4228109019a15dc13c8fcb1b720c6c8938075283e3c3400840cd87f20f9c0fa90d90d8a47cc2958e3314e60b7c1928a0b1c1a488449e8495019a2664315907c819b189c3d587b30efa1d042089008806700cc0668ec303da05a2066c0cd0aee00cc01082a71b72191c422905f026207c41aa932303164c5c89380a904d507c6010803304f20334422857721b230ca0e4c9bb067904c6422811d0c8e04c414a8683270a20a475a4131854e3cec18a8829269903360198021054e36e432380cd1d8607fc86882011e764e1405a80c302621a245cb8c4105560ffc31240cd80420a9c0198647108a1d7c08e8113017218948f988970a560ffca31818b0a4e0ccc19787bb0199062e05a820b13910336929827921b2033464d829502e634742f48c11192e079c5758ae504ea4c12066c279173e16ac6088c9703ce302c47e82750cce17dc52190e0817307d462080b5042100ce010803301720a1c2bb8647054e0a8c0ae8d308173191c01082a7054600cc0ae8119277209e405c87bb019a07fc7b3937903fe191c28f852318620ce405480b716ee0f92066c0b9004200cc08c82a70c8e4ee40668b790a4d033601082a70066191c15180b90f7609e40ad815d023204746dc93b903060a7c15c80cd03163e845bb83d51cad062e3238021054e0a7c15c822d04f2147431281f90e3a03c640e8dbc819b4ac40508d77040e0cbca3180f1018a17741ad81f6817300841538647054600cc0ae8119023a4ee406681ff01763d9c19e8021006604641538647277203340ff8f67023a02ec14f82b9054605746dc851f0c4a0ce405c82ff172a0f540f840cd80420a9c13c8647054600cc0ae8119023a4ee444b85011882140c0418ba10a3a489c3ec403380420a9c6dc86472772060c14f82b9108a00cc0c585771a0a08ec06681c904ca4c8c98b8271009601647f34271840600ac062826b80ea051a132c57703f649a45ac9253071e079c56d41c980420a9c422818b0aee09e40e4818b0aee008442282a71b7209e410189a700561774128c07526f1033615c84b1019a342c0eb423b804221140c58d050aee00cc15382790c8e4ee42018fab0393012c9bc418b806600841538279108a191c14f82b91d1e4ee40ff82010172062c25881c9043a3104618421d810620743b541c98316191c01082a72772))) (q (q (ReplayFast.packedGroup 6 0x244205ec64f003638043188f15129237947d84021813205fc05080bb02d247cc311861f0a06041c05e8131017a2cec010904d0f3638e43ce873d02f6060c0cb84951c7649fc90441979eaa11020c1cd0918262c2c08581830ea6514c2bd9208830716744b4417b9a460f44354910509720d441b340bda09a1e8c348879d0efe2fcc8048491123e02f448d413181760264050817f02d2041c82687a30ef618bc3278021167634240988495014205fc8f986230c3e3294282850309e605ec0ef8c75040a4d345f68537115232ca0bdcd2307a21aa41b3949f09d611e45be9406826341343cd8e3924fe486c574869312fd041e327801b25763c0c30d40998176193c00d830105f2443404c81071396046492a857126d2188c117813102f6060c5f9925319a621da0c1c833151a2e3c22a8a6520d64ba20bdc01b06c6374c00841318c9e006c7008de72592205208cc64f003600b4539810d102a3802083c64f003602ec04c82f90a0240bc5aa832f26c64e849eb8f2b01623e1c92982bc81330be4177830105be02ec327801b028e272c0b492550ae2041c04c862f209a1e7439e811919a640cc4198c4102723d8493584bf1e5d041e05d82f90c9e006c0a3816924aa0bbc327801b0c72188c4e5926b020e276c09841698c9e006c0168a730c35051e280902f16aa0ccc13c87d521b214ec1058d98826341343cd8e390c5e2fcc4928a3f10ca4bac23b40998c9e006c04c411991b62492086c64f003600b45398bf28133272c6f38098820f379c964902c81e3008422c8d0881db0a9c37c874d283e062c9b540cd88b21cb2061c5050a060a9c422875f0226272405c8a0881770bf47da82fd1fe2323417e9191023e045c327801b0a56187c62080b9016652b48944099a592484a048d02f01422d541998279173901d622892b880cb17242b5925e80a337845f940378c0a4a5c9308cf280674fbc82c822901864512016cde71482503451f402b88a62bc2010cb470b2e23ea00dc03304a6008400d80331dee04dc37c82a70bb236e4323938f27564364893831503ea21141fc93eb00560f6c06686d0805700841538033003652d437c8ef7271e4eac2ec8db9224e04dc3238315108a00ac86c81f527d60fe489d8cd526d224f4505810907ce007c04c802d006e183c53385870a3100de533893d1416313c1f0807503fa05cc7508c0f1cf6275458d8455139d00b65338587127a282c016860f18be1ec49458ab4805b24f45058b30803700cc129802d0c8e014401b801b170a2d2c0fd806503ce07ac07640658b0e0244510806521ba19ac54e8631162100de01080330036014401688090c8e0a9c2ec8db921d600dc55f828700963a840ba409183d6425c84d87b10ee22894919908f1679019665f8909242500b63238033003632ac98b85d900420a9c6dc8091224e00b403a83e1067100b63238033003600843af8845022600dc3ff8051023a161c16f80f1004200cc2ec864700360244422811d00a2084416f8eb507ce1d7c08980370ffe042401680210066191c00d8845023a01443af8113006e1ffc032409180420a9c3238033003621143ff811d19564c5c14f82a302ba02ec19e833919ee180404840bb8042211432382a705460574019801b0ebe044c01b8df51b72417c3ff8051023a161c16f82d11c3e20b44e4915108fa0e0405d80f183ce426c0f5909715ca52340f440bb846e359a032c99114423ec4773902c806f172c5a28b7b0b1e11bc312402da13607ac84b806518be2ab200dc05100660084323802d1012341400d80370806189473b89a3132e1faa01bc02100660144016801b0c8e0a9c2ec8e8f1b72047420c862327d6298420f86811fde016498f82030056031403a841f05be282c86881fb02ea3a847be92d914ce36f401b92951cf6183a01bca0b0c4e4a8c3d58e7b0e9e27e4509914f131e3c2c503401b8bb2370c00d8036805b00cc2ec8021054e36e4323884502620a8c0ad815d20d629843408fef262e00b419e85fb067100b6323803300420a9c6dc85d900a2211409882a302b605748358a611fde4c5c34085cb0226047416890491c3e00b40a385fd1739014605d803300a2191c01082a70bb243449dc80f11d1e08042b88a5f27460872078c11d056d02ee019864700420a9c2ec8db9093a4e8c0f14051806600842ec8051020e2114089811d0ebe0a9c32382a302ba03c452c8df5017631040fc8c3081e3191c44b8c4101774e8c048c81d0fa9014601985d9020e008415388450066191c151815b20d500ce010803300a21be409b820d054e02ec048870704050246019802100a21be4725947901764acc15394b50b0e09e409b8091041a38643a68845021227247cd8197011229fc49e81731c9a0c7c1f386232442125433f923b066a0ccc1c280f121ce21044358e5510a103c60418c10817700cc01080510df204dc04882a725da406c0138c3514fe507a048cf4f096e1bc2028c0f100420a9c3238091021a009c0288f69023201640b8833d052a4d6c341405181e204340138e4b00660834323802100a202ec3fd92ed0402382c70883e710f21fb453f8169021207245bb925282d30a9c0ba410d81e200841538db90c8e4ee401980911aa60a7c74882b900a202ec13c87fb043a4de40258dc70bc226ea076cafd03d1024608680f10066) (ReplayFast.packedGroup 6 0x118c25284251b1512d603d80e31b1236341ca80c7016202bc05484b51a5a0394a8d8ba31af2016c25d8d550202343c8218d80897b0c946c744bb81c63624063873307824ddc1b883251b0512d603d80e31b1236341ca84b5001a016c25ccba3096f0cb46c744b581c6362406386950e660f041b88d831b160c9c5d18039169d12ce63084b182de361a254c58b29d243c48a4449da37235d20b7c18f02de343a24cc2351ae912068ee8d0e88ff08e411a8d4d1a5635d2077d05f1a1d03a60a98d8a81c703bc07480e3182a11f65ce8d79015e08d47478d7488f7410c65641d58cfa3182069c6dd01a6137c0ea4479972e0082234c1011f190d862c8836088a3006c5a0422d8cc218a411641698932480c0b48e92888f11cca0941678c62059c9364443839a1234272444180fe3f3a1a5c5bb06950dee2d1930a86bf0a0401042db84f235e213bc5a7261506062cb9306818309d451140bf811202fc90e818106ca0d7c05880c106f5060605f860b030211d497682770302403c3828442800b00140384277817e149c8968602830309dc29380890302230c23c4277a43a188c28092ff08f1098e9d0813c830311cc0978263030202fc16d80890c063c9c8968525059a18941438b9704ee4edc21c8cf88303022463240bf81120e942238501205e3f648a280bf1186189205fc4470a023f6481780bf03fe18841d291450112312423c81810881111e9209435257d02fe05f85010112110694b83ce817f40bc05f81c5088218142e480bf21a2110e140829c888340bc28085ff1d1e164216dc2db0f5218ec00d42db88820b3416d85250ade006a220c36125fe0ec4343443b81f60b44634441183de08a485b91ec87c30f846368ae2881b18bc78a440183de08a485b8a3d1b250e1e227922a81430be4050850117ca485c5ef80b1078e3bec1c343ff87fa4d3c8d7429786e2397414b428d8f3a1e6c3a88e390519002e86c800b0a750ff61c8836b0f690e7e35d871b08520e7c967919487df00fc038948b01a234ba1f0cc6d16090f6e02d8061176d0c6e310831a859f0b3c19c43d99b0a0e7c6c643d5a97221ea1a8c089066f021c8e4887a862f07fc10080350aa50a2681694170cce2652134c64106a20cdc14441198c3e046201ac6230a0600d20bdc49904d100d6326817b00690456a2d831702290f3632693bc879718d43e043c99b5a18921dec3d109d23964767831d09a50ede4ef849312410bd628080ba856f15c487282b705ea350a1d1c5a30b62438498541ed83da14ea1c7c59d0b4628b2106c1ed04190e2e2f28b411bb10dee2e7860286ef390c9d643678c9633921adc4951c610d461a8828985122024150d3931d8643441508355817e04f21a9c4e509c250a4a134337866e045c32d8eb527250d465c38337866e4d3465e9392866f0a8414f85290cf90c7605883530792428218dc62319750c566be8478860f198479e41f992ae07e217fc3430b2908462468481089e252a0fcc21103f2294a179c62f248d0bc6a488674841b4e14382860883b304dc726831f0a8e34a47e592211bd2083425a86c1018a01cc0ec42e98b3e16bc66442e79716312a16ec32f1bf50b6651d8a9e8123024497142d58f3a244494442bd892a15ca15dc70f1f190ae617b8196855b16ac39742ab81b6396a146d45302d2444a13ec27d0902121c4b5427d95f612344af4271a0723a340c6907a84d70fcc8b990570b564dd2134c49b1295019e010806704a6275a132c6611385094e01080670c9e006c513862f0cc22a6c2d48f14843b1d3410e82690df103361f992a91995019e327801b00ce27842d380cd00ce3c3c3ce876d17e621dc0fe91d30a2e094c4ec40cd819a494c11bc5a7046d033603385a704ca193c00d8051148a379c4ce86671e2a3b1c066929914a21c7c45d426580ce243a117c1fd0481019e132822f0c9e006c70d8f0f0f3a1db42d2887700ce441a117c2650c9e006c2d2822f05be3fc45f9908327ae491c78a42658c9e006c2d2826524a609aa132c26504e2124c242848f127509c6327801b0b4a09ae5f9822f05c227ca132c64f003637842d28bf3045e0b844d286671e2a18cc3188a8b19f62ada129c4f30305094628390908477124c0e4423783fa0722117c6271dae184c30890ec845b09d46ce421d83ea1c32108c957125d081e87e8f10840715ac7ed41f9890224aa0fbc3f50dcd07d6820801a83e3159c68341eb835a3f1a0f4c0d92415079e1618e2e83c7239c227845b11a500ae0158902839319a48018f14832f420c75d418b87ba525a0c1c3f3212105ee09c8314820f041c2258daa82d316ac9f041478b52296a098c6610cc62bb204cc62701321e74328861121bd026639e8098820f041c2cb85a1149904663118314820f36ac2258a4e81e351a483c9083059a33fa076ca7b1581030e26893a5076e182205ecd390a4d002e105800a81770d648b98bdf0bda0eac85040999b921e12048c45511d9008680d80bb0c9e006c01088450186149c92a91f30a560bbc19980ed013240ac086864f0036008406182a70a560bbc42292550122062c86c800a8133193c00d8021018614ac1778527108a0ccc076863924aa47cc05d8627028e19444e5802d14e63c4a010c0bb0c9e006c04c80a102fe272c01080f126c6046432691f30c4602f45f98fb11bca)) (q (ReplayFast.packedGroup 6 0x36442bc858b1e72361a0e9c0a90162003405780a31a5a2eec6bc8007174608e411a8d4d1aea01648dc852326ed048e1c88d86820302a4058800d015e028c6968bbb1af2001c5d1807b00b612540718d89018e2d841b4836d06e60dd41b88d871b060b34a129441088e15e468781011b220e5c12685f302463ccc34a87270ed2170c2e081ab0c6a38f2091c0071746362c054813f029605446308057024603ec4024101801a038c6c4836d1b0e02a405880af014634b45dd81011af1048e05680fb04c5028e0038ba30072362c00680e31b12137c77881530d2e1a6c34e86a10dc61cec6b78d0f0246360c0e9836906da028a0e9c0e31b12031c0569193011e0f0463083910961048e0038ba31b1600e4778869d0e761a5c35080e31b12137c00680ad06e236541fe9193096503960b78c6081bb361c2318391057646ba003c007009b12dc6c24015864e3612003c0dd182a03946968d8b001a038c6c480c70152048c6c1804d000e0da41b68d87059a04bca129441088e118c687818f03420054780817d18c203cc07c880b195a10e40ae94ec802b137c36486dd03a5001e0718d890726039469680dd182a362c00680ad1c521cdc39a8eed0e521a848c98c61002a001c1868421084e32b40ae867c802b037460a80e51a5a464c63080c7015a023c00a81d5831e118c0118d0e8247039469680dd182a038c6c48371008638a439b8eed0e2a4ffc33a932b195a10148de8c6081d7343c051d4431b0d005606380ad2326023c7a384b2801f037c69680e11af203745d180e31b1236141c98061018e02c4057803f001e353c038852f0d2a1a7434c870f0e7600542f885f31b223e942f48d810af20694a7d8f391aea162c6c3401581c6362438d8f370842037c69680e11af20e4c03080c7283a0f146c384d50b1a343c03e81a11c5600545a18d811b2212a46ba400f81ba0b7c071833a801b038c6c48d8d001a13646c5400d9b1a028c6c2800f182a003469680e501d611f2080c1e90931003603d806101c636241ca80c7034e04040068ef30e66048c1e08ba306e2360c0a6c3331b1d040608080e31b120e540a68ba301ce35e41238d7503aa1cdc39a8eed0e52096c6c382c506da4fe45638349085209ce6878463242a32b212dc0af0b1608e41188d4c83d30da41b88daf059a360a0eac0e31b12031c1e083c506d20db42f88d8f097e361a0a6c1a7020216ac0718d89072a031c0588b6116c6048c39b875b07820da41b6837306ea0dc46c38d83059a45146d7846304aa129c2528637106d048e01c869909c9040603080e31b120e540638d91020235e407580e71a5a2e8c0a68d87058a0db41e081230e6e1cd41398729069505366c881011af2039c5d180eb1a5a01840718d89015a07a414b87af0e6e1ccc34c82730eb23ccc2df825b027e2f6c0a6842103a90a5e0808d7901d634b40d380e71746038c6c48395018e02c42d985b7052e360c13987370eb60f04253836908c64512139c0ad1dda1a6405394051e661084656813f029a07520f4cba3007234b403d80e31b12003434a84e4820301ec03080e31b120e54063824d02561ccc3b481011aaa06c46c0847b1a1d003e0518d8500c236340718d8901c2037c6bc8d2d001e361c04082731b2209342f981e884e7361c16280df1a5a03846bc80dd174601840718d891b1a0e5406385ab04e6360c88683690782048c39a824b0e5236049dd90351a1d09ce01f83fd06d61cdc39a812304321c54394824705ca270479c400f81be34b40d380e11af201840718d89072a031c00786950d3a1a6438d873b168609cc1e0812b1aea0afc1b48daf1b21003e06f8d2d034e03846bc806101c636241ca80c7001e0f041e2812b06d217c46c78d91097e35d45a184b51dda09ca25fcdaf239a14fc89c44b581be34b406e8ba3000e1392139c0e31b1203846bc812b1b220e5406383c106d244b41e285f101be34b40d380dd174602c43c4852f239a17b46ba86711e9a1d742538463272a191c312400f81be34b406e8ba300c2038c6c48395018e1cdc3998eed04e6003425f8d55001e04fc5ed8d0f061a10847ea40a39b1a12d42618d8701463054139c0dd01c235e412682471b2235d46958b9c8147363425a84c31b0e038c6c4839501461a8c35286990e7612ec6bc80eb01ce13aa051cd8d096a130c6c382d30152028c5d180e701ca35e4696824d048e36446ba8daf0b160da4744823923263534630945903de1752051c2731af203ac2618d870146038c6c48395018e34b426286950d361a743ac86e30e760f041e28369088a118c25284a7084216dca168d910a96362c23a8f8509d3063c68744c589d234b2261c0e31b120e5426187370e6a1a6439484c51af2038407580e7182a13ae6968ba309d300e4272cef11b1513160718d89049636042628d83064a4ddc269c327174513168d7846308ca390468744c381c6362406383c106d6130625e8d82896b038c6c48d8d072a12d460a80dd01c2037c5d18d79098212ec6c78d87064a0ff46c144c1974634b40718d89018e03a425f44bb81c6362406383c106d212ea25fc05b0e6e1ccc34c800d000601c225dc44501c6362406383c5025617c46c88d8f0a8244b4a168f5b0bd912d60718d891b1a0e54063807b096a32b402e81b10ed21ac4399876107820da41b68d87088a) (q (ReplayFast.packedGroup 6 0x13469680b1195a01dc5d180dda9161a7439d82488163069c06c839509b21094006815307821cdc35f812c809b36240078d8d072a362c26c800d000601346568425016206c468788eb036a118c0ee84a502ca1d6c5d18699291502c60078d8d1b1636240268cad084a003469d822b1d06361434d948b09710136001815b1ffd003e0268d2d1e96000c16f804d1a5a037465681bb1b1200345d1948b03ba1a5435d870f001e343c6b684210162050206ed13700ee318a026c2df1b16362400184df009a32b403b8ba306720d04743843708c60ffc6c3942d08de1512026cd891b16137c06c8153009a343c07e81c123ba037475e404d800600340268d891b16137c12dcd6f035d01366c4825b1746362c3708eed27fe013212dc1a31b12362c06c803f000d09260a987b4848f3ccc60a93791df234c2115d0ab1e6d054e001836902a507a65d1800d00063a0c34d81db9e6606be76f8c1482831324231800d1746522c34a870f235e361c1d7936d26f6134206fcd8b01be36246c7814103b6360c84181e91b0a0ce40d781d3884e074c0ae8cac83d300341968ba329161a7439d81e907fa361ca1684450a820da46c883970f6906be0ed90831b0605046c78d8b01be3624202800d035e36141968ba329161a6c3a5845d03d3137c26c8d2d1b1a0ecc73541af83b6360c6c580df1b121014006830b1e6e0ce4390874b08ba137c26c8d2d1b1a05940d741db8282363c6c580df1b12101400182f705da0ccc1928ba31b0a053c090c00d1e661a6c34e86e30e76048421184271b1a32b489b8d2d09be35bc7148d0f06da111c6c34121801a3ccc34d874b0d2a1aec080845d1b0e137c26c8d2d1b1a44dc22381211959050606f8d8f028236147e284211b163624202800d0006232460a81db1b060bb41998ba322aa0404741874b1b0e117426f84d91a5a36340dd844703ba343c0ad8d6d1959076e79b804306e20bc20a0cfc51b1210140068003065a0c945d18d83210600fca45844511921a5c6c38c270e2605020e9c423084e36346e28cac835f06eca174161a9160dac16191650d2d054e1b8814f9192305206fc11d02a2054c6c38ff12106362c6c180df080a00340b0814f1cc606bc0e98c1506de22cc22788b883a7037c00188c8835f22bc466414f9b16361c006800302c2363c19a8329174636140a783991b1a0ea473684cb1b8a0f94696819f152232b42e580d11af2109c6c8824d035d058600684c911c236320a9c0df074a05448419395082d05461978d8e829f0b140068423169a040469688e51829037e06f814b9b0a05261948d8e82830b0c17140df9b16101400680df1a5a0bdc6c1841721060b041f88b4d1b1a0f1c26581c7038a0a72090cd6d1a1d037e17b80de82033d6479940df9b1600346c1841721060fc473688eb226e36346878cad084a42ac78440b19cc6006a006c003027e02c4696800d01be2e8a006c00d01d33624071c3351b1d00360588d2d027e000c0ed800d027e3c840588d2d036e32b40068ba302863c34630400d81c600340a58ba2801b00346c1813f00060aca072c26107623daa071c0b11a5a04fc070c0031efd037e7bf814a814b033c78c808e801b003409f80b11fe634b2006cc151af2029438a80df1af230540068087093102961b8872b0e6e08e48ef82351a9a36446ba81ef1a56099c1158d870af2495a006cba306e2010c0588d2d173a0294630805501c2038c6c2814b226e193400684331cee0b5c4d740e398c204fc33a84050241038663080fb0295037e60a8d8f065a362c8d18d8481a70e5c1ca8d91187a3632058c13f000603a45d180b1195a05047a08c60818f0dc438c40b1816231840a78d8a816303a45d1800300ed02be1b683c0814b05446c540a386e24cd46ca403d83260392011cbbd1a1d003e475846308e646bc6c3400d886e052a003c4df02a63bfc778400381c63624063800d1b16001c5d180a3182a037c69684df02a6003c6c18003014a008c01e8ef11b021a6c0d2943a814b0e5c1c983911b2236146c3842f086a0e04897403d8006028c60a800f1b06014c6c580071746037c696815301c6362426f80e11af2003406380231de252f434e85f10be61cec6c88d8f07823e941b490cf21e1008e0018421001e360c0518c1501be34b40038ba3001a038c6c480a9007600f46308d4d014a36143c58cad087210c421d4003801e360c6c580071746028c60a80df1a5a054c0718d8909be03846bc805b001a031c05680a9014a36141c980af1b2209342f9812b029252f43998cad000600ec01e8e2b0ed231846a68d81034203ec14c8d0f05a231a42388022815f038c6c480a51b0a0e4c0518c151b16001c5d180df1a5a03846bc800d01623bc400180d3015e3602069c15300b6069471580d28163038c6c480a3182a362c0038ba301be34b40a984df001a031c34d86e3015e05846c040af816219fc2788248814b003c6c1800701463054070832526f1003e6c580071746028c60a80df1a5a054c0718d8909be03846bc800d001e0fbc34d869d0dc61cec1fe8d870976029456a40a3800e2e8c6c5800d01c6362405681d31b06028c09f814b02a2468c6308d85086e19f2051c1d31b06040405480b1001a02bc0518d2d177635e40038ba301c6362479986950d3a08e411a870f0e7635346ba8f5d0462) (ReplayFast.packedGroup 6 0x36476f8c150086063c7dd408f9a5a01346c18d8b00021354006800300921a6c371825a807301346c18001000600e46c684e71b12054c7a580779746034c0d7403980ae343c6c5800d000634ec741869b00723d0c5d14039801a00e202bd005236a36340d88d8b084a00f46c2804d1b0600040068d2d09de0cac5d180490d2a1aec0964049807e3bc201ec04d1b16000426a800d007a101420b80ff009232b421394390e8e1c6c35d839f27f235b46c684811b0d0126000803d009a105c07f90831fe210146c182c11b1613540068003226e48546968d0f169a3634a76815d174600fc06880710d2e1a6c38986e30cea35bc1b4814e807b000c0d7803d0002015c1e88d88807b362c0268d83001a000c4648c15007a361c1b78049195a46f45d18be11e66040434a842108461c3c89b8d8d1e8e34b40e281d4809300f46c383990006232460a804d1b060dbc6c5800d084e3f047a9872108c63a0c6b68cd91a1d00f600188c9182a015c6c4830b1b16000426a800d007a32b4213807707b2139c696804928ea343a024cfbf1add00f602b8d891b1601346c18001001a46f45d18f330d2a1c6c7848d8d09ce07149fa8d2d007a012203bcd8b009a360c00084d5001a109c7e087211d061d746b68d0f01fa47746c681b10246129202bcd8b009a360c00084d500060e4c0a980cf01ba0f045d1873700ee3bb49ff8cac809b362c00084d5001a12f46c2804d1b120e0c60a80571b0e023c5d18f3302021a6c21184270dc6363465684e7038a34b46b780ee811f01341988d8880af01346c4833117460b341be943501120e0c60a84bd1b0a015c6c5800d1e661a5434d86bb0dc61d2c047840506120cbc8178b9701f603f46568d0f084e35b2047cd8b00021354006943908ba32b4210842301f644dc6c691dd033d013625e8d851b1600340018393009a1cdc39986990242361c06f8c151e662e8c03b8f4102ca32b469684270346023a06fc3811191013625e8d8501be01346c583930772015c00084d5001a06245d180d5025205cc1e08c151b0e0da479983090d360cfc371874b0a46019c23084210846109c6c68cad088e44dc0cfcd0f1ade34b20c4c3b90002000c7a0816509e101366c5839300060b345938d8702421cdc0b98ba302ca0bac696901d009a38a20b9c00109aa0354094804d078104866c5800d1dda1a649fc842103a62e8c01ccf330071037e00180df00620b340fb8d87203a30541b680d3029a2e8a06fc4051b0a00340018173029a2e8c06f80d51b160e4c00084d502520f0460a8369024105ce20a84051b0a362c1c9800109aa0034210845d0e8e1d2438d873727f2361c88a84ad075e504c8a38369182a033c1e040d3801a3ccc34e873b0d361b8c064800109aa0f041ca8397072236346c88d8723ba022423f8d0f1af235bc0698d2c82530e0c6c480031192000426a80d500c5048e231818881bf1cdc34c81da81bb000426a800d01b9030e1988ba280c70da41c081230781001e064800d1e66001c34d8d8d0dc6018a035cd75046a35e202ac1a317a2109c04786dc8093343c021800109aa00340078fe117c23ccc1b48d891b0e1a6c1d286e31ade34b427391370c9a2ea49d384450879003e79980c91e45000602480010006003c1bf88c8801f000400780e31745003e60a807b000201241d2800f1b060034001805b1e66032434a86990e36363c1948d8b1b0a3c241608d8d00d601541f286010bf635e46c8824d07423bcc7e0819f0842315c2ec80c280ab01540fd800d0192003c6c180df1f622d845b1836922da144c2d391b91aea08d410d86f30d1501ae064806b001a000c6a68b9d0c020f941b481fd22d902c61d283d30bfe0d82024c0491b1500e601c8c148093363c001804900ee2e8c0078d831b0e0b0c000800d065236141cc8039182a3ccc1b781010d2a1084211870f1b1a0d241d481c5233501266c3800f1b0600040068003195a012419483351b1636145d18427007e04049fc8c150e421c944648e830d3a0da46b68ef11ea6343c0588d2c8093362c094804900aa34c2094ccad0002037c0948421084a109c6c68d8507520cac0da817326da197c00d41b5964e0d8c7348320825332b46c38129001a00041958d8527f21c847418d6d1a1e037c65a8165299234b20b7c36906de404c60a4129995a037c00680eb0d2a1aec6b68d0f196a40140b940eb9746003412340af87063052007c151000336240078d8b09be34b400080af1b19003e0008d8d001e02be0dd800303c101361b68c14801f003c6c1814d0099023e38d86bb061a004c094404d9b1234b406c80011b1a003c6c18057001a2e8c01c8c15009a3ccc00381730d3a071439d816f1b0e0e44057403980063b7a003c0d9001a00e479986970d361a84371808f214a35bc1b480ea800336246c584d9092a003c6c1805701be00340038d2d03ca32b4212800117460c9c0b2843f119d00060068001028312f46c240b188c623aa000c0d5036200041cf8fcc800f36246c584d9092a003c6c1805701be00340038cad084a02c44678cb5087e343c19381e91a7502c60e5814d02e5013606f800d196a13a44434007834e362406c83951b1613640078d83000601dc5d1804d07820da480e8c150072001a026c1a7001a1ce43718ad4801f362c6c4800d0006003c6c684d9072a))))) (q (q (q (ReplayFast.packedGroup 6 0x29201cc7150e6e38a2009c0391b12008c60a83431e0a2e8c06a80128073008c60a837f239d008e6c5800118c2003402080231a5a032c0c98039000a36341d2806b1a1e11cc2668d8308164fd465680f51962302426a8369235216343228fdc80d7008c69680391b1a00046308193000a362c07b81a101ba071403586b7179a03ac6c186df099a1b2c0b6406b8dc2035a011cd8b01120004630800d00ee2e8c0648f330046343c0c886b500d6001406f8d82804701dc5d1800d1b16031c6c28f330d361d2c34b87130d2a1c6c1a180231b1a00046308473014e13347368d830842102c1608fc10622117c37283a102cd029e1a18077004636342398ba31b16031c6c281bb075e03240008c611b1200140ca818527ea3a040538cac818f0d0c03b80231b1a06ec5d180c71a1e11cc0c340c785a60004630819101f501de03b832b00ee0c9c6c183ad1b1600046308d89000a0dc40c88d0f1ce632b405280cf072a109407e407781c636146c5800118c200346c48005019e06440ca8d0f1ce632b405380c71b1a136403b40c788e60ebc8068e80814f0004630800d09aa01dc052cd8d08e6416a03bc427072606c41cf80770e661d1c1e283c108c216845f940398686008c0008c611b16003406581a70326136c00281d106621b846c18eed1e12034a011cba30192004e6c58d87011200046308ba30076016c00680030026362426c839500e252f434a869b0d3a1c6c35d87270e961cec78d83c1195a0da405380a51b06102c784845d1b0a108491c8445285a15e42319079068214bc2a080231b22031412285c7094200e44218768814f1d6438d839509b2361c0008c61001a0eb41d88d851b22108c05385310b6206e422e84610b66194c25182c70812355475240a59b16004c6c484d917460e54006800118c200ec038869d0e760f041b4914508c62e8c6c58d8900023184006803b00e21a543ac871b09b20e54a5e84bd1b0a108c0dc8313094a128c16481b30795008e0008c61036e06f40118d2c802700046308ba30076003403886950e3605446c58d831e12052a007cf5900e1001e1918d84800b004c0029379000a35e400380c700b2148c11a849c800b004c5d18007018e01640008c61014a03dc687808501ea32b400480f3000a36240678041001a000c0078f3306d20db434c8d87059a307c22381ef1b1a35d41ca80ff1a5a039471f8d911b0206cc22040c7800a022c0018d4d0afa08e413d8d78814b00046308041001a004c5d18f251e65004e0a680079b12360c006800118c2362c6ca86a30d6e033c2058fa30026031a002cd89019e00046308041001a362c0028d830816365406386a3002609b2002c5f11b1200046308041000a361c1b68391014900160028d8b0be236240008c61008200340038d8d09b20e54a5e84d2800f00146c58d89022634b426f800709a5044e00282cb09a603ee044800118c201040068f33001e0da4222844708c601ac68740059b1617c46c480cf00023184020808b001a36141c980a506d20db46c38089059a044c69680fb088e04bca2092ff1a1e10642318121174601ac0024121859a05dc3468571017d03ee6c48d850726362c2f8800d0006363426c94bd078a2e8c399839f01f632b2089c3930002318402080a506da361c1b480cf001a137c7a887390dc607446b781a71a1e111c6c640ff800231840c984dd000d03f603d800118c2003400180f503621aac9cc82450d7a0a6c35091931a5901ae0008c61032203dc34a86c902fa000c0d681ab1b1a36041d78bf5174e01aa07dc15f056503be65680ef0d6e000463080f5032600341988d831f46362a077c00118c21a8c8c9836f01dd03ae0008c61031a03dc0068d8b01d63e8c5d180ef8662360a06bc00318ae0e940008c610d9a3e0c06b8d791792097c5ec40d78002318407b81a10d9a05f4231800318ae03bc6c8800d01ae07446c584d5099a360c0008c6101ee0e9400680dd1f46136c3598d8d0e36132c74384211b0a0e847e040ef801a09840478d7881d7000463081a1179e362406886b51b0613342318bbc81bb06840008c6101ee32b406e8ba301a21e3435a86cd1b0605f406fc463099903760008cad18c203dc00683311b063e8c35986bb1886034e1958d84811f035c0e7407781ea10a48c3919480af108c6c54039897a00e2026c00118c200340e281bb038232b46968d0f031a2f42021d48b1e7e0ff201cc00118c200e465680f51b0636246c5800d096e00f65d1948b0d2e3b2c8e84039807206dc7af8d831b1213540068ba329161a741a0873b07fa361ca1685410ad6364409582da807334b46c18d8b000231842058039096e05d201cc00118c200347ea8881031a343a000c003000201346c18039195a03ec01e8d8902a6010c8de807680873fc489b84f0807b00f46c2804306560ca40754043800600041e888c9182a1a6c3718039195a135400680431a5a35bc8078d0e808706dc0ad84e718b500e601e8d851b16000426a800d000600e407e8d0f0086015c6c4832901d61a5434d86bb0dc634ec6c683d109ce23246968d6f1829015e0218ba3007203f4687803d1b0a01346c1800d01ba522c1cb86951b221aec2a884211ad9010e01c800302263d0201cc0571a1e06a401c808f174634b401e8d85009a360c00084d5001a000c1958d8902a6) (ReplayFast.packedGroup 6 0x40bc0bf8301000e310409c8f611ac5004600380210cb228d2003c6590035001680d8005205e19640108450800b1964817800304f2004c6ec8bcb043235ca001c0050006001c041808721c60042003c005002a0094193800702c645dc2934007800a009415980e7205e000c010865900364f1c7278006804b00142964023a7120a9200ac005002a01cc2968527064e04cc6204015800a14b400a80050602149c8bc86c5006900560028015056614b200ac0e722c1000e002817f24aa0c9c1808003277e3102001c00502fe49541939177010e00a4041800302c6367a007c01b0bdd001600780048027006c2f2400f804e1be2002c00500963b640548c410a4a00140258ed901520bbc5cb400d805200bc66b4009a81237fa003c7a10715001601382810799000e296852706020acc0548c408003000c260800118c2362c205800d000a2e8c0098d87000600ec0b081491b11001625b80038046001c6c280051a5a004c6c3800118c200340018d890012399c5d1803b01aa003a004c0031b12008c6c280131b0e13540048f05182a033c1b6948e8013000c6c480131b0e36141cc80151745000e01180071b0a001469680131b0e0004630800d000613546c5800902be2e8c0808c1527f20e0c3908d830e964262001c023000a34b400380131b0e3614162800118c200340018e67174600ec6c58101182a4fe404f83830e421c4c6c1874b2656102c1b4845f24a2094a011c0051a5a001c0db800303c236146c584231b1a001469680070026361c1cc84d509ce362400a8ba302be002200ac0051a5a004c6c3800118c2003401d80d5008601c46c1869d0e760f041b4836d1b423052004c00501c234b2003cd85195a00940098d871b0a32b49fc800118c200343908e832929001600480071b12137406c80131b0e0e6c0008c61000a360c02282c306d60f0439b871527e2362a002c141000e001460a80091b12137406c80131b0e000c16280231b06362c21181b91dda0052011c0131b0e0b1400480071b12137406c839b06d60f0439b80231dda06e200ac7370091001e6c580131b0e02040038d8300120e6c0d38015007a2e8c0008c6108160b0c006832b169a3612011c0570011005600a80090292015c6c24015813a00545d1800118c2001c6c1804500120034038869b0e96362c26d9098802b004c6c380071b060b0c004800118c200341958d850522362a003c0150046343c0428007037a030c0098d8700120e6c0d3800118c20034001805b0076034403886950d361c6c387809b0dc609140e880c507560e9c6c88d85058a4fe4a1b84970b760d32003c009000231840068cad00722e8c01d80d100e21a541cf80068073004c6c380ef015d008e00480131b0e00046308465177a030a00ac00118c2064c05740098026361c0048399072236146c480150646360a00acd8d0026361c00483911b120e746c88d8b0002318400a8ba300763bc434b87130006102c16182e306d20dbc1a28c15177a020c68781c118e601bc6ba8d79046649446a640158026361c00483991b0a0e441958d88801300e46c880231b0206946c58d8d0026361c040800118c2000c0048ba30076034477880630d3609543718c73008201340e08c1509be343c6c4818d0d6a0e0c6c14009807236440118d811b1a000c0298009008e092c12a8d7918e60054a9f8d8e802b00046308d8d0072364400180231b02014c004804704aa31cc0e08d0f031a03dc0e28cad034a362c0068d8909be2c4c02a80151b0500266c580131b0e0004630805d001201846568d8500d636241938d8308160dac03b406b80c2034a023c0391b22008c6c081a50026361c04080030ed21b740208ef5182901060d2800118c200340c98005011e33a46bc4039804636040d28d8b0026361c040800118c209640238d830072305402080cb000a030c031c05b00c500e60118d8104b206946c580131b0e02040008c6100722e8c02d803b01a2018e76e8ef08073011c6c180231b0209646c583271b0a018401c83831b1100e60098d870102000c06c84df0072513a024c0632039011e0118d8104b206946c580131b0e02040008c61001a102c01e8ba3009201740048cad00d6305402380778026361c161800118c2011400682e30e221c5c38786b90692043c231818d242a343a035c36f181101260098d870102362c0118d81034a096401e8ba30092014e06c80e88093004c6c38081034a096401e8ba305860004630840b008a3bcc38a816f05c500f602d80d11dba0122011cd8b1b1a004c6c3800118c2000c0e3802307522ed46ba803d1b06011420582c300a62e8c02d80d100921a5434b86990e1e1c4c171836f182a020c5cd8d9108821eb40d081a304e5014e0718022808f0da4809403d9b1a071c001802307522ed46ba8383182a08d46bc825f1e62363a011cd8b0026361c0008c61001a000c6c4800501b2137c60a8023174600ec0218ef11b061a7401cc0530e76018c04a4023800a30546c58d8901b236340098d87000231840118d85029a360c1b5803906d64caa011c00301062e6c6c881c70026361c1d980c5176a097c6ba8d790be6079c1938d82800b000463081930009004e0008c610046305403583811b060dfc6c480131a1e03dc0018093000231846c5800d008e00f2035c023182a000c04b40138026)) (q (ReplayFast.packedGroup 6 0xac0168bf315da2b8c42b923280ab029402a8053003600b401a805917e62bb4571906724660b7c0fd908307ae019a02cc055006a006c2ce85a715b900e6016885f0072216200dc053005600b4327801b0f2a2c3c63c811d296e4224533405380b22454029844b0c66194c3ce8055012a00b49444053805a193c029801b00c602bc5768fa91e1d02be0318053005a13dc1a740638c9e006c02c802d15ba00e4759405380aa19943318131170a014a02cc06300b2015401a8107005a193c00d8bf31405018e2258055012a00d402c810700c502569aa8b8525cd018e319802d1e2901665dc80558c9e006c015802d00aa0474a5b82a7191a10640fd83770c42107c02c8f6928a20a8c9c4813503c2024c5fe914f1bbe072202ac64f003600b416c803913ed00ae0168055014a00ac01c88d88057018c04a8035014a0154331802d015e00ac2cb8f1527b218e2057c063012a00d40168bf305fa105c1fb821714e502560528055012a018c01689f517e6165c05c82b9015d02e645a859b08a6292a057c8f108a62b7a02ac063012a015417e841707ee0fd401080b908a602ba05cc7d1172d02be42c8b96812b018c016809503c60294057845315da2fcc2cf85a515d20ae452640af8a2623fc5f98f6d0b4a0ae445b409589ee198c016834e80c700b49b0809511a216645f98062812b018c9b0864f06c600d4a0688d480c70294465405595ba114c47740539592112c549402d80c600b40298055012a112c31980af251a0b7c05280950c66194c3ce87a30d22193c758894907ae0ba454a40af9526121c4a1405580a600b4031805508a618cc329879d0eda02e4057895d1da6222a05cc453090e02e44ae8ed311b902e631986530f3a1db4057d17b03f639640334055805a018c02a8493090e39645234055805a018c4a584851cb2249a029c02d00aa0254057894b129e12140298926815f02542498487148e014c56240959ee629f202ac02d00c6114c22580551222396424384931b9a52dc458405580aa22144ac94b71275015648884851cb2375ca5b887e80a707dca5d946107ee11e2016c09508a618cc01690792106421416f82fd00a64a3408e8e0680a71e54711402d812a18cc2258063170a19ac336802d1bce2af4329879d0eda014ca388aae80a71dfc01a8d23242e2b041a191111a7900b604a8063170a02bc029892d006a00b2029c44b0c66014c031866b0172030c424893f108e2a9c02a82071c11030e01a92171566212c4a0881700a902e62dc84fd0c663c3c8f787a3084649da029c0630cd619b45548a3f109a213c4a1803506d2485c55c8053156102be04a844b1dc227b204ac063170a19b404a80af15ee02e405e862f1e1e1e743bf80c5080e4a3406182df150e515c103834324ca2a0a062c95109222a12061c66b080e24e441e883b00a902f64aa8491151502e63368067147e379c0fd84f723c502be057806301720f4490b827f071902e60318035012a2e1401640af80c600d404a8b8505f200b2031c0af014a018a057c0951f61018e031821112de47bc57c81f91f6216e42d7896704fa15ac6bf40639f622c3c26b81f912de2be415a8e850c5e121c329886310c21e8c3cd80550ef638e42e280631afe15ac4b340a7892e258a004c25700110296756801a813f18a47c7409d89060d3a04dce171c25025e2d2876d091e0b84502409587e63adc07840558b2e3c3c31785af030210343d18c190f3247bc12584930d2201542fa408f96ca1a2a042c6330ca21e943b3879b1c7247dc960865d09361ee42df85bd231a138203cc56f0a02366a03bc2a904d100de6668316803b172401b400d803a0032038c633070d01be2418fec80d7142c66340638c6a14d2030c459190d017e3328dda80bb07d438f405b8402297a02bc1f11f69014e78787a30d2216c43cc921b00924b0c60c805280ab036c1ca846880a706cc1ca824b055500de2838569006d0136177910880970c0c5c58cee80273f1400940498b624b12023c4f714f101161b4825280871404872404185fa0102019cbb3006501062b38fd8806b00d4835403d8c420fdc150403b9f66149a01cc59d17e500d62b8903d09ce2f749d1860a8053124c2d4868a804b372c2e640158c6e126c1f484490cc218ac84f856d060e1ecc7498e3d034a03643a2839704b2531c2154013a10a0ef2008c3eb0519003e31887770a6d0026187853327ce1c8a003c4f5069d001600386f7000a0c5c003800100061084042808700f2020c0448c2f177e36946f88d190192093c004800f199e37fc0d480f91df9002609b8003000e1bdc0088001010e36941278bbf010630bc06480851a3202246f892b100be1964210800f00120d448e484370fa237ec6fe845b03d5003e95880b7016a001c37b8659001d00460448df1010630bc95880b7010e21cc9bc91c91532404441a836d1bed001e0018421000e14bc18f83db002202140438083011230bc5df8da51be237b468c80c9286e0e643908eed1d0644f466782951bc606aca7d4011800e13fc6148004800f001486880b5062d0016001800502fe49549228301000e34c405e81390171001e00292550a0a49140bf8003000e2e849c2828f0c0d001e00880070cb20084002924514564954311902f0006097400980b5016e21ec2f785b90f6d004e002924524aa) (ReplayFast.packedGroup 6 0x848388e770229017632b86530c623c3c0528083014a3c3c02e808519f62522042c6530c62195c7878e01156e12bc7ce405d8cae017422c821d010d01760528085001a3c3c02e8ac0810f0294042800d1e1e240c02ec5a300b9021632986310cae3c3c10e8e0080bb029400686530c22184c32b8f0f01720c7c3c985ab1b7601741a78e02810737ac001807380b22c24035400d814a003432b86530c6218cc7878073003601945734073814a003401a86530c621844787807301062cbc0428fc5010d02160c580a70c6200d459786110c26027455b408380ca0032039c073063e0034041945b0109020e1ee856b26b24bc41038035010502161ee856b25e20f7c83240838d1a0fec8494073814a003401a86530c62184430986571e1e2cbc59f89c70b3201cc0c580a71c023fc472c82df253212146514073814a194c3188f0f001a00d459786150c22189c2578a11010e25f41ad903e801b029432b800d0036194c31886330c5a3c3c4fb88d910be2b9c066856b0b921e9c3678304801b029400680730ca618c432b8f0f010a2c8422d8082810b0294001800c810723e443a82b6801b01cc32986311e1e003402c8b2e80d7016458e400d87e230842b5831f1c9a01ac057800d0276020c05b90f3099d020e2b583f1079e33ac66f933680e7195c32986310c5a3c3c0488deb026e000c2b5831f1c9a01ac91083f90c923c1c77580b317fe01cc91b9373067a0f4c7104079a81a2572026c0790109005603c8014807701e47a4401780f2005a013c0791de500062b384ff0a4e01342b384ff00024ebc0028ded0076030c90b852f004e2efc06283ab231e0bf416e92cd1cd237c4a1b87250d3a031c041885b10a630bc2268f32818f159c0008ded0a5e00ec06283ab009a485c8c792cd1be250dc3908e8309fe4ebc0138bbf00d6192c5fb80c72121031627f856700024ebc013833e809b00042b3804d205d000601d856709fe192c18c8555271a00049588b97205d000688485670a5e0c9c5df803b0aaa000406182151ad20bf46fd8e69063e13fc0628035154a1a9c11893791b4a3be489a8c2f0dd21a5479940c59cd209e458b403b8186159c27f864b23861b3c01d8c1d018900ee27f8567242e4ac482c803b21221c7422240c5a42e48e4884832709fe159c7348341066e42445fb810326de16240b888aa8187030c2b380c51bf5031e0798103020a4dbc6678d1918e206a40a18126809b159c27f806b242e192c9588fd9007601345fb8c310792476c02940c58ace13fc9d780050042009c6f6806b242e192c00d833d067e4ac4177830121222fdc61880f3020604145948ccf1a3205146f840c38ace001406184ff0042192c18c8555271a37ec00d92b1172d030e27f80210ace485c325855b23861b3c01380c31bf6006c1a092b120b20c04618844481870c8c6fd8fd9003502e613a8a32816b3d5c02c88bc815f083c2ae40a9868601ba053c0a5142102262bb85230671006600c90f329761f9c958886710720f545fc401985fa006408f81171d8231041fa808880330bf400c9190812b3d5c0ef87a104f234da044cb970a5502061fb841c80ff16745e9407d9852008203dc59725f901e603c807b00fe01f441085a3014a20ac13a8f0f0f3a1bf411e81fb03fa020203ec07d0fad0206010881280fb0294415807d00f202044098021006a07ec406848d0112167457a881a811301e4330862700f601fc92d40818b4e01e4052882b1e1e1e7437e808880fb01e403381fb0fea189c03e808100f601fc1e192690cc219943318b5116ae20ac403881b06ba111c5bd407980fa020403d87d7015e1f2405a87fd014a20ac3308095104201e406181df101a12340e681990dae1b4c36d87830e9e19bc053846b16ba2d6c5a9881b100e0d6423a8810812b02d43fe882501721f5c052882b010201fc11f86fb0efa160c40d87030f2e1bfc3b785a30cc207f4054851704ee08b424384f30b5602543fa40c3904a00d403c8ea31026205c044932523a502e6843881280f302d43fe88250b3a169c2d4881b102601e43fa40b5815e1f243eb882500fa020403d84910216066c36a86d30e7e1d3c87a90231002201c31f81df101a073422b932f104209e413a8d34815f38d441240a98c524792053c08100fe16742c2860d0cdd02568b98806811301ec03f822e810f019c0fd86130c5e4a644be85a50221018e05289f280b3018c05280591245018e787879d0eda169c31786611e2a018c02c8513008a243c951927d22d62eac48e40639f6208da02cc1fd0a2601642d381c9091a02947d8806700c61e743b6917b0a2e13cc9518a1d04d6285a031c0a51e1e287202cc5a7039212342438fb120a20164329862d16960aba02cc48d1f62169c3ce876d0a2e13cc95181831429011602281fb00b2169411d8059122e01140fd85a50916072202cc0a504ca16a41b492910c4e1e143ce80a51e1e289a02bc087011202d405b8c0480ab401c25692392229014e2c890010b2900e686c8bef0b25000e326831f00ae159c37b84ff242e393c00682ef060201ac00180051cfe2fdc978828b051e02a405993a1087e0f9475c8f06805b108415a849b014d00ae33083a28037014c015801b014a00e402a802d004204746ae81ff192500b6016805915ba167c57440598b32165c56f402d80a6))) (q (q (ReplayFast.packedGroup 6 0x242d3890f00d245aa040c00d0f3a1db40408083046e51c48b58de120c62472041c003092208da040c0a527ae0b5400640619fbe0184001407794d20102034c2df00d2420c0094061814a118c2418040809f02947598b391c0641ac052804f009b0a9c3a6804d295a0762027c0a519124dac3a6404d8df24e3c3a6820b26d500f622a84e280770af4009402f86b245cc2c98e4b02d500a6112801280473ba4278401d9402008c4508803014a280c179801d13f200840ff8201005227f400d859d281a27fc14482e7007e3782014c0a514063c3c3cf801d13f219843138501005e27440148912805f00744fc921717ca27ec97089fe803b479c3b681fd23a627ec31e8a0100b202945018f0f0f3e1db48bd89fd003a27fc3b6859f22f627f428386290c96189401783f30012004c03489d0805f1db48bd89fd0b3e146c16f80a514061984001809713a20f4474a80130906027a00ec065003a016450040239226200c09f86270c9e008c0018d1b014a280c1798661209a19543ce879b0f3e004c71c802f0052314c4e8859d009627f2017c13f0c9e008c68d80a5140641343ce88990cc24a244fc4023922600244e8800d0f3e189c0528a030cc200a200fc5a30c9e0d8c0ef800d0f4a1d9c363879d0e7a35247d88353005e000c01d89f9003e1664011403ba0de43d4491402f915a126c450402383660e541dc81570076373c2fe8d4b0ce609643858d58803f000c4ff89130b3e0182004d085005e3b4c7e280090c7a01da004c01f07a20f4c0528fc509923b4c0ef8013005e02d40118627001a00f43ce8d3f07c200242e2859f001500f6141908880471324011402f85ee52ec017867b20c100be90b8ed305ee3f1420b803d20c1007e842802f003e0bdc0268e890671013617b8384805f3b4c7908ce6803f3adc00f82f7070a0d5c7698ce71e423f143118591005e4222011c11b0129007e02682f7083a0fdc6738ed31f8a007c1148355002d007e310801f03e6024c0568022809b0bdc20b8ce7009e0bdc9e18ed31f8a18845c581f3009e024c7628023809a0294011402f859e00bc1a040638f3e0032026c67d010204f2019c5010065012e01088c320d10126817926927de16ac28081ed014a00d405f8fb10562012405893a10f3218e46178b6d1e2a37dc1ba89e080933f64305833126f100ce0298033044e3a3a009cead0026283a01fc5711785004e01f8013295600343ce80a514221984503804d2511004e50680a50026284431786610e11004e01f804d0026008410081ff0096485c17c80492786387454a404b807e004c01081ff040202942f392b10a02012c90b82f91f62017e5448f2d0d51004e01f80a51782004c547404d807e029402c8013122100fe43b803f014a2fcc508403f807e168c0a3403f807e01344ed40498be22c2c0528a1104ea50340248b06809b14040528a11006a2f940fc8f0f17e61e7c02685a91251013631386610052274a01fc5a714a900be1da8fae803300fc4ef8fc5140200bc94e80a51436248400c8a250c5228d433385a7293a001c02f87631456283c03a80cd115500fe017929d014a248400c8a250c5228d433381fd045a001c1e18a31145608841118c47145d00be01f8019144a277c2d28827013600bc00f83b71242029451a81fd045a0234518819705be01344028065145613d484783790eea0d0c3818e2d0b2901361db89df145e03c44d684f706f100fe05280128077092c06d803a805b113c026402786f60a4c5a440179d32392c8cb400f80de4aac543400b8cca503a004c02d056a05ec4aa40038002000c0434001800227a404189ef0b46000c4f587f913e200343ce87a30f361db437a86910e86029413a89f306f607f48b585f90c5e16dc2da85ab1c923c7410f84f30c3a13e427d820501aa00fc004820928f61bac37689e3002e009c25081250859000600089f1000601744f540018552000c00089ea8007020c4f780030b62018a001c0830a5e27bc00189ed098e1dfc3c8837a8007000c4f88641014a27cc041800f13d214bc4f7850100160dec3c78e3921860ac40484003814a000c3d1869101060dec4f7400f80c6020c4f7800f1d5a27c2048c2a9053d003e2d884f50b3e003c024821320a1021e31e89ea8107029474f89f10106021c280808513e63ec45f98be51ac9021e74f89f113e619840428fb113da16742064085806a020c74f89f0810727a42d38083194227aa041c083006a27a431e89f1014a27cc317927d00ca27b2041cea313e2020c02e89e8810701644f8405d86be0002020c00d0f3a189c3c28bf3136d0036052800380063c3c32986330cae0034465863115ce184430982a7017a00041a78ae2801b195c001801b0ca618c4787863315ce141c0068af10c5a01046788a1115c6167c0fe81c9090e2552001c6530c623c3c02e80032062020c43a8ff11dde41941f8862d0c2a189c08b8fc505da202c4be8cff138e284494c8ced167d020e02e8fc500ba000c8188f0f19f628446108495126e017400190311e1e020c67d8a11120e3fc416f83f10ca6185430886130c4e328c3bc8a6d068e094459a408390620172001cf0f014a020c042800300d5021604180a500ba195c787845b010a32e402c88f4810b000c041c0a500ba0fc432b86530c6218b478788751642016422d8b2f11f2) (ReplayFast.packedGroup 6 0x1d440058009001e0f4c008831d0036007c009903f004612541c480a90005007e1e9835900460e2200dd10307a60294153947f220a40fc76785cf009a3de47fd802e8023003c0528059007e289c005800f0022029401f80091f620da400b801b00760ac43a6805913f2287c407802c8037003c052803f00b2284a008c00f00120da4052800b00b200fc0088a1300b20024052803f11c600343d287670036230449f80750eca2f5c0438a80803700ec02c8009014a00fc4718fb106d200343d28767117a2fcc01e907b010e007a008c059155e25e447a806d00d5003e004800d0f3e029400b80590c9e004413c80b9001e2bfc2bb8b6b0071003e052800b001e015c280802118522ee2007c0110016029402b8009001a1e743a8879f0c4e3ec400d80130cca00e42808021014230a41a18bf10b8a003a01cc0590c4e2fc459c401b80123ec4008800d0f4a1d9c05280170016016405d82f50c462abc00d8b3900d630e42d182df0131004600580a500ae0024006879b1c721e7400b80590c4e198400880391f621e14020804b1655010633080170022189c006879d001200e47d887850016029402b801300aa1404020405580b22a9c753809112e1010600980091f6200343ce8751014a005c0058021014230a41a189fb0cee4aaa01cc0170012002c05280388023002c0528009002e004401cc03900821404010808303fe0be402f4041802609e431780a5002e0164327857701822a3c0208dbf054e168c7b188f08073002c13c83d1014a015c006879b1c72005c32780bb00960d640348e950c46143c2bb803907124ce40df40118cc2002c0528057001a1e6c71c879d002e016431380110176012c1ac862308ee125490d8b1912ea3f7ca4e4011a5c2004c004800b00b200442808b1900ba25d2008c0130016029402b800900b2004402a834301422c6402ec09115550156009800d0f3a1d44052805900aa279c58c806f004230a42e2405580b202440388aab00fa2a1a008d26d0016015400892e112d501569708944809f24b483c8dd680370294039401780ba006c00b800b0a0e192c02c80a514d200343ce862704ca1e1402c804f19e224b2027c0591bae01da00dc00b0ad60d9a00bc01b0016141c325862507ce00343ce875100ba016400480a5002e1724a2a806520320d0c7d8804e802f0024052800b0036141c3258625001a1e6c71c87a30d22017402c80610102005c2d5805500c645d200bc5070b22406441484030206005a031c49500c20f4402e80a500b2002c00d800d0f461a4402a93db15be127c00983591d2a0e2417d8f7b09dd018602e80a500b2006c006879b1c721e8c348800b0a0e01848b985ab00aa45d49ed8c8a80c300247d880a50016006c283864b0c4a0f9c006879d0ea2017402c801310520f8423383431ec9013e027801280ab0dec59c404f87c2119a00dc00b0406141c02e93a1002643fc030400b801600343ce80a50036189c0278009007e3ec44e5838f0f09013e005801b014a0084006879d0c4e0a1c4e5906d1f62276c3c2401b80360024052804f001600d495d801b0c4e0154006879d13961e1202ac0550f3a003202ac66b2576018c6298abd00aa2b02031c66b2576260c4c3805584ea02ac90b8d3c803702940318cd30016017431c802103fe25ec02792c9001a1e7401a8627010a006c53b805514e1021655080ed0f09006e052804f001600d405c802103f600343ce86fd1702018c669805d003607fc4bd92c90f461a4426a837b0bf214241df83bb2856090c051809880f3261c5788ac121ea240a031c04f014a4b240098937008101562d6896c809f002c01a86610c5e01540278a731e2a01e4499404f80aa002c01a864f009e485c17c86a907a234847828e8901120cea02ac00b0042002c01a806300aa07fc4bd8bb90219018e041800a80ab0fe43268e77095a3ddc1fc8b8e809f0084005c0a500b2013c00589791bbe2fcc02a80091bde4a4202ac0590012375a005c04f0016015400480670c9a2d2a02ac059014a015459a804f00160fc466086270026018c033926914da3414046834706ca30ac1428ee30835015602a804f17e600245334055809e002c1f88059090e004c03180552521018e004804e8017006c02780a50012019c682806300163a2a031c0590012299c03392690026375c1b28bf3166a30dc536400b809e002403388092866013c00480671a0a2024533800d0f3a002c64c90468017189c005404f9442021405280591982189c04a8097009e018c5f8404f814a01645108085012a025c0498cc117e601640279212812f02940428a21012601645478aff092225cca06818b12e902560498059155e2aa45f9940d151e062c55540939f62016466086271e260032042c0a51442024c00d80591982484c57f8059012a1244554940d010a2aaa04ac0591231024e7d8805900363304137406d88aa195c3d287670d8e1e7439e848d00b21d940e687e90216104c87a844302b20554207839500da06c41f682e509561d64388409188aa41343d287670f3a1d4439e8270810f12545ea801281070804010408187a20d5c66840698c3e191c05d403b801a1e6c71c87991d5246142d5803a80b30164040800900ce07ec03485a7001a1e743b686270a360b7c841800b8016004a034c627001a1e7c3ce876d0102)) (q (ReplayFast.packedGroup 4 0xdc00e4005803e00340e6803100120a9c002801c807b029400740238b52005c01185a70015008ea55802315ea168c00d403b80264164280859504ce3a3c29540258022009402340398c56120c728401586865154017401386b2004a004c4890029000600084930019000600b8009001a1244000400b8016289200cc00b003100ce00588aa8063002c7ab402f801628aa016c00b104d009e00587a0804b002c980402380164af2010c00b1325007e0058a1a8037002c51840178016277a008c00b145d003e0058a34801b2484005c011001e277400f82a7002e002c0088501001e019c0ff92b1185202940418e1d03f600343d186910f3a1cf437e801b004e01e200fc00b014a005c008800f00ce07fc958827901063874006879f0c4e277400d80b91bce023a00dc00b002e4ac4041800f00ce07fc70e8050802f005c00880a500b2003c006879d0c4e09945348784802f003c02c8a9a8023003c033801700160044140801f2562140483a85712102010c00d80330802012200fc059008a275a00dc03100b63412008c01707ba003c033800b041a00d4682800d0f3638e43ce80a500b2193c3138281050e1044132804f0f0a241c4198011004a4ea42c880530b56062c0eb87991d9a0c6c1588495062900460b5811903863fea007c00d0f3a) (q (ReplayFast.packedGroup 3 0x1ec3c880270bed001600280a50046000c007862b0cc2001c00580351f62007c3d987ab0eae1df417c929b005e18d400480110a0205a401d400980fe088c0104007814a001401181fd0042001c00880090446022c000801110e200941a1932c800f000c0028023004202940078661000200340098007005d004ea2a8343002605e401c400983fa001401180210446090437f86fb0ede1df48e98c9f055a00ba002c023000200f433080050016161c0018017001a0b840fe80a5000e0f8c00a8024800b000c01e8023002e00340468035003e003433080010c561ecc36c802d0ae200140ce8109021600cc00482a7108a) (ReplayFast.packedGroup 2 0x3ab4000801900410006002801b000600340038001000a008c31580a5001e19840108027005600bc283800903f607f480d800a801318ac3d5874f1c8a002411083eb02f20bfc23640098cde1c0c5c08e45002e08840144007814a004400780030c56001401185af0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31949 : (runProg 6 (evenMask 217) (s31949,get4 s31949 0) p31949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h32 h52 h64 h84 h90 h91 h94 h100 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s31949 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4435 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z910 90),(R (R Z5623 u32 32) u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u121 Z2128 121),(R Z6928 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2923,Z7775,Z2923,Z2923⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4741 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5755,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u62 Z2351 62),Z7166,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4901,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u100 Z1754 100),Z5825,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2538 121),Z7293,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3531⟩,⟨⟨Z638,(R Z5052 u78 78),Z638,Z638⟩,⟨Z1957,(R Z6746 u52 52),Z1957,Z1957⟩,⟨Z2741,(R Z7588 u28 28),Z2741,Z2741⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4459 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z5639 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2189,(R Z6980 u52 52),Z2189,Z2189⟩,⟨(R u121 Z2956 121),(R Z7835 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4829 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z5771,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2420,Z7199,Z2420,Z2420⟩,Z3373⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4989 u32 32) u78 78) u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1817,Z5846,Z1817,Z1817⟩,⟨Z2596,Z7398,Z2596,Z2596⟩,Z3647⟩,⟨⟨(R u7 Z707 7),(R Z5547 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1996 7),(R Z6804 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2786 62),(R Z7641 u52 52),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4560,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u22 Z1101 22) u30 30),Z5714,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R Z2238 u108 108),(R Z7043 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u71 Z331 71),Z4862,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1663 1),Z5787,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,(R Z7244 u108 108),Z2439,Z2439⟩,Z3427⟩,⟨⟨Z547,(R Z5016 u78 78),Z547,Z547⟩,⟨(R (R u100 Z1870 100) u108 108),Z5866,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2645,(R (R Z7451 u28 28) u52 52),Z2645,Z2645⟩,Z3713⟩,⟨⟨(R u71 Z746 71),(R Z5575 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z2052 u36 36),(R Z6847 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2848,(R Z7696 u28 28),Z2848,Z2848⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4621,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),Z5733,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2267 u36 36),(R Z7097 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z363 71),Z4882,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1729,Z5805,Z1729,Z1729⟩,⟨(R Z2475 u64 64),Z7267,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3471⟩,⟨⟨Z578,(R Z5034 u78 78),Z578,Z578⟩,⟨Z1920,(R Z6409 u28 28),Z1920,Z1920⟩,⟨Z2664,(R Z7520 u52 52),Z2664,Z2664⟩,Z3757⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5607 u32 32) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u100 Z2075 100),Z6894,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2868,(R (R Z7737 u28 28) u108 108),Z2868,Z2868⟩,(R Z4096 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4440 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z943 u27 27),(R (R Z5627 u32 32) u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2149,Z6939,Z2149,Z2149⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z7792 u52 52) u108 108),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4745 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5759,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u62 Z2360 62),Z7173,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R Z3263 u125 125)⟩,⟨⟨Z440,(R (R Z4972 u78 78) u93 93),Z440,Z440⟩,⟨Z1763,Z5830,Z1763,Z1763⟩,⟨(R u121 Z2547 121),(R Z7303 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3611⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5511 u32 32) u93 93) u96 96),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6760 u108 108),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2758,(R Z7592 u28 28),Z2758,Z2758⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4466 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5643 u32 32) u96 96),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2207,(R Z6994 u28 28),Z2207,Z2207⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7849 u52 52) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4834 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5775,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2426,(R Z7211 u108 108),Z2426,Z2426⟩,Z3384⟩,⟨⟨Z515,(R Z5004 u78 78),Z515,Z515⟩,⟨(R u100 Z1850 100),Z5852,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2610 u122 122),(R Z7409 u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3663⟩,⟨⟨(R u7 Z716 7),(R Z5553 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2012 71),(R Z6816 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u22 Z2792 22) 62),(R Z7671 u52 52),(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4567,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),Z5718,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2243,(R Z7051 u52 52),Z2243,Z2243⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z335 7),Z4866,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1675 1),Z5792,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2448,(R Z7250 u28 28),Z2448,Z2448⟩,Z3441⟩,⟨⟨Z553,(R Z5020 u78 78),Z553,Z553⟩,⟨Z1893,Z5871,Z1893,Z1893⟩,⟨Z2649,(R (R Z7484 u52 52) u108 108),Z2649,Z2649⟩,Z3727⟩,⟨⟨Z754,(R Z5582 u93 93),Z754,Z754⟩,⟨Z2058,(R Z6880 u108 108),Z2058,Z2058⟩,⟨Z2852,Z7717,Z2852,Z2852⟩,(R (R Z3999 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4652,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),Z5740,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2318,(R Z7126 u52 52),Z2318,Z2318⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z367 71),Z4886,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1738 u36 36),Z5811,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7279 u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3498⟩,⟨⟨Z586,(R Z5038 u78 78),Z586,Z586⟩,⟨Z1924,(R Z6517 u108 108),Z1924,Z1924⟩,⟨Z2697,(R (R Z7529 u28 28) u52 52),Z2697,Z2697⟩,Z3763⟩,⟨⟨(R u1 Z814 1),(R (R Z5611 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2086 57),Z6898,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2874,(R Z7742 u28 28),Z2874,Z2874⟩,(R (R (R Z4372 u32 32) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4446 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R (R Z5631 u32 32) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2161,(R Z6955 u108 108),Z2161,Z2161⟩,⟨(R u57 Z2938 57),(R Z7821 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z286,(R Z4818 u93 93),Z286,Z286⟩,⟨(R u91 Z1376 91),Z5763,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u62 Z2367 62),(R Z7186 u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3335⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4981 u32 32) u78 78) u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1789 u36 36),Z5835,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2556,Z7332,Z2556,Z2556⟩,Z3632⟩,⟨⟨Z657,(R (R (R Z5517 u32 32) u93 93) u96 96),Z657,Z657⟩,⟨(R u7 Z1981 7),Z6782,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7596 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4528,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1075 u93 93),(R (R Z5650 u32 32) u96 96),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2228,(R Z7007 u52 52),Z2228,Z2228⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z322 71),Z4851,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1553,Z5779,Z1553,Z1553⟩,⟨Z2430,Z7229,Z2430,Z2430⟩,Z3390⟩,⟨⟨(R u91 Z522 91),(R Z5008 u78 78),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u100 Z1857 100),Z5857,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2630,(R Z7421 u52 52),Z2630,Z2630⟩,Z3677⟩,⟨⟨(R u7 Z723 7),(R Z5560 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2019 71),(R Z6829 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2830,(R (R Z7683 u52 52) u108 108),Z2830,Z2830⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4576,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),Z5724,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2249,Z7061,Z2249,Z2249⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4870,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1695 65),Z5797,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2452,(R Z7256 u28 28),Z2452,Z2452⟩,Z3447⟩,⟨⟨Z561,(R Z5025 u78 78),Z561,Z561⟩,⟨Z1899,Z6039,Z1899,Z1899⟩,⟨Z2656,(R Z7497 u108 108),Z2656,Z2656⟩,Z3735⟩,⟨⟨Z780,(R (R Z5599 u32 32) u96 96),Z780,Z780⟩,⟨(R u100 Z2067 100),Z6886,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2856,(R Z7725 u52 52),Z2856,Z2856⟩,Z4036⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4682,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1182,Z5746,Z1182,Z1182⟩,⟨Z2334,(R (R Z7135 u28 28) u52 52),Z2334,Z2334⟩,Z3211⟩,⟨⟨Z386,Z4891,Z386,Z386⟩,⟨Z1743,Z5815,Z1743,Z1743⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7285 u52 52),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3505⟩,⟨⟨(R Z596 u108 108),(R Z5042 u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1937,Z6713,Z1937,Z1937⟩,⟨(R u100 Z2704 100),(R (R Z7562 u52 52) u108 108),(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3780⟩,⟨⟨(R u65 Z847 65),(R (R Z5615 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2112 121),Z6905,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2878,(R (R Z7757 u28 28) u52 52),Z2878,Z2878⟩,(R Z4420 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4454 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z982 20),(R (R Z5635 u32 32) u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z6969 u52 52),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z2942 57),(R (R Z7828 u52 52) u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4822 u93 93),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u91 Z1386 91),Z5767,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2404,Z7194,Z2404,Z2404⟩,Z3353⟩,⟨⟨(R u90 Z480 90),(R (R (R Z4985 u32 32) u78 78) u96 96),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u100 Z1794 100),Z5840,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2585,(R (R Z7360 u28 28) u52 52),Z2585,Z2585⟩,Z3641⟩,⟨⟨(R Z676 u30 30),(R Z5538 u93 93),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u7 Z1990 7),Z6794,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2777 62),(R Z7629 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4548,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1088 22),Z5710,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2234,(R Z7029 u52 52),Z2234,Z2234⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z327 71),Z4857,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1597 91),Z5783,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2434,Z7237,Z2434,Z2434⟩,Z3417⟩,⟨⟨(R u91 Z535 91),(R Z5012 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5861,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2640,(R Z7442 u52 52),Z2640,Z2640⟩,Z3692⟩,⟨⟨(R u71 Z739 71),(R Z5566 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2030,(R Z6842 u28 28),Z2030,Z2030⟩,⟨Z2836,(R Z7691 u28 28),Z2836,Z2836⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4608,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),Z5728,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2258,(R Z7072 u28 28),Z2258,Z2258⟩,(R (R (R Z3118 u108 108) u122 122) u128 128)⟩,⟨⟨(R u7 Z343 7),Z4875,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1703 65),Z5801,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,(R Z7261 u108 108),Z2459,Z2459⟩,Z3456⟩,⟨⟨(R Z572 u28 28),(R Z5030 u78 78),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1905,(R Z6095 u52 52),Z1905,Z1905⟩,⟨Z2660,(R Z7510 u52 52),Z2660,Z2660⟩,Z3750⟩,⟨⟨Z802,(R (R Z5603 u32 32) u96 96),Z802,Z802⟩,⟨Z2071,Z6890,Z2071,Z2071⟩,⟨Z2860,(R Z7732 u52 52),Z2860,Z2860⟩,(R (R (R Z4072 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨Z194,Z4712,Z194,Z194⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z5750,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7157,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z398 1),Z4897,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u100 Z1750 100),Z5819,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2515 57),(R Z7289 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3522⟩,⟨⟨Z609,(R Z5046 u78 78),Z609,Z609⟩,⟨Z1949,(R Z6727 u108 108),Z1949,Z1949⟩,⟨Z2719,(R Z7578 u28 28),Z2719,Z2719⟩,Z3787⟩,⟨⟨(R Z859 u89 89),(R (R Z5619 u32 32) u96 96),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u121 Z2121 121),Z6920,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7762 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R (R Z4429 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4436 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5624 u32 32) u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2131,(R Z6930 u52 52),Z2131,Z2131⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z7780 u52 52),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4742 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5756,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u62 Z2354 62),(R (R Z7168 u52 52) u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z428 65),Z4902,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1755,Z5826,Z1755,Z1755⟩,⟨(R u121 Z2541 121),(R Z7297 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3534⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5053 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1963,Z6750,Z1963,Z1963⟩,⟨Z2743,(R Z7589 u28 28),Z2743,Z2743⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4462 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1032 22),(R (R Z5640 u32 32) u96 96),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2194,(R Z6988 u108 108),Z2194,Z2194⟩,⟨(R u121 Z2961 121),(R (R Z7838 u52 52) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4830 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z5772,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2422,Z7201,Z2422,Z2422⟩,Z3375⟩,⟨⟨Z493,(R (R (R Z4990 u32 32) u78 78) u96 96),Z493,Z493⟩,⟨(R u100 Z1845 100),Z5848,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2602,Z7400,Z2602,Z2602⟩,Z3649⟩,⟨⟨(R u7 Z710 7),(R Z5549 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1997 7),(R Z6808 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u22 Z2787 22) 62),(R Z7647 u28 28),(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4563,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u22 Z1102 22) u30 30),Z5715,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R Z2239 u108 108),Z7047,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z332 71),Z4863,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1666 1),Z5789,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2441,Z7245,Z2441,Z2441⟩,Z3428⟩,⟨⟨Z548,(R Z5017 u78 78),Z548,Z548⟩,⟨Z1871,Z5868,Z1871,Z1871⟩,⟨Z2646,(R Z7457 u108 108),Z2646,Z2646⟩,Z3716⟩,⟨⟨(R u71 Z748 71),(R Z5576 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z2053 u36 36),(R Z6867 u52 52),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2849,(R Z7703 u52 52),Z2849,Z2849⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4623,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),Z5734,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,(R Z7105 u52 52),Z2295,Z2295⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z364 71),Z4883,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1734 u36 36),Z5806,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2477 u64 64),(R Z7274 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3472⟩,⟨⟨Z580,(R Z5035 u78 78),Z580,Z580⟩,⟨Z1921,(R Z6411 u28 28),Z1921,Z1921⟩,⟨Z2665,(R Z7524 u28 28),Z2665,Z2665⟩,Z3759⟩,⟨⟨(R Z809 u96 96),(R (R Z5608 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2076,Z6895,Z2076,Z2076⟩,⟨Z2869,(R (R Z7739 u28 28) u52 52),Z2869,Z2869⟩,(R Z4104 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4442 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z954 91),(R (R Z5628 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2151,(R Z6942 u108 108),Z2151,Z2151⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z7793 u108 108),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z247,(R Z4747 u78 78),Z247,Z247⟩,⟨(R u91 Z1372 91),Z5760,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2362 62),Z7179,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3319⟩,⟨⟨Z453,(R (R Z4975 u78 78) u93 93),Z453,Z453⟩,⟨Z1765,Z5832,Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z7308,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3612⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5512 u32 32) u93 93) u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6762 u52 52),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2761,(R (R Z7593 u28 28) u108 108),Z2761,Z2761⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4467 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u86 86),(R (R Z5645 u32 32) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2212,(R Z6995 u28 28),Z2212,Z2212⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7850 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4836 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1430 91),Z5776,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,(R Z7213 u52 52),Z2427,Z2427⟩,Z3385⟩,⟨⟨(R Z517 u27 27),(R Z5005 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u100 Z1851 100),Z5854,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7412,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3665⟩,⟨⟨(R u7 Z719 7),(R Z5555 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u71 Z2013 71),Z6818,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2825,Z7672,Z2825,Z2825⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4569,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),Z5719,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2245,Z7052,Z2245,Z2245⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u7 Z336 7),Z4867,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1689 65),Z5793,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2449,(R Z7252 u28 28),Z2449,Z2449⟩,Z3443⟩,⟨⟨Z555,(R Z5021 u78 78),Z555,Z555⟩,⟨Z1894,Z5872,Z1894,Z1894⟩,⟨Z2651,(R Z7485 u108 108),Z2651,Z2651⟩,Z3729⟩,⟨⟨Z758,(R Z5583 u93 93),Z758,Z758⟩,⟨Z2059,(R Z6883 u52 52),Z2059,Z2059⟩,⟨Z2853,(R Z7719 u108 108),Z2853,Z2853⟩,Z4008⟩⟩,⟨⟨⟨Z141,Z4660,Z141,Z141⟩,⟨(R u71 Z1174 71),Z5741,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2319,(R Z7128 u28 28),Z2319,Z2319⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z368 71),Z4887,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u100 Z1739 100),Z5812,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7281 u52 52),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3500⟩,⟨⟨Z589,(R Z5039 u78 78),Z589,Z589⟩,⟨Z1925,(R Z6527 u52 52),Z1925,Z1925⟩,⟨(R u100 Z2698 100),(R Z7530 u28 28),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3775⟩,⟨⟨(R u1 Z823 1),(R (R Z5612 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2089 57),(R Z6899 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2875,(R Z7743 u28 28),Z2875,Z2875⟩,(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4447 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z971 20),(R (R Z5632 u32 32) u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2162,(R Z6957 u52 52),Z2162,Z2162⟩,⟨(R u57 Z2939 57),Z7822,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4819 u93 93),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u91 Z1377 91),Z5764,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u62 Z2368 62),Z7191,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3337⟩,⟨⟨(R u90 Z469 90),(R (R (R Z4982 u32 32) u78 78) u96 96),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1790 u36 36),Z5836,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2560,(R Z7349 u108 108),Z2560,Z2560⟩,Z3633⟩,⟨⟨Z663,(R (R (R Z5519 u32 32) u93 93) u96 96),Z663,Z663⟩,⟨(R u7 Z1984 7),(R Z6783 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7619 u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4532,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u22 Z1077 22),(R (R Z5651 u32 32) u96 96),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2230,Z7017,Z2230,Z2230⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z324 71),Z4852,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5780,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2431,Z7233,Z2431,Z2431⟩,Z3412⟩,⟨⟨Z523,(R Z5009 u78 78),Z523,Z523⟩,⟨(R u100 Z1860 100),Z5858,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2632,(R Z7430 u108 108),Z2632,Z2632⟩,Z3689⟩,⟨⟨(R u7 Z725 7),(R Z5561 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2021 71),(R Z6835 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2832,(R Z7684 u108 108),Z2832,Z2832⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4584,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),Z5725,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2252,(R Z7064 u108 108),Z2252,Z2252⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4872,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1698 65),Z5798,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2453,Z7257,Z2453,Z2453⟩,Z3451⟩,⟨⟨Z564,(R Z5027 u78 78),Z564,Z564⟩,⟨Z1900,Z6041,Z1900,Z1900⟩,⟨Z2657,(R Z7499 u52 52),Z2657,Z2657⟩,Z3737⟩,⟨⟨(R Z782 u32 32),(R (R Z5600 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z2068 100),Z6887,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2857,(R Z7727 u108 108),Z2857,Z2857⟩,Z4044⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4696,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u22 (R u20 Z1183 20) 22),Z5747,(R u22 (R u20 Z1183 20) 22),(R u22 (R u20 Z1183 20) 22)⟩,⟨Z2336,(R Z7143 u52 52),Z2336,Z2336⟩,Z3231⟩,⟨⟨Z387,Z4892,Z387,Z387⟩,⟨Z1744,Z5816,Z1744,Z1744⟩,⟨Z2507,Z7286,Z2507,Z2507⟩,Z3510⟩,⟨⟨(R Z597 u108 108),(R Z5043 u78 78),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1939,Z6717,Z1939,Z1939⟩,⟨(R u100 Z2706 100),(R Z7566 u52 52),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3782⟩,⟨⟨(R u65 Z849 65),(R (R Z5616 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2115 121),Z6906,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2888,(R (R Z7759 u28 28) u108 108),Z2888,Z2888⟩,(R (R Z4426 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4455 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5636 u32 32) u96 96),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6975,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z2943 57),(R Z7829 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4824 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 Z1387 91),Z5768,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2407,Z7195,Z2407,Z2407⟩,Z3355⟩,⟨⟨Z481,(R (R (R Z4986 u32 32) u78 78) u96 96),Z481,Z481⟩,⟨(R u100 Z1796 100),Z5841,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2586 u52 52),Z7367,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3642⟩,⟨⟨(R Z677 u30 30),(R Z5540 u93 93),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u7 Z1992 7),Z6795,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2780 62),(R Z7632 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4553,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u22 Z1098 22) u30 30),Z5711,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2235,(R (R Z7032 u52 52) u108 108),Z2235,Z2235⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z328 71),Z4858,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1598 91),Z5784,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2435,(R Z7238 u28 28),Z2435,Z2435⟩,Z3422⟩,⟨⟨(R u91 Z538 91),(R Z5013 u78 78),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u100 Z1867 100),Z5863,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2642,(R Z7448 u28 28),Z2642,Z2642⟩,Z3696⟩,⟨⟨(R u71 Z740 71),(R Z5570 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z2033,(R Z6843 u28 28),Z2033,Z2033⟩,⟨Z2838,(R Z7692 u28 28),Z2838,Z2838⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4616,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),Z5729,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2261,(R Z7078 u108 108),Z2261,Z2261⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨(R u7 Z344 7),Z4876,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1704 65),Z5802,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,Z7262,Z2461,Z2461⟩,Z3458⟩,⟨⟨Z573,(R Z5031 u78 78),Z573,Z573⟩,⟨Z1911,Z6233,Z1911,Z1911⟩,⟨Z2661,(R Z7512 u28 28),Z2661,Z2661⟩,Z3753⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5604 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z2072,(R Z6891 u28 28),Z2072,Z2072⟩,⟨Z2862,(R Z7733 u28 28),Z2862,Z2862⟩,(R Z4080 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4716,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1231 u84 84) u86 86),Z5751,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7158,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3254⟩,⟨⟨(R u65 Z415 65),Z4898,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u100 Z1751 100),Z5820,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2516 57),(R Z7290 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3527⟩,⟨⟨Z620,(R Z5049 u78 78),Z620,Z620⟩,⟨Z1950,(R Z6729 u52 52),Z1950,Z1950⟩,⟨Z2722,Z7581,Z2722,Z2722⟩,Z3789⟩,⟨⟨Z864,(R (R Z5620 u32 32) u96 96),Z864,Z864⟩,⟨(R u121 Z2123 121),Z6921,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2910,(R (R (R Z7764 u28 28) u52 52) u108 108),Z2910,Z2910⟩,(R (R Z4430 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4438 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R Z5625 u32 32) u96 96),Z917,Z917⟩,⟨Z2136,Z6932,Z2136,Z2136⟩,⟨(R (R Z2926 u118 118) u128 128),Z7781,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4743 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u90 Z1328 90),Z5757,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u62 Z2356 62),(R Z7169 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4966 u32 32) u78 78) u93 93) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1756,Z5827,Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z7298,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3589⟩,⟨⟨(R Z647 u78 78),(R Z5054 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6751,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2744,(R Z7590 u28 28),Z2744,Z2744⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4463 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1049,(R (R Z5641 u32 32) u96 96),Z1049,Z1049⟩,⟨Z2196,(R Z6990 u52 52),Z2196,Z2196⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z7844 u52 52) u108 108),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4831 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5773,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2423,Z7203,Z2423,Z2423⟩,Z3380⟩,⟨⟨Z506,(R Z5002 u78 78),Z506,Z506⟩,⟨(R u100 Z1847 100),Z5850,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7401 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3651⟩,⟨⟨(R u7 Z713 7),(R Z5550 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2007 71),Z6811,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2789 62),(R (R Z7650 u28 28) u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,Z5716,Z1129,Z1129⟩,⟨(R Z2240 u108 108),Z7048,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u71 Z333 71),Z4864,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u1 Z1672 1),Z5790,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2444,(R Z7246 u52 52),Z2444,Z2444⟩,Z3430⟩,⟨⟨Z550,(R Z5018 u78 78),Z550,Z550⟩,⟨Z1873,Z5869,Z1873,Z1873⟩,⟨Z2647,(R Z7472 u52 52),Z2647,Z2647⟩,Z3722⟩,⟨⟨(R u71 Z749 71),(R Z5577 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z2055 u36 36),(R Z6870 u108 108),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2850,Z7711,Z2850,Z2850⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4624,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),Z5736,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,(R Z7114 u108 108),Z2310,Z2310⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z365 71),Z4884,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1735 u36 36),Z5809,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2480 u64 64),(R Z7276 u52 52),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3473⟩,⟨⟨Z583,(R Z5036 u78 78),Z583,Z583⟩,⟨Z1922,(R Z6495 u28 28),Z1922,Z1922⟩,⟨Z2693,(R Z7526 u28 28),Z2693,Z2693⟩,Z3760⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5609 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2080,Z6896,Z2080,Z2080⟩,⟨Z2872,(R Z7740 u28 28),Z2872,Z2872⟩,(R Z4108 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4443 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z958 91),(R (R Z5629 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2157,Z6953,Z2157,Z2157⟩,⟨(R u57 Z2935 57),Z7802,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4748 u78 78),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u91 Z1373 91),Z5761,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2364 62),Z7183,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3326⟩,⟨⟨(R Z461 u26 26),(R (R Z4977 u78 78) u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1787 u36 36),Z5833,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2550 121),Z7309,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3613⟩,⟨⟨Z653,(R (R (R Z5513 u32 32) u93 93) u96 96),Z653,Z653⟩,⟨(R (R Z1976 u110 110) u118 118),Z6779,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2764,(R Z7594 u28 28),Z2764,Z2764⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4516,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5647 u32 32) u96 96),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2215,(R Z6996 u28 28),Z2215,Z2215⟩,⟨Z3018,(R (R Z7851 u52 52) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4837 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1461,Z5777,Z1461,Z1461⟩,⟨Z2428,(R Z7217 u28 28),Z2428,Z2428⟩,Z3386⟩,⟨⟨(R Z518 u27 27),(R Z5006 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u100 Z1854 100),Z5855,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7413 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3670⟩,⟨⟨(R u7 Z720 7),(R Z5557 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2016 71),(R Z6819 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2826,(R Z7676 u52 52),Z2826,Z2826⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4573,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),Z5721,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2246,Z7054,Z2246,Z2246⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R u7 Z337 7),Z4868,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1692 65),Z5794,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2450,(R (R Z7253 u28 28) u108 108),Z2450,Z2450⟩,Z3445⟩,⟨⟨Z557,(R Z5022 u78 78),Z557,Z557⟩,⟨Z1897,Z6029,Z1897,Z1897⟩,⟨Z2652,(R Z7491 u28 28),Z2652,Z2652⟩,Z3732⟩,⟨⟨Z771,(R Z5584 u93 93),Z771,Z771⟩,⟨(R u100 Z2061 100),Z6884,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2854,(R Z7721 u52 52),Z2854,Z2854⟩,Z4020⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4668,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u71 Z1175 71),Z5742,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2320,(R Z7132 u28 28),Z2320,Z2320⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z369 71),Z4888,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u100 Z1740 100),Z5813,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7283 u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3501⟩,⟨⟨(R Z594 u108 108),(R Z5040 u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1928,(R (R Z6563 u28 28) u52 52),Z1928,Z1928⟩,⟨(R u100 Z2700 100),(R Z7555 u52 52),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3776⟩,⟨⟨(R u65 Z840 65),(R (R Z5613 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2091 57),Z6900,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2876,(R (R Z7752 u28 28) u52 52),Z2876,Z2876⟩,(R Z4408 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4450 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z973 20),(R (R Z5633 u32 32) u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2171,(R Z6961 u28 28),Z2171,Z2171⟩,⟨(R u57 Z2940 57),(R Z7825 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4820 u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 Z1384 91),Z5765,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,(R Z7192 u28 28),Z2401,Z2401⟩,Z3351⟩,⟨⟨Z470,(R (R (R Z4983 u32 32) u78 78) u96 96),Z470,Z470⟩,⟨Z1791,Z5837,Z1791,Z1791⟩,⟨(R Z2581 u52 52),(R Z7351 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3635⟩,⟨⟨Z670,(R (R (R Z5520 u32 32) u93 93) u96 96),Z670,Z670⟩,⟨(R u7 Z1986 7),(R Z6789 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7627 u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4536,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1079 22),(R (R Z5652 u32 32) u96 96),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2232,(R Z7020 u52 52),Z2232,Z2232⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z325 71),Z4853,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1578 u27 27) u32 32),Z5781,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2432,(R Z7234 u108 108),Z2432,Z2432⟩,Z3413⟩,⟨⟨(R u91 Z525 91),(R Z5010 u78 78),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u100 Z1863 100),Z5859,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2634 u52 52),(R Z7440 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3690⟩,⟨⟨(R u71 Z733 71),(R Z5564 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2022 71),(R Z6837 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2833,(R Z7688 u28 28),Z2833,Z2833⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4595,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),Z5726,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,(R Z7066 u52 52),Z2254,Z2254⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4873,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1700 65),Z5799,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z7259,Z2454,Z2454⟩,Z3454⟩,⟨⟨(R Z569 u28 28),(R Z5028 u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1902,Z6043,Z1902,Z1902⟩,⟨Z2658,Z7507,Z2658,Z2658⟩,Z3738⟩,⟨⟨(R Z783 u32 32),(R (R Z5601 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z2069 100),Z6888,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2858,(R (R Z7728 u52 52) u108 108),Z2858,Z2858⟩,(R (R (R Z4070 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4708,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u22 (R u20 Z1195 20) 22),Z5748,(R u22 (R u20 Z1195 20) 22),(R u22 (R u20 Z1195 20) 22)⟩,⟨Z2339,Z7144,Z2339,Z2339⟩,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z389 1),Z4893,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1746,Z5817,Z1746,Z1746⟩,⟨(R u57 Z2509 57),(R Z7287 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3512⟩,⟨⟨(R Z598 u108 108),(R Z5044 u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1940,Z6719,Z1940,Z1940⟩,⟨(R u100 Z2709 100),(R Z7568 u28 28),(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3783⟩,⟨⟨(R u65 Z853 65),(R (R Z5617 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2117 121),(R Z6915 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7760 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R (R Z4427 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4456 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z5637 u32 32) u96 96),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6976,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2945 57),(R Z7830 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4827 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5769,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2408,Z7197,Z2408,Z2408⟩,Z3359⟩,⟨⟨(R u90 Z482 90),(R (R (R Z4987 u32 32) u78 78) u96 96),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u100 Z1797 100),Z5842,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2589,(R Z7381 u52 52),Z2589,Z2589⟩,Z3644⟩,⟨⟨(R Z678 u30 30),(R Z5541 u93 93),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u7 Z1993 7),(R Z6796 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u22 Z2781 22) 62),(R Z7633 u28 28),(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4555,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1099 22),Z5712,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z2236 u108 108),Z7038,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z329 71),Z4859,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1603 u93 93) u96 96),Z5785,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2437,Z7239,Z2437,Z2437⟩,Z3424⟩,⟨⟨Z541,(R Z5014 u78 78),Z541,Z541⟩,⟨(R (R u100 Z1868 100) u108 108),Z5864,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2643,(R (R Z7449 u28 28) u108 108),Z2643,Z2643⟩,Z3708⟩,⟨⟨(R u71 Z742 71),(R Z5573 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2044,(R (R Z6844 u28 28) u108 108),Z2044,Z2044⟩,⟨Z2842,(R (R Z7693 u28 28) u108 108),Z2842,Z2842⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4619,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),Z5730,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2264 u36 36),(R Z7080 u52 52),(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R u71 Z361 71),Z4879,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1706,Z5803,Z1706,Z1706⟩,⟨Z2463,(R Z7263 u52 52),Z2463,Z2463⟩,Z3469⟩,⟨⟨Z574,(R Z5032 u78 78),Z574,Z574⟩,⟨Z1914,Z6325,Z1914,Z1914⟩,⟨Z2662,Z7517,Z2662,Z2662⟩,Z3754⟩,⟨⟨(R Z806 u78 78),(R (R Z5605 u32 32) u96 96),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u100 Z2073 100),Z6892,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2865,(R Z7734 u28 28),Z2865,Z2865⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5753,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7159 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3255⟩,⟨⟨(R u65 Z418 65),Z4899,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u100 Z1752 100),Z5821,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2518 57),Z7291,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3528⟩,⟨⟨Z621,(R Z5050 u78 78),Z621,Z621⟩,⟨Z1951,(R Z6738 u28 28),Z1951,Z1951⟩,⟨Z2735,(R Z7584 u108 108),Z2735,Z2735⟩,Z3801⟩,⟨⟨(R u22 (R u20 Z877 20) 22),(R (R Z5621 u32 32) u96 96),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R u121 Z2125 121),(R Z6922 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2911,(R (R Z7766 u28 28) u52 52),Z2911,Z2911⟩,(R (R Z4431 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4439 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z924 20),(R (R Z5626 u32 32) u96 96),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2147,(R Z6936 u28 28),Z2147,Z2147⟩,⟨(R Z2927 u118 118),(R Z7785 u52 52),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4744 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5758,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u62 Z2358 62),(R Z7170 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z436 u89 89),(R (R Z4971 u78 78) u93 93),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1757,Z5828,Z1757,Z1757⟩,⟨(R u121 Z2544 121),Z7300,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3610⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5055 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1973 u118 118),(R Z6754 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2757,(R Z7591 u28 28),Z2757,Z2757⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4464 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1062,(R (R Z5642 u32 32) u96 96),Z1062,Z1062⟩,⟨Z2198,(R Z6993 u28 28),Z2198,Z2198⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7845 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4832 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 (R u90 Z1423 90) 91),Z5774,(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨Z2425,Z7204,Z2425,Z2425⟩,Z3382⟩,⟨⟨(R Z514 u27 27),(R Z5003 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u100 Z1848 100),Z5851,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7408,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3661⟩,⟨⟨(R u7 Z714 7),(R Z5552 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2010 71),(R Z6814 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u22 Z2790 22) 62),Z7666,(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4565,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),Z5717,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2241,(R Z7049 u108 108),Z2241,Z2241⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨Z334,Z4865,Z334,Z334⟩,⟨(R u1 Z1674 1),Z5791,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2446,(R Z7249 u28 28),Z2446,Z2446⟩,Z3437⟩,⟨⟨Z551,(R Z5019 u78 78),Z551,Z551⟩,⟨Z1879,Z5870,Z1879,Z1879⟩,⟨Z2648,(R Z7475 u108 108),Z2648,Z2648⟩,Z3725⟩,⟨⟨(R u71 Z751 71),(R Z5580 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z2057 100),(R Z6878 u108 108),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2851,(R Z7716 u52 52),Z2851,Z2851⟩,(R (R Z3998 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4644,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),Z5739,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2316,(R Z7124 u108 108),Z2316,Z2316⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z366 71),Z4885,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1736 u36 36),Z5810,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2489,Z7277,Z2489,Z2489⟩,Z3475⟩,⟨⟨Z584,(R Z5037 u78 78),Z584,Z584⟩,⟨Z1923,Z6513,Z1923,Z1923⟩,⟨(R u100 Z2695 100),(R (R Z7527 u28 28) u108 108),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3762⟩,⟨⟨Z811,(R (R Z5610 u32 32) u96 96),Z811,Z811⟩,⟨Z2083,(R Z6897 u108 108),Z2083,Z2083⟩,⟨Z2873,(R Z7741 u28 28),Z2873,Z2873⟩,(R Z4116 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4445 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z961 91),(R (R Z5630 u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2159,Z6954,Z2159,Z2159⟩,⟨(R u57 Z2936 57),Z7811,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z269,(R Z4749 u78 78),Z269,Z269⟩,⟨(R u91 Z1375 91),Z5762,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2365 62),Z7185,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3328⟩,⟨⟨Z462,(R (R (R Z4980 u32 32) u78 78) u96 96),Z462,Z462⟩,⟨(R Z1788 u36 36),Z5834,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2551 121),(R Z7322 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3620⟩,⟨⟨Z654,(R (R (R Z5515 u32 32) u93 93) u96 96),Z654,Z654⟩,⟨Z1977,Z6780,Z1977,Z1977⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7595 u28 28) u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5648 u32 32) u96 96),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2226,(R (R Z6999 u28 28) u52 52),Z2226,Z2226⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z321 71),Z4850,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1469 u30 30),Z5778,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2429,Z7227,Z2429,Z2429⟩,Z3388⟩,⟨⟨(R Z519 u27 27),(R Z5007 u78 78),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u100 Z1856 100),Z5856,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2613,Z7418,Z2613,Z2613⟩,Z3675⟩,⟨⟨(R u7 Z722 7),(R Z5559 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z2018 71),(R Z6825 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2827,(R Z7680 u52 52),Z2827,Z2827⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),Z5722,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,(R Z7058 u28 28),Z2248,Z2248⟩,Z3071⟩,⟨⟨(R u7 Z338 7),Z4869,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1694 65),Z5796,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2451,(R (R Z7255 u28 28) u52 52),Z2451,Z2451⟩,Z3446⟩,⟨⟨Z559,(R Z5023 u78 78),Z559,Z559⟩,⟨Z1898,Z6031,Z1898,Z1898⟩,⟨Z2655,Z7494,Z2655,Z2655⟩,Z3733⟩,⟨⟨(R Z779 u32 32),(R (R Z5598 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z2062 100),Z6885,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2855,(R Z7723 u108 108),Z2855,Z2855⟩,Z4028⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4678,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1177,Z5745,Z1177,Z1177⟩,⟨Z2332,(R (R Z7133 u28 28) u108 108),Z2332,Z2332⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4890,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u100 Z1741 100),Z5814,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7284,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3503⟩,⟨⟨(R Z595 u108 108),(R Z5041 u78 78),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1931,(R (R Z6695 u52 52) u108 108),Z1931,Z1931⟩,⟨Z2703,(R Z7559 u52 52),Z2703,Z2703⟩,Z3778⟩,⟨⟨(R u65 Z843 65),(R (R Z5614 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2095 57),Z6903,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2877,(R Z7754 u28 28),Z2877,Z2877⟩,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4451 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z976 20),(R (R Z5634 u32 32) u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z6967 u108 108),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z2941 57),Z7826,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4821 u93 93),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u91 Z1385 91),Z5766,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2402,Z7193,Z2402,Z2402⟩,Z3352⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4984 u32 32) u78 78) u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u100 Z1793 100),Z5839,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2582 u52 52),(R Z7357 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3637⟩,⟨⟨(R Z675 u30 30),(R Z5534 u93 93),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u7 Z1987 7),(R Z6791 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2774 62),(R (R Z7628 u52 52) u108 108),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3832⟩⟩,⟨⟨⟨Z35,Z4540,Z35,Z35⟩,⟨(R u22 Z1082 22),Z5709,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2233,(R Z7023 u108 108),Z2233,Z2233⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z326 71),Z4855,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1579 u27 27),Z5782,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2433,(R Z7236 u52 52),Z2433,Z2433⟩,Z3415⟩,⟨⟨(R u91 Z529 91),(R Z5011 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R u100 Z1865 100) u108 108),Z5860,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R Z2635 u52 52),Z7441,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3691⟩,⟨⟨(R u71 Z736 71),(R Z5565 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2023 71),(R Z6841 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2834,(R Z7690 u28 28),Z2834,Z2834⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4596,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),Z5727,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2255,Z7068,Z2255,Z2255⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4874,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1701 65),Z5800,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2455,Z7260,Z2455,Z2455⟩,Z3455⟩,⟨⟨(R Z571 u28 28),(R Z5029 u78 78),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1903,Z6079,Z1903,Z1903⟩,⟨Z2659,(R Z7508 u108 108),Z2659,Z2659⟩,Z3739⟩,⟨⟨Z791,(R (R Z5602 u32 32) u96 96),Z791,Z791⟩,⟨Z2070,Z6889,Z2070,Z2070⟩,⟨Z2859,(R Z7729 u108 108),Z2859,Z2859⟩,(R (R (R Z4071 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4710,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z5749,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7156 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z392 1),Z4896,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u100 Z1749 100),Z5818,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2512 57),(R (R Z7288 u52 52) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3519⟩,⟨⟨Z599,(R Z5045 u78 78),Z599,Z599⟩,⟨Z1945,Z6720,Z1945,Z1945⟩,⟨(R Z2714 u84 84),(R Z7574 u108 108),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3784⟩,⟨⟨(R u65 Z856 65),(R (R Z5618 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2119 121),Z6918,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z7761 u28 28) u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R (R Z4428 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4458 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5638 u32 32) u96 96),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z6978 u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z2955 121),(R Z7832 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4828 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z5770,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2413,(R Z7198 u108 108),Z2413,Z2413⟩,Z3372⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4988 u32 32) u78 78) u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u100 Z1799 100),Z5845,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2590,(R (R Z7393 u52 52) u108 108),Z2590,Z2590⟩,Z3645⟩,⟨⟨Z705,(R Z5543 u93 93),Z705,Z705⟩,⟨(R u7 Z1995 7),(R Z6802 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2783 62),(R Z7639 u108 108),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4556,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u22 Z1100 22) u30 30),Z5713,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R Z2237 u108 108),Z7041,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z330 71),Z4861,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1659,Z5786,Z1659,Z1659⟩,⟨Z2438,Z7243,Z2438,Z2438⟩,Z3425⟩,⟨⟨Z546,(R Z5015 u78 78),Z546,Z546⟩,⟨(R (R u100 Z1869 100) u108 108),Z5865,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2644,(R Z7450 u28 28),Z2644,Z2644⟩,Z3710⟩,⟨⟨(R u71 Z745 71),(R Z5574 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2046,(R (R Z6846 u28 28) u52 52),Z2046,Z2046⟩,⟨Z2843,(R (R Z7695 u28 28) u52 52),Z2843,Z2843⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4620,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),Z5732,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2266 u36 36),(R Z7093 u52 52),(R Z2266 u36 36),(R Z2266 u36 36)⟩,(R (R (R Z3123 u108 108) u122 122) u128 128)⟩,⟨⟨(R u71 Z362 71),Z4881,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1712,Z5804,Z1712,Z1712⟩,⟨Z2472,Z7264,Z2472,Z2472⟩,Z3470⟩,⟨⟨Z577,(R Z5033 u78 78),Z577,Z577⟩,⟨Z1919,(R Z6341 u52 52),Z1919,Z1919⟩,⟨Z2663,(R Z7518 u108 108),Z2663,Z2663⟩,Z3756⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5606 u32 32) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u100 Z2074 100),Z6893,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2866,(R Z7736 u28 28),Z2866,Z2866⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4740 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z5754,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R Z2347 u125 125),(R Z7165 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3257⟩,⟨⟨(R u65 Z422 65),Z4900,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u100 Z1753 100),Z5822,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2535 121),(R Z7292 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3530⟩,⟨⟨Z625,(R Z5051 u78 78),Z625,Z625⟩,⟨Z1954,(R Z6744 u108 108),Z1954,Z1954⟩,⟨Z2740,(R Z7586 u52 52),Z2740,Z2740⟩,Z3803⟩,⟨⟨(R u90 Z899 90),(R (R Z5622 u32 32) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 Z2126 121),Z6925,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2914,(R (R Z7768 u28 28) u52 52),Z2914,Z2914⟩,(R (R Z4434 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31949 ok31949)

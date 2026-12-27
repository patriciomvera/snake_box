import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s34897 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244321) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 8486313014205142695976) (lf 2885984291) (lf 2885984291)) (node (lf 401441) (lf 8855419052257054507084) (lf 401441) (lf 401441)) (node (lf 123710025162959) (lf 7674737329858134196246) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 614411) (lf 3408231) (lf 614411) (lf 614411)) (node (lf 22542605918217) (lf 9150666016837537234984) (lf 22542605918217) (lf 22542605918217)) (node (lf 118760544960648) (lf 8855446081551400173658) (lf 118760544960648) (lf 118760544960648)) (node (lf 65427989127207) (lf 891800694129475616) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 12013707411) (lf 963886877550231636) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 8486421107193269551156) (lf 4228259887) (lf 4228259887)) (node (lf 14027448525) (lf 8191327221019652587528) (lf 14027448525) (lf 14027448525)) (node (lf 131407411994799) (lf 909820590197129258) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 87421711769747) (lf 8855274910680699322396) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638307581975) (lf 9371900852629469298742) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 7969732111551181389844) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712122584) (lf 7969930299621600002122) (lf 16712122584) (lf 16712122584)))) (node (node (node (lf 1597587) (lf 3326251) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 9371765736944066543656) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 8412679184486756958292) (lf 1613893) (lf 1613893)) (node (lf 9371950412022486253726) (lf 1071939182069088278) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 139275) (lf 3375473) (lf 139275) (lf 139275)) (node (lf 97318121824393) (lf 9150404810258172526636) (lf 97318121824393) (lf 97318121824393)) (node (lf 981897982156300482) (lf 9150639026026098540640) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1108016365720617126) (lf 7969759141945038684196) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10537312389) (lf 7895963154052764991516) (lf 10537312389) (lf 10537312389)) (node (lf 16040583343) (lf 8412679166894570913844) (lf 16040583343) (lf 16040583343)) (node (lf 8855446076609906966672) (lf 7305631306099873546252) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1657386792662138960) (lf 7969885249331675054128) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1946378253) (lf 8486457122796149047324) (lf 1946378253) (lf 1946378253)) (node (lf 8120623157) (lf 8855446061760190873654) (lf 8120623157) (lf 8120623157)) (node (lf 136904298930391) (lf 7674737328758622568468) (lf 136904298930391) (lf 136904298930391)) (lf 1148553160883421374))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 125905424130181) (lf 8486457129393218813992) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377247941) (lf 8486529211176512684116) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976446263456) (lf 792718203792261146) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1433759) (lf 3539321) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 8265123224305089069100) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968260748) (lf 7453115184498247565320) (lf 114362968260748) (lf 114362968260748)) (node (lf 61030076604459) (lf 7453277330577507614758) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12282159251) (lf 8855211860285916020764) (lf 12282159251) (lf 12282159251)) (node (lf 1080961229026328744) (lf 9150593965840568942644) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8043744303020015894674) (lf 792710507210866700) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023603) (lf 8781650074967428808752) (lf 2023603) (lf 2023603))) (node (node (lf 6375612447) (lf 8486511165991677591580) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276699) (lf 9150503897146556252218) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 693636812966674454) (lf 122610245066907) (lf 122610245066907)) (lf 3260681))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 9371927866530652176424) (lf 96218610196643) (lf 96218610196643)) (node (lf 15503909063) (lf 8855419057754612645974) (lf 15503909063) (lf 15503909063)) (node (lf 8634112179769926238370) (lf 7453250305681208459296) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10805715085) (lf 819754097288069172) (lf 10805715085) (lf 10805715085)) (node (lf 1351106279510458404) (lf 8486322028001467220020) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966989007) (lf 747672311913824264) (lf 14966989007) (lf 14966989007)) (node (lf 62129856897103) (lf 7969786166841337839658) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14563942549) (lf 7527091322972686172188) (lf 14563942549) (lf 14563942549)) (node (lf 6863008549520194945170) (lf 7822257256844736544822) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106488855) (lf 8191327223218675843084) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 936853183077679166) (lf 17114800375) (lf 17114800375))) (node (node (lf 14966841503) (lf 9150666010240467468316) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309487) (lf 9150639005135377612858) (lf 105015911309487) (lf 105015911309487)) (node (lf 630813) (lf 7305703369191469744150) (lf 630813) (lf 630813)) (lf 3227925)))) (node (node (node (node (lf 548875) (lf 3309861) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 9371756729744811786280) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 8486511192379956658252) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862815) (lf 7674755344256643710998) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 81000833945388945089052676) (lf 3228009) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727649128487) (lf 7527082324569524437036) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979623499) (lf 9150621008329054142554) (lf 58829979623499) (lf 58829979623499)) (node (lf 108203214782563847118798886) (lf 909815092638990368) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013756563) (lf 1117009264881107028) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 9371864822732938641460) (lf 7449468971) (lf 7449468971)) (node (lf 16174948559) (lf 7453151215494289850380) (lf 16174948559) (lf 16174948559)) (node (lf 140203773452463) (lf 972870984980430890) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008776339) (lf 7896125283639350624284) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642742935) (lf 8855401025763917086774) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 7969759133148945661972) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826438225983) (lf 972888577166475338) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 872488965) (lf 3244337) (lf 872488965) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 9150422822457658785832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758931139) (lf 8412697198885266473044) (lf 13758931139) (lf 13758931139)) (node (lf 53332689952801) (lf 7453205266386399789082) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 253959) (lf 3482023) (lf 253959) (lf 253959)) (node (lf 792726454291169416) (lf 7822338316140471222316) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1053962173398212802) (lf 8855473108646722584676) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 57731273498665) (lf 7305766427282834440228) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14295408773) (lf 8486258964412544385052) (lf 14295408773) (lf 14295408773)) (node (lf 7583703085) (lf 9150548929844295155764) (lf 7583703085) (lf 7583703085)) (node (lf 5704933443) (lf 7969732107153134878732) (lf 5704933443) (lf 5704933443)) (node (lf 132507191877809) (lf 7969903263730184568880) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88521223397525) (lf 9371900838335818137628) (lf 88521223397525) (lf 88521223397525)) (node (lf 434217) (lf 8634103147273783115830) (lf 434217) (lf 434217)) (node (lf 15101272277) (lf 909808495569223700) (lf 15101272277) (lf 15101272277)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 3211591) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 9371900844932887904296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172895966150788) (lf 8634112170965712289876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181475939) (lf 8781505947684724785178) (lf 7181475939) (lf 7181475939))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 8486529189186280128556) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465227) (lf 7453160220494521352200) (lf 5436465227) (lf 5436465227)) (node (lf 131407411962059) (lf 8781505954281794551846) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14429905047) (lf 7527082315773431414812) (lf 14429905047) (lf 14429905047)) (node (lf 1080961228892078224) (lf 8855464075059188760628) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48933972254741) (lf 7969849200743446724620) (lf 48933972254741) (lf 48933972254741)) (node (lf 135255098540210) (lf 8781532989073698357310) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 4228112407) (lf 9371954881531346681884) (lf 4228112407) (lf 4228112407)) (node (lf 1532077) (lf 8486457139288823463994) (lf 1532077) (lf 1532077)) (node (lf 122060489179290) (lf 720658410730946582) (lf 122060489179290) (lf 122060489179290)) (lf 3195149))) (node (node (node (lf 1188972292462395396) (lf 3162463) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 127005338443943) (lf 9150593959243499175976) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564253893) (lf 8855446079352376918102) (lf 14564253893) (lf 14564253893)) (node (lf 1603338648727339044) (lf 7969786161343779700768) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 11879456905) (lf 1008905281637974068) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292621) (lf 9371765743541136310324) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 792708308187611144) (lf 16040714443) (lf 16040714443)) (node (lf 110621361578709332567638062) (lf 7453340383171314171946) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 972865490509791368) (lf 8264961085922410414108) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1387137825643986964) (lf 7822338321638029361206) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441748167) (lf 7674521155976508391444) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 8781623061066245931070) (lf 17114783975) (lf 17114783975))) (node (node (lf 6509830173) (lf 7527046293573482151976) (lf 6509830173) (lf 6509830173)) (node (lf 140200551866527) (lf 8043735291414593568844) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701915) (lf 8191147084731138834454) (lf 69825498701915) (lf 69825498701915)) (lf 3211543)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 7896026211044618059816) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 9371954907919625748556) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612319) (lf 8781559988681230073878) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 112710479093893) (lf 3391851) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288670245) (lf 8412526040109193527340) (lf 3288670245) (lf 3288670245)) (node (lf 120410416455883) (lf 9372063002007264231514) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726941383) (lf 8781587015776552484896) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10182836931262867980292) (lf 1144034161180262490) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879702695) (lf 8412670159695316156468) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 7969669056758351577100) (lf 14027432081) (lf 14027432081)) (node (lf 9372026984762365821102) (lf 7674701315354766327856) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 837756402579759250) (lf 8633995046589074866204) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855784546461073558) (lf 8412697182392592056374) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1549304248486510676) (lf 7969786154746709934100) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1720444884026638398) (lf 1071971067906293840) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 1409392645) (lf 1409392645)) (node (lf 125905424130211) (lf 8412634124301227360296) (lf 125905424130211) (lf 125905424130211)) (node (lf 125907840311491) (lf 9150566961834990714964) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025179345) (lf 7969732114849716273178) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81605370723245044590002182) (lf 3473779) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1400875) (lf 8855355984270085161004) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 9372063007504822370404) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642341) (lf 7453367401470543560740) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7822230220957683957892) (lf 9371702679952213475356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524526761) (lf 8486484157588052852788) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698586323) (lf 6494019602851450667020) (lf 14698586323) (lf 14698586323)) (node (lf 132507124760752) (lf 7969930285327948841008) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10805813397) (lf 9150548916650155622428) (lf 10805813397) (lf 10805813397)) (node (lf 1531963) (lf 8855473083357955145782) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 8781587009179482718228) (lf 16711950553) (lf 16711950553)) (lf 3293443))) (node (node (node (lf 73735) (lf 3342663) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 8486466136592473571368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027664488512300269574) (lf 8855491114249139077204) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772459235) (lf 8191264180520473935898) (lf 15772459235) (lf 15772459235))) (node (node (lf 5435957261) (lf 3473791) (lf 5435957261) (lf 5435957261)) (node (lf 1053944579064430763) (lf 9150666019036560490540) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5302214727) (lf 7969687068957837836296) (lf 5302214727) (lf 5302214727)) (node (lf 130857656139978) (lf 7969903258232626429990) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7896026205551422750854) (lf 8264952078723155656732) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 8855473082258443518004) (lf 3959873587) (lf 3959873587)) (node (lf 118761551708356) (lf 891789699013197836) (lf 118761551708356) (lf 118761551708356)) (node (lf 8121147479) (lf 8781541996272953114686) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805829783) (lf 9371972895929856196636) (lf 10805829783) (lf 10805829783)) (node (lf 1417373) (lf 8855401027962940342330) (lf 1417373) (lf 1417373)) (node (lf 745557) (lf 7453232285785140805654) (lf 745557) (lf 745557)) (lf 3162383))) (node (node (node (lf 11342520453) (lf 3318163) (lf 11342520453) (lf 11342520453)) (node (lf 127005875364007) (lf 9150611973642008690728) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564253833) (lf 9150621006130030886998) (lf 14564253833) (lf 14564253833)) (node (lf 15369781444) (lf 7453340377673756033056) (lf 15369781444) (lf 15369781444))) (node (node (lf 14027202705) (lf 1080962875676033076) (lf 14027202705) (lf 14027202705)) (node (lf 11879686309) (lf 8486340042399976734772) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092566125297862) (lf 7453367386077380771848) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090799) (lf 7453367404769078444074) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118757994430600) (lf 8855256896282189807644) (lf 118757994430600) (lf 118757994430600)) (node (lf 12148056213) (lf 9150503894947532996662) (lf 12148056213) (lf 12148056213)) (node (lf 122609976631495) (lf 7305604288900155785236) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781943) (lf 909835983359918150) (lf 16577781943) (lf 16577781943))) (node (node (lf 15100813471) (lf 9371720700947792756776) (lf 15100813471) (lf 15100813471)) (node (lf 1144019321196298414) (lf 8634031101774372962380) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825364451415) (lf 7453340372176197894166) (lf 69825364451415) (lf 69825364451415)) (lf 3326231)))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 8486322021404397453352) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 9150621000632472748108) (lf 15235342531) (lf 15235342531)) (node (lf 8265145767599913156766) (lf 8191327228716233981974) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 918820095555379332) (lf 3244399) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7046832169) (lf 7527091331768779194412) (lf 7046832169) (lf 7046832169)) (node (lf 129207314784459) (lf 9371972933313251541088) (lf 129207314784459) (lf 129207314784459)) (node (lf 1108016365720846534) (lf 6494001601647080685604) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12147925139) (lf 6641584557038233780252) (lf 12147925139) (lf 12147925139)) (node (lf 12819226795) (lf 9150539922645040398388) (lf 12819226795) (lf 12819226795)) (node (lf 16175079633) (lf 7305604284502109274124) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913489) (lf 8781505959779352690736) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1286173) (lf 7896161312436369653788) (lf 1286173) (lf 1286173)) (node (lf 1107989974220062870) (lf 9371927874227233570870) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384981) (lf 7969849205141493235732) (lf 14564384981) (lf 14564384981)) (lf 140204243271902))) (node (node (node (lf 4630683653) (lf 3473723) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552453) (lf 7896161319033439420456) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758931077) (lf 8634085149367948017748) (lf 13758931077) (lf 13758931077)) (node (lf 123709958062288) (lf 7969759136447480545306) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1695889) (lf 3408249) (lf 1695889) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 8412670155297269645356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 9150666053121420951658) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282196226605860044900) (lf 909817291662245924) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10256777044238822162438) (lf 7527046286976412385308) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 132503030833321) (lf 8412724202890844700724) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134467) (lf 765688909446594572) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 8191327243009885143088) (lf 811059) (lf 811059))) (node (node (lf 1302559) (lf 8855419025868775440412) (lf 1302559) (lf 1302559)) (node (lf 1414164371814629402) (lf 9150666024534118629430) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794139) (lf 7010456384819777716246) (lf 1794139) (lf 1794139)) (lf 3383707))) (node (node (node (lf 1122439) (lf 3211601) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 8265123222106065813544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430036163) (lf 9372026969911710318676) (lf 14430036163) (lf 14430036163)) (node (lf 15504007363) (lf 8191327230915257237530) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288604689) (lf 819740903148535836) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 7896026217641687826484) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 738665112659066888) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 8191327237512327004198) (lf 1957999) (lf 1957999))) (node (node (lf 10805764233) (lf 8855247889082935050268) (lf 10805764233) (lf 10805764233)) (node (lf 12550856883) (lf 9150639001836842729524) (lf 12550856883) (lf 12550856883)) (node (lf 118761551593620) (lf 909804097522712588) (lf 118761551593620) (lf 118761551593620)) (node (lf 8523800631) (lf 909831585313407038) (lf 8523800631) (lf 8523800631))) (node (node (lf 12819095707) (lf 9371981903129110954012) (lf 12819095707) (lf 12819095707)) (node (lf 8523341883) (lf 8855446063959214129210) (lf 8523341883) (lf 8523341883)) (node (lf 794701) (lf 7674611229068567592982) (lf 794701) (lf 794701)) (lf 3293455))) (node (node (node (lf 1384585) (lf 3391845) (lf 1384585) (lf 1384585)) (node (lf 8486322024707362447494) (lf 9150620980841263448104) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14564335753) (lf 9372026971011221946454) (lf 14564335753) (lf 14564335753)) (node (lf 15369535652) (lf 855771897110446112) (lf 15369535652) (lf 15369535652))) (node (node (lf 1812111379) (lf 981884783385329718) (lf 1812111379) (lf 1812111379)) (node (lf 792728653582860428) (lf 7896125296833490157620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502292496) (lf 7969903241739952013320) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203907735759) (lf 891806191687614506) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 32437673615379) (lf 8043618171436002656284) (lf 32437673615379) (lf 32437673615379)) (node (lf 4228309031) (lf 8486457137089800208438) (lf 4228309031) (lf 4228309031)) (node (lf 135804116066455) (lf 7305631310497920057364) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121032793) (lf 972886378143219782) (lf 8121032793) (lf 8121032793))) (node (node (lf 15100813457) (lf 7896017203845363302440) (lf 15100813457) (lf 15100813457)) (node (lf 9371806279240076607646) (lf 8265123241897275113548) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025195735) (lf 855766399552307222) (lf 123710025195735) (lf 123710025195735)) (lf 3277083))))) (node (node (node (node (node (lf 286725) (lf 3277089) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 8633886966795087544360) (lf 2886000675) (lf 2886000675)) (node (lf 175926021586976) (lf 9150566957436944203852) (lf 175926021586976) (lf 175926021586976)) (node (lf 140202833862871) (lf 7969885235038023893014) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1155085) (lf 3424615) (lf 1155085) (lf 1155085)) (node (lf 57727112241189) (lf 9372026945722454507560) (lf 57727112241189) (lf 57727112241189)) (node (lf 118761216065672) (lf 9150593986731289870426) (lf 118761216065672) (lf 118761216065672)) (node (lf 57731273252903) (lf 7674755349754201849888) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161191059) (lf 1008922873824018516) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 8633995059783214399540) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 972852293282758664) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485263) (lf 8781559999676346351658) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 120407194837147) (lf 9150422815860589019164) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841255) (lf 8043744286519220420662) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061472918) (lf 7453232284685629177876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712122584) (lf 936859780147445834) (lf 16712122584) (lf 16712122584)))) (node (node (node (lf 1597603) (lf 3375405) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 7822257249148155150376) (lf 55528894308389) (lf 55528894308389)) (node (lf 46734412128323) (lf 8855401042256591503444) (lf 46734412128323) (lf 46734412128323)) (node (lf 1843297) (lf 6125039693076896153626) (lf 1843297) (lf 1843297))) (node (node (lf 253969) (lf 3408241) (lf 253969) (lf 253969)) (node (lf 97318121808009) (lf 9371765739143089799212) (lf 97318121808009) (lf 97318121808009)) (node (lf 1053955576194228418) (lf 9150666047623862812768) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9076870067985174806694) (lf 765702103586127908) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12147990677) (lf 8043537106642709839900) (lf 12147990677) (lf 12147990677)) (node (lf 1450033) (lf 8486466143189543338036) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 7453205258689818394636) (lf 1728595) (lf 1728595)) (node (lf 1657386792662138928) (lf 891809490222497840) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 18143888187405) (lf 8634031075386093895708) (lf 18143888187405) (lf 18143888187405)) (node (lf 450601) (lf 9150593966940080570422) (lf 450601) (lf 450601)) (node (lf 15101272279) (lf 891794097059708948) (lf 15101272279) (lf 15101272279)) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 8634031081983163662376) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 8855464092651374805076) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709555343520) (lf 7453340374375221149722) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 8486511174787770613804) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713499443340) (lf 7969624018563054534664) (lf 112713499443340) (lf 112713499443340)) (node (lf 1630363545429098570) (lf 792724800862027814) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14429642899) (lf 9150359765465805717532) (lf 14429642899) (lf 14429642899)) (node (lf 8855234388183685070992) (lf 9371954894725486215220) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1744981) (lf 8781442889593360089100) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 1071953475720249392) (lf 1859795) (lf 1859795))) (node (node (lf 2080595991) (lf 8634085118581622439964) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 8043735281518988918842) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 7010483406417541988374) (lf 122610245001371) (lf 122610245001371)) (lf 3293449))) (node (node (node (lf 9740061023700435124228) (lf 3490135) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100616656707747) (lf 8412724196293774934056) (lf 100616656707747) (lf 100616656707747)) (node (lf 127008023044291) (lf 9150566962934502342742) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 7674611234566125731872) (lf 1876069) (lf 1876069))) (node (node (lf 11879456909) (lf 918833289090400308) (lf 11879456909) (lf 11879456909)) (node (lf 1351106279510409228) (lf 8633895980591412068404) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040730831) (lf 7453250292487068925960) (lf 16040730831) (lf 16040730831)) (node (lf 69826438324327) (lf 792726999885283370) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14563844233) (lf 7822239228152575868956) (lf 14563844233) (lf 14563844233)) (node (lf 1482805) (lf 8043618185729653817398) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 972854492306014220) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 8781587032269226901566) (lf 16712130791) (lf 16712130791))) (node (node (lf 1318945) (lf 9372062967922403770396) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 9150666026733141884986) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826911) (lf 7453277321781414592534) (lf 1826911) (lf 1826911)) (lf 3277077)))) (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 6863008542915004121128) (lf 11476967587) (lf 11476967587)) (node (lf 97322144410151951708749891) (lf 8634085144969901506636) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699612375) (lf 7969903249436533407766) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 81000834017453136196747268) (lf 3309929) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 2751782921) (lf 7822230229749414133804) (lf 2751782921) (lf 2751782921)) (node (lf 99739700883462732043010058) (lf 9371981937213971415130) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526599) (lf 8781559994178788212768) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 981902375571374166) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 7896161325630509187124) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353743) (lf 7969660049559096819724) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017742) (lf 8781623050071129653290) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 120407194820755) (lf 8265060165114212745244) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322663) (lf 9150548930943806783542) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882133) (lf 765693307493105684) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563640414) (lf 8781623067663315697738) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1409359877) (lf 3309873) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 7822338313941447966760) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14295802051) (lf 8486484175180238897236) (lf 14295802051) (lf 14295802051)) (node (lf 6510288977) (lf 7969714100451206758426) (lf 6510288977) (lf 6510288977))) (node (node (lf 385055) (lf 3359091) (lf 385055) (lf 385055)) (node (lf 92919873962120) (lf 8043699245025388494892) (lf 92919873962120) (lf 92919873962120)) (node (lf 1679437) (lf 9150621013826612281444) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 7453340379872779288612) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14295670933) (lf 8633832917002489233436) (lf 14295670933) (lf 14295670933)) (node (lf 62125695672337) (lf 9371909858729212428340) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107619411) (lf 738667311682322444) (lf 6107619411) (lf 6107619411)) (node (lf 16175186128) (lf 8191264192615101841456) (lf 16175186128) (lf 16175186128))) (node (node (lf 88521223397517) (lf 8043744272225569259548) (lf 88521223397517) (lf 88521223397517)) (node (lf 991285) (lf 8855464076158700388406) (lf 991285) (lf 991285)) (node (lf 15101272277) (lf 8781559987581718446100) (lf 15101272277) (lf 15101272277)) (lf 3227907))) (node (node (node (lf 13221666949) (lf 3227975) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 8043744278822639026216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 8855473099850629562452) (lf 1630279) (lf 1630279)) (node (lf 7181492323) (lf 891797395594592282) (lf 7181492323) (lf 7181492323))) (node (node (lf 1140957193) (lf 3383707) (lf 1140957193) (lf 1140957193)) (node (lf 129205167022243) (lf 8855464070661142249516) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465223) (lf 7969669054559328321544) (lf 5436465223) (lf 5436465223)) (node (lf 131407411962027) (lf 7453367402570055188518) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 100615985488019) (lf 7822230220953321111580) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466419) (lf 9150611980239078457396) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 8781505939988143390732) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 7453376422963449479230) (lf 2023543) (lf 2023543))) (node (node (lf 6375596055) (lf 8486529180390187106332) (lf 6375596055) (lf 6375596055)) (node (lf 1532061) (lf 8855392020763685584954) (lf 1532061) (lf 1532061)) (node (lf 120410617757850) (lf 7010501420816051503126) (lf 120410617757850) (lf 120410617757850)) (lf 3244301))) (node (node (node (lf 1188972292932182022) (lf 3211615) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 127005875314855) (lf 9371954888128416448552) (lf 127005875314855) (lf 127005875314855)) (node (lf 13356277897) (lf 9150593984532266614870) (lf 13356277897) (lf 13356277897)) (node (lf 1603336999258325028) (lf 8191147090228696973344) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 14026940553) (lf 1026919680147488820) (lf 14026940553) (lf 14026940553)) (node (lf 11611234469) (lf 7822257255745224917044) (lf 11611234469) (lf 11611234469)) (node (lf 14966972615) (lf 7453340364479616499720) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090855) (lf 7674701312056231444522) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 118757994446996) (lf 8412535038512355262492) (lf 118757994446996) (lf 118757994446996)) (node (lf 12148170917) (lf 8043699250522946633782) (lf 12148170917) (lf 12148170917)) (node (lf 119311441748119) (lf 7969669061156398088212) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 1071961172301643838) (lf 17114783959) (lf 17114783959))) (node (node (lf 10625756950164884652048) (lf 7822194198753371848744) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551833775) (lf 8265096220299510841420) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690001999) (lf 792716004769005590) (lf 53332690001999) (lf 53332690001999)) (lf 3227927)))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 8043600163634562908200) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 8486529206778466173004) (lf 15235326147) (lf 15235326147)) (node (lf 140202699579599) (lf 7969930271034297679894) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 112711552835717) (lf 3441003) (lf 112711552835717) (lf 112711552835717)) (node (lf 2751766537) (lf 8633886968994110799916) (lf 2751766537) (lf 2751766537)) (node (lf 129206509478091) (lf 8486529217773582450784) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805726941351) (lf 972865487422292000) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10182981046450943836164) (lf 1117015861950873696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819243183) (lf 8486457135990288580660) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353741) (lf 675616916899020812) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762097385646) (lf 7969849220534656024624) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 981886983952629915) (lf 8855355975473992138780) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1107989974220161190) (lf 8486484158687564480566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1549304248956297302) (lf 792714905257377812) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 140204310388959) (lf 999917871512141912) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499043) (lf 8486421100596199784488) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182403) (lf 9371927890719907987540) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025179297) (lf 7453232287984164061210) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1187975) (lf 3539315) (lf 1187975) (lf 1187975)) (node (lf 32438747504683) (lf 9150503889449974857772) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436448837) (lf 9150639029324633423974) (lf 5436448837) (lf 5436448837)) (node (lf 62129454227497) (lf 7674755351953225105444) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1237015) (lf 6641602571436743295004) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 8634058110177997701172) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916739) (lf 7010528436916257636364) (lf 14295916739) (lf 14295916739)) (node (lf 16174940336) (lf 8191291214212866113584) (lf 16174940336) (lf 16174940336))) (node (node (lf 10805813389) (lf 8265123215508996046876) (lf 10805813389) (lf 10805813389)) (node (lf 34638576050203) (lf 9150620988537844842550) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843417) (lf 972858890352525332) (lf 1843417) (lf 1843417)) (lf 3318163))) (node (node (node (lf 188423) (lf 3195211) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 8855401018067335692328) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027736546106338197510) (lf 9150639019429028773972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789635) (lf 909811794104107034) (lf 15369789635) (lf 15369789635))) (node (node (lf 2214731785) (lf 3506559) (lf 2214731785) (lf 2214731785)) (node (lf 1053944578930204834) (lf 6863008549512073887796) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6375989323) (lf 7453205256490795139080) (lf 6375989323) (lf 6375989323)) (node (lf 130857656139946) (lf 8191264187117543702566) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10805764245) (lf 8412526031313100505116) (lf 10805764245) (lf 10805764245)) (node (lf 12282405043) (lf 9150620987438333214772) (lf 12282405043) (lf 12282405043)) (node (lf 118761551708308) (lf 7674755338759085572108) (lf 118761551708308) (lf 118761551708308)) (node (lf 8121147447) (lf 7674755366246876266558) (lf 8121147447) (lf 8121147447))) (node (node (lf 12819112095) (lf 8634112140179386712092) (lf 12819112095) (lf 12819112095)) (node (lf 102266662387868) (lf 8265123232001670463546) (lf 102266662387868) (lf 102266662387868)) (node (lf 745549) (lf 747680008495218710) (lf 745549) (lf 745549)) (lf 3211535))) (node (node (node (lf 11342585993) (lf 3342687) (lf 11342585993) (lf 11342585993)) (node (lf 6715398561535624495238) (lf 9371972902526925963304) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564335813) (lf 9371981935014948159574) (lf 14564335813) (lf 14564335813)) (node (lf 15369781412) (lf 7674701306558673305632) (lf 15369781412) (lf 15369781412))) (node (node (lf 7674638256168252833928) (lf 1116991672695062580) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390243469) (lf 8633913994989921583156) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 7453376393276635529224) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 7969876238833885413418) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269787) (lf 9150404801462079504412) (lf 1269787) (lf 1269787)) (node (lf 99517749035156) (lf 8043735279319965663286) (lf 99517749035156) (lf 99517749035156)) (node (lf 118211661586583) (lf 7453178241490100633620) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 8781560015069509140550) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805813393) (lf 6715425583125804515368) (lf 10805813393) (lf 10805813393)) (node (lf 1144019321196298398) (lf 8855392030659290234956) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 69825364451407) (lf 7674701301061115166742) (lf 69825364451407) (lf 69825364451407)) (lf 3162395)))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 8633895973994342301736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 9150666036628746534988) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918371161194654) (lf 972859989864153110) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7046766601) (lf 7822239236948668891180) (lf 7046766601) (lf 7046766601)) (node (lf 129206509461699) (lf 8855473106447699329120) (lf 129206509461699) (lf 129206509461699)) (node (lf 1108016365720846502) (lf 7453232293481722200100) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14295408787) (lf 6715371533333206204444) (lf 14295408787) (lf 14295408787)) (node (lf 16040452267) (lf 9371900851529957670964) (lf 16040452267) (lf 16040452267)) (node (lf 15101206673) (lf 7453178237092054122508) (lf 15101206673) (lf 15101206673)) (node (lf 62129856913457) (lf 7453367408067613327408) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143888236565) (lf 8043735265026314502172) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 8412724203990356328502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 855765300040679444) (lf 136903762043093) (lf 136903762043093)) (lf 140204243271870))) (node (node (node (lf 9463472261) (lf 3522875) (lf 9463472261) (lf 9463472261)) (node (lf 125905692598437) (lf 8043735271623384268840) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369674949) (lf 8855446078252865290324) (lf 15369674949) (lf 15369674949)) (node (lf 1013431976446263456) (lf 765696606027989018) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1302663) (lf 3424633) (lf 1302663) (lf 1302663)) (node (lf 90068884532267570048622602) (lf 8486457131592242069548) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724033677) (lf 9372063010803357253738) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960349040680) (lf 8191327236412815376420) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10256777044239291965446) (lf 7822194192156302082076) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 132503030833297) (lf 8486511179185817124916) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 7305703363693911605260) (lf 14430134419) (lf 14430134419)) (node (lf 1666396739890462770) (lf 972874283515314224) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214846491) (lf 9150566931048665137180) (lf 2214846491) (lf 2214846491)) (node (lf 1414162721943142426) (lf 9372062982216054931510) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087579) (lf 7453178242589612261398) (lf 6376087579) (lf 6376087579)) (lf 3178761))) (node (node (node (lf 1237127) (lf 3244369) (lf 1237127) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 8412697174696010661928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503777987) (lf 9372062998708729348180) (lf 15503777987) (lf 15503777987)) (node (lf 15504007331) (lf 972862188887408666) (lf 15504007331) (lf 15504007331))) (node (node (lf 5436088337) (lf 1008892087498440732) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 8043600170231632674868) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 6272640657369000624136) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929895) (lf 972868785957175334) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14563942551) (lf 9150395794262824747036) (lf 14563942551) (lf 14563942551)) (node (lf 12282388643) (lf 9371999930721760002100) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 8781559983183671934988) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 8781560010671462629438) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966579355) (lf 8855491083462813499420) (lf 14966579355) (lf 14966579355)) (node (lf 8523341879) (lf 9150593969139103825978) (lf 8523341879) (lf 8523341879)) (node (lf 794653) (lf 7969759134248457289750) (lf 794653) (lf 794653)) (lf 3326223))) (node (node (node (lf 106507) (lf 3424613) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 9371981909726180720680) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118761216065732) (lf 8412724223781565628506) (lf 118761216065732) (lf 118761216065732)) (node (lf 1892455) (lf 7453367399271520305184) (lf 1892455) (lf 1892455))) (node (node (lf 1812127763) (lf 1053942377423388726) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 8043699249423435006004) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220432) (lf 8191264170624869285896) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140203907735727) (lf 7674755355251759988778) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85231410240267290920763402) (lf 8264979100320919928860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228309015) (lf 8634031089679745056822) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061571270) (lf 7453205263087864905748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693419988264484952) (lf 8781623065464292442182) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1008894837821505680) (lf 8043591156435308150824) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 516145) (lf 8412697194487219961932) (lf 516145) (lf 516145)) (node (lf 123710025195727) (lf 8781505945485701529622) (lf 123710025195727) (lf 123710025195727)) (lf 3293467))))) (node (node (node (node (node (lf 286727) (lf 3195173) (lf 286727) (lf 286727)) (node (lf 3422871587) (lf 8855247895680004816936) (lf 3422871587) (lf 3422871587)) (node (lf 1597507) (lf 9371927886321861476428) (lf 1597507) (lf 1597507)) (node (lf 123710025162911) (lf 891795196571336726) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 42334217805837) (lf 3457383) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670247) (lf 9372062974519473537064) (lf 3288670247) (lf 3288670247)) (node (lf 118761216049288) (lf 9371954915616207143002) (lf 118761216049288) (lf 118761216049288)) (node (lf 61029808136231) (lf 7969903254934091546656) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403111059) (lf 1080980466318344199) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 8855355988668131672116) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595533) (lf 6124985642184786214924) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773485231) (lf 7969930282029413957674) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120407060603027) (lf 9371783744745506291740) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841239) (lf 8486466144289054965814) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798001593970114710) (lf 7010528441314304147476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040024) (lf 8781587038866296668234) (lf 2040024) (lf 2040024)))) (node (node (node (lf 873787397950718084) (lf 3522861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 8264979106917989695528) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021443) (lf 9150548947436481200212) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018385) (lf 7010483408616565243930) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 385041) (lf 3441009) (lf 385041) (lf 385041)) (node (lf 792726454291169416) (lf 7822257251347178405932) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1053962173398221003) (lf 9372026976508780085344) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129454243941) (lf 7969786163542802956324) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14295474325) (lf 8264898035527627112476) (lf 14295474325) (lf 14295474325)) (node (lf 3288703017) (lf 8634040095779488186420) (lf 3288703017) (lf 3288703017)) (node (lf 5839167571) (lf 720652913172807692) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792661942320) (lf 8781541988576371720240) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214830093) (lf 8855392004271011168284) (lf 2214830093) (lf 2214830093)) (node (lf 991287) (lf 9371954895824997842998) (lf 991287) (lf 991287)) (node (lf 16711885015) (lf 7674755343157132083220) (lf 16711885015) (lf 16711885015)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 8855392010868080934952) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 9150611997831264501844) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859683) (lf 7969849208440028119066) (lf 1859683) (lf 1859683))) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 9150593961442522431532) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362968211596) (lf 7453151213295266594824) (lf 114362968211596) (lf 114362968211596)) (node (lf 1630363545429098538) (lf 7453340380972290916390) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12282224791) (lf 9371720694350722990108) (lf 12282224791) (lf 12282224791)) (node (lf 1080961229026328720) (lf 8486529193584326639668) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5973385285) (lf 7453340366678639755276) (lf 5973385285) (lf 5973385285)) (node (lf 1859763) (lf 7453367415764194721854) (lf 1859763) (lf 1859763))) (node (node (lf 4228112411) (lf 8855446047466539712540) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 8265096210403906191418) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489244874) (lf 7453205264187376533526) (lf 122060489244874) (lf 122060489244874)) (lf 3326217))) (node (node (node (lf 1188959098322862084) (lf 3277145) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127004935774371) (lf 8486511172588747358248) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486466157489704943750) (lf 9371927891819419615318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731139018789) (lf 7453277327278972731424) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14026940557) (lf 954862086109429812) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292645) (lf 8855256909476329340980) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 7453277314084833198088) (lf 13893198023) (lf 13893198023)) (node (lf 110621361578709332567834670) (lf 8781442906086034505770) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14563942537) (lf 7896026204447548293148) (lf 14563942537) (lf 14563942537)) (node (lf 3557187621) (lf 8264979114614571089974) (lf 3557187621) (lf 3557187621)) (node (lf 103367511432038939215151126) (lf 1071933684510949388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 8191327250706466537534) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846493) (lf 6641602578033813061672) (lf 2214846493) (lf 2214846493)) (node (lf 140200551866551) (lf 9372062984415078187066) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690034775) (lf 7674638250666331865110) (lf 53332690034775) (lf 53332690034775)) (lf 3293461)))) (node (node (node (node (lf 548883) (lf 3211559) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 7527091329569755938856) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 8855446073854818779212) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099679) (lf 8191264178321450680342) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 112710479126669) (lf 3342697) (lf 112710479126669) (lf 112710479126669)) (node (lf 7046766631) (lf 7896017206044386557996) (lf 7046766631) (lf 7046766631)) (node (lf 99740291179273090748661770) (lf 9150666044325327929434) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143526567) (lf 7969930276531855818784) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7748434236364146507923) (lf 1008923973335646294) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 8043735278220454035508) (lf 7449468967) (lf 7449468967)) (node (lf 15101206733) (lf 6493929530858903093260) (lf 15101206733) (lf 15101206733)) (node (lf 9372026984762366017710) (lf 1071950177185366058) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 120409073901723) (lf 8412634117704157593628) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322647) (lf 9371909859828724056118) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769431) (lf 7453277320681902964756) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640382) (lf 972891875701358672) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552483) (lf 8043699242826365239336) (lf 95119098552483) (lf 95119098552483)) (node (lf 15369543875) (lf 8634058127770183745620) (lf 15369543875) (lf 15369543875)) (node (lf 6510288929) (lf 720660609754202138) (lf 6510288929) (lf 6510288929))) (node (node (lf 647199) (lf 3391859) (lf 647199) (lf 647199)) (node (lf 96768366002312) (lf 8412634126500250615852) (lf 96768366002312) (lf 96768366002312)) (node (lf 44535388921925) (lf 9150639028225121796196) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454243881) (lf 8191210142822503530532) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 117108525670533) (lf 8855193845887406506012) (lf 117108525670533) (lf 117108525670533)) (node (lf 7583703081) (lf 8265123228703135580212) (lf 7583703081) (lf 7583703081)) (node (lf 6107586627) (lf 6494001588452941152268) (lf 6107586627) (lf 6107586627)) (node (lf 16175186096) (lf 909823888732012592) (lf 16175186096) (lf 16175186096))) (node (node (lf 10805813403) (lf 8412679153700431380508) (lf 10805813403) (lf 10805813403)) (node (lf 8120606761) (lf 9150611981338590085174) (lf 8120606761) (lf 8120606761)) (node (lf 16711885013) (lf 7969930269934786052116) (lf 16711885013) (lf 16711885013)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 3260743) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 8265105207707556298792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630151012419) (lf 9150621005030519259220) (lf 56630151012419) (lf 56630151012419)) (node (lf 6913024067) (lf 7674755346455666966554) (lf 6913024067) (lf 6913024067))) (node (node (lf 2214731789) (lf 3408255) (lf 2214731789) (lf 2214731789)) (node (lf 837765199746654370) (lf 9150611975841031946284) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6376005711) (lf 8191029983444245594120) (lf 6376005711) (lf 6376005711)) (node (lf 131407411765419) (lf 7453376409769309945894) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 118209782145171) (lf 7896017197248293535772) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421747) (lf 9371972909123995729972) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 7453367388276404027404) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523817079) (lf 7969885257028256448574) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375858207) (lf 8855464061865049227292) (lf 6375858207) (lf 6375858207)) (node (lf 1482925) (lf 9150539925943575281722) (lf 1482925) (lf 1482925)) (node (lf 999919527894007962) (lf 7453223278585886048278) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293453))) (node (node (node (lf 11342520453) (lf 3244383) (lf 11342520453) (lf 11342520453)) (node (lf 100617059360931) (lf 8486529186987256873000) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564335815) (lf 8486529212276024311894) (lf 14564335815) (lf 14564335815)) (node (lf 1603338648727093284) (lf 792721502327144480) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 11879587985) (lf 1035926879402246196) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 8264979113515059462196) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 7969849198544423469064) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735787) (lf 7969849217236121141290) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118757323341960) (lf 8486322014807327686684) (lf 118757323341960) (lf 118757323341960)) (node (lf 12148170901) (lf 8265060179407863906358) (lf 12148170901) (lf 12148170901)) (node (lf 122610110881991) (lf 675621314945531924) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783927) (lf 1071964470836527172) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805829789) (lf 8412490009113151242280) (lf 10805829789) (lf 10805829789)) (node (lf 140200551833759) (lf 8412670172889455689804) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701911) (lf 8781442895090918227990) (lf 69825498701911) (lf 69825498701911)) (lf 3277079)))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 8264961092519480180776) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 9150611993433217990732) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579551) (lf 936831192845123606) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 112711552966797) (lf 3457387) (lf 112711552966797) (lf 112711552966797)) (node (lf 7046766629) (lf 9150395803058917769260) (lf 7046766629) (lf 7046766629)) (node (lf 120410282221763) (lf 8855464099248444571744) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143297191) (lf 8781623044573571514400) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10182981059645083369476) (lf 1144050653854679160) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16040468655) (lf 8634031088580233429044) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 8781325796003048243212) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372022478413690945710) (lf 8191210149419573297200) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 981886983818403986) (lf 9150503880653881835548) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1107989974220161174) (lf 8634058111277509328950) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549304248956297300) (lf 7453340371076686266388) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 140204310388927) (lf 8781650096957661364312) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 8633995053186144632872) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295867589) (lf 8412724220483030745172) (lf 14295867589) (lf 14295867589)) (node (lf 123710025113761) (lf 6494019610548032061466) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1302673) (lf 3252619) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 8043735273822407524396) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 9150666050922397696102) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500738601) (lf 7969903257133114802212) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10256632915856606773254) (lf 6715389547731715719196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132503030849705) (lf 9150566944242804670516) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916691) (lf 7453250294686092181516) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 936845486496284720) (lf 974947) (lf 974947))) (node (node (lf 10537312397) (lf 8412697168098940895260) (lf 10537312397) (lf 10537312397)) (node (lf 32439015923739) (lf 8855491097756464660534) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711950553) (lf 1071938082557460500) (lf 16711950553) (lf 16711950553)) (lf 3350935))) (node (node (node (lf 319495) (lf 3342667) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 9150548923247225389096) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736550504854511622) (lf 9371999948313946046548) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15369789603) (lf 8781559990880253329434) (lf 15369789603) (lf 15369789603))) (node (node (lf 3288473609) (lf 3539327) (lf 3288473609) (lf 3288473609)) (node (lf 1053944579064422562) (lf 7527091336166825705524) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449731147) (lf 6125057697579801018376) (lf 7449731147) (lf 7449731147)) (node (lf 130857655943338) (lf 909818391173873702) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10134659209) (lf 8486313007608072929308) (lf 10134659209) (lf 10134659209)) (node (lf 12148170915) (lf 9371981916323250487348) (lf 12148170915) (lf 12148170915)) (node (lf 972894631594852500) (lf 7969903243938975268876) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800679) (lf 7969903271426765963326) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966595743) (lf 8855473069064303984668) (lf 14966595743) (lf 14966595743)) (node (lf 1564735) (lf 9150566947541339553850) (lf 1564735) (lf 1564735)) (node (lf 745501) (lf 7010528442413815775254) (lf 745501) (lf 745501)) (lf 3244303))) (node (node (node (lf 1187977) (lf 3514795) (lf 1187977) (lf 1187977)) (node (lf 8486285992611741450374) (lf 8634112146776456478760) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027366537) (lf 8855491115348650704982) (lf 14027366537) (lf 14027366537)) (node (lf 125909249589412) (lf 7969849211738563002400) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1204243) (lf 1144013270459334708) (lf 1204243) (lf 1204243)) (node (lf 11879686285) (lf 9150422829054728552500) (lf 11879686285) (lf 11879686285)) (node (lf 53331750412365) (lf 8191246156226359771144) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058063) (lf 7453376411968333201450) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 32437673631771) (lf 9371765730346996776988) (lf 32437673631771) (lf 32437673631771)) (node (lf 1499191) (lf 8265096208204882935862) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 693635713455046676) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372063017957162926262) (lf 936857581124190278) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15100813469) (lf 7527082322370501181480) (lf 15100813469) (lf 15100813469)) (node (lf 1144019321196232862) (lf 9150539935839179931724) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 105784551419033653416149022) (lf 7969849206241004863510) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195163)))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 8855256902879259574312) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 9372062994310682837068) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918371161129118) (lf 8781623039076013375510) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 918828892453732493) (lf 3309935) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318121824421) (lf 8264961094718503436332) (lf 97318121824421) (lf 97318121824421)) (node (lf 129207314800843) (lf 9150621011627589025888) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071983720075411622) (lf 747687705076613156) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 117108525670547) (lf 7527028272577902870556) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 8043744285419708792884) (lf 12819226791) (lf 12819226791)) (node (lf 16174948497) (lf 7969687071156861091852) (lf 16174948497) (lf 16174948497)) (node (lf 62129856716849) (lf 7453376415266868084784) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143888236557) (lf 8265096193911231774748) (lf 18143888236557) (lf 18143888236557)) (node (lf 450613) (lf 8486511180285328752694) (lf 450613) (lf 450613)) (node (lf 14564384981) (lf 8781505944386189901844) (lf 14564384981) (lf 14564384981)) (lf 140204243140798))) (node (node (node (lf 10000343173) (lf 3277119) (lf 10000343173) (lf 10000343173)) (node (lf 99517145063557) (lf 8265096200508301541416) (lf 99517145063557) (lf 99517145063557)) (node (lf 14295801989) (lf 9150593983432754987092) (lf 14295801989) (lf 14295801989)) (node (lf 123709958062240) (lf 7453277323980437848090) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (node (lf 90068884532266470469812234) (lf 9150539918246993887276) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114362968260804) (lf 9372063014101892137072) (lf 114362968260804) (lf 114362968260804)) (node (lf 13282196226605860044840) (lf 972867686445547556) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 84023517546408279781031942) (lf 8043555121041219354652) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030800529) (lf 8634085131775761973300) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698569923) (lf 7453277316283856453644) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 8781623053369664536624) (lf 2023651) (lf 2023651))) (node (node (lf 2214846487) (lf 9371927859933582409756) (lf 2214846487) (lf 2214846487)) (node (lf 12819325083) (lf 8043699252721969889338) (lf 12819325083) (lf 12819325083)) (node (lf 52232909840411) (lf 7969687076654419230742) (lf 52232909840411) (lf 52232909840411)) (lf 3211529))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 8855419032465845207080) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430101703) (lf 8265123247394833252438) (lf 14430101703) (lf 14430101703)) (node (lf 15772442819) (lf 7453223284083444187168) (lf 15772442819) (lf 15772442819))) (node (node (lf 5436219409) (lf 1116978478555529244) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 8264961099116549947444) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 6494001586253917896712) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574827) (lf 8781623047872106397734) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14563860617) (lf 9371756723147742019612) (lf 14563860617) (lf 14563860617)) (node (lf 12282388627) (lf 9150666023434607001652) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 7969930265536739541004) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 7969930293024530235454) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819095703) (lf 9150638988642703196188) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705591) (lf 9150611983537613340730) (lf 69823216705591) (lf 69823216705591)) (node (lf 696397) (lf 765694407004733462) (lf 696397) (lf 696397)) (lf 3178773))) (node (node (node (lf 221195) (lf 3539301) (lf 221195) (lf 221195)) (node (lf 1384489) (lf 8855491090059883266088) (lf 1384489) (lf 1384489)) (node (lf 972891882010476680) (lf 8486511200076538052698) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 61029942616135) (lf 7453376406470775062560) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10134659219) (lf 1116992772206690358) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 8265060178308352278580) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473473078771728) (lf 909801898499457032) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203773485287) (lf 7969903260431649685546) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 85232590831888008332066826) (lf 8412553052910864777244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3691307031) (lf 8855392018564662329398) (lf 3691307031) (lf 3691307031)) (node (lf 8191327264458147414166) (lf 720657311219318804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712122584) (lf 999907975907491910) (lf 16712122584) (lf 16712122584))) (node (node (lf 1335331) (lf 8264952085320225423400) (lf 1335331) (lf 1335331)) (node (lf 516129) (lf 8486484170782192386124) (lf 516129) (lf 516129)) (node (lf 140202833862875) (lf 7453367393773962166294) (lf 140202833862875) (lf 140202833862875)) (lf 3178785))))) (node (node (node (node (node (lf 155659) (lf 3227941) (lf 155659) (lf 155659)) (node (lf 6644097059) (lf 9150395800859894513704) (lf 6644097059) (lf 6644097059)) (node (lf 4765294659) (lf 8412724216084984234060) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 8781541974282720559126) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 80999653353768227677749252) (lf 3178857) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26940786663433) (lf 6715425585324827770924) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 9150612001129799385178) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 8191264183819008819232) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14161207443) (lf 1080980466318344203) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 9150503893848021368884) (lf 4228243499) (lf 4228243499)) (node (lf 15101206735) (lf 7305577262904345001996) (lf 15101206735) (lf 15101206735)) (node (lf 140203773452495) (lf 8191327239711350259754) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 120409073885339) (lf 7822338307344378200092) (lf 120409073885339) (lf 120409073885339)) (node (lf 100617327796375) (lf 8634040096878999814198) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 7453250299084138692628) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 8191327257303536304202) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 8412553059507934543912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 8265123246295321624660) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018337) (lf 7305631313796454940698) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 647185) (lf 3457393) (lf 647185) (lf 647185)) (node (lf 96768366002340) (lf 9371783753541599313964) (lf 96768366002340) (lf 96768366002340)) (node (lf 1053962173263995074) (lf 9372063005305799114848) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 66527500755045) (lf 792723701350400036) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12147925125) (lf 8412471988117571960860) (lf 12147925125) (lf 12147925125)) (node (lf 62125695672361) (lf 8855401024664405458996) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107603027) (lf 7453223273088327909388) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792259289136) (lf 7674755358550294872112) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1946329101) (lf 9150539909450900865052) (lf 1946329101) (lf 1946329101)) (node (lf 8120623145) (lf 8486529194683838267446) (lf 8120623145) (lf 8120623145)) (node (lf 1777879) (lf 8191264177221939052564) (lf 1777879) (lf 1777879)) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3457347) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 9150539916047970631720) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 9371972926716181774420) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 8191210137324945391642) (lf 6913040483) (lf 6913040483))) (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 9371954890327439704108) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 7969660047360073564168) (lf 1695823) (lf 1695823)) (node (lf 1630363545428901930) (lf 855775195645329446) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14429708439) (lf 6715425576528734748700) (lf 14429708439) (lf 14429708439)) (node (lf 1080961229026295952) (lf 8634103146174271488052) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5973385237) (lf 7674701295563557027852) (lf 5973385237) (lf 5973385237)) (node (lf 1728691) (lf 8191237178713918963774) (lf 1728691) (lf 1728691))) (node (node (lf 6375596059) (lf 9150593952646429409308) (lf 6375596059) (lf 6375596059)) (node (lf 1532085) (lf 8412670162993851039802) (lf 1532085) (lf 1532085)) (node (lf 122060489244826) (lf 7969714098252183502870) (lf 122060489244826) (lf 122060489244826)) (lf 3178765))) (node (node (node (lf 9740061023700435124228) (lf 3342681) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100617059377319) (lf 8855446054063609479208) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027382981) (lf 8412724221582542372950) (lf 14027382981) (lf 14027382981)) (node (lf 1603338648727339076) (lf 7674638256163890004000) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 10805715081) (lf 963869285364187188) (lf 10805715081) (lf 10805715081)) (node (lf 11879686315) (lf 9150404814656219037748) (lf 11879686315) (lf 11879686315)) (node (lf 14966972619) (lf 7969786148149640167432) (lf 14966972619) (lf 14966972619)) (node (lf 110620845065368920025317422) (lf 7305766430581369323562) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 87970997764232) (lf 8043600157037493141532) (lf 87970997764232) (lf 87970997764232)) (node (lf 3557072917) (lf 9150422830154240180278) (lf 3557072917) (lf 3557072917)) (node (lf 103367511405016791359471638) (lf 7453160227091591118868) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130743) (lf 972881980096708670) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214830097) (lf 6862963506918730334248) (lf 2214830097) (lf 2214830097)) (node (lf 140200551866543) (lf 7896161338824648720460) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690034767) (lf 7969786155846221561878) (lf 53332690034767) (lf 53332690034767)) (lf 3162391)))) (node (node (node (node (lf 548899) (lf 3227943) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 7822239234749645635624) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 9150593979034708475980) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612367) (lf 909809595080851478) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 112711552868493) (lf 3359083) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727112241161) (lf 8264952087519248678956) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 9372026973210245202010) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 127008828350631) (lf 936836690403262496) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1220629) (lf 1117010364392734806) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 8265096207105371308084) (lf 11879702699) (lf 11879702699)) (node (lf 16174948557) (lf 7453160222693544607756) (lf 16174948557) (lf 16174948557)) (node (lf 8855513644349823500462) (lf 7453340386469849055280) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 120409073868947) (lf 8486421093999130017820) (lf 120409073868947) (lf 120409073868947)) (node (lf 135801968320663) (lf 8265123229802647207990) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769429) (lf 7674638249566820237332) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563509310) (lf 8781623070961850581072) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 4630585349) (lf 4630585349)) (node (lf 99517145063587) (lf 8265060171711282511912) (lf 99517145063587) (lf 99517145063587)) (node (lf 117111747289283) (lf 8855419056655101018196) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 7453223280784909303834) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 647215) (lf 3424627) (lf 647215) (lf 647215)) (node (lf 96768365985928) (lf 8486421102795223040044) (lf 96768365985928) (lf 96768365985928)) (node (lf 5436448843) (lf 9150666049822886068324) (lf 5436448843) (lf 5436448843)) (node (lf 66527500754985) (lf 8781505953182282924068) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136283269) (lf 9150341751067296202780) (lf 117110136283269) (lf 117110136283269)) (node (lf 91882494582086001678942224) (lf 8412697181293080428596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430150867) (lf 7453232280287582666764) (lf 14430150867) (lf 14430150867)) (node (lf 132507124760752) (lf 8781560002974881234992) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 88521223348365) (lf 8855401011470265925660) (lf 88521223348365) (lf 88521223348365)) (node (lf 991273) (lf 8634112154473037873206) (lf 991273) (lf 991273)) (node (lf 1777877) (lf 936830093333495828) (lf 1777877) (lf 1777877)) (lf 3260675))) (node (node (node (lf 7231862348606289805445) (lf 3293511) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 8412679160297501147176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 9371981933915436531796) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504023779) (lf 7969903251635556663322) (lf 15504023779) (lf 15504023779))) (node (node (lf 3288473613) (lf 3441023) (lf 3288473613) (lf 3288473613)) (node (lf 1053937981860438178) (lf 9371972904725949218860) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7449747535) (lf 7453178234893030866952) (lf 7449747535) (lf 7449747535)) (node (lf 129207851638955) (lf 7674755353052736733222) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 118209782210711) (lf 8043591149838238384156) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959857203) (lf 8634112153373526245428) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 7453376395475658784780) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 891817186803892286) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805829787) (lf 9150611967044938924060) (lf 10805829787) (lf 10805829787)) (node (lf 1482909) (lf 9371900854828492554298) (lf 1482909) (lf 1482909)) (node (lf 794715) (lf 7969732112650693017622) (lf 794715) (lf 794715)) (lf 3326221))) (node (node (node (lf 1122437) (lf 3277151) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 8855464068462118993960) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027382921) (lf 8855473100950141190230) (lf 14027382921) (lf 14027382921)) (node (lf 125909316706469) (lf 8781442900588476366880) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14027071633) (lf 1053941277911760948) (lf 14027071633) (lf 14027071633)) (node (lf 11611234445) (lf 8412553066105004310580) (lf 11611234445) (lf 11611234445)) (node (lf 16040845519) (lf 8781505937789120135176) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090831) (lf 8781505956480817807402) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 118757994446984) (lf 8633895967397272535068) (lf 118757994446984) (lf 118757994446984)) (node (lf 99517816152213) (lf 8412634131997808754742) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 6125012668180596998164) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 7969903275824812474438) (lf 16577781975) (lf 16577781975))) (node (node (lf 123705863954589) (lf 9150359772062875484200) (lf 123705863954589) (lf 123705863954589)) (node (lf 860289795624386718) (lf 8486457149184428113996) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 52232909938767) (lf 7305766419586253045782) (lf 52232909938767) (lf 52232909938767)) (lf 3293463)))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 8412535045109425029160) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 8855473095452583051340) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918371161194702) (lf 8781587010278994346006) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 774704907479523460) (lf 3539307) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288670217) (lf 6863008545114027376684) (lf 3288670217) (lf 3288670217)) (node (lf 129206375243971) (lf 9150612004428334268512) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805189808295) (lf 1071944679627227168) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10537312403) (lf 6346436651858344083484) (lf 10537312403) (lf 10537312403)) (node (lf 11745452199) (lf 8855392017465150701620) (lf 11745452199) (lf 11745452199)) (node (lf 132505178579089) (lf 6125012663782550487052) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 855780693203468336) (lf 1974385) (lf 1974385))) (node (node (lf 981886983952621714) (lf 9371864809538799108124) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1107986125593821334) (lf 9150566945342316298294) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509781) (lf 7674701299961603538964) (lf 123709622509781) (lf 123709622509781)) (node (lf 140203773386943) (lf 1071975465952804952) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436579) (lf 9150503887250951602216) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369609413) (lf 8486511196778003169364) (lf 15369609413) (lf 15369609413)) (node (lf 123709622460577) (lf 7453250302382673575962) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1433745) (lf 3375481) (lf 1433745) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 8265096202707324796972) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 9372063008604333998182) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642281) (lf 8191264186018032074788) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10256777031044682629126) (lf 6862963500321660567580) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97318390276241) (lf 9371927873127721943092) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698602707) (lf 7969759128750899150860) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 8781587024572645507120) (lf 974899) (lf 974899))) (node (node (lf 720662262378037388) (lf 8634058096983858167836) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1414164371814629418) (lf 9150639002936354357302) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 2040025) (lf 5903651740395191353366) (lf 2040025) (lf 2040025)) (lf 3482023))) (node (node (node (lf 581639) (lf 3178833) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 9371909852132142661672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893165251) (lf 9150666041026793046100) (lf 13893165251) (lf 13893165251)) (node (lf 15772475619) (lf 7969930273233320935450) (lf 15772475619) (lf 15772475619))) (node (node (lf 5435957257) (lf 810733703893778460) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 7822239241346715402292) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 7453223270889304653832) (lf 6375989319) (lf 6375989319)) (node (lf 129207784521898) (lf 8781559997477323096102) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14563860629) (lf 8633886960198017777692) (lf 14563860629) (lf 14563860629)) (node (lf 12148170899) (lf 8855491096656953032756) (lf 12148170899) (lf 12148170899)) (node (lf 117112082825364) (lf 8191264172823892541452) (lf 117112082825364) (lf 117112082825364)) (node (lf 8523800663) (lf 8191264200311683235902) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671579287) (lf 9150620974244193681436) (lf 10671579287) (lf 10671579287)) (node (lf 4228341815) (lf 8412724206189379584058) (lf 4228341815) (lf 4228341815)) (node (lf 794709) (lf 7453250300183650320406) (lf 794709) (lf 794709)) (lf 3260687))) (node (node (node (lf 11342585993) (lf 3375461) (lf 11342585993) (lf 11342585993)) (node (lf 8486322021408760414342) (lf 8855473075661373751336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564237449) (lf 9150666042126304673878) (lf 14564237449) (lf 14564237449)) (node (lf 125909249589412) (lf 8191210140623480274976) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1543675923) (lf 954863185621057590) (lf 1543675923) (lf 1543675923)) (node (lf 11611185293) (lf 7822338320538517733428) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192781) (lf 7674755336560062316552) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 7969885246033140170794) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 50031738724379) (lf 7822257242551085383708) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405351) (lf 8412670160794827784246) (lf 3691405351) (lf 3691405351)) (node (lf 135804653068439) (lf 6125039689778361270292) (lf 135804653068439) (lf 135804653068439)) (node (lf 2039929) (lf 8781587036667273412678) (lf 2039929) (lf 2039929))) (node (node (lf 123705863938193) (lf 7822230227550390878248) (lf 123705863938193) (lf 123705863938193)) (node (lf 1144019320927797406) (lf 9371900864724097204300) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 105785658228184424395685918) (lf 8191210135125922136086) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244315)))) (node (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 9150404808059149271080) (lf 29140078370853) (lf 29140078370853)) (node (lf 8338874188302428700867) (lf 8043744303011894837332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371954918370892693662) (lf 999881587628425238) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 918828892453707908) (lf 3342703) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 92919941079177) (lf 8633895976193365557292) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314768067) (lf 9371981940512506298464) (lf 129207314768067) (lf 129207314768067)) (node (lf 1108012517094375590) (lf 7453250307880231714852) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 117110136283283) (lf 7822176177757792567324) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 8265105214304626065460) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353681) (lf 6125039685380314759180) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129454063665) (lf 7674737344151785357360) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15944730714125) (lf 8412670146501176623132) (lf 15944730714125) (lf 15944730714125)) (node (lf 3691421737) (lf 8634085132875273601078) (lf 3691421737) (lf 3691421737)) (node (lf 15101272279) (lf 7453376399873705295892) (lf 15101272279) (lf 15101272279)) (lf 140203706269886))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 125906229469349) (lf 8412670153098246389800) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369543813) (lf 9371954912317672259668) (lf 15369543813) (lf 15369543813)) (node (lf 123709957996704) (lf 7969786158045244817434) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1695879) (lf 3473785) (lf 1695879) (lf 1695879)) (node (lf 90068884532267569981440010) (lf 9371900847131911159852) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936861435992506508) (lf 6124949611188743929864) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1925227) (lf 7453250308979743342630) (lf 1925227) (lf 1925227))) (node (node (lf 10671546515) (lf 8412490002516081475612) (lf 10671546515) (lf 10671546515)) (node (lf 797232803100295312) (lf 8855446060660679245876) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569875) (lf 7969786150348663422988) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 999895881279586352) (lf 2023635) (lf 2023635))) (node (node (lf 4228128799) (lf 8412724189696705167388) (lf 4228128799) (lf 4228128799)) (node (lf 12550824091) (lf 8265060181606887161914) (lf 12550824091) (lf 12550824091)) (node (lf 122610245066955) (lf 8191048005539336503318) (lf 122610245066955) (lf 122610245066955)) (lf 3227913))) (node (node (node (lf 1630343) (lf 3359063) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 9150566937645734903848) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503843527) (lf 8486484176279750525014) (lf 15503843527) (lf 15503843527)) (node (lf 15772442787) (lf 7453232291282698944544) (lf 15772442787) (lf 15772442787))) (node (node (lf 9731940489) (lf 918828891043889196) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 8412535051706494795828) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 7453232278088559411208) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574823) (lf 7453277332776530870314) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805747849) (lf 6863008536317934354460) (lf 10805747849) (lf 10805747849)) (node (lf 12550824083) (lf 9372062981116543303732) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 8781587004781436207116) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 8191291221909447508030) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966579351) (lf 9371999917527620468764) (lf 14966579351) (lf 14966579351)) (node (lf 96114251522628260181950494) (lf 9150620990736868098106) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 696349) (lf 7010555464011580047382) (lf 696349) (lf 696349)) (lf 3195157))) (node (node (node (lf 352267) (lf 3359079) (lf 352267) (lf 352267)) (node (lf 2751782949) (lf 9150638995239772962856) (lf 2751782949) (lf 2751782949)) (node (lf 114362498449544) (lf 8634085152666482901082) (lf 114362498449544) (lf 114362498449544)) (node (lf 61029942616103) (lf 7969885240535582031904) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10403094675) (lf 1117004866834595916) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 8412634130898297126964) (lf 3288719399) (lf 3288719399)) (node (lf 12396716473473078755344) (lf 8781559980984648679432) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 131407411994831) (lf 8191264189316566958122) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 85232590957989897477251082) (lf 8486340029205837201436) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 7986405415) (lf 9150539923744552026166) (lf 7986405415) (lf 7986405415)) (node (lf 9076798002144061571222) (lf 7453223277486374420500) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2040054) (lf 1071965570348154950) (lf 2040054) (lf 2040054))) (node (node (lf 2617548835) (lf 8412526037910170271784) (lf 2617548835) (lf 2617548835)) (node (lf 4228259873) (lf 8634058123372137234508) (lf 4228259873) (lf 4228259873)) (node (lf 123710025195679) (lf 7453376400973216923670) (lf 123710025195679) (lf 123710025195679)) (lf 3211553))))))
set_option maxRecDepth 524288 in
private def p34897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15403584650f7619ec461880a8bdf01fc15f82bb04020b5c82e8e9a87bf17c42f7883d07bd444e02f8464a2230754310510f8ff20afa886c61d0c3e14dc2e550938dda1e7a3fcd0930ff144261429108a053070c1be9028a2170fec76f510985163392882c3fb07fa39925b1d107220a17245cc83d916c60f143a286d6a20f0de41bd8dd0a20b17245ca4855907e2152881c50f0979440646187f2a1ff03dc09a50fd8042112287dc0ff004943e60e880c6a1ef008c22450f582820432879c209049943c62308580a1df102482847ad8f5a0afa876c7d7016142de02a90b6a1d716cc32150e981e2137c06350e781e2439627080c692bf0f6c4af50e389da031a870c5190c85437e07480c68fc7226c3f149f18a321cca4f3c9e707b227c2278c45f09e143762d98638a1b7039404b448f8812123a86cc305202d214e4628852a1af0c3c063433b8676031a86ac047013140fe058903f026d434e07190d2950729dc53e86e31505434e02e8311018d419e0e2807d20cd4346022809ea19f0de480b506781f60e0483350cd857e002c0bd50cb8a22031a033c0670f7e206a3e8c0b10fa2230c42b84faa193145c06350c786360b523edc7db016143160238096a187014409b448f8d82123a860c6291f8142fe3e880b0a17b0144035501980d621c43e148c7a032096241ec83d016122b646388ad0e7542ee0288281005a018a032c05100c9412631484fca053014482488711026095c00580032051412602887c30fde412241ec7d7113620f285cc2d7067d42de07d81c300fe0ecc1c0817b213a42d682087f6a16721c440f50b183ba0e4a857c3150e29214641f8850a15b082c12450ab8fa602c27e0c0b109fa3f043e850a9862a1caa853c049214b082412450a180a2032c85050a3816a0cfa850c08700ca427e3df87caa13b03ec09a42b787660ada469c05d11a5426e0ec87a8a1330c4419f5097919a20d64638834a12b41044005093913620723e7c85d107e1f3a848c2b9211f021c846c81f10e21f32845c0e305e60cfa844c0e305e64172807c211062e0b52469c311201d22ee820881a90eb22f445d47d98fb202c2431c86310ea234a843c39d152542161338392906709ac1c947b98f7220ca841c7570bda1e3a840c32107e941fe1a883dd077140ee070903aa0fb12ec04d48c9919623247fd507b83ba0fd283cc4e3018d41de1b38226a0eb13bc30e507381be4152838c0b5202541be15c87ad81621eb440c506d9186205a835c8b5101d41a640087bf916a1efa831c055050e418a833c053016240fc09e5065919620ca823c819208e0cba831c02b00c51f2646287c8a0c33eac43b505f8cd2408639d902110ed41760228096a09b01fc02a8203209a0ae4406905b918a206282cc0552099415e023809aa0ab00ec04b47b590a202c43da87daa0a71f5405850518162114c3ea884b916a212a405c80b2099413e4098871109d41361018258a097014c80ac02901964052824c063000204d2823c8c5104d41160e983f4a0871374063503da07a02c2820c8b50fd540fe3f588b50fa940f63eb882b9fba04d23d9c7b3105540ee0d790128fcf230c3f347a580a61e9280ac063016240543dd503991361fe281bc1d907e940d618c83f4a04b40944055033838604d2818c8c3101540be46287f4a01702d480547ad918a1f4a3d4c31307e91e9607d80b10fa21f4c3ea87a50f521eb43fe87f50fd607ac0be85e5026d40b63d687bf00d540ae3f6889b102140a609a8063204f1f9c812c8c30f75408e46287dea043232c455501f8f66204a80ec31d072d406e4668891918e224280cc81301621ecc3ec425386320b42125c24b002e094a054c0ab0152405e1018256a02b230c3e850138086025a808c05d063a403e1048272a01b017418e820904e9229e46887230f6f1edc453500b816e0fd2804c74d0f1a3eb67d6877aa00f00640118248a00b13cc25e500389d618821f9c4eb0c710fc61f980c107e14006379879a8f0310d42a8459b8b361e02109c213042a1d227ffc5ad0ef93ff60a483969ff71d343c7482f918e20ba548c3ab152121067ec80248f731ee44204ff98eb21e3a7fbc52f0b3a3fd60928552915f22bc39d4ff38ec61dfa7f8c0ed067d217e465885e906322f44184fef803e00843304fed84320c6c1674feb86320b327f4c317059d3f9e24c84bc9fcb1e2c39088c911962282175c20b05d60b322c1c4150b053f8e27284150951305e60b86a50d62306260bcc1b0d4e305a7f0c4eb03be15d430c4fdf909a3f7644d87ec9fb702fc0124fd9841a083c3a44fd78e561ccc18a8fd589de031a7e9c1030a813f4639e87430afd3f3e2708fcd83aa18627e5c7630f0521a646188689f9302cc05d81fa9f8f16c43c24fc5818207ea7e1c0ed06893f0646188569f7f046411980248b071394250457d8b061cfc2be4fbd847e19e230dc4670af9185e30d80c30c2d3eee26e84a09f73091c11b80249f6f0c6c1684fb584220b327d9c8b910f3231c43c4fb18e8e1cfc13583969f5f141c28d80c69f5b22dc7d5c8cb11913ea63a1873f0d3e1a6418f82729847308c61d858b18d1308e2c6858f18453e9e299853500493e9611d824314093e8e19487269f430d441eb83b69f3f084418b827a9f3b0e941d78a150b1a28427cdc3a5075e28727ccc32905c1) (ReplayFast.packedGroup 6 0x227415c881b20b61f84835882704ae0cbc848837d073a427407c8111007242840ac8e0ea1431c7c34181591bfa38242338dfea13b05646b3509184060bf415c881b20d6095c0cc907302b20df46b3903305ee3732846c37507620fba833c0e520f91f4e100802d209506860d087d2903f00cc1008087211a0ae23e9c4011cbd1ece16b819920e5068603387d31a5e0b6c06781a120ce057c6c1819f01f200c404387cb0fc241040ac8dd1073f1fb41cf8110834334bc06782db05fa06846c1819f0062021c3e587cd0f7e1ecc197881f00c6337a847cdd1073a1fb240fc0e700b2074c40f41a19a5e033c16d815f19be00a403187bd0f92068404348c38052070c461905d099a133c1ba8ed31dae1e5c1fb47eb8fd62112833c29719bd418e20984110e9102c61ba81d302b2374402981c301621fb282ec063204e1fb23e9c7d319be0a5c3e98cdf209a415674d904f8366011407082f7012d413606a82fd005a0b64100904b8572231c40d47d58ed6180c3cc47d38faa019c0d987d2a0931e1c3748ed6a0670bf416c882b806e405a3e9c15f1b0600ec07082fd20e6026416b81591ba21f4c06e8ecf09763b2c01c882b202f08041b382b9044e201c40d4fcf833e0e627dfd06b10313e7e16b8248873303e445a439187221d041cc4f0f85fe029c06e8efb08ea11bc7788f011dea101c341825d1197413c22948c78f7e018a035c05100d50f7e0e683de8f4b071c3d248c580aa231a461c07b209522f60938fbe916b0c1c88742b780fe0ada459c4cd2091123e040848e91630c2c83348af80f64282455c1bd21fd22a602f90e8913f06f4861489d860a4132031c05100c501a6028806882f701f40bd425780aa095a045c07b01150af603f82bc857301fc15c417d80fa05f2229c05708a5021e03d8086891b0204246445180ae114222ac05708a905fe03e817e84b7015412d425f80aa097a12cc05504b1097602a825c827b014c09e413780a604da09cc053027104ee029813a826b014c09a448b8102122a044c07b01110afe03f82be857701fc15d489b917a22ba441c8bd1105218645e886090f722f443d47ab916a1eaa444c8b51111201e45a88068fc322d43f04845918642fa3d1c8c30f45210e42288429077211441d4825908a2092205c8a9081522564548894910b22a444247b191961ec2447c8cb111d21fe465887e907f20fc44f488d907e2232439c83f10e5219e41f886690bb20fc42e487190e22272445c87111152026438880890df226c437486591362192401c89b10051e9e46287a6900b2314402473b91661cea423c8b10e751ec6455873a8817211c20540118f6200423d7c7af00211eae3d580108f4f1e9c00847a38f46004240cc05521b11fb607d805320651f7e0dd90168b371d942cd427380ba09ca13dc05d04f509de02e827684eb017413a427980ba09e20a8c05b02a11f5e02e8f9e8fab0a6476a40b18fda226c3eb80b08fa7074c06f81c300a63b0417e807f0fa6066440c82b900061f7c45a87d50161206602c8819118a209c197881f903e3b523e9c0df05fa01fc82a87d305720804415c2f71d351f4e0e98053103223143e980b18fd602c240fc71b0e3e3b5c7678817864241e23f5c059098e031c1908ed7099e136482e47df81f6070c02987e10fd604441ce909c80cf20ac0338ec50fbe4474787480f89ae3d4c2378f4a8fbf3ba41018e4300fa3c3c17f81531b2a1f7c6a280cf05b600c40cf90908fbf390c0a98d9501f23ba4101807d1e1e0bfc070815919d60354015815b20c63d543dd87bd1186231440b87df05720b5c16c8eab008a1fce04b8199050f151c0894067905644143f9880f00ce3f3c847911700fa0c041d98203057e207c14390ce903f0c04669881f1981423e03e83011d7e337c72f8d2f076603540ce802905b6423a033c06722154066156824880cf054c180807f203235cc7198ccf1a3600ac10180d5050e0b6c03382b8a03301fc0a98301038a0ecc80c8203057e206c45a9124a23333140cf8cc0a03301fc6978d8305b603e40cf82bb0ff205ea3f9d1050fe6203e71e8ec11dbe01f41d9830b0406203a80bc07d01f2066c0bd47f38fe6442a409c65d00491fce18091050fe6446402a9129199e035414390172032204a894c20300fe0c041d9880f857e206c45a880ea24f0354816c051205a206a3f9c07f0602441441587f30406054c89288b510360afc1d98ccf1ae6448c8129016a24b0c04407c80f202f01541bc9109202d448e06a906280cf015403347f381c201fc18091051056337c719805101aa07141d981531b060a5c01580f900c61eec46187f3102e05ec0cc85eea20b20ac0ac91048b4b1694890c7650ef9207e06782db033a207a88fd11f033a066c684511f9a46067c6bd481f80fe0ecc15f881f10e21f348878001010d433e40d88b5101e015418090cea21f01fc0e283b3221e05ea88cc3ff1cbd43363148ed28feb01fc40187ff1136231440e87f52199423e84782ba905744647628f0f1c863ba44158df0a23b1004738482b81f6070c17f805506fa0a1480b882b1021446e16b903aa2330fec71e8ec11dbe378c03e83b30616080c15f881b116a1fac41e511787fe398288acef508de3bea82ececf08de3b327e7c3ff1c5120f60e2805507024272405c6351f9d01ae06a806a88cb)) (q (ReplayFast.packedGroup 6 0xb5c74f8ef1009a0e7412b81fd2031003e12c800f08a50fe6277913c871b00440d082ff1c6e0a148268ce32052375c02d806703a603841fc81c71dfe3f5478181531b0e00ac89187bb0f7a40c48a4825d0cf61a1477a84eb0aea444c0108419082e05441c2c38d070a1d228a4ce3701f20a1403e82ff2292452e8278e9ea2930ddc1bf8805204601540ff8367045609643d381150c8e10943428529228f102c4234fd586423f528a2c6510dad44b603e8055004e010c022804700c6361c74f8ef10f7a03e40ff8367204620143d38115084a08aa1fcc0e105fe0a148148dd700b6074c03e805502a6361c07c91230f76440442284c7225a031c77d83211e06136c26c8eff1dea18d42ba83f91f99450e1b39141810e04443f087caa09b019c0d08011050a38dc17f9033209a070c3c1504d83a6057c6c380f901ce01f402a904d04ba45048299041026a1e0a8a0c059098e031c1908f030cfe3c02826c0e700b2074c80f87d9098e44b40638efb06423c0c23784d91de940ce1be878382b2375a008c1a104060bfc81982db0572206c83587bf01060044142881908020df47148dbb02a61e0c0ac8ccea06710048194fbf90360df47df50338022346c71481a1050a40cc667904d228140ce142815f1ae640cc8a0d04f1c5d41a631790bd20d207aa89fcf8b09b63e1a89ec797216944ee820913986fa1fb240fc2dd103d068671981a11d7d44de31781eaa26b00ac06981bb00fa0c1403187bb226a02dc6a65131a262132c02f8f1ca26b035c182805500c61eec6a68845017a44c21fcc3f903f544b689684cb00be3bd26aacd55217944ce7ec824c850f101c14350958c4e157c0f59095026d44c6266913103c23caa898c4c7099e44be06383211e5d438e33f86831e5e438c78e512d899a44b40f08efea25b131c26780c706423c0a893c83b0e7542d6190871280231004008504b8bd6179c09b90b502f91f8e2668cff0f2e33ea3d7c37507dd0cae19583ee850f1f8c3d7406b8dae194432f825080230684142801080c3103488940118342080c17e801101aa01ac03082871a453ac60a9911c9aab1eec6a6c20322591e0e06a912300c600a4684406180d6004406a81a104060bf40308153223a0a1e16d802920950186035801101aa01840d0820300aa0bf403f912705b6342488e80f90056448c0ad87bb0f7a1efc6aa903120da1e8c8119059057e3ac46a982870cf610146aa8d09098e11346a78467222635342bc8573055a35643c185490aaa1de45234eb181f20bf403f8eb1050f414c0ba82869d6319ec20284c7089a13346a78d570aea444a1fcc5b9033205f2035c06b002203540d0820305fa019c1fc90911b8a077475880b7217a1eec896d03120da449612b908d057d3ac68268e5d008a449c16b87f9836a025a3f9c17b0ff20afa1fcc06b0022413472e804501aa0684101805505fa01fc0338d7b01f2448c01587bb0f7a40c4836902304ae0ae415f837505ae44ac1d8819902ea025c42280b7016a03941fc8e83099e133474587971d0d01ae00881a100d6019a2c8cfd904a101ae06a820305fa01ac81d82d7205a0ae2035c0d500d6407c3e190bc80d7164402280e103a6080c17e825720b20dd403587bb0f7a41b481182b9057e0b5c1d8809707de0664190912d1b5619fc6d44591a09a074c10182fd212237340ad81531d6a44946bf82d701f2448c01587bb0f7a1f04818902310ca095c1ba87f3002a011c0a88eb10ab6152408a83a10b211fce07087f2a25b03e4015912b873a0442893c20305fa449c15c512581aa080c17e87d3057235fc40d87bf2245232e203868311964162885cfbf103543a61f883ef0ed60cae190879881530c8406384c709de1f640e38cfa8023068417e80670022029c06e80cf0152354c6918cc11ab2442c23a88151a9a11bc4288d4f0d06101c22940a98022037405380c903420bf403380a919a63a0c02c9125113a41641958815107e1b9c745832109c643a406351259d121a0c2378e7c81530684054904f224944a63748cfea24b44944138cc4a24b40cc66b511789be444a054c15f0342413c05450ffa1223822227c76b0f3102a60ac90911b9a40cc6b340118342080c17e80a90022348c66982db057242cc3e690ff1a46447c8438d7a8023080c02a82fd00fe445c66082db113a0ae433d881b216641043e6912502a633240e180fb026e1f642ad844f098e33cc8898405081a004401a8cf0a24b330488c90871989445e0af9116a217039c02c81d32215445e0ac911d05b6445a88ed0911a1d445e10182fd057242cc3e690911ace343c887c031033e021a885d0590cfe1a0c6ad8d4f21c70c8487150878062021a054c1a10152421c87f8cd2a20b06d483950ff82aa4362843c15f104f054c8488cc8815306841018067104e334c06f803b01520bdc16b82d920e6026c72e83cf00f20924125820f208f10dc33846e18a1e1cca17bc2fd208e0ae2054c0df05ee41cc1e583cf21d20ca402c820300aa0bf403f889d05721b8440d90b30fb241ac05481c706ea3a1c1f887970daa421a17bcd7b20660bdc72e46e1898e1b8406383211d1543a60ee90d9a1223712413c827198a40cc8278cd6a19f06cc04b50c38f2e0c841fb4827904e42fe16b81b320e542866b3909186fa40ae40c902b0fd9209e0d0820305fa) (q (ReplayFast.packedGroup 6 0x360c07c81a0857b337c3fd81af1b0603e40158869057a1fda434c3b3038a05ea2f7c01101c600d466f8ebf1c6606648448e9b005a1fec762831303a607ec3118425014a028c05380d71d9e22a431a86371d9a3b4c768855d00d21eec8368869203217ba212c1d3005a0804028806300ce360c0b081531da23b2c6e840678f7a201481187bb00fa03e41b387a3044e08ac08a82d7084a019a765c0fb0386018c82e87bb06ea1f9c83683f707de04dc1d8855f057e3b4c18487971dad1fee66f90891d3600b40718307076617bc1cfc81b057b1efc0344067812e011c76540359c660044074803504fa0af41cf8e5f07fa3b141898067100e3a6a1cfcd2f04fa03a475f815f1b0603e4018819f0ff63b1418981d3067e0d1c16b871702b237440e1839f0f961fdc44c808702f6029405380d107623b3c1fa872920910e7e07c87e120820e7a3fdc19f006203e418383b3038a3f3c0bd81fd04021fdc3fd8e9b0fc242cc01f811105760d8c7cf42bd806a004415e80b100ce3a6a15ec2bd1dab397c1fe8ec494170bcc04d850f06910af601a905500cf0a5476a403580223afc71980671cbe0ff476280351a5e0af474d82a3062603a4403c2f1067d0af6066819d040200cc16e881f010e44243e58d832082201c0aa908f044d00d60088e331d7e019c72f83fd1d8a06ec02c80b11d36080401a80a5014e036c7678edf1da60af4505815502c6374476880fb0abe04dc3f4905b05720b5c8824a0b81623a6c100803b01d238cc6c180f9006e0d9c1c690170fca0b5c404809b045612ec5058eca857b06640cd90731b060b5c0aa81631ba20af47684edf86260784873403581623a6c0dd80e900b23b7c01a83091dae44246c1815502c6374476880fb212a4132884c20101f200dc1b3838d0fba1f9488088090fbe0acc11340b18626339201acedf062606ec0748059040244246c1815502c6374476880fb016242542638034a21306ec07c838d21c71f7481191010ffe05f42e781ea9dbf0c4c0dd80e900b201f40cc819b20e642246c182d71d3605540b182011ba23b4407d8edf015e0c2476b82bd209b3b4c819c1e11fa90af607d81bb0abe189c09b87e90fe2416c43982bd203305dc2fa4edf80a60ae440d905b208242ac09b84c70abe00d601a80c69ccb06d43f5c2f520e51ebe2cc852f0f0102c60dd807d00a603ec3d290ed0fe63b4c7ee83b103c21ebc3f64067802203a402c8ebf1c66019c18981d3016234bc0b2815902be37446c187eb014a03447678d8d1d3638f615183470a12031a6c6c03122451fae0cf803101f63b4418980e900b21fac1848ed71b1a3a6c15183471daa1e143bc8a7f1bc71bbc0634d8d80620b748a147eb8386014c18980e900fa207c74d82a3067e0b5c04387eb0f8d282e3328ed481630c4c074815f1b0602c40528a0b1d363396151908a941700dc462d0bf202d02c671981591ba203ec0e181651da201640e980c7098e02c41848ed71faa138c2768ed31d9e3b342af8625026e1fc4428885d10ce115427e85930d563b52058ce3302b2374407d81c300a601640e980c7098e01f487680b10fb240e41f790b3076223142f740679d7e38cc0088ec50766019c6978ce51d360a8c0af81591b060e44883819f14160f2c48d4ce5838a0ecc183807d040200cc16e82bf1036416c40382291daa1994765846b08ea3b34767805701a2132c85540679c663b140e28ebf076600440ac815f1ba2441c6c180fb026a019c3f48e9b205e4224462c19902f51ece17a903a80cf080418380f9006e22d43d99016806b07847694027907e2052008c0111c7a01f476f8ec1060a0154033803519ca44248488de300b607740138e650376034c6c68d3d0052018c3dd88451a9a02dc4624f1d8f7642f26c6c0d30376077402d807d060a015485e87bb2062211440c8375118a039479391352032363478dc0fd02a1231689888c51e4e3c6c78e4027804e3b7a1bbd03120b1009e8488de303ba016c18283770192035c0658f271a7a3c6c78e88171e5e1a1482c8027203e06bc3e18d8d1e5700ac034481783ba016c40b4027860a227482c82d7203e025c3e1802700d13c6e18284671e5a3c6c871802f20b23c3e812806886ef42446f181dd00b6080c03e830500aa42f43dd87bd20621f24811881920b20dfc1bb81531b1a03e401587a30c9a3c3c69e819f022602242948423108e102c3418f2c9e1f03848718f2c806b0044760913d00223c3c7328ec11dbe019c01a80a701b64132462c4c709b244ba01acec11c7a42446f181dd1cca06ec03e90331a7a067418282031e5a00d478e868320b2231440684d909ae416c7978f2b057e0c843cb83b107e900d6237847108d63c9c7948f1b0c5e12d401a81eb01121f243ff50339d8242446f181dd03760164101807d060a037c79690e320662312787c0111d823c3c89ec28d1e5941367938475209a3c6a891c2dd202d4136182846f1e5a232c78e5033898e44c40638f27064211bc79784d91e39406626584cd1e3a15d47954f0f80223b7c7608e3d212205646f1438d806e06861b38110802300440d084011cc106860d08011050a0e3406a8ce320663c3a1c6c1a100220a1471b82ff209a338c8148dd7071a34d401480630f761ef481887c92046056c0a98efd1b0e03e40cf81110226021c1b183670a92) (ReplayFast.packedGroup 6 0xdde1468e5285670c14101908920e638bc16b827f05720de48854065806a0c14101801100ca0ddc1ef87fb19ca33ac66983b3116a10943fa80010f8e0aca672c305103e0f7c0418ce51ce23aac151803f1a9e05540db8cdf060a365407c8031103e3aac49582f121c604441b1806a99cb080c7e790b71b051fee04183050406067488f8cd31ce20ecc15f881b208220f40aa8dc486ef080c3d6837719d63f3c85b87fa8fff0c5419f437786ee05646a7437784063f3c85b83768f5b020c1828203033e179c675911907660afc40d9041107a054c66445e78bce057c6ca45e7860a080c1d982bf1036410441e837782b2057c6b3417fa20e2062032c035060a080c03f8055002201943d683df06ee33ac66983b3216e1fd415f8cc903d6207482d805b0c4640e4855817f098e16e42f38cfb03be3f840638cf3062a136467f437786ee35141fe8d2286ef00d40088e3302aa0dda3e8cf59060a41643418f4b08de11ac25e437787be369c7198e71060a080c03f80551b2a03e41bb8f5b062a1f4415c82d7067e0d1415187291d563d4c1c687dd2046440442287ff02fa13342658e5f03d51f4640d87e1071a3394755437787be369c6ca80f91c6639c401d8305040601fc02a8e9b05720b5c04d84ab06ee1f441a44377860a09f415183769d37207482d9039100642ac0be81eb09b6136472fc5b90c463d5c7f08f4a9c67369c6a7cd4f1be1374618a908a8fa31c5c2878f53099e1f426d3c203116a42dc07c8d839aae05546adc3fd1af5355e1fe8dc48f5b019401a82030f5a33ac45a90b701f21fee664815319891eb603280350f5a351485b87fa8f5b06cc3d643779d563d641c6867f06ee1f726a7d09119bf0a347ac48c3a082056405542bb840622d485b80f921390196008803500ca230c15d880f99d60ff466942bb860a080c15d8d45223e0ecc15f881b208220f40aa8d0e857701641ef8199060a080c03f805520e60b5c15c881b20b6410485584c7018e0aec05581df1eae133440742bb80b2131c0638203060a066483982d70572206c83590410076026415d8cdf0a1e0d1a66fc203060a0ae440d906b1a9d0aee41e8cdf03be0aec0aa84cd1b4e066c7434d4f84fa2d8a66fc19921123734707828316c70de440c48c380ca066401a8305040601fc02a87ad19d60ecc0e282bf1036416c82090ab107a131c66488b180b643e23d6c035060a080c00887ad1a8a0ecc15f881b208220f43fdc1591a1d1eb61828203211241cc16b82b9103641048358159015620f48838dcd04fe2062055d1391be101960cc8035002201940558cc105ea019a055c3df062a0c14101807f00aa02ac27f8d451ab60ecc15f905b215613642378d4e81570c54182820300aa13fc0558d5289ff06643f543df838a06ec73842bb9ea63a0c41e819b1c1205546d24067833241cc04b8cd30086066c662406580220c540608305040601fc02a81fb00ca18d40338ceb19fe33ec1d981c509b61eb2033c011062a03040fd86350f3e0c1403f805502b20e440338d451ab6355c68783b3220e2d8c26d83df1161019e01d850d0131019606081fb00220c5403f806501560aec675806719fd0aee311831520e600ec16b8099057212ac41084bd10ba11ac27c84cf09963dca032c0111aa60bd403240ab80fe35146ad80678766071426787ac80cb33dc8398d52806b00447198ebf006a337c0338d2f057613fc05580651cbd17be2e9808880cb06ec065802900ca1ef43e087c910060ace04481b18bb207aa055c0111c663afc01a8cdf00ce34bc15d84ff019600a43fd81b1015601943dd87bd22021f2404382b302f603ec0a98dd08363004475f803500ce34bc15d87fb1c66337c0d885ee8ff738cc66f8d8301f213fc06580290ff61ef43e4902301121774089489f8c8e19aa3fdc0cb005201922f7c0ed03a607ec27f8313019600a403287bd0f8a1f2442e808705ae0cfc1a2827d0e2e17bc28c8ece8bdf074c0fd86230196230c6e884fd00b6131c06344ff8626032c014805100fa06640ce819f1cbe360c07681d303f605840a98ed11ba2070c07d80650f761efc3f387ed026e0dd42af83f71da61e5c31a8ed71d9e133c1849052857700d466f80671a5e032c0148ebf1c663b1415d84250f76019215dce331d7e00d466f80671a5e032c014801100ca067472f80ed03323b140e283b3060e032c028807d0f761f14836884510ba0aec16b80850bde0d1438b84ff1d9e1ca476b84db1da6075415e44ff899a13fc769862303aa07ea2f7c0ed01820c5476b84cf09b63b3c76982bd8c6a07ea033c03519be0044033827d057a0c4c149908b1d350af676a8067006a337c82782931d35019e00880e3006a337c7198ebf00ce397c06982bd00063b1418985ef005a00ac74d8d83036a42222f7c0d30376014403e80630f761f043df87e72202200c0f585ef1ba203ec44f87ed02f605f42f2837507623b4c3fbc1e107dd17be02d81dd018e131c82983091dae205c7ea90cd1d9d000e21287bb00c6000400188b4884b0ecc183910120da21a400582be857b038c0cc819b1b06010c0d0c2f5012d019e00880e3006a337c75f8e330bde0af47628313209e3a6c01681a1014a019c0d78d83202e0b5c155833e80cf00b4100805100d21eec033906d1b06446c15c41a180c61ef48118425035e)))) (q (q (ReplayFast.packedGroup 6 0x3d4c0ce828b21220a0c8348df11b2a055c7aa4065860a080c1d982bf051640b2001c001006a0a2c00140279a1e3f3c6b34003800200d4182820300fe0154008800300ca07141ef80271a8a00a403187bb0f7a40c483687c92046206482c82bf0eba0ed40ba817902a602243d18d950c9a044c2948423108e102c3418f58804f07141ef8305040601fc02a83230106009c81d8d9501f200ac03187bb0f7a40c483687a32046206482c82bf057219343ae83b502ea044c29487b110460e341714065802200d40008003060a080c03f8055015240b415f83b3076a351401480630f761ef43e09031108a1f24811880310324164263875d00ca36540a98e71033a02240f584ab0c4613d47a985210e520fda032d10100c902a600880350002000c18280a9004e02b473882831b2a010c3fc43f79eb619fc7ac428381f200ac0cd80630f761ef4818902322562062056c05b060a080c03f805503a240ec6ca80f90056018c3dd9031108a1e8c82c84c7080a11340638f4b062a11947ad857509b63d5a054c30504060ecc81682be80cb03e40cf87a302fa0224089864d089a14b4211914680070c1410180a91be20ecc00182bf0332206c3df90bb00c63734014806481530c148144065a112343a013c2d705e61f4c7554001806a00440008027199e0ddc0328dbb015202b407481dd06260c141018e5302b238a40e08e510506206482c83750cfe0fdc3cb8e548bd71c0c3cc40a981d23b5a032c37701d20c1410180a9037202b40e58e5100ca0a0e189880d102a416c41f82bf05720ec416b83f5068a1e1c3cb87170dd23952054c0e900b20c4c182807f00aa02a41418e2906fa2064408901f1fba200c3ec813b03d617ac72881e11da90a0e07480590626074c76a40a9833202a468d80e906260c14101837d10320a0c4068e2f20b60a8c7cf40a9860a080c83982d71f7e0ae2032c37d1031009e1898027016a02e407480e301da03c46608cd319ee06740328cc9084a06ec1828d4d1d8a1ff426784cb099a07ac67f8cf319f6188c2ba87970c3d01960dd8313060a080c03f805501f61fcc1d883ef07ea0dd43f68fdd21da133c3f1402780ca1094032802719a606ec3fa8cc903ba016c75b402780ca10940328cfd00ca33c40e38cfb015a0c1418987f519920774101805b00fe01540138717068a0b5c15c889d216619fc0548cfe804f0c146a6885719f207ec76587870f2e33fc33f86e5004e416267cc6230c6a13f467b4cf1862601943fa8cc903ba016c76a481f83ba0c4c182819902a6056c662911919f203e48448cd704fe00dc1b38d4d202e1f7416b8115012e15240238cf08feb4244212c28d19f901961898305084a020c74387f503ba383440f8ecf00ca06ec837406584fa0c1402c820300fe0154032833e9d9f07741898343209a39721a1c059054605540db80c712560bc41a186ef0da938360418155223d1fd67438313060a421c40f8e0d1d9e09f418282030fea44e2767c28d1c1d3b3632886709c1b3b341898305040601fc02a908f0546424484e81e11c1a3b3c824509d9d9a016476a508fa1223732843c19d1b8a4244837c28d1d113a1e0ac8313060a080c743827d02be0cfc16b82b9103642cc82087cd221e415689c8d669d0f074c18983051a9a1f1c415881f1b4e3734151815f067e359c16b90869057067c0af90a0884b20ac2128e870f4a20ac7438d23209b06ec76b504b8dda1b52743c1dd00b20c4c182820300fe015406384c71d0e09f480c81bb20931f648598f9fa1720ae2743c05903ba0c4c06384c7060a3b5c0dd81c71d0e3f5476f84eb1d163a0c73e868520b2205441f86e70e323a2276bc05903ba3ade1898ed4884b109488e87a5851a3562212cecd084a3b5c3d280b11da51e9680c805906260c1403f8f9f03c23adc3d280fb209607ac89d88009d6f09fc0588eb6a03302c47f0c27f1cb93e7e182807f00aa031c263913b20a53b5e18282030332019c84482d70572206c82091391da709fc6e644259d9a01641898305040601fc02a84252122371476a81e11c1a3b4c82987d921da41ac85988711006206415f82b903d60dd41d882d70c520fc41a290ff0f0e1c5c39486e91c213b4e0f08ed29dab031c2638ec4884b3b341898305040601fc02a819900ce109416b81e10572416c85590911da73834767c4d7099a37fc23790fe9d9b06ec0e18dc4905705644154ecb87960fd2762c305040601fc02a90530fb241ac85991249057074c1898305105606646d38d0f035e413c6b38dcd01f209fc75fc38d1d3735343ee4da783a60c4c1828203038603ec3f983b107de0dd48158da70fd920ae0e98313060a057c74d8d0f1ace42248398dcd05ae09fc4154e9b860a080c02a81c3084a447489c8da784fa1fd63f4833f20b60b5c15c442580b201fc8398065818e0b5c263906e800300d4182820300fe0154008806501d2038c07680f1199e33ac6698cc107be33dc1d9819d0fea1fcc15f842503d6000482d87c7215613d40444065806a01947218da7199d0a0e182820305ba0ae440d906b10320a0c7294da79b4e397e1fe8e2891570c141018055115600dc07b87e90fde408c82d901f02220ae410f881899cb38cc1bc81af1ae607246724da79b4e38ce0ac8dba9b4f0e040e48ce51b07057c6b94ce581ee04d43f7901f1032) (ReplayFast.packedGroup 6 0x11d47ac846f1e8a232c7a541a1a16e05546ab417f801600d400080a502be054c0d840278016043c01a8001014a004401387fb02fe079c691417f802200d400080a500160664844817f19ae09fc141417f84060294064810f004e019c16b82b9103641ac0cc8043013242240bf8eab04fe1f420bfc2030572206c835810f004e1fec0cc8155034205fa013c1990f5a179c66081b106160a0a005c0350406000405080a501920044005830d004e0ed41fb8d951ce203e406d8f5308163aac13f838c881700ec1518a0a871b00ec1018055006e405c1c682d70fba026c3d184bb1e8a11bc2038f4a87ef080c45a80f91ab50ed615d80f9116a35140668e70857735ec0668d08804f00d4101801100020294005830d05760564013439984060972013c0271a9d0aee10182bb1186206c85f82b8861b33ac1cc8cc4804f080c85b802680170664005830d223e42241da819b1fc10ed613f8d7e861b002c0cc87ad03420c2c0ac8cc0861742240ac827f19ad068610181b10342080c844907305ae0ae440d9041015620f476941a19a8a068468741b1840633ac66481a1876620f445d82be8017066414181a10f5a002c844815922390686101825d0361002e14181990f5a002c0ac81a08507080c675825d87660de488582be8343423c0d0911d006e41cc115c2d7202d081e662819b19a508166e2819b1acd06c66ca819b1ce106866758cc901530e04815400b8bce3312000c0350022000471b80a900160a2c1028d87040e068469a802900c61eec3de87c10fce1f2440191390112375c0a98e61037606c2114c6f90f31068610382051b0e0a2c1898e3701c606840d78e61217a06ec03e80550f761f043df87e7100644e40f58dd700b607740bc84c720a60c3478188171faa3bec3148efe840f08146c3828b1c6e06640d08d35005206740318e610f761f9c0a9840a83430a2c71b80e3225a0682102c28b1c6e03e401580630f7a1f2481182050226081c69a85dd0111081e71b828b0056018c3de9023040a000c74f87bb0fce44e46eb81dd0f7e0c4c03e805501c64224179904f02f2398426381bb20a60c341a28ecb0df23c0a102c28b0056018c3de88050332067c69a80e3225a422404b8e9f05ae07fc83b400b8152000471b803500223c04774830b05160de48148dd7038a08146c382071a6a00a403187bb0f7a440481887c904ae002c11485ef02f908a60ce81531cc1081e185828b06f202bc74f82f320760a0a102c30b05160de405790291bae071403e8055064603e401580630f761ef48809031108a1f24811825704ba131c10382050cfe1a047818315045234d40cf817d010e044c29382e1104a1cea114c05b01c60ed2057c1ff2176409412b40a9800200d400880a907be0c4c67180e91c6e0fdc69a80af067e08a4115440ba272375a115c3d1079a24ac48c83ab0dae24bc39e877e8453067c0ce8d8702be3982057c31305463a7c78080af1bae113401981ff01d20d9c0cf80030fca2024445822704560b5c33283451de21c5c23b846b1dfa3bd43bc86830d7902be1518e9f006607fc78080e906fa44e43f487ef0fe2201480f885d04ae096c05786831dea11bc77d846b1de2199425a822909f60b5c38b834487ef338c71b83f70376070c3c18e6087ef338c0588e9f062603a41fb81dd02f213fc205844d82aa361a205c4c703fe0c4c03e805501f200dc1b3838d0fba1f948808845101205ec186822707623c0c16b83f50df20d121fbcce31e0202c474f81ff062603a402c8dd701f60df489c87ef203e095c12d830d0d063c0c77a84ed018e07840e98eff1cc20fdc84a84711df90fde27f8ce28153000401a80a907bf0a3478040a980023ba40088ce301d238dc01a80a907be3a7c151880687bf0de40e2830b01d2016403e805503fe095c408901f1fba1f6441e84c71bae0ed61fe90f91cc102a60008ee9006a00441bc8e37062a3c0c0548e9f02ea0a0e1fe8e6082eb0a8c0ac83910daa286a054c1c5061601f402a81ff04ae407c3ec84cf09b24452001c0f90719000601a80110002000c05481751a360a2c0148313060a018c3dd903110320df41418dba82eb0a2c0548175076a1eec85d80631c5e00ac84481b51ae50ed60dc8313060a35320bac0e306263c74182807f00aa40c44228819098e0df40bc8dba81530a2c05440ad89d6444a054c0a903720c4c1828d5481530a2c0548313060a02b40ba80b51aa905d61018305205a0ae418990bd0f7605d4141c1dd1a9905d618282d7217a1eec81890590f82200c3de87c900aa01fc422911d076a00a40ce81eb01120d1427a90ff0e524244707867f1c2102b60548313060a03b40e98d4d1d8a1eec2638063005205e488e40a981520a2c18980e3060a015403f80ad0f7621142638179040641b415c82d7057e0ec481887e710320dd41da8175050641520bac31302ea0fba1dad0291b8905e602d81dd018d05d60da9070815b0a2c85e40a986260c140e980ad0f76353414080a8815b074c0718313217602a476284c7018e016c827908e815309f4147908b1d71000e0008003006a02a4721828b1a3600a403187bb20622d8a054ce431cbe390c182820305160de440c880d203e416c3e182b900c60b5c015903b1ae501963b586030f39000e00080350022000c07180ed01e20f7c0328d451ce2)) (q (ReplayFast.packedGroup 6 0x31a186c3210e1d0c2e21084bc857f16a431c42bd88ce154215dc2c70da50ace3288672851f21d444942878a3e031a141c4e90e1d097607080c684b300541244257894a12a420784c4840f095c0e1820684af095c6dc81cb1c8d095e0e481c5039a36fa115c0ef0579081e0e381c51bed08160e681cb1bbd06ce78a81c91bd106c60ea80ef21c906860d1808682ff195c368417580760262089c3150e52138c38740d383ae04140c840b186f604d2055c5b30c8102a63a48fd9004a194c12840a78a6e17e42e240a581fe073c0d48190814306440c9810b0b89022e16c820105ed019e32f881280ab1a2c3488748806f19843a4403586260d12013c76d0f3100463018638801712f404d40038832105c3a44001802200d400080a50016000c67180d301ae032c7308efb1a6a1ecc8a58d87005607fc14080270626074c4548ef51e021a0c034902504b1009e14081ff1b0e00ac77483791e1e095a001c00b0002028405180a5019200d400880271cc2033406d8d351df6000c0668e651a69000e7308e3700aa361c20580f903363a7c0ff803700061f7488090310f461f7c0be852d04fe07fc12b82590c9a0d441bc837f224e0eda013c15f006a0004064800b004e34d40688efb07be016471b80a3014a00446c3819f00ce0c4c0e9808b1c7a3a7a045c0f903fe000c3ee9101206205ec846825680cf002c71b80271a6a361c0cf80310002029401a80110f063ba407c8381107a1fa43f79023203e044412b836303fa07fc74f82a3007e0bc412440278022399400880350002002c1ef8e37014a361c03380b11d3e00dc1b381b303fe05648398dd705ae009c89c40679dd20de46c380670332022c74f81ff0006095c81887dc81170a8c6e8817480cf056484490731bae3a7c16b883d03fe00dc1b38027844e20243f7400b8002029401a80110016034c06580271c52346c03387b31ae5019e145802b00ce0c4c0e9808a80cf390c01583791e1e2062013c0010016032c06980a5006a00440138d2300ce0a2c758406780ce0a3c6ac40679a12019c6a281d3062600ac045cd4d0f7601a2033c28b0731009e000800b01ae034c06480350022009c021828b00ce0c4c3d98e8321b207740bc881711523a2c0538e7c80cf009c000800b01a600d410180a500ce09747384067840640ec16b82b910364104835881902a6441c05540278002002c01a8011004e0a2c18980d701a6080c05080a5019201540338d7b1d0603e401590d903ba205c4548e8b1cfa1a1482c889d101a0b5c3d384071cf6011c83e4067862602940e98d4d0f763cac8278d7f005a01a2013c0010016034c01a82030146029400880271ce235ec1d980f900560afc3f9881b03321efc8448e5d050201a2013c00b006a0a2c000800b01ae029406480350022009c033808b00560e6408980451d56405c16b81b30151044e05280c90366422404b822b1d5502a60e8809d0a1a07ea045c20304ba3652033c0670056022c8488df08117080c1d9839f057d019e6ca80a91acd009e101825d1ea5002e00080a3006a00440058ccf004e346c0668e2906ee360c045837d1c65009e73280271c8602946b9811300ce38a406d8e4d004e390c0588e2f1ae600dc18980a50192405c16b9073061606640bc8dbb06fa22aa089c0b11c5e00dc13f88c4804f044c0138d1b019a057c7144113814635cc0138d1b019a38a41bc8377011720644088fdd02b236ec07b8134804f397c67282b28017000401a80110016009c0bf808b084a009c0bf808b198203344138cd28117022c0af81128117057c0aa808a82ff009c732842500860c4c0649091199207740bc815319a6036c67b8817115233fc67980a78d0a227416b828680cf09fc14680b11d71009e1898203014602940138067198a446466080f901a203343f98cf719a60ec40e983ef07ea0dd43c380a720d6109440c4067862602940648067223e0aec089808b03ba0d0c0d080cd02fe349a0d0cd231b1a3972089d06f019a1e92045d11d019a4362033c1590626080c05080a501920154033827d067e0b5c15c881b21661f8482087cd20aa03e40d080d1033e00c46d381130f56022c704842308ea37f20d0d1391a1d019e0e9805906260294064911d01a220ac87f8da71ace363471e8dcc804f0c4c05180a50192009c66280f900ce081c66980db19ee10948488cc900b6077440b8edf115233fc67d8cf30d0a4164406902f0b7605f2053c0a7014a032440d889905720b5c1a287170e5244a2033c31303a6413c66b827f1a9a42443ee8cc9103e000a013c3130192009c033827d2032036c0d0816b02f206c428483468363406406d827f01623aca0d0c479051a3e0a033c0c9014a009c1898203034207740bc81b101b6019c141881711520c2c16b82b9113a206c40e906b207220641ba83ef07621f7c102430b80760c4c143c09b0a0a0d12141c1a103ba0c4c0528da501623acc0bfce9b0005019e0ee83130192019c0cd817f05ae205c454889d040b36ac3428d9e83630c4c6bd80b101f2397401b901705ae019c75f41a18142032486c80db21fe102c84781a10361079e23c816a8363080c02a847508de42446b38dff1bfa000c07c8037050d0686848820482ff066c06d8da4804f06cc3f5400b82fe009c00580350002203c05380a5034239c406d8f5319be) (q (ReplayFast.packedGroup 6 0x19da80cc50f086e11fa658c3ab196124561d58914a02f0d3444d8892a0070ebc50250018dbe22627fdc1cf018d3fe622284c49fdb0eac6294fe982d611dc0b34fe192b63f561d289469f7f11b434e4fb58ec21e727d6c3a515c52b9657283a516b93e7e21c84c49eb7425c3c64f5786361c427a2c8f315d30e944704a03874a2ba227cc1cf03f504561d78a0281af035c27c4039807204523e9c6a50fa50a063aa8280908f14dc20341ff805a07fa102c313108d068601881a0836708140d942b7860e0ada459c0db1165123e268848e915f00a44574eb3853e3aca15ec76b05793cae35287dc900f0c7c4034f1d83c2430a372c0e50dc908ae0ea822a8b83076c2e046cb8d963fb2787c3171f693c0e02282509dff03142514ef58636031a778c1871ca93ba61ac83929daf16642a84ed58b521e92769c5a70af93b3e35482210fb915261888278822b152408a4ec581c2433a75fc20904ed3ae63a2869e9d6f1d1c1cb4eb3807e4292469c29d11a53ac678d81709d5713a418d86cd0e1d097e27781e10f2e1872101c20304bd3a7e30587be9d3701240984427884e20524aec3ab12b9232e4658e449d171d6c3a88757196d3a1e07182f3068939f63b8864f0d3139ee15180e9068d200e01488029ce315c48014e658cda33a439145c182161702730c05901be3f5272fc62f09f905d606f8174927f24e449f842712753976105824c9cab14c42e34e5383b61eea728c74920c6391e32d80249c871d347d6878a922f08447f448038196200c031402787ea009c1f742238cba125c368421f922e087c4998223127d087e10f822112a5245e48b8927044a2462386c20904f51c2e38580c50e191f4e32387dd0dbe1f4a486c0dd0e3e3f02480c90d12061634480490d8b1e162c48641ab8356026271ec5410e9138ce3b9839a9c5f19c4714c7430aad389e2fa88730fe1383615a8fa085031b7c34340af850202ba003c84d10963f748298007026d37fe32786729a431d0c39e85808d43191c333469d8d421cf434e4d199a32389c0cf8d209a33068c0cd8d189bfb1d343c54df789321b426f4c095098937363b48dcc9bbf0f647fd448b8812122a44ec1c31139375e112866c99eb017c02d852f0b01333602f805b00b23404666856119e937462db87849b9b017c02e86f30d4137163b0877e9b7f017402d8353072d36ee02f805d1b57193c34f46cf8d9a1b3c34c4da7a04e04ea4d6c7430e8e086a463c9ad0b1a26fa27cc4f9118e216a6d2c019003a008c7d385549b3f103c250417d81f2067c0be4d958eda1e6a2e0c5c1032d36361e580968163072407b80b09b0f10743a443058166103c025802484bf0c1412f4d83820e15cc0a84d7f83f218fa6bdc59f0c7220347d74d7389d21b2420e84a2857b180c2cb86390a5e0af42bd47378a6e1cdc39a85c70b8a05cc24383b910721b0a6b3c173090e17226adc05b018d355e02e80c69aab1bcc6a7c7690f3135363a7877a9a8b1dcc3a44d358902445c2424d278b5a1e02691c6490ccd1ff60e987fc9a371d343bd47a38ca245143d186d09a1f12642614d098c9e19c267fc65105821b4a67ec7730af51cee36e86490e761b0a67dc6db0c961b0a67cc42d087e009267bc01521f933ce2d5869099e3011c04f4ceb8cd233a643d88a499cb01e41574ce390be159266fc76920011df62d8877c99af16848904cd39f561e32667c07902d933262d78552998b01e40b74cc18b2e14b25d4c6490cd12d8e29885ca94170ad41dd86c51073225441c48cb9b32067c6a448c98c0618f2462c89b119d230e18b821104e922ee07688b5853a4262455c31104120a7413a4217842e08643a447d980fe0bf43ec46e58dca0f4404c48a981e2148244ec0fb0ff507fe14081ff044d105e2b98417222522663aa878c908f03b441fc1d3018d20f6076882b83aa031a413c30f05ca207e10582cc903b2074674828b1d85207614c8285052e338240dc8c9116d206622c8024901b016c40648158c9219aa409c72310231edc45f480f8c8e192c5d4480d80be15f2404c4ed0f3102262588088900f1a5413d4803a13e021a3fec319018d1fee029903e8ff3013401247f58c060fc23f9c6590fd71dc43a447e789b219f422947e583ae04140a847e383b20f0c18c83ee86930f0c7f54341869202dc1a047e18b6618f23efc7df0fc2281c3598b4a8fc31adc35889fe8fbf2d7450286b516911f7632386688fa71a2443f88768fa3191c82f47cd87b63fe23e1c7670efd1efe29b85c68f7703fc0c847b38dba1e323d6c4350ab11eae3a186708f4f14c43c047a58a6215423d1c31b05d51e0e39f877c8e77199c374c87b11251b96072809a8d7b1cf433946918a62154a342c499014d1a062d485528cff14c42ab4665847e0dca326c7730b0918ee1a984708bdf1dcc1ca45e7887615622ddc07902e114b629785528a530d4c1b944ff911e208a27ac50d1fcd136e24c85ca898f07d431d44b58b52154223cc4410ced11c63b98149072911962f185c6889b1944368442589321712211c0790909102e3298670880f1dcc0a483f78b4e15fa1efc77302920ed62ce857e873f10ec33843998caa00921c6c4210ccd04b6096855687031954329802486ff14c42e243778e7e171219dc5130e550cce199833a86cf07e406343438df6031a0f7c1f703de) (ReplayFast.packedGroup 6 0x12a4836887580323b12427c5190e5d16d628c80aa89ff222c42743bf8bda1e2a054c3c9077e456405483bf0b6a261c43a91530792422c0c68fed0df61b648a98491073a121c54d8b7711ee432427f418d831a0fa42e386e98e7e1e7227fc649044a1b0c37484fe930f21d42da83bf1fda1bec36c8d5522b212441e4848715162c54589864b0d86224c43d898701522c424c3d15315ae355458988e51d9e27dc1d28b191f6a0fa40638517130d21d61df9159079202a443a4be78bae25a244bc3ab12e521d61df85b50796454c1e485df10ea2f9c4ab48759fda1b641e591530922121c43a88970c921b0c449887b0bae40e41ce8934a073089427f839d0a2625a244bc39d12d521d624389530c921b0c449887511ae35542eb89510a2618fc31c8587112e256c7da82050e653fb63cf87990e7e0ef42e34987867a1cca44bc3a522cd16d644b85b522f2261c1e5839d0efe1d9c4b149878b6a225c8bc83ab0796269a44bc3bf22b20f240548896873319e433984450731225e2da83bf09220f248ca90390a2618fc24388971fda464c1d58c45044a261a44bcb1516222c6432483a5112e2b5a8cac5b5077e0f2424391910bb630e461a8ab7044a143c4c3c649130d464e1d58abca323176c587518f8bb630fa2dac3c9077e16d48ac80a8a15342a439950af8e5642bc39940a9879602a28c4c771072d02a621b850f098a19c483987452032017c0545173a0e61212774c53719f902a621b84c50ce219e43a1873d008a02a22dac5df077e12441e48ee922e60f2c2898639090e46248c785b513b9463e28986390c7e463c2da9190930f261c27f51918c920e7444b8972a31f40e44ad51898a2618e42da89cea2e73ba42ef83cb231a175c4e3839d0f8625a2774c3ab0bbe45cc2ef83bf09220f242438ee907963f52774d1890c92463c289863f112f078c39587330db20c5438a832301da1b0c3b8833f112e09ac421840307aa3ba227fc649102a1084262872b0e66020c36c83230d8613fc171498790ee223c4c386c2a31f0f2c8c6c5d712a1462e071872ea3130f2c4a951878a6e46163b981490afd45b6289863ea1fb144c31c5017867a0cd40634dcb8ee21dfa4c5c50f0e550efe1df91530796262c6e58963073a252a756c7610f31372e1df898b1b96454c2f0839d16d13aa62f08bec9b97262c554c5e115ed262e1df85df1552262a5f3c39d12dd2aa68a983cb0bba0e744b049998bba26324c5c3cb131317744a449878db21caa2bdc7610ef90efe87e83c907962624554893b1296267c11289870bb226744d4914b0756269c87284a30046006420d841d04a215ec2e38999077a0efc3a487671316258a554d0fd079226248b685e117ee2bdc554914b17da08941d58bf521ca128c011801908361074128857b0b8e2f9c1de83bf0e921d9c5b4898b8fca0f6c6e58ead0ac63aa24c4c3cb0bba177c4a490fd0796262c2ef85dd132e26448a58487131a19241d5899521ca128c20d841d0af6171c4c483bf0a4a1d5c3a487670ec6258480b899722fe263a6c3c41b1b0d460e6ff869d0e5e39f4469517182e6171a633c58b0b1e319a87ed0fd22e146061d28a86a2ff192c37186c2a2fb1464395517b83c618fa8bcc3cb129545de27480c6a2eb1dc477451738796255a8b8c4a321cb1374872516f931645b44c385d9133945b62ed85e117d5262e2ee85d70bbe262a8a3c9a70bc22fd2887d10f228e2c62887c3ab221d3f867f0916b875644f28b4c39d1745459e56f8ae122cb1a9c6a6514389ba18e2846d08d0756450a8b1d13512b541be1d5906ea2c310743304fad87563eb28afc39d16e145761d48a3693eb0ebc4fa512789ba449a8adccf90ce1456629f818f0b8d455e26e84a2a2ab01e4154515387ca45463b6879ca29f0ce4399514d8a3218e28a5c41509ca128a020c47b0082120a8a4c39d07562dfa8a3c39d16fd450e1d48a68a27b0e744b9513b873a2e5a89cca0707462b9a89ac3a9125d44c619087309abf357c6a1871f1ac944be25b84dd0aa214cc29884a8a25b1dac3a4512b9f4e15442a9840f023a0092147ccfb051e4362894c4a909ba1312893c4e90e5d43ee2a88553081e43ea096c44302594496052863ca24716bc3c0511f875e27da88ec3a91509446e00c824ea2330eb453051178a720092769c1491da544563ac83db0f19443e1d28ad6a2170e9456d510983da031a6f4c26b0d3916862108de88af716843b2857aa20f09fc34451058186009a16ac4e906360b5287fc7690d4543f620e840f0ce143e63b88392a1cb13a439542d585aa008c25450e38a76009286cc6ab1a99433e3b78698a19b10dc68450c3886e19e285fc23b0ce542ee36f86ab201142e61d28adca16f1ac439150b38b0e42ae2868638a13b193c84e50a59122228c39050a18eaa1b7c3c54c49989231421a3c0f1068d427e1f18394a13b1d8c34c4c498dbe312284ac6dd0dc6312a848c6dd0dc62d42847c53b0e9142364fe83af1681422e1ce8b7aa10f0e745c5507d87520eac53f5077875e27fa837c3af123141b62898256a0d304545ac505f9d6205ba7a2cf45075641661ce88fca0ab1b6c627504d87b20eda5e8c3d917a1412668d877b0ea22caa81fc1330ac940e628685b10c7140b636e9008a0570eac1ce8baca0530e944b55027912a23443c65025848a))))) (q (q (q (ReplayFast.packedGroup 6 0x100473b4e6b9e2a0ff473540af85fe02ba950ca4707522c6294fc3db253b0f645b3529b87b20edc84b8790903b207414d8299051a337294cc10102061d22931c74d24c544260f9910893ef27dc5af48af9a0622bc6b1529787b2400294ac05b01760fd41c851df8a7e171a639c74f18e544e64f991df22714a4e5ae832d140d27ce1d589f2a52314f4251528f89d6120a946c76f0d354a2e22c8482a5131a9c3588b50a50f098c4d652858e7e1542941c75518e1142e31c86430c0e07ba143c50b050d4a0632486c2a4ff17442ee8b6a97ff17442ee8bfea4fb0eac544527b87562b8a54cc3a5153149e63b8869aa4ef0eac58b5275985e174c5f948138dba204c68d5273874a2df2938c5b321c149be3018d54a4db4164479526b919e1e3a934c0790b661212933c7570aca1e2a932d22105c5498e3ab875917151df605c86208ecf1d9c3be5261a4c217442e98bf4a4c330c42ee8c02a4bf0f9c37d879aa4bb07d492dc50d21d5149e293852b1849145628a8503018d49661d58b4ca4af0eac5974c218b1a308292ac5d1171d494e0928cc8a4a31dbc3a48e478cb2391a881c4352205493e8dd8024a49b098c9254863885e155a2b2c8630ac9492e03c82aa99c7338c45b52498ea21d4c5c1452d8b3214b2923c22f047a0092922c77104d6196422d869e94270e945095243874a283a501c3ab140549061d58b1aa47f2d7c1ce8bbaa47b1dcc7fe523b8a721fca91cc3cf16730eac59c5237874a2b7e1d58adea4470eac5884f99a4463e628b4d169168146061d59180a2170eac885523580f21202919c6f31aaa1cb476f872aa2bf457c583513ba2762cd2918c6a70d6a29927d9c33d0a3a1cba669c77b1f662ea2450ccd3114148be876886f0be948b6230869c987f192429287b110ee20b440a854b06d128265048c3ea457175c2e78c3298c317a42f68c60a4531b7491252278bae2672813d027244b1924362522397524886412887c9853175c2e78c28a327175c8c9521f99d21c9a344c64b0eba1b6c12a8688a43b10d48ea521b8c1e12442e452198c2611742be521789d2361c25450cb8a02432a5b1c0230a81061e0c38b62a42b000c88952138ce2013412452118172187a907c5391f7148361d28ba0941b0ebc506520b8ed21e6a904c5392259481e2439004a40b08fc33a52038a721d22185c487061548062f690a0a3ff0e745cc51fd86521c8a8fdc43f0ce930362ee8c0ca3f310dc25e51cb8bb2175c57b50d989ce128a408d1cb102243628fbc6f90a121caa719c64f0ce9309e23090ce97f31dc4230869e97d32fe45f44beb829238ca5f4cbeb0bb2173c5f44beb97d6174c61347eb8c9e1faa8fac2410cf127ce1d283af13e53fe60488ff88c37054c30d51f38bae174464151f19906149c61e51ef89c247b624884bca3d7139c30f51e980b2016c0b746299f1a3a4c3148f92a3cf016c02c816ca3cb192c36d86c4a3c7478c59b85e51655478e2f685e91639478635b86af16a13d7e2ec85cf15f539ce05c86188c4f189c7af862f1ced189e31386251ce5477e1ce83a9143d44a689484c2a3bb0c3c16751db848219d28ecc7470e7e0f941ca51d7881e128a76bc52f1dad475609291d38b5e15627f2c74d0dbe1aac7f251d18ee209ac327869aa39f1dc44194fff8ece3ffa8e6c5230aa1472e36f86ab0e4147261d59168a38f10ec68451c5888219c28e1c5ed0b1a390a8e0cdc5176d46fe3a1869aa37b1314839847e985b175c2e78c2ca35b176c2ec899095270f2454949b78bb6173c4db4c0b8b5e1a423c2cc0b0bc2270a054c5d90b9e2fea00ec0a9003a16b43c2487586221cb200ec0a9003a21d48d647398e720da28d6c3cb235946ee3b8865b0e9146b68d6801d236946e602180e3012d46de2f885e918d546d68da8c830baa271a8dac5cf0bb626ea8d9cc870b9e325a8d8cafd0ba62cb24c3c7430e7e261a4fcc3af13f146b61e591aca35f024422184c4965f2cbc2e78b38a35b02a41d5801d10ea46a68d489510baa2cb28d4c5cf0bb6253a602d1a90b9e176460251a99822174c64251a780f211fa891cfb30ef5261e13786a290eb0f244c3863f235221d2418c83110f60da48d3866aa1f7195411886729de314c489142358caa08d4339401d815214c42e38ef121f6448c00e91a2a1f70eac87d51ab8ede1d2287dc0a90a62171c7789123233e00768d484a30046007400c85ab21f546a626e82bea34f10840878556a34b2d042ed895aa347468c4ca85d9138d468e2f085db181d301e60385d90bb62632603cc070bc226fa8d0c7711ca1467e8cf8afd0bc225428cfc5d90bb625228b3caff0bc2254a445c531009a01242ab40a98792459c05483cb1116266a8cec5d51619466e61585d317dd4666371917f2036226255bcb730b9e2dd24cecab50b9e2ada4cdc99b0b9e17544ce499b984e176c4cd51979862173c61e519586b20f128c9c5cf161945e62928c629367177c4d9507d8ba2177457d5069a0fa41a28bac5d10bae31fa8b3c5df01520f2444583cb136717442eb89b2930f13744c34875895221d412b5159867227c2872c6e30eaa1e2a864c26b22e9422e1d48a5ea0db01e424150398ba2175c5964fed875e27ea5fcc5d10bba175c5fc4a098ba2175c64249f7875e2822445d0e51116261e28984a491174394252863f21ca) (ReplayFast.packedGroup 6 0x236c0d78029057623ac02e805b073a02fc47e48db875606ba05fc3970e8e02fa2dbc6ed0da50aee01481af11b60eac57440299b8a00a20d7c1af11c200a41d28dc511e506be475805d00b60e5c3a381af11ca02fe2d780be835f175c46d40bf80b601640b78ff51f9100a601488eb00ba016c1d580bf074a0e5c47040bf817a01741d288e106b24a5205dc657057502ce265903c805323ac014805d00b649b47a28359072d00a62db805b00b205b401488f51ba22452014c0bf0176187c46d801b002602cc09888e70bda33346e8932b00b6386402e8ed900b205bc145837d035206bc72c8d61019600a482e40b3817602cc02d8059024a07ec0b748e79ba2239c48748eb9ba223aa473c3ab11cd23ae4768fc911d6161c8f448ed91d623b439f90590b0e3fd4480505991b623ac476858f0ee60e947fb88f691db23ac2c3805b00b223b47e4816e91db23ac39f88ed0b0e3fd499548f195d2236a475cdd111d6236c4788ae98bae2422478c8eb0b5e374446d873f0bae24242ed8ff511b923b6479890f0ee64162475c3ab11d6236c57487730eda4cb447348eb8e7a236c02f805d00b601641d583a511c21dc43b6839111da23d41ea881b21761a9c47888eb0ce2406421d91caa6671b342515331869e0ee2996c5ed11e9244e098816c920716bc99647b1869e1ec2474c0bd0176017402d8353078e0e441cb876d07e9236e6e8891311b64cc402d805902ce0f3c7e448db9ba2244c1d588e9024604ac46d85df12054cc61d588e8a65f1dc48db874507354cb621d87a4a657156c48089090b12244a93dc695255926ce12783cd04991f4e3aa87d2812b0254261499b9366266a16ac6cd05a939860f08e60834303340d0503d80a640f2003c053000d227603e889ca38300fc420507988c2169c2414eb18ec21e641908fb4976b16a431e4baf8ed21c243cd4b878b46232250dc67121f633e247dc57b176e0eac1d78baf15c6286c2d98b8709c623ec28c8079176a05bc3b4876b1d6203043874bb580f2146c0b78171102e0464032879d0c1205425d7c7d511f60ebc50d85b300f2417c0b7860903ba1e7a5c3c8fb21d52a7e077907891f7470447d8a9f0f3a074c3cc832107de0f1c93d4a9f8bfa07d44b785d5172923ee47d8761176e4cac54f8bb5075e286c0fa81f103f20d0c3cf8607018e0cd454f8bb504561e4c3974a9f8e7e1d2c3b58761176e1da45d786ab170e22fc3db932b07562b8c0fa896f153e0fec39185d50db22e542fe879e953f1cfc3a5876b0ec22edc3b48baf0d562e1c460884303c64ca41e68a9ea6571d845db876b0ed22ebc3a5873f03c60f543ca917d176a1aac5c388c110864ca454f83ab079a2b8a5c3c77b0b0e2e1c1d5855302562b8a994c32908050d0e37c8342a64f0c5441e53258bfa18fa5c3cb7b0b162e1a8edc0790292169c0b64dbb86ba0d6c3b88dbb0c9e491467c91db255d206e40d8d1aa6471dc4135814d072d4b0695792c0a64305041cb531f82924c768c287470bdd4c6e14f8396a6330cd437b872ea62f1cfc3a0810ca62b11148fa51b181be026a7a2d2b71e893d7e7af91b0a627194c2198670a3934b642e54e779cee3c4c2008e74a173472485c53118ee61602987c7450e7a0e52986c26304354c2e1c9814507e94a0e3a69282a6131a4c3a4530783c20fd2982d04502cd46de3b8869e9907051c0b741978a6214d40cb4c63a36e318c641530383a606da980c6550ce5480e1ac923c9d171dcc9014c739d1631ca97fc12503ea16ac31e81b70b82154a8aed15d160d4bf68458b34a5f7092497cc20924794bde1a987f2a5eb0ad417052f38bf21efa586cb0d0ba62bda978c4a52426449a977c12519e54bb60ed81b6a5d710cc2998556977f4bac5e985d3177d4bae2e785d917794ba637586d2a11f1dbc84752e787462a82972d2e5187a17645fa52e58bae17746074ea58bae2922750cea11dc234fc16e8ea49d433a8416c82df1a6d3a8669482db1d412a5e1ed83d9152d477e0c291dea5c70c3c1684d458a6e3512909c0c524254b8618783150da54b7e18782cca577194433992bb009a19c2851c0c121454b7680592db86260cfa3ffd2b30ffd484e05c833e841b1d14106921284b3007c12c52d9881e009296bc0f7026d4b3e20d84a0a41f4b3c960920e8efb02d43be52839d164a0a96ac149247a17bc969c31d04e94b460999266a3d747ac2e54be597ca0f5c5dd444d8ca2113436b820b25794b3e1a98d44a2f3125425e4a21875e0e9451050d98a7e06148bc90d90b9545e62e285c7094606147ed45278a4e45e461852cd8306171a893d12709494b2e3b892af0e914b2644786c4a58f103495c511f8756447a915c3d9179928269158a08a58b0e5c961c1070e914b063b9908ea57f0eac4f252bd8dae1bc416652bb8ca21b5c8568672a5730d541ab8024a55f0d6c95752b780ba02f494a5067808e419a95ac14102d14ace05b80b90e294ac67cb8f670f123e4a957c35d00494ab618f8274a23b0c7c13d49f9875627e283dc39720f60e4a631c5ed18c541ee18c907a93ef27dc1d5911c8303060408b81ed036d4aae3b9853b06ba1d22954cfa7004a04742a952a7828a05a22f4c791113232242f48c9ca54b05241c852a38e8e0e4a94ecbd51f422e5a78ad115253a1e3273bc3fb07fa39a2735ce6b07f6)) (q (ReplayFast.packedGroup 6 0x2d438b809d1d3a1ccc236846f08ce342c403870d002e007c0fe8ea10262051c0b481cf01160bdc69b8cc31a7e4e5469442f785ee3bcc71c819f127d0bde17b8cd11f9e33b217bc0cb10060bdc0cf8e3e9a17053c663c7730afd022e6c48cc71b02364468580cb01153a7634a800b09ca14dc276831f266a1c5421284150e5222ac15093a9100e005c9d28e9ca75314dc0a7877307ed002e34a84ed2752444c20c86d727524e8c34a831f09da444c011827b00c2006405a87150eda1e740ef81d50c22182403c816f08da16bc399800b097e2fa2005c7290672002a9d4c695063e13b499a87150dae1d1410a827b274f053c2f753a58046085433984488537034425884c90536021a9d1c4ed24f61a5401191129cbf132c72f537f80fe4dfa9d0c60704514e7e3f4905b056d27fe1d589fea73b01342244e9d89d211fc24284a30b4e3a648894ce1808604c266ac04b026123d61d58a008ff705040b647cf872a076408644fb83b6043214dc7cf09f50a5637588f4801b1fec003800d08a10a4e1498e9d05363352149c293052a33829cdc1f10c814e660f8863c841b083412553978bae176c48f539581aa022a9c9c4990da9440608481908f972e041eb8bce8f8f4b84378872c82f70ef480540fb81f61f2c3e3904122021fb41eb817aa7233d841fe8e8ea71f177c2f08beea703193c379876927021a629c6c4670ce14e2e0fa9270a713058c1575387887619e276cc7430e7e3b62870c5a921c11eae21d87ab09694e1621d8ed6a70716a42f353819a12119c395537f860e40f2964d2f5056a4b24411537d84d60ab268fc19f1a3d34662049050995734646554eb98e823ae29bdc0d1096213ea0f5c19d03d5414602b80d120a14de64258452a6ef21443ed537584d61a7c3a28392a6e7143c21b84c50cf242243704e298236050c2ce816c92f71104714847892ef4dcc4bd85d712ed4dce2ed85df17894dc6010853d21ef172c87b85c4a247448c69149c7934e175c4e3536f8bb6175c4cf497992f217542e8897692f325e42ef8bc2a6db4db45e985db12f14db62ea85cf12f540964de85db190931fe2239024936f26dc4e185d518fd4dae305844e8cd7169c2dd42e385c6488433550b589d242d29b4c45d0b014d9e07b8138a6cb0ce43705021a042199a9b1c4bb21a94d8613d82a4a6bf072496b535d874a25c29adc1f10c0a18f29acc6130451147e28f934aa6af315c3528c4ca6ab1bec3965353866a099c1565327a64e1caa9a8c51d0e654d3e1d48b4aa69b146c9a5c1f90c854d263b8839a87770d3c15a83ba9f93195c36945499f92152439653478cae1bf4369534583c218627ccc2b51f3112a620d85bf09514d0e94c802490670d4c419534187ca432299fc5310aa6394e2e58e530b894cf6021809ea677090c6ff53399b760e4a99bc4410aa14b069608024a64f13bc993521fa43e19b299ac76b0c2a1e72996c7690dfa1a6a995d2af23414be629b92cea5d316a42244e1f8386071c70f50ed80a2035417e90eca36314bc3b981490b0115963ab85650f1d00ee01d91b087bf14bc1ef52a39982165c025855086a30f741a883b69d8713bc94a4e998cae4ba273cc0ff0206171a71dc5130979345e375817e8347068c0cd8d169c5b1cfc9514d799cda0fec73c4d7787fa3d3a6b8c07f00fa38ea6b7c29f04120e2418e82728fb706fc06d87da9a0f1c2c38784ef0f3934166828299052a0a3474c4d059a0a09fc1488ec29a0b3a9c1428e9c995f18e4077863c97a32f4463c4cab9956341a53bca771a0932ae6bc819d1ae129de6b7819d1aed29b65368a769953068c0cf8e2c94ef32ac5388a810d4a29e2536cca914ee29bc3558a6c94ef1a9c3588a7699531abc35a86b7195132ae97c8caf0d5a32aa97cc6a90d6632d294ac3210e2104de07d8136a4fb085c16643c383b20f0c050526d842e3faa6dcc1bf1b7147a60838150a28713748eb513786a20ee287bc1db032142de3378a9886c3008c010836120c5429601f8671049d417606d913685d34224174821a862f084418b827289cb139420a9112a0b317f42e34fc9863e09e27dec5fb2286171256ac3a507562b527abc14902dd3d1622f81789db31bcc34c4d61809a43dc12848df9ba22acc46f927c9533013412848df91be374455948df91be2a62574c519057d2abe03c907891bf237c3e18ab291bf2ba446f49e9847e37fa46fc9e90d5e2abc3b889e90efe237c5594ab18cb2118c34f48df8d5e1adc55788df15612ab61a992f925a9237e3b8835311be1ad45568d091bfe10b47dc814102320e5c1ca8fe9078e09c49199044999b04ac2d7855495d31f0c559835311be245455686a7155e1dc4135924500f20e5c1558141248d245611f90fb1f7a19cc1b984130096046401248c5918a1e3a487c4e709411c963a387410afd12be46688d111221edc67d84af0e49240667490b691eb195c34d48ed9f4e1542442c88511a123ae80090611e55239e2d984c690ab42943614821809a4b62246cbb3073a2d4a184c1cf01de410a15cc1cf0321001606e86c10612132403e800510aa12bc246400590421f6c00282b891cb09241e38fea91b70a7c10482728d9b0c5c06342d189a21024228421985a20b3410c86d089731b347ab42bb81ca137425c8099003212820d7c6510da502fe376872c8053) (q (ReplayFast.packedGroup 6 0x1b163628839076d3a0e1a992f7249d354e22c87730a5e10f423592af1c5248f4109802481333a0c726819d1aa5010e02180989ffb14fc29e8fb880db1dbc1358ffd254a052490187470e8a15fc2c0900b09d6078423180c725960c4c0368b93054942e62d390f099b31bb4631c76b0f351ee685c916885a74a7c5dd429387ae3e843dc8402851b318c653428b851a0a4a13fc293051609fc66c422380460b34169831b044545de24c904aa233197c8f9509f803e00541264de3a4ca19a2645c3810ce9321620e84a698cb1bb43cd4c1f866a4d5250dca1b21f60e0467c91f4970705141ac909e963b1bc46f14a4b8886155a4d5c64f23f52446375898a92170d4c093837290670ebc48888330faa1d443a98b830e961e6c3cc86091216181c1f580c714960eac58e83cf03f201cc4d58c650bbe307a632c5ab025605c2488c7510e9e1d4c3a6874b122232146328b991916446459b81490b460eb4530826b1f6246142c0923d0722180423192af00da2e4c0b78205054944663a6874f19161d4c5cc875118ca23e41388ea386a611c42d183c726b60fd25c9c049007e05b247cc353247920ce3a68833190a1d3447c8b3722321d343a78c8b0ea62e64135875118ca2e4c75c923c97271d343a78c8b0ea2118463248f98e9a1d3c645875317321d44632891106a605242d188f9247a07e4137868d02d63a2c08c8b9298bf0f1c8054c5da01605e25c9c127004923e61a981490b4648f42388695206615f2419cb93106623e412f8753171e1d4462e83ab0c762cb247cc751172620cc62e84610ea63b4c5c748338e0e1c243a9883311f24924301806508c2167c2be81dd18be05e2419c8330c0601943a584610b3e15f467e83890e861a7a419c7090e0e1d4448588330f2e0fb40638c5f9f5e35fa419c7530ea22e0c3a583ab075e2c744198a4a97271d443a78753172631f462f8065064234e603283ed0c0635ea695c05d063e45da415c4e710550b667518d411a560b6469c53b98a1a131279fc7190e3a3cfa2f2c5e518f1323e6408c61191d4ede39f8747072933a635286470e4233a4333451fa742147c06353b5969e1aac5ab53b380ba41aa9d8c42122450ece0b983b30b96121c8cc53af8e7a0e7a9d6c2b506a14eae2a984730aad4ea61e787710ec642e29d3c8790c922ea41b288ac858f0b1c36b51f389321b5a4e3c9c70bbe176c61e5197a3e6465a9d2c4bd21b6130a9cac7450e7a0e4a964c6db0c964b2241fc23b1bfd0366190883e801b03640064ea39d463b8c16e8ea69d470b7c16d8ea2a60707649815379862a1ca41a2531d8e161c4c27486d6a6131dc41ca506b84121fe22b5c56b09050c0e87983cd049d0bfe1098274801f10249bc400d8606414a004c2ff09961a0c5a6885b109641ac0074007899606f42b0800700120032003c1bd0ac2001a93dc6510ced450e1898ff08c6318c430c4fdf8aea362234bc68f0d2e1d2209ec13d1fbe0b42860c35d020a0e2486050df8d1a4c22860c3c9122e0f12266c7990e7a1b420e0c1c10999261e1ad898723751146661847e800f001c2284ef3826605aa74ec7f110a2115271cc56308a912a636984a89b231a546c4c4ed222536060e483069a6f03b44584d2980ba0e1c3a49063020e3e9c2a044538812114a266c4cd2181342e2e586209987016486f430780fe0c1c82947f9a0c61fe2658c1c90f69219e3c385f689ff13fc22945938fe21de4433859297cb08244d94b4d81ba1c7c27e44ff89fe1aea553c4e709512a8e0a28394896f12dc8a14a97820e4b2a306c29f21e515a638b8e7a876b031c1a1822909c21cc213cc33d0e6603ac157400b8d2a0c7c276800b04f2444c27283b484f3002c0f081d30b4a09e42cf85190c810ed6011841904f61b5c1f6871484f3002c0f081dd03a602d434a831f09da116413c838b07da1c541da860d0e8615a429b853b0dae160c2878a9700ba00941318aa3079e42342e785d7223e30c2551c16f02d611ac09883cd012e131254bc50f002e10e493d880780e212122f4c78d0e9a17a2306c00b04f207841c581dd07ed11b66588b4c876b14bc1da427980161a5418f827903ba074c17bc5a71989075e52483d91445053e54b8aa307ae2a9a045c46d04f1002e00581d7063e1a54005841509ca13b499a87150d920bdc045860d002e09ec0a783530bdd183618f86950016105427284ed266a1c5436482f7011601743068279079e169c0a3807902de07540e781f10f7e266a386d29f17c9183620a92b9274d0bde02e86730ce210fc661870c83af1a5427287af0b3214bc2c187a50c1a11ac2e381cf03ae05ba045c08b00ba002c20a869509ca0c7c13c814f24f6005c49f408b8d2a002c272808b03be07542b6860d0b061b84150816e8117002c2768695063e1394045858705ee1ccc370846f25f2342c236c70d055d0bde2c386950016139417b814f26390bde150800b09da161c34a831f09ca01744038017003e051c0b782f7221204c2045c00b082a1a5418f84e50116160c28786e10542169c02e8485087211b413d8cc3829e24fe95785ee88db007c17b8131028e07b40b742f7828e05b2045c00b09da1a5418f84e5266a1c5405a8537084a4b3404583390e6611b468588070e1a005c04c82f881171a5400584e50a6e4b34276831f266a1c54212827d0d7e) (ReplayFast.packedGroup 6 0x4a8e8cf87af161d48ce2d283d123461ebc4e35137a06a0be21ebc3d7226d463e8c789a8a31b0f641eb89749d3f182c74f876b0f3a10749194e918bbe4632737cfab1131399e7378e670e363a42737c71f0e3239ba941cc590bae32928fdc74506ba456a83bc499098135ce1d5907695ff4d3c53849f5875627d2326c3ab15fd10763b985370c164dac74f879d23f60fac1f685c509d2034c20e8d730d920644326801f0d1619849b9870ea4cf17e487e5265873a0e9457a523f8a6e182c74f876b01a615fa919c1d90655457e56a915e83d3328c0f489e0a44f35cc2e251fb8a6e182c74f876b0f3a44b40ec9100a24b4bcc2fc9124a3830f6499846138c26202206bc4cf01ad46ee8768552a363345c6c486d0971b1d4c3a68b8ca1db046c0948024a173050499541eb837607aa71cc0ef27b10a263b790b880130a2400444d789ae38e2003c0db000d397e06d8e5e877f1d5c1df4495892a4dc26e6c07f21d9354e00f8dcc89a3354c66f448b89a2122a8d0c5af152535fe28d8d7e9067188c4195183871247ea89dc31124c9183601f860ca22303c49bc4ec38f2e3b0a86cc657265942de10790b6a19316748d8509b86264112558c76f156112e627484b88d9b0174366503f8f0e4a0a639c77718e53c6e3b593589deb14bc95140e581ca4d8a75bc059238139c61ae92c49b9b005486c4d539b9a48ca639c74d18e533163119226831b18440c64cbb86b646ea5adce2725ad2d6636886d709da3bd20d5d10b2275038607081aa9083012442041eb819a07aa5abc311107904de0e1813684ef09dc13a837505f640f25a7c73f1d6d2d1e28486f508be460a59ec50d23f12c0e6aa935519bd0ef61de909a95e704ac2964957824a179e2d785e6822b045459e8af3022a2cf44ab85d91605255e5a3921d12ad2d1e08a85db1679183e3078228966716bc3d24b25890a01842414b158a4640fc9db4af38bae2c52571c53124a52a4e09489f1887a15524c3c3810ce123be137821a822b04547e38b58910b1914333452ba3d23c6c2a941158b66045458a90c90a562c942fc8b328a57221408a8b150b1614943bb90690a5604cc6624885822a2c540fa85df12ad14ae1d28ae30eee41a42958b5b13e22d5c86485e324ce159436f8af2822b16ac08a8129087a156208acb47164a04541d28ae30eee41a42d588ef130e2a4c2a9811b11092a4e39f87471f4e098c1cb4987874a2b8c3bb9069219207542958b5b0bc627c45ab88ef02a61a442a991111f4e39c406284ef130e098c5a78e2d114e2a4c1fa4b47874a2b8c2d588ef0a5e46c46a98550910b32ec1d28ae30eee41a42958b5b2192178c4f88b5711de46845a793b50dbe390c2b0888514362d1a65dc3a515c61ddc83489f111de46849da8cbaa343391c7d89245259532ee2958b5b13e22d5c5a7870b0dbe388208ac5ab219248fc092811b025204540b781df074a2b8c7ab8cba9fcb10ac2a84cbb874a2b8c2958b5b2192178c4f88b5711de190c27984e10c4214c43d28cbb23423f945a7411580f2045291fc5ab0eee48fc0b8452b8eee432447786090c0e41a41d28ae327c207d429583eb018e01cc9f18b150b564f960928170a7c743242fe8b338ba22cca671c5b302e114ae9f083a515c61ddc83490c90bfa2ccc3018b250a561d4430385e313e236549f18e2d072204cc9f28baf276a4f9c58a858b19c61dea9f3c5ab1fe94f96864860727c20f2c2fe8b330c1223bc06385d30ba22c0c58a808d25fd4f8e133826b0e1d4f8686485fd166617544ab53df8476430a864d0c9160642ae2d990aa8c3716ac30d4af387aa0f6457953dd8f4a12dc1bf53db83b2064a9ecc4e301b121c603280d90fa9186e660852f0c361542373c8710dcd36368b6851303e207e41a187990f3e1cc43b6831307de45b428983c9003a38ec260804701c2363280ac5a30af927c62d98fc70a32405432089f10e5642a407688ef2736031c2768483247f01e483450c98bc2174c2ec85dd12ae2ccc59e92ef16292bce57990c9169d405628c9014a3931dc49ba50158b66190c4779326997b14c44459132914f0ca435586df114e428265dc74706b20d6c0c891c8996b190c23a8168822b0eac08a4ae595ca0e741d58bb8996732cc65a86e3197132ce36e86df1965280e501923e996f32dc65e86db197501ee03d805120294f5e3b78580a7ab1bf40bf50c785f20f2486353d38ca2411a442c6472142221414053d18dae1b4418d8712914322843905327a64e1cca9e7c2591d35186e31c861b0c791a26356868885970b2c10d4369869e0da217fc395072e0c7417f520f86a6483a8c3c60b230d4bee0a4900717264abc97d53cd8bc642829e5c60b108d4f26305853708494f1e44182808e73089443c882f0e7219a29e2d1f30e86136a9e1c6d30e5a32e29e0d3950d35420e1ec9082832f06dc1e581968517019c36b427f851609fa9dfc51b0c854ef63a2835d06b6456a9ddc3390e5933f629884991ca6155a663c7690c0e1c1c3cc4819998e33f40a68818a58f017c9635355863a1fda172c2e5007e0a8c41383c7215949961508274a49f1da43ce432b86561e72924c5831f7611f28fdc1dd063a0fba8fac1d303f602dc1f751e5856a47928b4c67314d9445e0819116a1e3180432084df0af920e609585530e8e14cc29a924706e5)))) (q (q (ReplayFast.packedGroup 6 0x110c21792af004a15f6075855b858a086a26fc3d105ee137c4e783cd12b60ea449785ab26ca27841ce897311ba1afc2ad826b086a15de3d285510ab21d0c3a385330a6a43b489480eb05de086a2adc64913ae1a9436d855b1102228c3438721089613cc21a807908f9156e4eb86a5274e10d48e6417f893205fa26fc2f707a20f344ad83a9125e16ac11d84d5a66e1d0c23c42f787a246d477882f689a7098c15543678b5e1eb217bc3d12345000617b800124650bde1d582f686c313dc39341cd8b4e05240b58f57039a01e400f853b02020a2496a43478a5e14b42ce90c921da10342a842f780024a8c1e683d123510aee0a482f6852f074c99a4203886e49ea000c00119ae4a8c1e883cd052e0e741014297874a00061e6800107a24a8c66b8296856f2b6c2ea8946852f06ac2ea807c842f1dac301879d1192081e0e9832a83970e441fa8313226101ee26f83f280031dcc000858700a201ec9968cf50c36432430084670c86072c1b3411388c2432205ec57d1fa24e3203dc3c90002161c02882070c0602f41e883cd00f6044a09bc3c90f5244da089c1cd06ba044a03dc3c90002161c02882070c0602f430081f900f6044c0a487730e8e16040b683c9017a04dc0634207879201440a480010b0e2034392811284072cd40e3c5d512b504c601080190261006e3b981c68027004c00d8059122507360a4816b1eae00f4098411388e248f418e83f525ae1f52019c70102fd004611a915a80030f242d180510002004401980bd0225072e0a485a31dea4cb4864840d01c902f60a4877300ba017c05e858107ea1d1c5f5411380a2168c00086390c86004430081f90066044c03d81490ee605b41b38137038f16040bed3b7063a2d3a09bc459029201bc072411382921dcc0fc85a31dea4cb467a90c9081a031c072d2af0aed01ee1e492b707a20f3403d909b07ea40d418e923d06ba338474d82f880f705241e883cd261e4a9495586cd19c23a6c5ab82f88067168c95183d1079a0f2489081ab006601ec0bb8fe080fb225c4a3407ba4ca2b4c1d58b6680c746344af40338b460f2402880cb25460f440c98e4500660bc499540338b460f2495183d100a2064c0658e450066347417a932a8067168c1e4805101964a8c1e881931c8a38c41e680012242395c89c827d0356190c2ad80d1006617448878cc102be054c6688dbd00c60dec0e48da680030f2495183d100a2064c1e6800100f6168c89080e5045601f487480651c8a280c94f83d907b60eac56940e58b462e1c71587a907fa391203ec149045620342be931f09be081203dc00107924a8c1e880510326168c311855b1c7e01ec1ba81491b7a0fec2008e451c5608ac72c857d0e4a072c91e807d02760c7472787f107ea134c439886680f7168c028800107924a8c1e8819300f638fa065c7f521d101ee1fd84011c8a38ac11590e880a3168c9ad40018b464a8c1e883cd01ca32bc31e880d27320004089806500a205240ac9121026e032c79c8f131e52339c0e682bb208644e40d58a031a7e0bec13e807a826f168c07280512242052400092a3079a032c10b8f388197168c0728051224205249cc8d7b079a4d62028c1130002168c0729399195e188c951855b05ae15f403e817d05ce0bd417881c705f6032c2378050819717d47aa405182e6081c31a88030402080c09b8e191a22332c065805084071fa43f8905b10e60adc2cd8f64838f168c2be84df101a031a089c0010b4603949cc880d0c7a32bc31192a30ab60f241b090e90afa3f448c284df00fa1ff436b817d21360c4c3ea81130e523ec41a3417d9e723ca42f98de68003168c0729399101a18f465781730c464a8c2ad83c9052e0d842be817d09be01f47c38e0b0ffa071c09b8efd0fde1fc480f887321d20dd426a83f5063a0c847688001227e3e2c10186e30bed135626f887086c3052440b87d507e105f640692a30ab60f34392857d09be1ff431a84d51c32071c2de84d30b3621ac437902f1b9a332c0af91211ad60d840be923d1a220c7412e44d58ab620342be84df0ffa18d40e181370fe23f74439859b09aa37342378d0089ab135471c8f948c6b3c1c6ed85f3838e18d214bc5a301ca18f431192a30ab60f4414b82bb05de0fec2f948039d76373c31ac5bd09a6389c09b45f59dfa3ad47058201273e04da2f9cf651eaa3bb40e385bd09a617d4436886f2082373409b8ced02b237d214bc5a301ca18f40b986232546156c16b83fb1eca071c14b8df50afa04dc03e87f11eaa21cc2cdc5bd09a617d214bcd4902a605644658ced052e200a1b0ce19042f16f40d540eb845a08e4012407b8be601ea03ed0ab0b05014603e85bd09a648bc44e80511995039631a86010c06181407285a307a20f34890836102d605bc02c803d01d604c40108101018e15dc1e483f1079a085c89c45778ee6407449f4361879a44849518149221e17440d54217866239da072c5a307a20f341e4852f1982186c996811b0c0a03949a7805b029215dc1b0859b21da210410b82f921ce4d661989138a69f168c996861b0c6a11d40b7532d8a5e1542995c3fb1c7d4b5e0088e3911914a8e951859f07924a8c1e892f301a617e489286390afa11bc0b652a3a54648ca962c10d1c8d4a8e1e883cd07564b1474892a2a58b0eac1e883cd1d22467c2ed87af1295) (ReplayFast.packedGroup 6 0x133c06e81eb83924dfa0e1c1c3027204d42b081c91ecd070e26580530fe2410442880e70ac20b447808f2d01be3d62073c0531e763c247b380df81ba3602021c04308ee016433d82710386132c0f587f110a2037c26b84550ac23a4c7c980e7105507ae45d868d06ea001423b829f007e082402c87ed136607ac9b38561071e396a0f5c38f1ae9070e45d868d04e219ec1ba8043000a11dc235829f007e082402c8e811ef2368c07389b3085a10dc1c1838f1c9609dc0e187ed0fe221744288f7109921b5c07b8f7900b209742af81ea84ef13a425091fb112d097607b8f7900b21b5c7b8827703d73df4277840503aa09740f580d11aa110167308ec31aa21c5c9bd438f885a33e408592ca870710dc21687710266129c8fd8cf925963dc41ca810b099240cc7258e1f1efa157c13bc5bd0c4a2d6a0f5c0df1df23d3c7b884c926fd037e265838e808711dc00281e31de5001614f8475041200fc0af8803000a0d740218cd125a64e42021c00501fe03d4010884d070606f4401837508ee11ac14f8209007e016409a9041100209dc7bc8e4b0c5e41740f581991aa241cc06f8043117a10dc127427781ea06f406d80ff06ba0a7c01f8209099633444618d7104ed001602c8209053e00fc0028c10871f115422985611f110016401803f053e01641048821109a0e0c0de815f08ee11ac23a87410ee20e2c5f588c304ea4ab406082fb19f20094879824f080a0b5c1e481230f764e441c7800507fe32da002cf7f1df23dc40028e4a871f332c7914383900621341fe829f007e082402c838f1bf24b4c1c583830ff2334608181190fd6093a1c7c05901fa0e1c1c7906a9007213414f847708d611d4104831711a609cc808815505f60c7c6688e211c2a38146fc88031bd6377426780db0e3a015c0df807f1f8133466688f2307fe3d3a668ccb707fe332e79a80071e7532de7b080071ecd213614f815f109a234c8088d78909b11dc14f815f1d2611ac74081551b92158423a8e8f099600fc1048059109a44ec9698d78909b0dd433d877108aa21347ee813901ea30463fc8cf906de093a45dcc1106030a7c1048165807e0c0a059c561027900e665b8f6b00720ff474b40399d660d8c30688bb02b2039c0af8f431c4205946da83c706020dec0e48f9701ee02c478787e91e1a408c03f80391eda11d421b846b20ae3e447bf8d6501a202ca65bc60d053e082480892d3182339f4327846b0ce12fae455815526112e1e0818e9a9657194456dc03327a12b4e2a78fd2958f1e7431e8e390c7126c606184a092bf308c6518c770b12315a489c3ab1675232e13182a48ac73ccc2b18f1e9193197c16286d2837706ec0e181bd039238920ddc8c9037607146e148c99b7236da462c7d70da5227678782530725225e02e802504ea09cc29f87ea90e713a49568d9f0a7e437a437c72b0e5a03c484c46cf94fa0ebc9e144a789d24cca0c7c31711861dc495786cf201e129c860818f10db14fc08643c183b20f04880406380c646344c2486b968617c458f46c38cba197c87644ad895a1b0a433c74f224520b600e837e901b203449786a71251203635486b513ad200e70d862f1c2918a69588d630c522b1c4e4808518211ff6312862886fb0df46fc47f580b200f49a147ef8a6e15fa3a5c22511d51c968a385df0bba2652366cb2b0b162c6a30dc49d0c3518d67c7871b1e61186e2fd85c8819f00c406782db01f2067c8a045f7885245e22fac07f05fa414a2f9ccb3196d166e28987330982038c173457d864a08846f142f78e821d1434d42e78982431425e413787a204dc4d389c70ba226ec17382f7139d0b9e1e683d1000226c41e48983026e269c17389950afa14944ad834f11ba496c85581f903e2178c2fe85fb018e278c1ec88c50c8a19244ee82c123e515f63ab89e309bf17f485542f180f209ac15582f105590bde1e683d112b60b9c4ca93df22690b9e1e881370bba269a10ac5b30a3249c49938638826f04dc1e882f7079a256c46e85a9096a15643a187470a6614d41ce897321da44d4075807904c6086c17382a4826f0f441e6895b226a0f4426f89950ba60f4417b89bb19e60f444dd8531026e0bdc46e83c913060f344ad80011362043c025839d12e615f410a882d06d2087408d90f7081e4b6495782c50cbe4c322bec3d507b2278c19bc76d0bfa1e7210ad0651f5614c4998817320b239544f185e30eae1e3a09bc3d1079a256c89e83d109be26541e48137004214cc20790f70b3504de09b85a905ed04de1e889dd07a2137c4ca82f7079a256c1e4898311ba00044d8857d026e275c3ad8337042a14c42cdc5d3137508563b6857d0aa61d248768215272a0e5c1f683eb1f5e054c32143378c960d3c4f183d90dc64664362878d091223344dd88350a620ecc8e0413787a20f24135877107260e5c0a0814501d60cdc09b900b21a90cde66383368afb1d1c1ad91ba866f1dc41358393072e0fb41f58141018e03ac19b857780e60a9226fc2f707a223741e6895b000226c41ce83a912e624bc2d584df0e961d6c3ab89d713c609ac2be8cc70aee110c21792af07260fb41f580c70a2a4d2a26fc2f7079a0f442d5895b075224bc1ce897311ba137c4ee84350aa21564299853521da03ac16292868afb09ac3b886571ce2166c2a885590e8e14cc2be90ec8b37)) (q (ReplayFast.packedGroup 6 0x162c0a7c9a50bc22fca09dc7190ef22ee41d18a808213037c397861f12be1c7c38c8f2f0366357c79280811a3103ee08b8d53262e1884263895f035a399a066c7690e5e4f5c33d80cd1aa61884263895f01f61c7c38c86251e8103ee9d48c6a819b037c3978175019a1c7c38c8f2f1e32357c06dcf251bda020420481c920a103363bc8c76800f11ac07b80df0cde1a643b481af213a10ec21b842d0cc611d4397847727ae19ec0f180070c5e257c05586211aa6036c06640df8996037a06dc0db09fa216c42b88890d72162c48389a5120a079442240df899e13247b940cd94a60e8c5c4400f801e3a547428e751cd239fc6e384cf0102114c06e80571961003e06684cf001e382c6fa8e030102114c02b9376801f133c06d8053037a003c7908f6f1dee1f6436086e6801f06f402980db01be3c4c7aa8eed001e17d206fc05301be063c77e40df837a014c06d807f060e07043ed884b10ba114c27e8f870c46187a066c0db1ed238747858f7b1f1606fc029807f099643ba043ce670e3e1c640038f3c808700e401d811901bd00ee01d9316800f1c7c38c8ded000e3c9201cc00508ee11ac14f8475041200fc02c81591ade010c01c8087062e234c1398ebf1f520304062831f0e5e2f94337843b01ee433c34c8e770ed2022430f895f0b9a399c3bc83fd1cd6189c14640899a1602aa043c9b3028233e201ccfcb0f863afa018c1e303763d747098e570062357401c80888063066c066803101f6021c1ff82d7116a3cc2044c3ff1e6100ee14f8475000a00ec0218d6908d6368423b8dad0ac2022401f820900b20424469827320223ea46c7831f1b2e4f5c3978db10e360dec5c44109936619bc1c74089853e082475f92d3255a0dd46cb8db1039219f426c8e9d027500ee1048059000a0a7c01f8089049e33e4084866f0076010c23b846b08ea01d40b581cf01be0dd43e1838f2276230c13a92d3255a031467f83950e5e03dc1e8876d03f6188c0d081b91f1e3c140a78f808373042c2b0859326cd06866ec8e171c12053e3609068821702c47bb410597a231bc63c8c750dc63d8a06fc29f08ee3afc7e5913881130f3401dc20900b200143068cf9021610dc01d8eb3007e10b495c866f008611dc14f847500ea22d4044816b0f860f3c0e784f90e660f1c3a481930c7217f47de838f1e1e0e2c44b85c316564ab406f829901ce1de47ae8f051aba0b6c4f340e795020ca44f740df9e623cdc058c7790be5022603a88b504120164002860d19f203d421b803b0876010c23b846b053e11d418b82732022031418f80f701123c446f28f311e3e3c9c0e4837b0165022614c808907f6351c16d8eea8113237c2ee89ea801b38046ec8de51be6385c02b87e700fe06fc26c884b0019010e14f8209007e0164058400588ea010c00280891c2902c60828cf90605022623a81591d1e35bc1fe8f6080730bcc45a4005860200e418f88db04120a7c956868d0cf61a4c06f80e708d6001402180b1099600fc02c842d086e053c8fd8cf92556225c1c78d291ada383c6f58dc108a6037442487c90112344c176803a811300c40cf8088829f10b401c831f11b6082414f92ad0d1a037c073846b008602c401f805923f633e454b8cf9085a4ab4346867b063e132c02b8e0f1bd637749558897071e020422980dd05fa370442590530372387c0e284ef0c421e5c6fc403981be039c0218477053e11d401f820900b21cbc01c88bb118626cc3e1866f087606bc67c92ab0282386c7078deb1c423774360871d197231d42c58c508073037c073846b08ee0014021829f08ea082401f8059062e09cc8088ebf1f5202dc06080c51f962ebc89c83c7079e0f343068039012e0b9c3378cf9219e06840ac8deb1bba37e468982db029d06862a9872f02d6190c082910d0b9618a44af8f9d1e7e1ff4146418f81024ddc22940e7853e082401f80e7031e0c5c13980c5060603de20780f6831f103c14f8209007e22ec4618275018a26cc07bc437035e128a073c40f007e016410492d9053e0c7c46d92af10e610dc18040df853e082401f80591156234c18889b3117610b421b8277007e0a7c02180df11a6001410489b301d222d416b88ab11761a3417983110ad2016407381591ada344c707838f006237040cf829a81cf35f46928e89071e00c4654829a81bf234c14f8005007e08244d98437085a03a445a82d7115622ec33d82f305ca11ac23b80430162132c06d80df0e2e1bd474c86f30946039c72f84fd1166386c7c986230292051430f40e790b6216442587c908a636a40d08d5881bf0c4473d40b19c0a05646b78d771d01010e002847708d60a7c23a820900b204cc021831711a609cc8088ebf1f520c7c9eb80b11eea368c7bf8f231df23d3c07b84cf01ba07241bd937e81631cbc33d8053031e132c07380b10ac2115442581c31b16364c06f8d9a83874d9c9af8f6b1e2e1c747e58c77074e294a058cdb301623d9a073c4cb0fe2410442880e70ac211520c7cdaf1f1a3d847c8856126be136474e4043800a11dc235829f08ea00fc104805906ea010c6d78f8d1eea15849b389b30fe210b421b885105a23e0c96c91fb031e21cc73e81af1dfe09d2021c37508ee11ac14f8209007e0164021913b118609d496992ad018a26cc2168437035e33e425180f503863dfc7918ef91e9e) (q (ReplayFast.packedGroup 6 0x4c96c44c98026483a258c013255112b600992b8894f004c28a448f80264aba245c013219511de00992468733004c1cc4455802644aa229c0131ca1106e0098cf88813004c86b4405802620f2102c01304090cce009833283df004c0f741b1802606c21ffc01320650ff60098fd687f3004c7dc40c78026031a1e1c0131f5d00960098024871f004c7d3438b8e7a1e62143c0130ed63c6c30180650b46497c1f48287018e07e4320438386b20f94238437d8bfa10921bdc0130a150de62fe905925221722183c6ed093245dc6fb82190e7a0c0e18c8c6486031bb484987990e7e1cf43b685c70fc616da17dc6ed0bfa07040f590930e7e1db42db87e320b1028605085c885e71d043a2835505db31947f585b685cb03845d442d1808e3b1214fc26b21b10386070887c85370c6410c827724d906f682581bd0b6d0a6600986ed0e5602fc26686d11dbe1cf4632428d803e2d8a13bc73f259e03742f54273a5c2038c1a2425d893247cc36a865707f1093e24c91f3078617220f5c5fd0e861cf42e286c903810796033874883930eac08a40678026019a0e2c0130bfa2b1c0e041c383f24c920e0c5fd0f3106fe009822f248e197403f41bd8cba243a0ddc6fd1a9d06e62fe863c836f10bc2a8419784de49e2091c6e3204d017e36d91fc80bb1d1c2ab405b847e0aca02cc6e5036d00a62d781971fe9004e09183a50756004c4708029079e2362014c01302460e941d588e10052177c47b40298b5e04ac8f3401380ba016c5a7805f002616cc47480288027016c02e8b4f00be048c1d5805902de06e46df801283731db495b83c700b2016c0b7805d169e017c09183ab002700a400981f50f02235c2f088e28247374402e805b024623cc1ce88fd169e017c01485b300261e049f388ff0bc2237202fc05f00b6169c98841239ba206e46e891e70256048c48485df11b906e62d785b311e106ce2d9914c8027016c02c816f03ea004a0d0c37b06f2374a0cec37d1d8d066e36d8720831f37dc3a1842482cb191c3528666827b1b4436b831b24f904e62208e2e826b12b4390410ba532153c420410986ba11c2082c655041219ca081c6fb18c503ee1f6933481ef168c9cd40f5a3c621ac59640e1904a4bd206fc671136503762df84e7259d036e7368d41033a3902068c7730b0234843a38030819b0c941968ad081631d445c640a39f4e155a018ce8b2581001e00383a507462952003ca11075e2e2a002c005053e00fc0188007053e082401f80591d7e05044c389b28063001414f8209007e028c0188d09016102ce3b880808147001414f8209007e3afc96980a3261e19c4058c3cd21e5028e98790a4813343b42aa408783260432040c353072901fe3a480438a7e010a02bc2890a72438a021c53d004900ee01d8bad075e285a01dc3a5074629c201cc03907460ebc4b9403992360e944974031807e093c32790a4801f106c97b400d8e864b12003cd0917c90016002847708d60a7c23a803f0412016401c800722763afc461827525a64ab439783750f86030406282fb14da03dc337842d086e10ec67c92ab255e03d4006815f072a1db401d931701be0384040800f0e321c7c6af8ee51bda3c6406881ea801f037c07a872f14da198c007807f0062010c0e483fb207a034469f404381be3da47898f4d0cfa0332018ce1d1c06379c33e80da801f037c0f180f50e5e29b40d7895f01f6188c0c985b90062010c05184fd10b621644258853010e015c007809907f6378204cc40909161f9c2588d14810f04e40e485611ea23d2c77386c10d9d010e09a80428103082414f803f078e0f24124404381be015c02180b11c0d015e0588e108087015c040890d081202046f68d0d0cfa4142018c0df0fd21fc4429885d169a13f40688d3d1a62350c2478d3a801b082402c8005053e001c75f87c308ea4ab489d872f14da33e407a803f085a4abc33792d304ea031495588c3087610dc07b82fb01820dd401c807508ee11ac08481bb010e010c01d886d001a00c44af80ab01131e6c31040319d1a00c46d6400d9cce18d40448099081202cc00640999f0a1c6c79340899e3e1c6c7bb40438376465407a92ab14da06bc1ba8119022e4a649e78103034205d43b68089026a187c3f4902f008618d40858561027a026406e404394da04140218562810f4aac3e184750e5e11dc23580871fd24a64081876d0112257c73b410981fe05aa06ece4d1ea621a477d404385322a041d58fa4800f001c180805904120a7c23a847700ea00e43b8803f08d6010c2168cf9255e0424124868d07a21fd406e413b8b16163c5264109879e046406ec39502d640cc31c805383a607ea021c2091cfa0c0a003c209053e001c0b2400f9bf637bc6ea848f1be1001e235803908ee082414f80591f524f5c139831f05f60314060901111a60c5c33d8005007e198c337843719f203dc34c80f50ed2010c06f800700a61c64007815f262e03840668de71e263b8469f81c906f603449bf40cd87f63d340668f5481b7382c70180cd88120a6427f407f80fe020477e405381be3da470e8f0b1ef63e2c79e81c900a601fc22980dd0f69001e23580f701be19bc34c8769035e427421d8437085a198c23a872f08ee4f5c33d8007019a03ec0ba81090c4604ec0c78f2f1e32036c6a1418f8e3e2d3442d88890d72) (ReplayFast.packedGroup 6 0x38a48d08f5708ba116401287f9080a098c15648d987564a24438c1490b4e01e4429887310ae11640684029832a237c014456588c21dcc0a485a705123b4c6908537276e097c34c419581661ac40ca86a70eee29b44af85651896189c438484983ea4f922b2c0b30d4e1ac40ca83ab25120f3c1bdc5df13a906563bb837b01661ac435a83ab0fbe0f3c496819512a629120cac6b10d6a0f3c2ef892c81ff03fc0ca437b92be0dec4af85650fda21221bdc37b11b1257e05986a70d6200a464d895f0bb627524c3c4bd09ca11fa4afc3cf10e30eac9444029805202cc35a86b10eee21c453385d7148a0eac3ef8953825616bc34885d514b921c63b8826b248a01e4471937d055623a423b80eb1f860d1407888710b5e241e0b884230a9e1ed2438c907016500a605986b50d6200a4438892c80e309ac03882aa80534914135877101661ac403c88e3055611dc01483ab12b100a63b8826b11c6491403c82ab01d64df44748e87068a3f0c05a8953024a00a24a9c0b30ee209ac471924500f20aac23b89078d6249dc1d5885b8bae2cfa059c77710b602cc4838a6d122b24542cf814900f23d5c0fc81f112a6099c1c892030f520ab24a9c59f0786031c49fc45d20d9245603283eb1a7124360fc80d89213167c03c81f51ead241e42d88df0165241630187c891ff17e477448df82920a2423087431da646dc302860104e2031c1e1807520f121ce03c885710a621cc47f8024916b01e447182ab0abe00940018480816702cc46f89cd10b622d43bb8a6d07562d2431385df188523fe08c8cce91fb047c01248b590b623f43f680b3109222d247ec0b311be216c2b288b481671aac05988df13961ddc536885b0d560eac5a286270bbe310247bc07726f902ce059885b11e71fb4470ccc7100316cc40c83c3100121262d9877104d6491403c88e326fa0aac07583451f864efa2b3c6430c7a17fc1e140b38d6e237c42d80b3149e159647088f282671dc413588e310a615a2059c8df0ace02cc35b8a5b0baa2122059c85b0b661adc539877711ee28fc2c583ab0fbe23f4138826f01660e241e3903707ea41140f0816f0b8e01bc02140b384e223dc51f8525016605141e183c7026616cc51380d307b215947ae85e30e3235fc2e48d2b1ed123f61a985250b161adc539877107260e5c1ea8133028a15942f183c701a60fd42e38321237d23de2d9853119e61e9465d88ed88561c722b3c85b11da23ca225c44b0266159a479d24504d61dc403c88e326fa0aac07588e9068a23c63be8d7e91d31dc447448ed91be216c470d24504d61dc42d9807926fa0aac47088e308ee03ac74d81711f8623a618983152781238e1ae932091c314c4679811b0f69237e46f88e1079e21aa470c6ab079e211246fc8df10e31ddc1e7887091bf216c46f837b8fda16cc1bd88190785237e42d88d983ea09ac3b892450b6601e40b8816f0242045c0a2848f0b7a0e4c34d83211d95216e46c923910b521b60c2886c91b3216c1e788d89117222c2c848dd8bb2175c5f648d991b2216a46dc5d90c9923661d58b2f0bae2b8c58848d787562c82469c3ab12a522ee021856890e30eac3ef4071917a4914135877100e201dc2478393072e0fac0bc485b90e21adc42d88490bb6298a42dc85b04d61dc492288bb0756225c4a948bb90b649141358771112e22ea45ec45f0e0e37a2439c07910a621ca45dc5db167122ce3b8869b116646da42dc8710d56216c649487190e2273245ac3af14dd22ce22f8710912f0d4c03c8853072e21ce42b8141004921c62ed8c9490d70eac5a4486984d62fe242ec4eb018d216e2ed89ca90b30514063485784c608bc1554853847a242a428d0d9109b3c3c9a3484ba6de177c4df4849939a1adc493484587562d12420c5cd235514e629c85b88c4f16ac31347ef8bf21fba41ec5130c8520e62f1926a905704ac6794821856a48a237fc6ff0e02031a0dec6ed037a319240cc6092731021e0a080868537157c1b941bd853606f2401cd070f3520069a580c68f931f243cc47fd825614a23fcc0b71f891fd63cf81d3004d1fc6304879c830f12640c347ed87d62eba3b0c7610f923ab2070c0e110291fa627984c08fcf123c1cb41ed82e205b40f681508fb70cac981879c8b8307742c2457d84c6009225dc2a719860aaa02cd2ff27ce04942d581f50ab2190c31e80470976170402c409d81c60272085c647010a15f2009c0130215028e00980a28fb3004c7fd40d18026034203fc01300fd010e0098042801b004c00647c980262b1a018c01300610266009809880af004c02b46c380261b0a1a3c013068d1ed600988408e3f004c5ab40eb802603aa38ec01321d90856009821481cb004c072471b802642e2373c01316b1004600980108d9f004c8fd46c1802621c235cc01325f519f60098e388c6b004c6c6462f80264c9a314c013202d0a2e009828a8c4f004c41c46258026322a306c013277917d60098ffc8bd7004c41545cd8026445a2dec0131c8d16e600992508b27004c40c406d802601b22b4c0131d05147e009851e8ac7004c58e45618026410a2afc0130ff11456009882081b3004c06c450b802624fa1dac013076913fe00992ca8703004c1c044fd802623b226cc013153d0c26009830889af004c48a434380260d0a267c0131435133600991088997)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10434683cf16762bc459190830bda233c43085d7162616bc092925302e2411458a468d8d4e0864020868d13822cec33e85df186d1a3610c83df0a861a2e47b867d8b5e153e0958873085636921efc6a70082176c2eb89a085ef1a4472a8e7901a60ae40b7410980f21dcc0a483df0b4e476c7ab90450c7604249db931f0b0206c422e8423099a335210cc3af008200a410c85b3107a4e2c2a782f70bc2249a2a7c7770d4e1ad440684f18bc228ca199c3330e6508661d7854f0082086427883cf0b97176c493454f808248c43bb84f1079e176c40644f189e2211435789fe89e31a9c35a88f4894b008c00c824c83cf079c0b342198432298a237c5af20d90e6e72a84e702d10bde60986af146108663578c9282f3086436a41698a62394a059c5d70bba28ba02bc0b52421010605987710052015c0208353025616bc1e68529078e427c268895f0aa615642af93b3032e21641c98b4f0dee3172089c3ed07d6296a027c5310e91010602b80b30052044c020804f03c205a43798a4e82d307840b484d10b95013e02080570b5e00a40598113009e05e41cd826f0d1a4e8c1c482f708f6074c215871d02d50e6e0bc80290166015c020804f0dee1bd42d7839b14de120c8db8eb90b7a01d40a0811b125a031a1cdc0290166015c020804f0b5e116c34582f703a60e6c23592a70e3a153c65d439b805202cc02b8041009e1a2c17b814508b605e42d78771090a01bc3f342f782f200a405980570082013c37a86f71aaa16bc3b880c707ea01d41ac84850e92153c0b882050e6505e601480b300ae044c020804f0dd61bdc37a85af0a1e147433e93dd094a05e417b826f0d1a4e8c537816f02d60e3c23a841f0e390bde02080290166015c02786f714b6076437a851d02f216bc17b8a6f236e3ae42de811b10dd0bde01480b300ae010402786f50a3a1bdc0bc85af0cfa11bc0b7404f809e05140e9872b0b5e1dc40b7816b08de01bc08d85bd0d31013e2d782f71aaa1dc41fa8a5b0e5e05a4027869908f6120c32b8435198620b427841698b5e0bdc52d872f0ee2216434d820519861d0c32d8659090a468438d871d02d10bde3b8827112be1a6a020c0570b5e00a4059811319be010434786f50dee28e40ef839b265e29bc137868d071e0bdc52e468f99be279c138826f05ee1caa2e5c27104de0bdc39785af0ee21a3a17bc5af0a32296c30b81db0a62172c3d286912342046c265404180ae16bc01480b302260bdc4f88a71028a0e6c020847b265e10ac137868d036529c601480b300ae044c17b89f10dea1bdc2d780c700ea120c242845b27460e6c21e8e2d0e3527c637586f70b5e143c3948a5b27ba449c0a2839b265e09bc3468a6f071e27c40d94a6f8b5e01bc21e84808737116c9d193490e8e468424742f780521cac02b85af0ee20e6c01480b300ae29bc0a282f704de16bc22d846f0e3a05b2537c2f70b5e1dc4537872f0d1f013c1cdc95f0d31013e137827108b6117c347871d0666434c66181b3049610f402742f78ee21a6c17b8743073646840a085bc94df296c13889e694bb11ec020842b09fd27c6215841e90df1d0c4f8800c83670e3c27f4057816600a402b81b314ba29c40f0886f0de60fac537486f94e207844378a4f8dea293a437ca7103c22a5c4378858952f45f430f4a7186a61dc466f80810726077c1388a390dea21ba537ca5b0e55297601480b30eee0854526ca4d223d293e37b8a398c3e188406385b303f2159a4f3c771278106ce014805701661dc46aa8a4f14e2279c1388a6f10de1bd452e8c5f0ee2293c53889e704e200a4059805714de21bc37a8a5d07121a3413781b3079e0d4c06c8a39024e29ce03f899a94bb02040a280c700ea29724f3c02914e2293c6aa872b0dee279a538ca4f079e00a428c850f22dd28e651c852894df4e8c4374a5d82820d4c23f84832766055c2944a5b8a1214740634a4f8166447c01481b301661ddc526c5d7211928e6002816689e31bd422f84f1190a1a62278c6f509e1289e22d85410d2d286e6108c3492a728e42c68a3c84bf05141c840578ee211840a485a711be3b4c1448d210a7614dc4a98ed9236e097c83a826f0c76075402b806f254e12040908cd4942f0fac0634a11a13e15021f0c3e107c6031a4f3c3530ee20e4c1cb81dd078e0fd247ec12f11f910be22185530aa210bc38e44438a660e3c38e84430ab1257e32d895e9397187c0ed85ca92bf1d0c32c871d0aa5254e3a185710d3121be1e6886e92a317442eb8bd2925b076400648d983e205ba41ec51321fa18bc41e44058e5e11d415441958f6a155a059c029016610140ca48598dea117c34e44058a324c642d9885900f241b49be845f067a08140bc816e832b49141d5819500521dc4135829511c6216403c935326fa0aac23b8405211223dc4a88b0f0bc2236457e48f7a33e46a42ed8ef11295236677884352251222e298888a81671bcc66f83eb1f6602ca45ec7a907ea4df437b931908de37a242cc26b0ee20e4c9ba839105ee13b40a286f7018e18a447b419580524914135877100f2238c9a9937d05560cf423b80b3032a10141d58e90880b1dc41e5909b07ea05141cb81670242123a0cac26b0ee24dd41c8845f10b102ce45e8d5519be078406340298eee00a4536819511b202ca1efc5990a5e01e48648ff707be) (ReplayFast.packedGroup 6 0x18e23fdc1050052193c3398247046e1dc446d86710b6623d416d81190ff504161d78104948b29f454186dd14f527c63d98a830f1904160648105163922ce12d86ab1482162c528425b948a162c52941059466236c2d980291a1210b4026848f0c9e1dc4064810504b60042082cd09085a013424790cd0c9e1dc41248105032e27c44598dab07264aec2338055121a12842df80aa945728ac2f0891e94bb177448e48b38ee209bc0cb88b306420e4a46dc02914ba10ec57888da94cb05545a748db8192236c53288db01922c761d58b1194021aac5024a678046299a3e2c049022e1f12578c679046e091c1c78ccc952f194c32a88fc8817102c69a4a5d91b6032452e4a7d952e29f2563c245153f0bf433846bd86a645a41b986bd0caa0e5c07e841b0cf12a5e3558a7494f71aac53d4a718cf200a2537c02111e9299e010801911e9297652e86b70d5e312c2eb8c9a94cb1adc35783ab16a1297651c86ab149f29942eb8a409473299c2eb8a4492a702dc062852091b700a48e388da827704ec4a948db805227fc21f842d091e03243b888db147220a4526c8e307f128e63b88dab0c9e1a6c22f82b3252a43e246dc26f0ee200a432789ff087e10b4866848f11b528ce6ff802893ff34240144387870e05b24f8c64f0ee204140cb84ed1b55279e2d9825a931f19e4151847e8193085406447f18e3a1a020cac015088e1fc498986710e861cf40ca48b583e2059a08ec11d0aad032601480c9099e050445a80290c1a03242678021238e10ec76b85af131d233e32892aa916b22d401480c9099e233c30680790282045c9a98167079641149db810d030a2fa24c7c6710cf234d439e931a925b0f6457648b58052233c8b74889899e1c5e00a90fb0c1a34243b8826b1b5611a445a40c98052032438b88889227230c95686d28e2f0f3c47b8247046e0bf4338841b028204641e3871691ef19cc48582fc91eb106c3e2c3810ce102ce059867d0bae17643578a2a81671f1405985dd0d5e3022476c14d0c3d237630682fe90eb09d49568874911b19e4980841a911300a4414880d887616bc40648878caa09d49ca482d8b4e4da238bcfe9105a1fe438b48298eee29323e2cc370d5e28f21f1c14507c60e4238bcfe90def41141c846bb8a3a11d4239817102da1fe445842fd8c3e05041c040c98052193c1978d09085a37fc3b880c907f204641e381411fd2411404040c98052193c1978d090ee237fc16d8b4711ba0324266867b002200a430682fd0fd519ee08b92b4865f1dc437b82710d350bf60148d09087e2d1c3278dff0ee218341248105032e1bdc1e5839718ba38b216dc46b000a36aa064c0290c1a1dc432780c9002223746ff825b82820e5c002929902d9032601488dd238e37fc684843f168e193c3b888cf0c1a1c5c3318cf1049242b49e781fd020a065c6d586f708d605b40a280c701921dc433d8375072605c48a1881d0d76221c444888d206220a43e2825b217a336c65f8cdd05fa0b6c19748dd8052471c684843f0c9e1dc4467860d08d236ac13788db80fe2fa2467c8cf11b6133a2b6cfe30ada477a46dd0470ca61cf428790c3086e01e4211901911c6169c14e8d910e5d233e82386530e7a1d0c21b850f2186233c242800511c63ada467d0472186433430f85a7208e1954329850f219a10dc0a0815d004a21ce80c804510df139425f44f982d605b403984f890b30d4c26b482d84ea00143fc8166901b4c4c33887430caa026230fc7450c3d1fc633c8673088e0e02345c3810abe19c230fc73d0961145e1fc865309910e6633c8431073112c61cb8395020a4b4a202d1ef0c3d04e69898441027219c432a871c87e7041491e42a98a2e141406342198172030c0fd40a98eda4e8441680598eda0fb43f8404187960162014c0290152086402082a907bf14642d9906d08460fcc03042a98152245410c41b58bba263a054c0a907be48e402080a907be1a9c40640a987be00a4054871b0432010434583cf07960aa40da88db0d4e1764150c3ab160106d61e8850f1316440c21a86e1235e3edc27284c508fe06d415182a10aae26b405142a987a20f3c3b680fb1e3614bc2cc8ed70c522a4c21585910962098c154840500ee0d0a345c02901520864345876d1852237430786e10c520fb4308879c8d170104353867d0052010410c80a90d4e1db44c586e10df218a41f6879d0c22173c2eb8c2a8cfb175c2ec8bee87bf0f7c10c88590cfa1a2a430c4e5237919f62ed83df0432216433e88d290b30f7c3bc936f07bf010435383df1382177c61b80410152086442c85d518f91a363468d9481e7027c07943df87be1a9c10c80410cfa0eac2ed895490b301e43b685310a86098c7ec82aa90971db407d8f1b105b18a43998c1f0a3a0ed23f3cfef25551c6e3b686ed18ca1a36089872a81531a34054871b04321a2e33e8b388a8716bc34888ed0f4902a638d868d0a86086401485af0fce2b8c054454384321c6c2a183ab0d151c6e346871b24721a3438d8779909630d238dc68d0756175c58883cf26dd1a36020868d0d4e1c6c3bc480d879e244a3f3c50f086a108a3bcc3ab078e2cea38dc68d07961a341ef8543078e0eac47b469987562c8a347c5db13411a3635380410d1a327c2ed89d9079e0eac5aa468d8ef20eac3a68219005201e49a981090d4e)) (q (ReplayFast.packedGroup 6 0x24406802880f70eac8cf4009801200a4059807b0ca20acc76690bf21f60904328876d03aa0d7403f8749004205041ca91d91fd606bc8a287030a2d075632881d482271d0c2fe9227038103ce0a5839481d302e41a240a9998a26742e88ac080f703cc05980e900121db4014811300b201ec11880a900f216cc34683eb07ca0f0c211906d0cde106c2168d89015a4a643fa92b480f700240898059016603cc07480790b660aac13383c320da01ec5924113816603cc00480290962090411881130d7a10dc29046bd80121af41ae876d016605041ca83ed11c6099c01480f309620904118811300f203a453e85208d7b00a426780b28d1b1db4401879b04ce187618a82ac82271db430688f50282238c1ca88ab02261cca258c0b301e6002401484b121861482218c4310ce112c634686f901921db433982790e8a031c228c3ed154503ce0798009016600a43b682fd84d6193c7389245020903ce0048071016703cc00482fd005202cc11b83530eda1144337855f258612c2228c247153d02ce07980b30052002417e83530eda1ddc30e87490caa114496986bc88a30bf401480b301e600243b683530eee18743a486550f364ab435e40f38166002417e802926760d0422887ed00b2331c0638dff048e43341e183cf00ea07e4079467d835e45142b5c7030941114601480090eda0bf41a984510ad619f43a48247046e23d408384b08cfb091c3378a9e8c3b1d0c339456b85fa00a422888f68a2f10dc250445180520bf41a987eb08a22fa42fa8dfe88a3433401442fd816611442b5867d00120bf41f683eb0a2e03a43b680290c9e331c063861d046a1b3c4f388f48c3b1db430e85fd1afd15ae0598451005202cc866856a8cfb02cc228851700520134684456b875615aa30ec259200e09242a08fd885fb0bf405984508adf041c1ca42fd8a2e27fc02680290c9e10b427f856f05fa00422b7c0090a2e27fc0268029085a123c3b682590add15ae30e91cb0d6e27f228bc0b3146611461d5856a8667200430387c885fb041c9db40b381d200243b680292702032434686f901660d4c90a82fd046e091c43a868b06660fb40898733198611fc3378e7086674e043b6868d0df24854064879d096219f40ef8d5b14b611449a842fd801202cc014938111ed02ce00480290d1a1be49c080e90eda0bf428b866f0c1a10b421b87490cfa0fb408987330666081412c8541264a02ca33ec76d0cde18343a493810962041c2b7d3b30725145e00480290d1a1be4064938101d21db43388745242a145c1f6811308a21cca28bc8870ce10bf601486790ce610fc014800927020bf2074c029270a03a2266ce912322252a074c0e910e2002428b8029099a03a228bc0e910960022264c62926a2031a074c3ab005219f4074856b0ade145c47684c88adf00a4538843f0ade053430fc3810ce515be33e80290c3e19ca2b5d1e1162103a633e80090eda00a407d8f1b0192183452d80c70e6603a42b580290012032433e80fb14b61ccc78d80c701d21db42b7467d80121db4014864f08c24aac6d5826f083638cc00285a70901148630e86ab0cf913360a4807923b6169c0b792190a4210fc216850b01ca08142668ce519aa19bc95545218b4e052490c807902de476c48a848501de14848618a450f8a0fb40fd45738e8a0bfa2b5c43f096205341c0912d0ae615aa2b7c671090a11fc3a1856f11b9216613c80c68213052480a40c987d61bec6ca400980520324004810908763b349c288b306f520b621d84b50cf214cc205c53502090dee21d80790b5e102a084c3ab001200a408482b3047e20b4355885906f62c4a42cc10914f620b4355802902123b3400482b3047e0eac42d482d805204247668009056608fc06483ab162e10dc58e4109875600240648029105a042443486ab10b22c4a434c859162d0426014800910b200a400483ab105a042435585d7167621a442dc43710b521a62d984230a1a216e2ee8b0082130424064802900120eac21f8437163a08fc54141098052002457883ab01920424416802900122c74434885a963b17745824af1847e214c29481190c492a0e29486c78ce604641c043bb856a0eec6b386c694fb122c4c34a7b805200241bdc6511d9a1dc41358dab081a39c41bd4a458ce2133c0a0930e91ff123c01288db8282045c43648b3a3a21dc41358dab09da4a5499c4869967a10dc28684e5234d20b600480c900521dc413591d11b5613b494a800900521dc413593388ff7029c8a588fe8cfb19f460485dd186d187630e8c3b0bb22fca30ec5d718190fde3b9865105663b3446790bf21f6075608285150abe10441ac813c821305240048773005204241208231122a01e48ed85a702de173406883f7105a11640ea848f01ca18746a281b10d5f19bc242410982920024064891500f2169c67282ab02de099c7e183c90211170e327886886f737fc082d0fb04820092004c02911b6002408287fb270610ec2d484b50cf24ebc3a385331a6a00140aa839684870e3c3f84105a70a00a2004c7fb020a00a447b8aad048e08dc12180c911b616cc1e783530c4623d454f811902823fa41e384b102da0d040fc81f1262e11d42358005032618e41c883ff0b861e8c00486b70d5e0dec6254009916629147c78f3d1dba00247bd4a538ba217746004a5182c2) (q (ReplayFast.packedGroup 6 0xbe204dc09b001213ec3558ae0813702cc347809b07564334416856c8d7b1b3c2f086bc8d7709044d546b58ed20712347c3ab00123f541d280090bb62b72346c43708451a2e2d784228d072c4c2c58b228cab258c2c589648c8300245d586a71761185630a85d70bbe270230ac68f186d06d65a2938f036915b62b68989129515b62ef8aa88a9315244d185dd132115262ef85e117e1053e346814e8a3b163c2c58b1e89f70024030885a89af249c2f08a30889f00245d586b514390fa61f489c50baa32021f4c58d0bb626ba1e2c3c5134a176c61d43c58bae177c4e2430d80ca0c343ea43a18ea21d4c5c4435f82e203f40b742f980122df43588b768137018404d410389c61c4204dc0090eee2b94358923680c301841e680b300c2453c28780610672040c04d800906be0be41cfc239045a079a17cc2a70fae0c7c17c827b002e1b921afd3bb00c1040e03083cd02050b3e21a84c480df10f42d7806f090905d634e8fbf0d36119c9424049887a01242ac41038166040c0308175229d079e1c781958b5e06542a94175813600240f68061013605d411c822d071e4eac0cac5af1fca1c720bac339054e4eec13290c702ea0aba0c4c615089d026e03083d101350606241848508b6112204dc09b020601848ac916e8207026c9b28060813f0f344f9409b80c20f340594061832a47dc04f81810a3a0e8404d810323aa3fdc030846e830300241d081950136027c08191d500823fdc09285af24a64874571807920ae0f2c39f8b250fb6202c97686188207027c04d819507420604406810283030af41ef41038136027c5a38103017228aa081c0090742065404d809f168e0f1c0818a2a8117022c15641038a3a01dc2d781031649027e1cf809b832a026c04f864107420f7a04fc195013619048fb85190742261c2d98b24813706544cf91f70742027c0c484cf183e00540f382a3018e026c0c042a3867a4d420f3c50f218610dc37091f90546263c242856d09c9062652e809e817b0f3c4f9409f832a267c8fb809f017a133c87d8c1f059e13241af83e903120f1205ecafd013f267c04f84cf09ae0f4a04fc0090742267c0ca854923ee4dcc3bb803913e6221c5a880bd0caa0dcc1238237013e23d4010911303ce01d49a880ed02ce034c6558683034729dc0d18d1f1c45079e32a80bd09f647d496d87330e5a205c0f34655824e04644468575846e23d227dcb5123ee15d4399872d068613ec21686bb02320fe444644fb8ce219e43a1873d0caa091c345879d027e046427d4575a1460cfc1a181fb21521e6c39e867108e611d482f40bd8ed6169c05e80b50a3a01d49a880ed0ae902f652292db0e661cb440b8f1d0179291699a834318c5267e1d08b11133d15d6241832b0aea05ba4cfc3a1032a291432083df163926664cc899e8c8314643018f1b0faa167c0328caf01b21902081c0790ed63c6c14b862906560ab49aa810301150a5e2d382971905286e6338a1a930f1ccc85490a3198522ce3a788b28fff002456041958ffe2d244ab8986823b06543a1811d0701261e3ff938b0ffe0f3c4c34b518e8a0d541ab841b0ce1261e5a487ff130e02cc26780211aa62fa24c3cb490ffe0e8428790c3086e3fe48238655130e0f3c1244987884601e42d3898696230f3c5884b4d8b4e4a2a5a4c7ff079e2d1a596c4b709011ffe1d08b2d0a321ccc8be90af09da14642d9906d0ffd2d1e1d08b10933f3aa44cf4b45a71e2682596ca45101a0e845968b2f148a28ac5884b2fa5663eca588c0091621218628787af086a21848814b2d948a0e7e58e839f08761d0c0048ccd13e52c7600483a115831ddc56049d993b2177c6274b11a46e1a9c570c3a507562b8257ec00915e30f1c4f94887875e221a560c03b00121a9c35a88869507133c26bc35709ad0e861d083cf15052a8e21e842b09592a0e54183a1001202cc0f6c0791fee04942d792530a6a07b254fd1cb161e177457e4a8387424e2c5414a7d94fa2db42ee8b74950f2e7c2eb8b7a95070e841e780090eee29ea53ec5d90bae2da253dd10f14e3175c3dc4147828e0a2252ec3cf01650e8652e83a11467146415f862f21c10e861d08a5d146600241d289939326176c2f08b6c94bb2974538499794f626a42ee899694f7177c2f08bf694e300244fe4a5d948a16cc41e4a45801228d61d2835d86ba2dd42ed8962923b176c2ec891c9467143c21a9103098a41cc23f845b1fc614c433f812f095a025c02a918a9333177c4cc4a2b80f204ac2d7817102da07440fd49ff8256302a4fec3a512510e8600483a113cf0eac56a899d8bc23f524c9c9610bb225a23e2cb9304a10e8600487771326443c00485df1faa00241d085df0f89264e287843522061314839847f1de23f8a4c6c3ab150d24a64948b690bc2258a494c5df0bba258247bca2b0bbe29723bcd36f0ef123b62d487a691bb28d42f0892a8a2f145c9cb8a3c89e313c449448b38ea21d4c5c248ab8ba6176463e4887874a2862089c73d022521d629a83f890d321a44c985d3137121a62f085d518010f062fe83c090b71ddc57243c187821e723fac5e10baa2daa3e2c3ab128d1b3e4da85d313191af62ea8bfa8d1b177c2ee89928a432dcc2e98b688a2f177c2eb89248963177c2eb89c886bb177c5f341d58b7a1a6a059c00913e500a610482748013) (ReplayFast.packedGroup 6 0x29c091c12b2705029e3bb9139116620b4003c8b3074a270c50e800716ee177c1e7896a800f22cc4e180070b4618141d28a1d00c20f3c494896324ce029c2438655079a048c2ef8971126a0ca439d85451025048e1d288b31386287400383cf075e168c30283cd0caa1d341e381228cab2e042ef8974800f0e9445989c3143a28ac0038b770bbe25aa003c3a51166270c50e8a2b00c2001c1d78a31148a0f1c09185df0caa25d448d8063201202c4371896c82470e9445989c3143a2a6c5c08a0f16c202c415a83d902462de2522c3cd138528c64b18929078217f492d8a3106e608748598cd2946305840e2873f20b20f1c0524a2b879e270a50ec82b02560f3c1b387f4938748dc45983a500c21ddc32489c30b46287488785dd0ba2177c56a910b00fa17e40539267098e121c572860509e6280c36e88548a4349fc2904a1d8eee3fdc03e85e10f5e2b524e1c8b3074a1ddc4e1910f0bbe241403e49c38eee270c03e85e10baa2b54778910a94330dcc09393b91d8a496a4f4c5190845276e286926893272a6c2eb8a9c92d325a42ea8b8e916722cc1d28993139a0f3c1ae499391660e943bb8a7b0f72176c90e807c91670e944c983cf0eee1ee42ec8ad48fb71f6c33240078ea21ddc00380b11165017602e837293871ddc0f6c1ed2271263e4c785d70bbe270a220c12b088113de27b8fa2939b04ac1b342878b46180c143851927350a1e3b58603050e0caa49fc64f127d27263f1879e937f31ec2ea89be938b16cc8668437167a14349dc84e520e611f24bdca8b0bae2a3a4a4c9490ba6253a28ec51d16161634587496195d6175c5764875884219fa431c4e508f911e632490208883110423c886310ea155a482c777227207d42d981ed00f2443c0b7905f03be02ac2ee850d22bd12b621984ac896b08fc861427b862209ea15fc50d096a12f455382be8feb1fd44b085d312cd0b0e1c782c3135911e623c8a9712f51e163a387848dcb1dac37248e9862223a2424c5ab109118163b589048953139c25443c18e820f020cbc65b032d03de30280f68823104456949c186263f0a309c76b0c25194e0108d528863194c21848638a66218a257c6db095d239610588e4891b2b8424649ab86a64b524c8c265055522f62ea8afa81630f3405846cf88524ee234fc41f0e7e1a7a351c265043513ae3b78745132212b21cdc1690946030c3dd839a87831d1c1e090588977418c1d0c04b089102c64f483a101620d4c3b8826b07260e5c0ee84bb078e22f225dc77104d60e4c1cb81dd0de63554064869d09d63ecc6ad43a18162085425d83a08d1f1d1c29a853308ee0dca25dc3cf00dd0fa635b84b487430f3c51a41338de62c0c91640b187420d4c3b8826b072602c435183eb07d20f3c09983c487d3331c1a9877104d60e5c1c981dd11c6491425d43a1816201844d583a107d21a3c3bd88b9106a0f1c93985df0d9d1a3e347927287d3189c1e383a100c20fa43bd88b9106a2704367c3cf0d9d27062ed920c87d304ac2c38691079e0fa24d5c0b113562bcc55783cf0a1a053a4d5caf313551a3e2c5868e936b2e842eb8b7c935f310c2ef89cc935748342eb92729347196490446a386a61dc41358393072e077435183c70a521ea44cfc15505491a8e429877104d6238c1a983930b7a0e5c0ee847700060f1c84086a29323118c351498f9872176c4d14989988e175c64c4987a04a173c2ea89c8826704ac294822f10a60e3c09944bb88ee12ea4c0c5cf0bb626d24b1c9630bbe17444b3496396e617544b149518e8e218c3c2489796ee175c5cd478586aa23f452584ac816302c43b8826b248a225a058c3cf016103b61ec902c815302a40769175056a2542076c0ed056a2f0c2e78bc48ea72adc2eb925481db30b461c40b181da01843c2898113fa14349348aaf08420e943a989650162348c89188790caa228c2ef8a9b17021b748fe47538ea62dda4c0c079198e20041348baf06260ab24b2c96f0bbe2dea446c5fd264a081e103879c8f0b28d4076c3cf01d911be8d6878481db189c037c12b0b5e01e40b685bb03a228ac07680ef26fa0ab4037868b155e11bc8f492c70d2d12fe2d4850d086a1e9c23d84851fc641cc25f46b7887a10ac47e86ab871e1a02187c5bd00ed026e29988fc80ef099415382ab04360c3c03b834480c3002403086ab0d6e0e944b2809b14322a0c570409b801226043bb809b079e44e444689651302190404d488d80c21aac0048987111a2b824c3c00913020e944b290cd14f922364c080610d561adc4b283a500122a0c4468a18930320344b2c3a500c2002435886ab174e259404d83cf246d25960308009074a1ac456f812b13fe0d9c5c885d316dd250636e83be927f1da403f480b9676175c589464190b6045c267444f96021774589406180c200243bb8ae5079e01841d28009089e2e842ed897089f7169c280893e889f13ec1d280611016113c3208627111b0f3c04d488780f2108c5a684488d1b16cc286868c90b701e40fa8ce2901700240308a831f351f6e3a2835506ae106c90246e58b3e2412059c0210945026e04d80b3219a27a437286b711ed1b960048061013602cc4f48f9a8167002403086e50d6202cc3a9c5df20511b9603080090166177c9ae46cf92e2276c4a08e0d13011a3e1d28b8885f3091c4d540b3874a)))) (q (q (ReplayFast.packedGroup 6 0x13048b740e98a2a019c49c4077805e0f342158aa30d6e196c117837300ee23f2017cdd1005d015607486d31e1e2a6c155402f80f201540ff870b078e0fc4003870d0be63d24677802f04f6188c13e85b300d23da43e088650a8a16520ffc079078e0f3402a84ad06e20dac117827b0b6605b40ff877509fa197469a41ff8b6608f40a1847700ce07fc24044ad80aa137403c836d00aa09ec1e683c70af21dd42d98119024e286418f80230cbe2bec9e88749242a12b425085bf08fa1b4c9cc82c9078515e61b6805504f60f341e3859f224a04640938a19063e008c32f8afb24924f4202ac0550af22c8c003827b079e49a428687248af30f3413d837100f20aac157826914ba0f0c934405580f209ec2cc83cd078e15e41b585b30b7605b402a848103a20ab46c186968b330f341e3837100f215e632b82ab055e09a47878a5d07861b4c34a847e897304bc554427b879e09ec187812b16450c3e00389c684f701e42bc830f04f60f3c25c836b0b321dd42dd816d04321fe4458921501de11ea2ccc30f04f612e411e822f0af20f341e783c70b7605b43fc814300ce28ba2bcc30f04f62c8c1e383cd079e169c03c84b9045e08f41b5854d8a9a059c045c7f91f86022a2a6c77509fa1d0c0338975133513f65178749018247a226ec9a706e512e61e683c7118909ee03c830f04f61dd409584dd06e20db41e683c70232049c18f80230cbe2bec3a4911327a23f4c23e84ad1bee22a4522427b80f20c3c1b884b9002e09ea25cc4dd06e20db418783cd079e0f1c08c831f0cbe2bec9e884ad129e12e478782c925f20a947e18749115205bc2bc847c89bb0dc41b6830f078e0f3427e85a70eea01e408c8127063e008c32f8afb0e924f447e984992226137218fc067063d13f61b68599025e047c2a6877503c90c3e1e7830f09fa001c59189c689fb195c18783c7079a0f3c27e822f047a0dac051807900aa0ab478786d321be010c4cd40558cae209c52e92e114961b4c7e180f102ce11fc6c1805489fb0c3c1e683cf06e60d5c03c865715820abc52e8ab715f90c3e1e683cf06da0dc434980071622271c097811f061e13f2588c693000e0f3c2d789c694974b841a244fd825e13f2349c3cd06e20db432b8077078e01e432b82af05564b7c36986d70232049c3498d87004923161b9874506aa0c7e51792e1063e1b2646282a489731b4c7878b11054912b63648261063d111e22384ac84c312e498e82610435269e1e683c70e8a0d5451780b725c2292c46282a6834f25244d38d85034e34ca591c68f0aad00ce32b8033103e1b5a4bac13f01a625d258fcbdd056a2b3258ecd0f21b63f9a560c7f915812c469708b03a3720d1407884c495fb05440b34afb818a02e44b2834504220a92576c0031fb64852525c61d223a0a9a18fc8870c3a292c18f82a495d732442e88c5a95c32354421932895bf315c2e88c8c9293314c4a48bcc8faf1f5c84a8c4892a7310462386df1885137623f84dd1152254c04549a58cba088e11189a492734f440628a2e8207040c23f4887816e02e4389469f8cba2a5a32cc6590d3d187618a834481d303a418f861c81d31c4c074808a900b01cc0b847d798b2415462a445780e607e40b74227874a258a100c49f083d07fe20a845727a100b601680690f7a201411381ff04023b243eb8eee87b716cc28c888707bd060603c85b30a320602031c0630bbe0f6a3e5c939186217544d343db8f960f641ed8b60953b01e46728a9d055509ee157827b05552b4e39e8a9686371b5c18d86d08773178c8b883b895833f0c1574ab788c2433c888847e95530e3c1f44a9d86220d1254dc82705592a5e95e86d094ef00845154a5d818202d41a24a4b868a4d82522c6d31e1e0a920b4c49f02d128c6889847c926b24d46224917a3ba245c1564a2f859a2592515c49f21ed28764cc814f036a23ac4cb49c3818e0f0c22f84828b831d043a381e10b81269624b86d692eb47ac2e349719f76160c23d496f9946175c62b4539a11e14e4012496d8cbe09324b5ce5d129d259698e86d286370c6c166494f80ce1b4a4a5c35702a117c636e88a08bcb17942f84949856a2af249cc5df0ba226ea49ac5df139d17c66348ca50be2323a2f2cc610bca323a494c3150e1d1fbe3b985a302921fba48fcc2f0baa269248dc76d038924165299274915722ac5fe85cf181122f64d485d518651a1e32586e321ca157434347fb8f4e1fea28fc0590eda032428f48b39292178445e47f38fe617842e9893c8fe724e42ea8aaa8a4301643b685210bfa070405084e909460de401081908fdb1fb44a785d112951fb62ef919c8c0b248c2e8891e8a430f9419b44a78eda0702185c8791122348c18592808387016466387ed094e070c06342bf886a0afa27fca2f0bc22492053c9250baa296204fc7f30b7a13fa003c521074a001c04f896f014e25942ea882b1729148600383a5013e25bc2ed8b9e814f001c7d6409f800e0f3c0e44007800e14841d288b30c0a029c34684370a1a4ee407b890512c617e49798d7f013e025c00a8af10321027e346809e920b148492e88b28a430e9445986050b46029c494852103ea17e431e465587f61c8a302c0a7000e22cc1d286050caa24a4409c3cd138919561e78605814e0e943bb8605221e177c03e4605920a22ca053c0071166) (ReplayFast.packedGroup 6 0x28bc131836d1335107613392e122a90f1613e80e90146161c1e28371045e214c1e78409045e010c5158476881305040f5816d0e7a0014517839106420c6436943c584fa03a41e7885306a614a408c8067037e1cfc87b8499093e0094131821b059245bc1b6c079060a0d1415241bf80fe098c83d821a81d3028c13e885301d206fc11783710eda161c1a980ed03d70504471800502d906fe429876d06a614a408c81bf11f2098c07641bf8eda019c076874900463f4a0c7c99f072d03b603380251b0e1b4436b8705059903a642983cf0eda161c1a981eb083a03a411781bf008604640a084f921e903a603c885306a614a408c806700fe008c13182a504e6292c05c80f1222611f483b8448814709f41a9818f01461dc405886570e9204ac34740a3878e09f40c7840906da08bc11e83c501460f3c0048af30c4e03b2051c38f079e0d4c09580a301d2050487a8193018207649878a2e81db31cc3bd88b71f56261c4db936d1bbe03b42f244678a520f3c1a9822311fa098c10d82c9086a2c0c1534409878e1022206c68f01461d247f7829a88130f141b6823d045e09f40c783cf06a604ac201c76d071e028c2af814121ea0e541f6819287e31d443a78c6c878b27fc0c7436d84fa1ff40c7c3cf031d0a3e8cd85d10bba2ff20cdc19b240e0a3a0c7c3c7031d0cd627793d0831f09f41a98335031e1dc413590f9231202c480581dd0cae1bfc34d418f866a063c13e8009133625e4127836b01160ca468d83d9117e230440d87b71086178c7d1840309e645ea0c7c33504fa00241a9836d18e61dec45c88b710f23eac1e283f1029e26bc2048c5918962f2c1ec8ddf1132178c36c818f0fad10262ef89d50fba1a8410e842114310fc6639877b116e3eac45f87b707e210242ef895323fa2ae2204c9d108ce25f21f8cc730ef622dc7d588bf0f6e22e41f885df06fa102494b83d91bbe0f5c20681b4881321e44ec8997157e1a841eb8fa3084213cc7f3437d86fa2f3c1ed8bc887e331cc3bd88b71f5622fc3db88b907e21024233c0ed252e0f646ef81b513a6103607c90088813224443c89d9132e25143508fa323ca10842798fe713bd0fc61be898512fe0f6e36f91fc878b0024639877b116e3eac1e2861512ee4a5c258918e866b09f419a826b21b202c219ac3db066a266c13e80091a9a1dec41985d50ba226821edc335133609f400488c1108622fc3db824f06d647f47d186d909e636541ea932903c643aa19ac27d10a60cd40f5c1eb05050cd613e8009066a45bc3bc83c50c2a263c8b2874f051e448c45f848708421edc802819a866b09f4429800922de1de430a9165117221e419a86a0811722f42ef808a87af1f5c8fe8aa515764a5c55f437d926e177c552436d8c7623e429b8267260e101a185c72109e60c2a1b5c91f0bbe17444dc424f849e177c2ea8ab485070cdc02c85fd094e0fac14180a084bb1264117831b10a60d4c0df804302824c3c212926d04b907ae3b6835300b217f425381eb014201fc755822f26190cd62108b1c84fb0f3c13e431f90c612f213ec27d0c4e09f4113802b000e07fc4fe42df8b6600ac2fe81c5247e4e6439f90590fca1eec66742d1878206e40e28373059f1cfc052905884fb0f3c06b8a3484f70f5c0c08fa081af01e406b4269954619fa130c6ed017e1cac96f80231f7506f637681bd0f31093e49d85d1127907fe2fe81eb06fa093c37441a78bae2f5a0cfcbd90bae2f2a0c0c2b102e64f1209fc50f059d044662685df13ad03e62f186d9031d022e2e889bc805f10e4403402b80560854017407783020f6a017c07901ae00ac1e683cf00ee143c370872b067a0b9c274802f04f642ba017c3cf005601e406b8dd1005e0c3a03bc07901ae01a61e7916e80ab0cf439586d30daa253c28480690e86197409f80550941012e888804b08fd00be1e683c7005e08bc4c84069866a102439485610da901560c5810c809713946c484ed0046106454b90ae805f1bac74c802da5be1cb2015c3c707e20f341e7836304fa00bc03c807700aa3f1c2d9802d02e205b4069804b000e1c2c2f9870d19de3674724802b01f201a43de90230222067c1688d4a80970f1c1e780550b6601e4016816d01a605c40f880d700ee2a0c01783cd09ba08bc11e904f01d233dc0a181070a1a130426d863909261882016c055060a3f1c03c8077005e0f1c1f883cd079e0d8c13e836d06e2012c08c80970116001c38585f30e1a33bc7578d4b005a0b7416f8eef25c63c62045c31f00ce2bec9e88a4b04c21b2202ac07900ee0f341e7805506e2069c0458170834f0f1c1e783cd1ba201dc03c80d700aa0dac11e822f06e20c3c2d3854c80ab0f1c1e783cd00ee01e406b8dd1061e00bc26e804b0232019c02a40d7825614b42d7817102da0744295407780f22a0c01783c707e20f341e7827d1fe607fc31185b300ee0c1454e8371047a05c40b6809703e2034c4e180c504d20ab4413861d0d3a10342308467089218e42558621278a001c38680d7034e151c2ef8d9d1b36365c38c89e081af36646768f691eba00ac06b43058b664d320ffcff3079e01bc18783cf00de0f1c1e681ff00662a0c11e802f081e112413dc499133507fe1e7806f00f200bc1e68a9d19ca0aac05b80b501e23f0c0718265155e07fc1b9894b02cd07fe1e78119060a)) (q (ReplayFast.packedGroup 6 0x1743818d9e87ff253c2b586d6816702cc15c43c593ae1a944e743bd9f6e094c3cd4293856a0a4a1c5c30d00ca180c06190e886bf0b347f580c1018a1c141af436b859a3fac36580c1018a0d7e04487a08327064c0ec81db0f390a764e485c684fb3fac18c83ef004626c200bc3cd002d03f601285cd01fa15fa0a7c611259902c63fb8798802f2a0c00b408ba0c638f200bc08b002e02c4268802b00ef1dc41358294802f0f1c00b404b8a1e1b8419e82e6802f053c025801711f2098c133807704fa14a40e8c119053901de00b8077029e18ec0458f1b05760814370414f811601dc0e8808b00ee005c0a783df0b0e0f3c429850f00f2108c42b8b25085208641af8fda868701641a1414f81160f7c00b83cf10a601dc02580090116143c0a78c73165e025c4c78779276213120a7c017011601e442b80770a1e0f3c429804b06a61db48fb9215234e10a43308a7280ef01dc579836b002e053c03b436b86d631cc00b8077025614a410e804b079e00243138c0719a611ba1b5c0170eda01dc025835310a604ac294822f081909f6117863b11f205241338005208a059c3f3829c80ef0f3c13e808b22de08f403b427d8096005c294827d06d61dcc3f380e904c6099c14e436b879e022c1ef916e869313a4050429d8ee60d4c429863b02924c1c01885cd004a10642c2427d802e022c064827d1e3603ec42c427d802e0d4c294876d04fa0e5c0aa82aa84fb005c045826306a614a408c876d10a62bb425d807919ca47dc24085290eda0d4c0ab8395049f0fb431441d1879e2182086cb4f021a4f6c1c8417b8a1e08f411783530e661cac19e829d0532158c0a58b4f07220ef408640bf88023a4a025c04b017e005c127808b078e08f4117827d03a20a640a088e3262e0e4439e817b03b20d242b186d284fb0a7437041d182320a62025c017017e0744127823d045e012c0958201871e33220e8c3530c7623e40a4827d04ce046429d810d078e40da025c04b06e2093a02ac0430401012e05f824f047a08bc04583c700aa07441b5807900960ab21b5ccf70892145434f41d1849e0a7400b808b0e6600141e3822f00aa1bc416686d9079e08f405f800906a60f7c1c5836b0b0e05c466781d114b50e2e021818914b6062c87a40558116005c1a9824f047a0f1c396882700a903a61a98397216203a21b5cc730eee1dec45b8fab26da30141ec85e8849f005c2948353079e0f1c05f808b10a604640df827d049e0c06033829904c6086c287872b05aa09e4173429980ce088c012427d90a60d4c47c82630789093e05f83c70116005c1a98529079e214c0958119037e093c01182630cbe09f47dd82990da109f61d0827d2362469a13ec3a10b06469a127c3c7002e14a44298119049e253c012828b081e105413e4299a2220a9a12fc77d0c420ffc12f427da34e4444672426194a218fa127cf0f1fd64b7c4cf8390837f019c0df873f1ca6127c24e802504c6086c164824f072205540a286290549093e81b93070b8d0626012849f051502fe045871b002f005c045800700561bb40c48f1b0c5202fa00bc0170116001c1e3802b0dda1cac117824f05320bb40de827d0e7a1a7c13085b685db1bb4289850505da16dc39e8c65268a1e62176c81f1fd6030430c9092853308bc1e78299093e1a7a14cc6ed0e5611dc08c8301045616ea127c6ed0e56093c4c581bd04fa1cf434f85b70936207c06086311fd61e7a13ec1bd1f762b4a127c6ed0e563ecc05f8299183e15844138611071616da00bc08b0056001c37683c7049e005c00f80230cbe253c3688f0f059209f44c5890f094244143cf427d8602127430886290aee031a127c3c700561bb41278373024e04644a792df017d093e3a0874505d905a643b888f26da22ac4db886923ca1fca051c16911f9022e13e808b0146053e2c3854e811709f404580b104d61dc432b8e7106a60e4c8c481dd053e03a4922847681d30d4c1c98529078e1ea40c7408b878e09f442980a30b0e0d4c045877311f205240f5826301a2000c012408b84fa028c25583cf029e266c2c380e9043a022c42983cf11e2093c04b850d085221bc23d424f845e214c012837109f103a613e8009014603a425583cf029e266c42983530a520df408c802511e2093c04b86ce849f161c1b584fd09e618e42f189970812093a27ecc73132e25e42a483d90be1053e074814f045e09f41e788530146161c02184fd08ee125487b8515229648d227ec587023213e60a08cce829f09f425580e910a60f3c05183530a5204640a7837d84c6455452e92e30f524e5410d414f8086009487b8495090e266400489970a9206d40a7873b22fe46642a2889107b2228c1be44ed818e07c42b344ab878e12aa26ec3c308f512ae13e876d06a6028c2c384ab079e12c4199899a83d70d4c08c81eb06e512c63b683eb210912ae13e83cf10a61db407480a30b0e00241a98283230e286c6118069092a12ac11784ad8cc201fa255c853079e1254141876d06a622742948119004a098c4d68393031e086c87b83eb1606191424384210cce21dc447898f19f61852074c3c701d1102645381b4878b019c01840e981d20dc425540e9895608bc10e83c504fa214c1e780e90146161c204806708ee088c045c97901160f6450e44ab878a09f442983cf01d214a408c8067083a) (q (ReplayFast.packedGroup 6 0x2eda089c3a31746173c5cb40d7a7a6001a015c0cb005627fc8b7402b86e64344006834101963afc10e802b000e04bc4348133065200e42ed811e81970dcc0658215001a035c26f800d01ae427c2d9850d24b60c1440c8639209e0b9c0a886070bd62e4c12b87050219035e25280d70bfa33cc9ce81130b66206431c91570141044e0898409093a12942d982011a6a1c1401f810c81af087406b8007025e0e8c3fa40d7894a035c9ce84a50b6634d44b8803f12da1022065c21506e606fc4e280cb001a07442fe85f50b8a171c3f285b302d618e415c802122ad0746003821d10d204cc19683a302862ecc9648b6681971e8c06583af27061f2a0dfc373043a00340df8007025f04bc54041bf86e61e8c0df80cb8bfa17d424e80cb0e0a08020dfc9c500570dcc3d1800d048e08dc537802a827704ec5348a550b12291a0c7c22b0c5d05ee3768651035e1f1c40f93010599047e5628ba3193a047c60740278dda143c3989213214618648498313004d052e37681bd0e7a16dc368827d2126139c487861900460304166414794be17544974085800e0c94042814325ea0ad441190651f424a742e78ba282870e8c5db409d948e177c497408597be2d9c5ea8bc117c2095424480851d8202746974133a5ce27ba06bc6810e8609dc06b86d0825f29fc53c89ef1452039c964411f84aa0214696410da13e25aa07dc4990f45032e14e81ae80df26044df404b80ce0ffa015c67d121e239416a879e802f4bac252400d878e00344388016801b0f3c01580171d3e0f3c1e6804b002e00ac099800d00de032c1b78aaf153a03c467240cb8096049c08c85bd002e1dbc4d1884108ee0ef4351406f8232049c01580170096195c37e884d21fe13ac2dc85711a9d0036015801700de19ac3fc80170cd6012c557800d0e8e1d140a384d9184d003602580170ede268c1b980cb047a11dc0c981430019032e0258373211e11da037c3cd0056005c025926f0faa019406581dd14ba076403783570b82118c34a8477054d01be0258373045e08f403740e980ca4bcc0ec80ca80df003429c401780963fcc1e7806f01d2005c4e3406f879e03a4037804a81d3012c07d83530ee209ac08683cf10a6238c08880e9045e010c04f4111894e070c37e8520821b03ec025877106a609ac31388e310a6027c922854081f70f3c07d804b00560f3400b8769021a1f2c35a83c1111a07042fe84952222493c19581d920b214fc23b938906e50436025802b01f60f3442884be81f70f3c00b86270e49021e3b4920b26aa1a6a025c04b0f86012c6e2802a80970f1c1e7804a80b7157c240404b80b6012c01583cd06a6021c08f8419021a08bc07d410d80561dcc0868528810f0444043801707be271a08fc11f06e2047c02d8087009600ac1e683530232049c0df8300823f016c043804b00560f340bd852882230f342568086821b03a4131826703a200aa07dc23d0825021e07d837101f6012c043802b06a60f3402d810d092a0464093837d0049043608680170f95043609580fb810e012c01583cd002e14a410e823f08de0442043c05b009600ac1e68017010e03ec08c812700ce100c1118477083a0db44e340fb80b600ac1e6811f025e019c14c822f08cd021e025802b079a016c294822f010e126418d873d04b9021e025802b0a5208f41a9810d0e861cf403380fb010d0436015852900b60d4c1e68403044611dc0a0810c81f7052c3e7404b879a03ec14b83530eda016c1e2804b092a183c1b88119024e0bb4314802504c6063a025c3c5052e016c154804a85db1db4228404b8eda0d4c02542a986a612c43b68c6507da0aa207dc29706a612c43b6805b078a14a43ed822f047a105417680fb0552104e3f3841285531bb4154872a882b0c1c22442ed852e14a411783c50eda0d4c02d82ed0097262c90b804a85db1bb4176429780b60f1425a876b082a1b844c5850f00f2169c14b833d09062d340fd832b1fbe05ba25dc6ed131512d600b84bb096a271a176c2ed0e5512ee1ef83c4896b0f14256c86100b50f161e683c4882700c4012829922c2104c9d2421795e6271c2d1821689571db4199449f811619da237c36700b50f1624f821d08de2a0c02d801713fe271c0ff81118956044425685df139e27844a183c51f322772256cabd188a315c62983290d4a0b92255c9830bbe2f3224fc46f00b6273400b89c70b660b42237c01708de1f2a24dc40d0c7111be4e6805a889312542564419896a016a181c3bd060602c220ac7d500ca180c37d83ef03a645b2206d28f1649016e1e783c700b508062d9830509d9016e100805b0056005c3e18724840304ac02d802b0a5208bc11e82008807098c1338a2e80b7100c8b78af300b5100e372805a86d71db4258833281631bb40588c6480b7371402d812b06d5035e38287031001016e06b876d06a612c402d833310a614a4117840322dd0cce2d9833288071994206436b802e1c9216fcb1f195907ae274879881af005c06b8dc50e49016e02d82df22de0f3402d876d0a5208bc42983530b6607ac07642df93fe14a4117885306a6100a02dc0d722de0b7c06b805b079a16cc03c85bb199e07e40f88151003e008467b9249082a1cf41b587c90daa181c3828800882b1b9c368870509b9102636b86d10e0a207a200c67d081e451202ec13d0da6) (ReplayFast.packedGroup 6 0xac1a982ed0eda14a43dd80af011202c424a921b00b648540d18d56816300ac00b80af0112246c294812b22dd02260158017015e0d4c17685290f7604ac006808914da230c3b6858702c6055c04083eb25a604cc8b7921b2232122c90a847f0842271c30a898f10ce1de2057c52902561db400680af23061e6c956828d042502be1a9800d01020bfc14692d28113005c015835305da1db400680af201a08dc014824701024ab406281410f420fe41c080890a7a1d22057c02b014b14a448586c680b709b4097401780561db41a9800d11c60e5c00b812702ae05540528a6d015e02c41198aed00b502c6015876d06a60e5c0a9815502ae049c095800d068212940e8881d1fa6246c09d80be815f0034536802b0eda0d4c1cb815502ae04ac1c983eb06ea09fc1e68341066604ec75e8f3b1db6340c06a80ae814b00ac3b68353072e005c0a9815502ae049c09588e3001a0f341a0815d014a05a410e8237103a04ec07680b100c202fe05f8f3a82d3005c093802b0eda238c30f415d80561db41a98397002e05540ab81270256238c0ae8237009e2bb4240415d80561db41a98017024e04ac47180cf8702127a00bc02b06a60bb43b688e303220e4c1f58397001a0f3400b80cf02d205748b7921b242a031c0d1c07503b105761a0815d103a145a0b4c3eb02670a0c30d8200819f003401583cd0a52033c252801706821db4471854103a200fc06fc81d0109033e01583530a521db44718237048e033c06dc38100fd033e01583530eda238c2948017009e14a41238237001a0e0406f404f8cde022a00bc02b079a14a43b68353001a005c0278cbd0cde19fa00bc02b0a52005c05ac04d23a5005e00685e714da00ac1a98529079a0d043b6839307d6207c10e82ed11c606441b189b303a2083c00b84ab01b61e6425480b50c32025c0fd84e1019d036e015800d06a60bb43b6839307d614a41e685e7002e12ac5368341103e0874471819106c6485c38780b90432138c04b80cf85ce16bc2ac80cf0842468c0b4866d0266231c0d1828501b5005e01585290bce00344d9820f0eda0f341a9801707260fac40f88e306ce0ffa0f0c209201a4ab46ca41d98916120a0e8c00d2265033e79d8db31e12396c0678d62837b129450841bb816a0cfc1da41b5801a1294126939d007e34d205ac0b51ce5064e0dd85bf27a905463b6926d24fa1c146ca402b878e00aa0a1cc15190e1224656412f8232049c01240e989ca03a208fc075018d03a66c486d4819708647e640b18682207409740379fb200da025c7050e06031a015c3cf00561dac025860b0f3a0cac0ec87be8097012c01582870196012c015876b0162336437680e90626143c39840e98ed60f340de404b8096085c015404b809600ac00680070cae1bf494686fd062e3f22043c3a31765012e1e6802b001a021c1c5800700962b445dc8be3150207a465c83250525012e006802b010e0e2c003811f000e4b9c0a183a300962eca043c08701d200ac0a893c92369054607480872345047e53485db125d03a61d7802b1d3e00340428af30055021e043802b057a03a43e540878056003407482bd010d00ae1e6802a81af035c4dd85d31329035e2f085d51805021e04283a712c500ae043802b0ed2035c1818e99061e337c6aa81e107de0c4c379884e81af021c06b811f061d035e006802b0ed2035c2d981c481af1da406b83bd000e0d040c981b503a200e49738327074623ec5b38151172d07465688be313c232e464682b502ee0c9471a408793fe021a0a3c64f088e013a043c087028e46d2043c02b0ed2331c2d5812b103214ac2a9855906561d0c65a81f9010e1c2406341b5868227bc53f8a29125e039c52f8151856a05dc71a4147823e001a099c5cb14c5047e428802a81af06ec30486fd24160fbc18c8fc88147247427f402b879a00aa04ecaa31999017602e8b8b0eb62eca02ec75d0ebe31c2015c02b00ba027405180cb092a1e1418740cb800e46d2051c02b0782027400387cb005601740958950813b017401583550e8a269418d84990f0a266c01583550e8201743a2831b09320d7c36987050665017602e809d00ba00ac065916f06aa028c13440cb80ba00348d180d7074e1fd202ec11f00560d543a3800d0782017400386bd028e04cc0a8832501961aa41f481b48197088417280ca80bb00ac1e0811f06aa1d143a08747001a0bcc1af834114da0744099822300ba4982117c17714bd088e1b7933d05b1074608f802b06aa0f043a0835f0e8e1d144fe84b900bb00342a9855700ba005c02692e8837f139423d411f96a200ae015811f138e00ac08f8a3480971ab40254151800e050a015c12b0055052e0dc82cf0389047e015812b0b66047c92d850d02be126a08fc9fd0e49044e1d79242814b06e416880a50bea4162085c5151d9903ee2e7892281af029c2e785d91459032e5ef898302162f02042c6050baa177c51d404b864e1b6c39188a3114a224444191e50d122d9a015c373019600ac0258a35138d012e0258367001a3afc10e89ff0296001c9788039026602140a3404b86ce00344ff804b013b001c8d1404b8682129484f8ebf013a207401f8e5d0095027601c85db014d00ae065802b0bce05ec187402b81960dcc10e800d0056110406b809d022603ec4b7832d07462a845d98b672592))))) (q (q (q (ReplayFast.packedGroup 6 0x17842ee8253002e1ff44d44253827605ec2d5891b12b908ce1f582671b2a0c54152419380b21db402587991b2a181c50b40ed805203b43fe80ed02c7003401541358c7608cc18e88f881db1d3401480090eee058c09d817b0a62094c34085ab023604a407687a506b2108404f813520d227e48918d2310ee3eac43f868704ee0ea427841358276058c0bd85e10b5603b42988681023600a40948359013e094c3a6800900f2150c1ef8263054a0c8c1d5819304fa09dc08a89590dc612bc09a868682c700a40b18359027605ec0da854304ba09b41004163805204ec1d583af02f61784298825712321a043f885ab0fde1b0c65d835b02d209dc0b1807907be0bdc4ac85e3114d0a262988cbb0a8500a614489f30eee00a2144c3ab0eee00344ce915e850f0eac1d28ad88507191c43d8883220e1f7209ac6491102220c43c8891114a04d4691428184d6492a13fd0a10aba0a0213ecd1b116609dc45c87a50c8e21e41c64277960217844aa426992b21784582421f8b66270a0d2cebd1d26358c0d2821e846708cc751425d8cbe0b2a12bc53114ed09562d989e884a7165c3fd423f801a26aa11ec00d1559037e32d80de836f14cc0db42338af6005a111c78713e107a62308a268203040466841d183a216420dec0c5165506ee4fa915c82c724cc2f08a88808737fc02181630376047433a41bb8876010a06dc3ab1ebd02763bb908d0bb227d2021c0430cf1016e1d5907c8087058c1e88043013a077a021c43f085a016c2c38163013a010c0fa80db0446047a06dc0790cf615f4155405b83d2058c15981990086016c0fa85b301b61db41de81bc81b7058c04e81e90566036c21f804300b6088c0a3877b117222fc45b88910f6e3eac0dd86530c3d088e484813283d30f2c0b140db887e0acc0b1867326021d1439e80db03d22fa210bc2ed099107a69c5816283c30eac58941bb920a06ec1eb41338266447a0efc3ab153d036e32980da83b30fac13392a4837b190c23a90671d7a3c246b182dd115d06ee2e885dd1556294c1478bff23ca2ef20dac5fb093a0dfa0d1c9f90b1a42320b1d38702c5064e57c85e1129905ee1d588b282d3098c2ad416795122c141ed8b0082c7027409d415d86861f520a8c30d0c06184c08441478ea21d3c34c413b875615b2099c5dd13e9047e88f858b13f104463a1857281db4cfc34887a5081e0e6a073c8f7075a15b206fc35b11dd035658d8b171616480458740998b5e0262061c4991bee0b1c9e884ef01860282067c1f103f2158a066c4991bee4f4444384e305cd02761e7809c819709bc47791891c5a02be0a29034814b144c130409d814a0272051c777002e0034524858b14ad02763bb80290406001a02dc2b300c1010e15980068053010c0148724808727f4014c0290e8e0272014c0290e4a00a44fe403792621754530402b875e23da014c12b06e5009e0f8939903be32d200bc3cf078e005c268800d0056016c00b84d1079a00ac00b80270086003401b876d06a603240148397015e32f405140af8eda17f417d81c50a42056c8b640378056005c3b68353004e14a409582ed0f7600dc051c9c7009f0ebc0068516806f183c2fe82fb038a0de40b0916c804f010c00b802b0eda0d4c006804f213e129405180af019615047ec8037004e06d2065c0af002e028c015876d06a6003406482ed025606ec3cc8229018e01d40b88ff109b21cca057c0170086013c051802b0eda0d4c00680c9094a427c17681bb0f321bb401b85af0a81028e01585b30a3d013e015801701920d4c176876d001a14a4057839702ae054c0aa9271037608a490a848100561db41a98017001a0bb406480430a5202bc1cb815702a6055493881bb04524854095906303b20e82021c02b002e010c3b6800d019200a412388e30ae9010e00b802b01920034021802b0a520464095890b0eda0d4c027817b113a0e0410d807e809f00ac3b68353019d010e9808274802f00ac00b8043029218ec14484610e863b4c3cb90ce80870f34066802b06a61db400b80cb001a010c879804d008a0bb402780a304e20444058916e819b010c065802b002e09bc0278353048e24fa065c00d008600ac1a982ed0eda238c00b839307d6013c05183410222145c40e803f03aa1c1c08f40bf819a039a051c00d025632f40a3867e809f0f3402183710086028c002801700560d4c00680bf21be032c0de80a3002e00ac1a98043000a02fc3b680cb0e0e013c0a0808102ce24344cd40cb801a179c05a8be4817f1db46ca8799230605b40b386330195028e021801700561db41a980a30256049c05f8fd30822003c0018658817f0d4c3f581d0814700ac1a980170eda238c051800d0086013c252854106823adc06f404f8c9e013c33840a3801a00ac1a98043002e1db41c983eb11c60d0417688e1017e46dc22f8367018e01d440e80a2817f1d0c32d855f0aad010e00b802b0a52242c08c80bf008609bc45d404380560f34294811912161db41a9839301aa0d4c2de85690436010a06ac2530326054205fc02b0a5204ac4cd8017005602fc6638271100102fe0158353002e242c294812b02321db41c9918902ae054c4cd876d0c7a1e5c0ea40b189161312044d07320763d5a00bc00d0056005c02dcaf30eda0d4c0a482ff0a6e1b944cd40178056003400b81e1002e) (ReplayFast.packedGroup 6 0xf3c4ff80a6803f16bc00f80630cc6027403d824b009201e412893530046082415680d907a60f8c52d872b1b1241b206cc5af024a494c1e5817102da38b469b91f7213501ee00f809d028e018c0048777005204948ea843d03ce01ec92681a2813b16bc3b884d112be0cbc04e807904d60ba4156869b0dea18a203dc77b00f621d406d407b917221e4350866d0542176456182251675007e3bb8063003e00a48ea843d03ce0bdc2d7807904c60c04152401f8b5e018c3318009049605a40248079028e094400f8263041e082c03d812523aa494c57183cb02e210842918e2d03e603640e484791ebe0d3c5df40d9929e1b5c27480d8860304947fa8171138238b20b4c5af0ee2092c03c826b248a4df447188e9068a3f0c0788906818700d415640bb8eee005c006830e80c70f3403140ab8ab20e1c9d940938b5e10d42178d3504120b12031c0c300c6237c03185650185018e1808215060205a44fc8751018600243bb85b300c6143404988f313ee0bcc08f911f0ef6149445c88b7062a21e442f80ab20d202ec2d08d22815700242d987510ee2195c05587491ece2c541ca87890bc605147cb8d7f0dfd0bce21a81e7090a09bc1624063860216cc0b480c30eee198c0dd85dd223e0a2447988f105e6257c3b88063009226cc247819704de0e5c1c991b706423d12180c169001227e43a88777211a16343bd88b710be030c180831707a20c3218bc5af0f02257c291844304de2d3c22591b6860305a418042f387a200a20b4c2f1018700040b4821507a2030a15bc1f50b6601e40b78145056e0f0c15fc40d098d0ade1338331055903a61d583af1401030e15b814702d200242d982f30a1a03a408f877b117221e415f83170842030a18bc1bf09790afe2d9891b059503a607482be85e71ddc0dd85e120dd030e89180c30ccd0b162a88a650ab10ade0b482b7055216cc03c850d0126276c2068b2508520bcc1558263058a3f6a179c2b702d214342d98079081a276c21482a901d60b160a0816d1cf20b2a15bc029047208b40f382b6858301e42068b25101241b20e6c5a709f607341678ce5040b1c7c102931e82d30f440b48777211a176c83740a7875e029a074c5af086a0d9c3c081b70e3a1b0c39f87471a6a0b14464807502aa03a436b839502fa11ec85a83ed0ac105a61e882c707a205a41cf802881f30ebc52140a3875e028a05dc77713ee1dec45f87b7223e17740dd88b920d219241798cd3115a0d9407c40ab87aa206c80485e30db202ac7e480bb0582411218ac74706961d1424788ad08b610a4324841f092e41a2049c09308724ee2189d00d072d0c3e3a68751075e295a186c517075a1332185c5d7223d0c0e2ee911e86030f3404e42f783761764846406d8ee6168c0a48fb10afe180c03642f58e8e2a4a179c6dd06150bbe1d5904885d30f8c0a28391208a05ba16ec14511690b5613591cf1c5a0d6c3f840e587ea4eda00dc0e508b2006a168caf7162e2c6c259881084ff2204466827e855f01e41579203254a1ea415242cf801a073403c82af254a0814152428f87560a3a061c64507561fb4061811485970eac3f642c78756133215bc00d02750abe3b9800d23b6238c74d429d875614720b4c435166610d403c85af06ce15440db811b0e861d1c22180eb04c605a415282e9225103ce06383ed01e50a5e03c8848852707d4875427d81223e7a035c251041601aa09ec657001a09cc09e82ae84cb094414681d0811b12642fd85ff098202340638adb0e86019c0c284da830f0cd4368413d8cae09cc7818265055904b62988187093204b426d8425030a019c6fb87930279095e81c9193161d07ae2f581ea83ff031c24591ec80c7008c88d40618cc6095c03186b100c200343ff82971f35018603180610d4e1ac412b877715ca123468b86eb09320cec88585cf0f71018e12b827d00c6089c0ff8777002e1ee477882b684fb1ddc0318227002e29ec0ffc3a504ae001c031822703fe1ddc00b8292844f1ddc510800d1405018e1d2806304fa0a7412b82bd00c6089a15ec5ab02561eb215bc5cf22150aa621a89da853b0e94031829387560ada031c78704ae018c0038af105261ddc006910f14e200343bb910f000e018c12b8685050e0f242c58d1b11720e9414e898c850b0a143e940f992b2177c58b406384ae001c24c806319fa4cfc1bf84210b0e178c68d8e4311721b6443c88851bed018e3bb8063001a00e42ef811280c7001c3c382570eee443c2eb87b90d0a0a1c2c5806301f10a7643c85df128e375c2a5873881f3402407c881a852f244400342938f4e16a407d418b808e09da047d11501f21f32023c51309323f9c2608047011e0bd41778731278a0a2c0c58562851f2c5c2c58b2684fb25a42ed827c81f7126429887af086a0dfc26d81db0809029e05385db01f509f62e7896684ef12642cd425784ae279c006825d874a283212bc77713ce00342f08038832b1f7473788768053010c0148195001a0ebc26b424f8756459a0cac3ab0052010c8b340ed84c648f2014c02901da00343fe802a81db03b4014800913ea01ec09d817b0b5614c43f7891b0f4a108403c8281032a0f7c13182a506460eac5848b01160a1a8436f890084531db467291510452093a076c0ed00f617642f0800d075e2492129c8cb004903b6014877701da)) (q (ReplayFast.packedGroup 6 0x2b41c7843d23a902b613189ad1c5a02bc5a740a7828221b2051cdf709b6109437786f10306015c0634075886a01ea031d0b7002501461359188809f124c0bc403d9d4a29aa00fc19302a1006e00f87770036005c31d88f9063a0f1c1fa805100c6006c00f83af001a198c01383cf0a2d006e3318063003e009c05187ef0596013c051801f0b4605240fa90f11eae05ac01e850d00ea006c07b80c68147028c3bb908d0cc6018c00f80270616028e3318063003e009c05180a70dca02a60a485a308ae0aec0f882af04ce031c300845d0211029e051866300c6007c01382c68147007c04fc069012f05243b991db0b4e045c09080250b9a11642c040859686175c58d404f8cc6018c00f80270266018c331801f004e04ec00f8909009d01a61ad80ec809f0eac0318663003e2a7c013c7af0a5e16747fb81490ee600a45c981d0803f025c1d78069004e0f3c0068085003e162c2ef8920803f009c0068063003e01a402780970146027c1e78777002e00241e3821d075e075c0538a41032a23ac371825b04ee03e2053c3af144627ac10e8587107a096c7cc80f9093200ca04fc587079e0d4c3bb8017078e14a44858495023204bc046850d24b618e40af80ad0905025e01380bb00121dec45c8879075e007c034804f079e003403180850a1a027c10e8cd30cda10847f38096813f1434004877b117221e41e783530eee005c00683c70a5228644858305092a0464097842105ce023489186a1093229d204bc0f90bbe24aa046c09f0b7a032a027c3cf009d01a601389cd003d009e013801f00d227e408f80970012447c3a883ab0ef622fc3db88b910f20ebc04680e90d42108428687770bbe174448c89fb27163f9c502819b20d102360318009223e1d441d583af13ca1dec45f87b70eee16cc28688f3107a27dc50285df0ba247f448c89fb0dba239c13e808d20d1025e0348027105101ee28685b3063d01a6013801f00d21db403d85b30a1a071414982ca80f701ec0a38009004e0a743bd88b9112221e4034876d0756007c03180db043a025c28784bb131608a413c81150db20ff49128b830c2202a204bc07b028e0024013829d0ef622fc3db88b90756007c0318097014e04542eb880b151e017c59f40a78012018c013807b07560a740a3877b117221e406d801f117e1edc04b80a70842087403490390eda01e424c8fe71a1e1444066826704c607fc0a283ed17064c3c18d40cd81aa0a9204bc879075607845878a8b24ee1a8402f8fa3084204542798fe7232501a61d5807b00f2009c00f8063001201a42d9850d07be025c14786830d9a191c066887901be0592066c6df114609fc8fe8a8c812f018c28685b30756002417788b9117e21e43db8097019a045469180df88420c7a066c50d0b660c7c210866701be191424c80cd030e239a06fc6a10ba22cc204bc3ab03c2490454583db24ed01a60048027053a0bbc45b8fab075601ec0348097022a175c40582c716860f2c371892d1131025e004802700f60eac14e82ef1172007c03480a70842038c04b850f1fcd01a614e82ef116e3eac1d58b0b161e0b1c1e58068812f007c013807900f6002403183ab053a0bbc45c887901b608741558267116e3eac04b80a70842038c24c8fe701be140439e93d081c70eac81c40df89323f9c280848b0e262e0c0bc40db8fba202a06ac0e304e600d49ca40a790f21a84405409781aa078203dc3ab00f24df41918281043a09ac0138063001201ec9a090d9022a23cc14e896119a60b943a88a8c80f7018c3b8826b0502087403c8027003e0024331807b005f01e49be88e90ee209ac47182810b66143401b883d20da00bc54c834508be075410588f122321c4203dc663053a0bbc45c88b710f23eac5d4866d0cd204542108645052a04f434d8d0f0db2282407a8dfc80d30eac2eb896121064902013c01f00c6009c03485af027e143c21a917280d3018c013801f00121ddc3318069049627e42d78367086a06dc03d8d3520e6057c0d2858d24b6423203dc01f0b5e1e0439f842f06b60d9c094806300d2198c125826f01be46241c98319028a122c179406980c6009c00f86630b5e0d9c778843500f210bc0db87810252098c3a18e2d169e05140348073006a025c152820b22521b4c19080b080e702e42888a3080d305a4140405b854e0aac0aa8073006a0e42013d21d003f007c01383cf02c5009e00f8027027500de12a807924d24df428d88e90689009e00f802703ea002409980630cc616cc03c81710cf6048401b8771248a0a0413585bd273a49a49be91110d3500de0fa85b3006e06e49c583ab089e191c02d828f0d9a1b7c034854515162c2c45391fd0aba4f1c45240698dbe1a84674887709e63eac9e688e680b7113c17788b9117e21e43db86a105a217740b38b08806f016c1d58b0c804f01a40ef401f80c600243bb8663003e16ac03d800d002e0d4c1e780bb0ffa0f1c095882b043a427c34085590e7e1d0c210829b2766009c1cb83930cda082c1ea92dd07ea0c8443b80c50da63eac3108ae9176a1a6c0ac881d11ba088c01b409da122045203dc01f042a018c02083d3060a05ec0048063005216ac02481e7041201ec331824b00f208742988b331f7a10841f0866d072221e40a988a30c860ab427983230e4e0eac134407b99e605ea00fc01f001a) (q (ReplayFast.packedGroup 6 0x6ea06dc01b00261f0c89a80db0036004c3e1913501be3bc42ea908a81bf17840dd40db8bbe4a8201ac01b0f86036c5a091a50bb22c1c90e803481b7004c3e1801b01b60ea406c40db80261f0c84680db0bb248740dd40db80261f0c846801b00261f0c2ed913481b329a42eb8a4681ab08841a08ea681a746d477891a2819b033451e85d114b103362e785d71475030e1d4825681770d4c189808081731acc3aa86df0506229439182910509028605087dc8163136c21280d303b644041ca40af994e175c62d40ad8172124c28182e6815310e40488d0e80ef183c298800d07a2053c445885880bf2d0401ac5d71631004e01a805f06b2004c02c91530962181c18280c680270034009803500be01e4331802f00d60f7c1e48076814321dc43c8fab114602b203bc01b0b661d9c03b93570bbe177460b850d019a103435288e713c101de3b380770bbe028403d8421019a1a8443c88a30796250c4f083db13c502861e5872480ef316c6268c5716322af432386df23fa0894675405f806a004c331802f00be1b941ef876d0b6601e405582c10786141c28d83eb04ce064c6ca89290559017e3318013006a00bc2d9807901561d9c00d806b00be01dc2ef813680ef0f7c0068c5b189a315c58c8bcd245640fc32386df0d4a0d3c45080af084212cc4ed8bf480d72424054405f80f200341ef806b0b66177402f807b0a1a1084592840d00ee124426380a080bf2acc60d8c1d18322c1c02f8bc080d701ac58c402f801a1dc403682f1050200dc6b08439005e070c13240af8cce408443b85230a4e3eac83283b90f1d01de2e88adf15d632245ea80af252d01ae62d8c4d18ae2af45e6805f87b21d2a01ac0350026003402f814900d2476c15d85a7012e0864167820519ca2e4c5c3818f0b25017e00d8013006a017c3b687c325ca271c8cb850f0dc209f430785f7091e0bb4314405f8f86004c00d80b1006a1f0c009800d0036017c3e1800d0cc64b944e391970bae143c13e83cb168231ac5628ca717b608943ab834f187e328403b8fe709323274210806b0982191c672808306460b8a02fc01b184a2c6455e822518b630f497289c7232e143c13e83cb0bee2f34247834f21062334417883506d2413408782b11292029c88c818880af0bb4258848a806b1f0c02b8421006a004c02f80690576169c04b8219059e081405d8069012e00348ed81310b4e0aec3b98ce5084608e411580fc8177003403480970b4e052433187c50399017e009805f003602c61e889c680bf0034009803500ae030c05d84210036017c06a8b41193a31ac56286470d4a14943ad8329044a378c795808310ee21e47d587b111462f6c0568359194e0bb425880b081ab006c0098035018602ec2eb805e819b0f2c4eb405f801a2c6455e8c4d044a017c79540c380ae108401a807905e24df41408a5d11d23a1c05840578f86015a056c6df015902be830816480af00d4009800d0036030c02b80d50036271c2eb8b41193a191c0b288771f5602bc63585250eb61ec406640d5989a059402fc87d10f22094451800d1632271c8cb805f07a22af202fc6a5044a0ca402f82e123fa314c15886d92725015e03c800d04d60bc49be8281064629744748fc3068a08742b2848b01aa271c8cb85d707962d045628bdb00ae0a7c0708ca080af175c5ed834f18d6329c1fa80570eae38b42128c3f1941035661e85650502087403c937d11d20c8c0068663138e465c1e5881f01aa161c316862b0846398c54c91191291035655e80d5053e252462982e12442205206acbcd184a30f462d83f500ae17b41ec91c91e8e11a47b240c3802602ee00d896e815f32748cb93cb108e4f3465340ad8caa400201ac01300361f0c9724013802600d42d5807915d2438428c80ab03f24d4c42e906c8157051446c4035806a004c055876d00f20ccc02d8239046502ae009803500eb01e403a8129015e079a03ac5ab0d02156429a8533087a03ac0568242806b004c0558129006a016c2d5842f00d2198c05d807900e902ee2d5842f00d200340174035802602ac094803500b70dac1ad81e6806b004c055812900f2079c13182ad0026006c3b3804101ae006c0098b3308420c8c05580350ece010405d85f30186016c10e80d51cc902ee00d8013006a06d40558129023602ec5998421064601e43b380410b56016c592821d09e6030c90f80d5982e1a942f089d6818727842f08c1a806b01b403c8289248a23c49be803505a902ae2d586810e7e1d1c05580590f9212c430380c703f22012055ccf30b561564660868100f223c421e86ab04c6030c7164013815604a406a80130156046c03c871d01d6134a06ac02303cd02ee03490c908b20092057c22d09a502ae00980ab05e216bc03c816d02e205040a287f9043234dc0fd80ef015e10ac21e80eb04a502b613182c30159004e05d85af00f20d9c21a87af036e004c69a40bb9ffe006c05591a280b7016c672826304ce1c741a2842b01e21a2a009c11b025201e42d7877104d60a04922937d0b7a07548888013090902be2aa841708f902ae1e880af0eda049405d92530e8e14d425885af00f202ac0b882ad01b23f0a05dc07924a6475415585350a6610f42be40af817602ba066c3cb17b502ee1e592530a6a1cfc09285af00f202ac0b88e2d21360ab2057c3cb24a6) (ReplayFast.packedGroup 6 0x8c013803f0046009c1bd8031811a133c30683ab11b61332013c0150046004c54880510062009a028c01310d600241f883ab16420ca42c6877b117e1edc1b0864d00ae009e2eb922280373bc43bc4015804e014487d80550b86006c00a40558046009c02a84cf0e2e0dec0ef808d01421332028c02700a2008c9c2809f058d0146013805500a2030c042405180aa008c013803f0012176c2eb85d900a23b3404e91c3161625340678af880ab0eac0114051886e10ec54f403f8ee249148668dbb04d6193c0288042804f008c01f80690292009c2d380970f8a0734014403f8026496400483ab164216342f6881b07b22bbc2ed83cb11a500c62d780790ee24914140937d11d23f0c1a280f10d16018c0b840238f86004c0188c9700aa008c30680c923ee085a011c0550f86004c0188c9716822b1465180230b860fdc64e803f19421b6c3258bdb069e0ad403c82bb00d2025c0ec86c51f86086448b83fb0e1e3b9202ac7c3002600c464b80550c1a43ec26780710ee602b400d814d072a2cbc02940718f86004c0188071192d01563e18031194e2b145a08013192e328c01185c307ee32746598ca10eaa01545ed8359057611c40f183d515c21eca02ac64b0eaa0d3c8f28a0b112622540b9889b11a24e1429191f108ca4282011c0310f86328c5628013192e0ca406180551942271c97283cb219a430c5ed80231939015606180d4806300c402a884b00aa00c405885c3003643ec00ac4cf165e0054010814d0a16014e15d809700a502c602a8079057601a40a485a7012e1f1410c8ce5040a0aaa052c60d0546133c8fb80f280ab1f0c02a8071818602948cb403180621f0c03880af8ee601e415d80690292169c8ed80970ff23f0c672824101a2173422c84070f6a08ac35792aa80e3004c03480970bb6273a018c055015e1db401882fd00e100c605780550f86030c058803f0bae4b9462b8abd189a314c0188bcc807f1db401f40b18eda3b341598651087e10dc11884cf0c1a01fc0a08749080247641af40578b5e01e421a842f063e0d6c02b405180a20e4c0828107070902be05888890162030c3e180dd015e0f2c4e340dd8162030c3e180d59d9a10dc97240cf823a4712057c5f30bae02bc62b8abd184a31345e68c53077e406c8f240c386f64e1c92286bb0c9e08c40d940b18f86004c2ec85d7236630547788c44803743ec328801b016103061d59002817f0ebc95f40bba1f64c542188024816343ec15988cf02161132056c7c30026325c6848dff009a02b410683f3049102b61358ab1091e4c8c08240a5938e028497240558bb2175c2ed8054814343ec98a843111fd02361d5825680cf004c013922280ab1f0c00989cf188a487460a403f86b20f942588802806b06dc26a840b266d00ce06180cc8063430c1948023843a4b2200dc3590ce219cc0268030802700d406a8135006a0f3401180d5006a1f0c009801b007e00cc1e7835300aa1c9441580d680ab198c84f87710b660c1492d850d209e18e417384c5154e10e4229403386e2198c252909f0ee20d4c32b8749078e00cc02a80dd00ce150424e820104e21c0434d4067905616ac7dd863880ab12641b38540807f1f0c01a83cf0036008c1a98017078e14a43fe890b0232023445d87ca804700d41e68023006a0dc433180130f8600d400b80d5007e006c10a80b8807f00d41e38023079e03543e180170026006c02a803f00ce0304378884f0f524e549704067802e0f3c1e3805505d6019c39e80e90da5019e1a9930b017500fe00d80130f8600d400b80d5079e008c1e380550d7e198c84f821d14da02fc1a080a11b262074839803f1a8226cc72e8067021a07f44b28ee30642030478b81911f9e390202ac663041243cc8068913009a1d0c39e85570f9602c4392402381aa1f0c01a80170026006c33183c70a520f3401180b900aa030405292710a32054c0e540a584da038202ac055109e1c5427784e304c101567f89270804700d42948119079a0f1c1e780d50f86005c009801b0cc6038c39f80eb00aa008c51590f7093a04bc1648200804703fc0678023059203b405280e902f2213c90984a0814b02b4052825f0efa0cfc42740ed94da02fc1a08d051c8224bc1178a28819f3fac1668391018203140a986210fc101563e1803501aa03ac48585290232019c1e683c706a6005c4a786d70436139426584e9004a015412f80cf06420e440a987e0819f28bc06785b481d700d448585290232019c06a87c3002e004c4618913129e09b498e80e9819e49c2071c5290232242c3fe83c706a6005c0f280e307260e5c62f8153028a055c3219035102e253a071c0671186244c36b828d04da127410040b994da02e2070d2ad04ea0c4442740b9817e0d0405c40a1950a24bc53c80a10baa2a0452f85e104ee28da06ac7c3003600d41e789c7079e034a05ac0b50ee22f9406a839281731c2c05c40db84e20e2498240d5849a43cc8c481dd07ea0c840cb40b98be63d0a01ac7c3017200d42d9891b0036036c59a8013038e07d492d85d3037502e601a87c30026006c06d80b907a2281c9c592930cc61f7c12580d5152902e63e1801b01b6256c01a80b91466038205cc7c30036036c4ad8b5f0026281c5ae80b916a6175459a828901c3177c58c40db806a1f0c009801b01b60104950925d0bba)))) (q (q (ReplayFast.packedGroup 6 0x5a001c00f001200443b8800106a61fac014812f20c6000c71980251b5500a63278353046e0f1c0654025800a1dc4327835304de0be403f82710fd64a6404d841103d200aa007c0110ee200043bf801700020d4c0048373046e0f1c008864f0ee2342421682db0836293406d801e801300041e68001006604ac1e7801106a600340098341006200bc00a8009004a4622004c0010232004409385bd02560f3c3b88353001a004c13790f3025e22ec1e3830501fe022c0078f0f20264ee436b8029001100ce000801100663fcc00b403380020d4c00683cd06e6427c1e78013078e00443b88033006e00fc8c48393028a0fd419081d5008a01349dc8998807f00041e78033006e0d4c1b9801104e2001416e8305043d00de00987788067000400683cd06a60dcc1e380b5002100c67f98010805739f47668102802300041e78010804b055440e4011804a00041b880250002004409386c6804b00043e1801106a600341b98237048e0094018881300561c92012c0010f86005c012803306a60dcc1e3816b02da1fe400286f6804b000400887c3002e0d4c1b98237078e003401f80250e7a00cc7f4867080670004008835306e608dc123814111e90096000801106a60dcc1238237001a299c0124015802600541d78c450bae325a00aca630bae28fa008c001079a00043e18011001a004c3bc802f075e0052017c9270bbe28fa013c9ed075e2b32011c529078e00341a08a6d002e0d4c009858702ae0204017839705fe006c0be83d5118641c44b282d901722b3c56490bb15950046000800d00261ff4252809313fe1af2004c9cf17ba321c0a182df02ee38da000c0230b66002400987670002009c01987711a1237fc3278235087e0b6c0088141020205b2019c00100461d9c0048013004e012400080230ece00cc0dd8013004e10ec2ee80368067000401187670026009c0048437009100be39e8110804f35cc57f40238012008c0138001005e1dc432782351bfe0914306895700fe00ca017c0090046009c000823500921f0c846860d0836045c05385cf005d01265638678804f00240118235004d00de88f92a0805f00dc97e402780021f0c01780230012009c21d9313013100fe3fc815b04ea1bda012c48f004900be18689c6804b00940a088e325a60e52013c74318fe0e3a011c001002635cc3e1800100262bfa00dc17d01c9000600d80010011006e004801b0476008c8618042804700240118767003620fc06193df056e1c92011c009003608ec3e180c327be010c972401b8026008c3b38027005e006c01f85dd0c9900fe0098767005e177460a40278026008c3b3803f004e11b201fc02300121e1c03a402fa4463112011c00907a2006c0098c068037002400987c30036276c21a83d1126a0124469401b80120f44009801a803f15bc3a440098026008c0178009007e35ca004c02f029200242d1806908ae0d1c00f815d00d5007e004802f00d20d1c0a485a308ae01b400f806a805f008c01780131ae601444fa805312ae0c0a029c023005e014407380131ae6240c0bd40518012008c01780131ae6143414989c4806f0eac7f6402f801200bc2d9807907be4df40559353067a270a017c0090b6601e401b802f03ea19ec267402f8046002401b802f105a04ea01bc02f0012008c009864d006e0a5c2ee9222806f008c009824e805f01e400485b30046004c346850d10d6235c01b8435087210a40289223005e123c469858b0a4a21141b581f511ce49640b785e30dbe4b4201bc079006e01ea028c4350093177c91140318b56090c1c784330aa1008e0248023001200c466b87ef1fee4bf42e892a08063012401180090ece00c402081bb0bba4a82018c009006214342d990cd167a10dc0df40498012014446f804880a30024011803100921dcc2d181490d7204443394049806200240118767138a037c8b140318012008c009876715fd008e01180090dca008c0048031105a01aa011c00900621d9c024864100450126018882d001100c6004891500260024018804900a2311403c802f002616cc2ee8c150a1a0afa028cfc7001101260048297006300240098fc7002b00544e740278b660dac17a805a8047271439240158bbe17542f08c45190e23b460a4009802600540138d73007e0024406803103bd002600a80270f864234060830b004e00543e1908d002635cc01f89f90b1a00243a8877b117e1edc05f802309ee06ea01fc5a7007e1ae4021403f886e43343b981490b4e044435c8676804f00543e18013004e2bfa018c50f219a10dc8619047086209643a1873d07023adc4394027a11a009c2eb89572541008e2d78957087613541b390cd036e096402490a7274a008c162912f063d009e06989c6804716bc1b38551085e04a41628e2d169e082c4a78073102e0c7a00ac0130046005401380310ee62ce403481490576169c04b860d0bde0e5c10c8053040a4d42013c027015e00c60118027018600c2013c0150046004c59c401b980e006c0374015802a009c064876d014a005401380c90eda008c00985db0bae495c46980772445009e00a8027007e01a40a481d90576169c8ed8fc319ca09042e680d1080e11640d88105084642dc955403f804e005401180131522019c034814903b20aec2d391db012e0e0c2c782cd1f861f140448ea0804f) (ReplayFast.packedGroup 6 0x74c82c87e3035e07e401080c70b663ef2010c1f5002e03141f382b90042128c02483d28033085427480190e1e07e40f8804a803313a42fe8eb1005a1c1400b873f20b200641e883c90572008402484a2803313a405b86c1005a1cfc82c85fd1d621c1400b80510946475c00c80210c4a133c8034051835a2712024d3df003d011e000915e808b00045738001008e011400085e10bbe2dc415e8b7e808f00045d185db008b0f3c4b9400b80162e5a021c203008500fe3bb803d80022b9201dc1ef005b17f40e083210f3900a64e58616801f00ec1e7803b008a00a41e5800f07460e740168961022a383441d88d51b8a1dfc0428763222a1b8c405402d801e0dd4014800700be003406c4029807600a41e7800f074a0e746e2805e805300ec1e5806f001e011416b803b0052012424c8055005a01344c4804700ba0e62016c049007601bc02a802900c602ec01640298092003c0378045093200a468b803f009a01cc13d883710f60e747678085001a00f201fc00f005a00340294029801e00a4006805100a6003c01f839d010900fe007806f007e1b6436f817f073a202a028c00f00de067c941804d84f6425c0474029801e00b401483a3147100b600783a300d100a60078029074600f2014c00f00de00fc36c86df02fe0e8c527400f8076000402b8001005a26d401d806f008a0b5c3a983cb00ce0d3c1d5800f00a2225c6e28029009a2a1c1ec806a80a300041d5800f008a08940288ff300e901460228001005a26d4194803b00de1d4c1e580671e561a9432392c910f2378c54388a3010612643f48726805b00b4000806f008a0b5c01d875307960c1c0038dc5001d00b6000802d00ea01c4028800d00da0eac7f9800e80e30004038803a805b000401d802d00a201c61d48057879e01b2016c001001a01b43a9804d00de00ec02282d70796019c02b8a870756003c038877f005a1cfc3b280a280eb00045bc85d7173901ce64f85d7189d00a601482b2805b197c365802c80e3015424c80a9051501be01d806f079e2a7a037c001073a29f2014c499005101ae15a806a80db2b742eb8ad680d71b741db86c510761cd446a87b280d328942eb8a2280cf2d842eb8b6480c7069c5e3405d8532082c88c405b8002443c006811280af0d3c1ec87550dc6192c44c86c5119a20d445691c10a460eca02ac1850a7e136a029c39d12c1014650785d7142901365c085d7174901260248001073a1d4a024c257001a033400083a30ea5011e04884450985011601d83d1008a00044c9404580760f441e7839d12f500fe3ac83dd0f1a233441a8351030241fa01dc00106ba00ec1ce84cc807700041ae800d0746145a01bc001091a00dc0068a7880471d6401140378002021a019c001007500c6000910e805f16c43b0402b800248da013c001050e421c594402583420672011d3ad07ba3d6a00fc0012271004e0098001017a0f2c3758d171d32195c8ea801f0d3a05d4235872f104e0aaa00fc43d04223c3c22a833908e61cba00ac00100c1004e000800680230004246400f80222dfa005c02b00162ee41e5800f07a20c1a007c3cb16ce066424c800b1772345c5d98bbb27a61d545d6864705a604dc55083cf00462b9c1a7800f16fe14c41bf88311071003e00780118bae2e8a007c49900162ee468b8bb30d0a011c71d818b171601741e78aa1084201041e58ae716fe2d9c29293d3175a007c32387b110ed002e00589730022003c2fe8012801f002c4b983cb001d00460088ba30bae10d45bf4011a7a6002c4b98bad09320254550802307962d9c1e78ae7069e00449ea93c9025a2ecc02e8b8b16fe1a9429287d0802313d45d180fb0061003e1698bbb16ce06641e78ae7004a003c2f18011174617b45c58537084a0052007c00f079e2b9c1a7819925361e4415888cd106a47040b993c5002b005409b8aa0804b2dc401285d925de2e8a00dc377038900565db801516e2009c5d688210046224c2ec85d310f62e8c00d8b96802b00545d1802f0063175c5bf402f802a2e8c5db81390f5e2eb45c588212036250200ac01516fe0104015c00b12e500565db86dd07620b5c2ee85df0ba22dc44b98b97079e2b9c00a8010805345140de881e804f17645d185dd0f562dfa012c5dd16fd002e0058b970bbe176c5bf88ed1745008e112822115ce003450f401f844a227a00dc427102a2dfc2108ed4802b2a842fe8bbb002a233400d83cb16cd006e41a834f056a413200ac5e30bf2498c3c5400b8b9e002c5d140138a1a239a008cb67001e004c46680111e2a2edc342926280270d3c41a8891238241340b982b1278a2edc1dd83d1154100461e58b67253e3c543c892630bc61cda007c6d90dba1b7c5db817f1765002e2e885d516fe01044b940058b521eb2001c6330572171a000c00300020d4c005923b0c7623e413785a5025e0f1c00b800506e5002e0018001001608fc11e93008017000c3b98001001a003c11f863b11f20524108826d04260f1c1e685a5002e4b7400d93071da6002c396400f80061dcc000800d00260f3c11f823d11f2084429483cd068216940118a6d004e022416c400380221dc4001864f00020d4c6ff8d09009a08dc03f8dcb002e1fac2af84111ce2007c1e38005800a036a001c001001a00440018dcb006604ac10a80148007000400180099b8a)) (q (ReplayFast.packedGroup 5 0x1c8d1403b800e2dc201bc007125d00d60038af48067001c573402d800e2c62015c007176d00a60038bba804f001c5b34025800e2d7a00fc007154100760038a288033001c54a4017800e256a00ac00714fd004e0038a468023001c5af80270039001e000800700221ddc009801727a600a42f08015074a00e200bc01500221ddc009800d005e005c09185df00b5005e000800700221ddc009804306e21ddc00880130bce003a00ac3cf0eee00040088013000e007c9e984cf0052045c42d85d9002d0046008800107a20182008c0190022009400a4019803200048c040258eee010402d925d0bba00a200dc5d10bba006c0268046802700cc00680248007000c00d4005800a16b43c18d26800b00ac1b3812b0b5e00140098035003d00ae90e8ef1236a0016002812b0552007a014c777008e003401b40278dba045200dcdd1003637440068027000200340108a12804f008452f4013802600aa004c00f00061e1c2e880088017002c5db402187460ea46e883af0089002601080091b8a006a010c02700422cda013c001001a29841d18b98804300048ff40138026003a00cc001079e0182009c00100c20f3c00080610eee005c92987770a6200ea008c0190042003c00c82d70eee000403080071fee0f3c00b80110796009a008c00100c21ddc35386b10022004c01e40278eee009c8e185d90b9e1b64016801b0a6200a4062804e8077173c00d40198eee00240008061003200ec01685dd0062173c571801a80770004030921d001d00660048018804b00ac0128b4a8053126401484248073000403e403780020972017c001007100b60008ad4804b000481540218002089a00ec03f16b9006e00081aa80331ddc00bc0010f71000e00185b30d69000e00185b30371000e2fe8017000607dc0d490590b921cfc01681eb0075000e2fe80171cf2006400d820702961cfc001401b802e17f40af818d00361cfc3b585c520b2139400e8639195e0c241f3879f00962cb200ec161002d006e00b81610389006619b84a70bfa454c02c81f50692243200bc0010bfa00bc00c801b002e006c0108018802f074c00b82fb0bfa070439f85c520b200741f780c5003a18d40fa80b280431be4486401b803217f43ce879f0e7e1be437d905903f21f6200cc0190bfa006c7da879d0f3e019439f86d90b8a416424384e50fca073c0fc804b1a56008431b84b7004a48d4536402589e6001c01b8025000e23ec5dc880f10a900862fe90dc8037006c19087950665006e3ea81c10e7e41643f285fd1d5a005c00d8079003d006e86e863702d900662fe80190b66006a00cc5fd00323ab40e0879f0e7e) (q (ReplayFast.packedGroup 3 0xf441ce8029003e01ac2e885dd000e00ea004c00306c60024018400b802a000e00183cb001a00d2001c3cf0762004401680330ba2003c0018013004a006400d800a80230854007400d801a0072005c0110015004e1e880048017002c01a8025004600040194005800a004c01080168027178402380050056010c4158012804300340174017802e0e7401c4005800a004e00080212292004a010c0130bbe45aa009c0210026003400b85df0059004e01b85df002500ae0078005007d0076010801c804f0d3c1a68026802b0e74013400b800200ac010839d002a003408a4007800e002a021c00701ad0106003870c807f) (ReplayFast.packedGroup 1 0xdd1000a000c00083cf03d9000e00280010796000c1b180310022000c1b1803d0006009c00580090082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34897 : (runProg 6 (evenMask 217) (s34897,get4 s34897 0) p34897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h69 h76 h94 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s34897 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3471,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z5083,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5729,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2432,Z7273,Z2432,Z2432⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3786,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z973,Z5190,Z973,Z973⟩,⟨(R (R u100 Z1868 100) u116 116),Z5820,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2622,(R Z7472 u116 116),Z2622,Z2622⟩⟩,⟨⟨(R u65 Z421 65),Z4554,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),Z5368,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2057 100),Z6878,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2864,(R Z7676 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z626,Z4976,Z626,Z626⟩,⟨Z1358,Z5472,Z1358,Z1358⟩,⟨Z2239,Z7091,Z2239,Z2239⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7833,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z877,Z5101,Z877,Z877⟩,⟨Z1712,Z5755,Z1712,Z1712⟩,⟨Z2453,(R Z7292 u116 116),Z2453,Z2453⟩⟩,⟨⟨(R u7 Z302 7),Z3826,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1002,Z5220,Z1002,Z1002⟩,⟨(R Z1919 u69 69),Z5848,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2664 u116 116),Z7508,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u76 Z477 76),Z4912,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u71 Z1175 71),Z5384,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2080,Z6939,Z2080,Z2080⟩,⟨(R (R Z2899 u54 54) u64 64),Z7714,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u46 Z661 46),Z5016,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u28 Z1398 28),Z5491,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2274,Z7153,Z2274,Z2274⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z906,Z5152,Z906,Z906⟩,⟨Z1755,Z5774,Z1755,Z1755⟩,⟨(R Z2505 u128 128),(R Z7351 u116 116),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z3864,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1053,Z5285,Z1053,Z1053⟩,⟨(R (R Z1974 u110 110) u118 118),Z6725,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2735,Z7582,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z522 76),Z4934,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1230 u96 96),Z5401,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2131,(R Z6990 u116 116),Z2131,Z2131⟩,⟨(R u121 Z2957 121),Z7731,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z714 7),Z5037,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1485,Z5540,Z1485,Z1485⟩,⟨Z2334,(R Z7186 u116 116),Z2334,Z2334⟩,Z3355⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨Z944,Z5171,Z944,Z944⟩,⟨(R u100 Z1799 100),Z5793,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2556,Z7428,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z362 71),Z4254,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5322,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R Z6816 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2831,Z7639,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z585 76),Z4955,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1282,Z5421,Z1282,Z1282⟩,⟨Z2198,Z7031,Z2198,Z2198⟩,⟨(R u121 Z3045 121),(R Z7789 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z751 71),Z5054,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1590,Z5582,Z1590,Z1590⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7241,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z5087,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),Z5733,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2437,Z7278,Z2437,Z2437⟩⟩,⟨⟨Z269,Z3795,Z269,Z269⟩,⟨Z977,Z5197,Z977,Z977⟩,⟨Z1879,Z5830,Z1879,Z1879⟩,⟨Z2635,(R Z7477 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z430 65),Z4582,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),Z5372,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2062 100),Z6895,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2869,(R Z7683 u116 116),Z2869,Z2869⟩⟩,⟨⟨Z637,Z5003,Z637,Z637⟩,⟨Z1384,Z5478,Z1384,Z1384⟩,⟨Z2243,Z7114,Z2243,Z2243⟩,⟨Z3231,(R Z7838 u116 116),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3547,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z887,Z5113,Z887,Z887⟩,⟨(R u100 Z1739 100),Z5762,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2463,Z7301,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z311 7),Z3830,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1019 u116 116),Z5258,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R Z1923 u69 69),Z5854,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2670,Z7532,Z2670,Z2670⟩⟩,⟨⟨(R u76 Z481 76),Z4916,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u32 Z1197 32),Z5388,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2091 57),Z6955,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2914,Z7719,Z2914,Z2914⟩⟩,⟨⟨Z679,Z5020,Z679,Z679⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5495,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u100 Z2279 100),(R Z7161 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z911,Z5156,Z911,Z911⟩,⟨Z1763,Z5779,Z1763,Z1763⟩,⟨(R u57 Z2512 57),Z7369,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨Z1062,Z5298,Z1062,Z1062⟩,⟨(R u7 Z1981 7),Z6758,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2757,Z7604,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z529 76),Z4941,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1234 u96 96),Z5405,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2151,Z7005,Z2151,Z2151⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7775,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z722 7),Z5041,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5546,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7200 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3750,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z950,Z5176,Z950,Z950⟩,⟨(R u100 Z1846 100),Z5799,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7440,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z366 71),Z4286,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1105,Z5326,Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z6837 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2849,Z7654,Z2849,Z2849⟩⟩,⟨⟨(R u76 Z594 76),Z4959,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5454,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2217,Z7048,Z2217,Z2217⟩,⟨(R u121 Z3055 121),Z7793,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u32 Z774 32),Z5062,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1595,Z5709,Z1595,Z1595⟩,⟨Z2404,Z7245,Z2404,Z2404⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5093,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5737,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2443,Z7282,Z2443,Z2443⟩⟩,⟨⟨Z291,Z3803,Z291,Z291⟩,⟨(R u28 Z981 28),Z5202,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1899,Z5837,Z1899,Z1899⟩,⟨Z2656,Z7482,Z2656,Z2656⟩⟩,⟨⟨(R Z461 u12 12),Z4646,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1161 71),Z5376,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2069 100),Z6913,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2875,Z7700,Z2875,Z2875⟩⟩,⟨⟨(R Z646 u69 69),Z5008,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1388 u92 92),Z5482,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2266 u12 12) u36 36),Z7124,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7848 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z894,Z5142,Z894,Z894⟩,⟨Z1744,Z5766,Z1744,Z1744⟩,⟨Z2485,Z7316,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z317 7),Z3839,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1023,Z5265,Z1023,Z1023⟩,⟨Z1928,Z5862,Z1928,Z1928⟩,⟨Z2677,Z7540,Z2677,Z2677⟩⟩,⟨⟨Z491,Z4920,Z491,Z491⟩,⟨Z1209,Z5392,Z1209,Z1209⟩,⟨(R u121 Z2115 121),Z6971,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7723,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u94 Z690 94),Z5027,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1447,Z5500,Z1447,Z1447⟩,⟨(R u100 Z2285 100),Z7166,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,Z5160,Z915,Z915⟩,⟨(R Z1787 u36 36),Z5783,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2538 121),Z7385,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3884,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1073 u69 69),Z5310,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1990 7),Z6775,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7619,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z545,Z4945,Z545,Z545⟩,⟨(R u57 Z1248 57),Z5409,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7020 u116 116),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z3021 57),Z7781,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z736 71),Z5046,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5556,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7221,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3382⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3756,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z961,Z5181,Z961,Z961⟩,⟨(R u100 Z1853 100),Z5809,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7455,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),Z4302,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 Z1113 94),Z5335,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2024,Z6857,Z2024,Z2024⟩,⟨Z2855,Z7661,Z2855,Z2855⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4963,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u94 Z1331 94),Z5462,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2226,Z7061,Z2226,Z2226⟩,⟨(R u121 Z3059 121),(R Z7821 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z791 76),Z5072,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1601 u96 96),Z5713,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2413,Z7259,Z2413,Z2413⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z5097,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),Z5745,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2449,Z7287,Z2449,Z2449⟩⟩,⟨⟨(R Z295 u69 69),Z3821,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z988 28),Z5211,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1905,Z5842,Z1905,Z1905⟩,⟨(R Z2660 u116 116),Z7490,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u76 Z469 76),Z4905,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1169 71),Z5380,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2073 100),Z6925,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2884,Z7704,Z2884,Z2884⟩⟩,⟨⟨Z652,Z5012,Z652,Z652⟩,⟨(R Z1392 u92 92),Z5487,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2270 100),Z7141,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z902,Z5148,Z902,Z902⟩,⟨(R u100 Z1751 100),Z5770,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7339,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z3859,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1046,Z5271,Z1046,Z1046⟩,⟨Z1954,Z5869,Z1954,Z1954⟩,⟨(R Z2687 u36 36),(R Z7555 u116 116),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R Z517 u12 12),Z4926,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1221,Z5397,Z1221,Z1221⟩,⟨(R u121 Z2123 121),(R Z6980 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2946 57),Z7727,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z705,Z5033,Z705,Z705⟩,⟨(R (R Z1470 u30 30) u61 61),Z5506,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2295,Z7179,Z2295,Z2295⟩,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,Z5165,Z940,Z940⟩,⟨(R u100 Z1793 100),Z5787,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2547 121),Z7392,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4062,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,Z5318,Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z6804 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2825,Z7627,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z577 76),Z4949,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1274 121),Z5413,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7025 u116 116),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3031 57),(R Z7785 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z745 71),Z5050,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u32 Z1557 32),Z5569,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7233,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3388⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3776,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z968,Z5185,Z968,Z968⟩,⟨(R u100 Z1862 100),Z5815,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7459 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z4338,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1125 u118 118),Z5364,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2052 u36 36),Z6870,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2859,(R Z7671 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z611,Z4971,Z611,Z611⟩,⟨(R u28 Z1346 28),Z5468,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2235,Z7075,Z2235,Z2235⟩,⟨(R u28 Z3091 28),(R Z7828 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u76 Z802 76),Z5079,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1605,Z5725,Z1605,Z1605⟩,⟨Z2428,(R Z7263 u116 116),Z2428,Z2428⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3472,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z5084,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5730,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2433,Z7274,Z2433,Z2433⟩⟩,⟨⟨Z247,Z3787,Z247,Z247⟩,⟨Z974,Z5191,Z974,Z974⟩,⟨(R (R u100 Z1869 100) u116 116),Z5821,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2623,Z7474,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z422 65),Z4562,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),Z5369,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,(R Z6879 u116 116),Z2058,Z2058⟩,⟨Z2865,Z7677,Z2865,Z2865⟩⟩,⟨⟨Z629,Z4977,Z629,Z629⟩,⟨Z1378,Z5473,Z1378,Z1378⟩,⟨Z2240,Z7101,Z2240,Z2240⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z7835 u116 116),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3527,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z879,Z5105,Z879,Z879⟩,⟨Z1717,Z5758,Z1717,Z1717⟩,⟨Z2454,Z7294,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z304 7),Z3827,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1008,Z5221,Z1008,Z1008⟩,⟨(R Z1920 u69 69),Z5850,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2665,(R Z7510 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u76 Z478 76),Z4913,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1182,Z5385,Z1182,Z1182⟩,⟨Z2083,Z6940,Z2083,Z2083⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7716 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z663,Z5017,Z663,Z663⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5492,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u76 Z2275 76),(R Z7156 u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,Z5153,Z908,Z908⟩,⟨Z1756,Z5776,Z1756,Z1756⟩,⟨(R (R Z2506 u110 110) u128 128),Z7364,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z3866,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1054,Z5293,Z1054,Z1054⟩,⟨(R (R Z1975 u110 110) u118 118),Z6727,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7586 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z523 76),Z4935,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1231,Z5402,Z1231,Z1231⟩,⟨Z2136,Z6991,Z2136,Z2136⟩,⟨(R u121 Z2961 121),(R Z7732 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z716 7),Z5038,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1487,Z5543,Z1487,Z1487⟩,⟨Z2336,Z7193,Z2336,Z2336⟩,Z3357⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3722,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z945,Z5172,Z945,Z945⟩,⟨Z1805,Z5794,Z1805,Z1805⟩,⟨Z2560,Z7429,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z363 71),Z4270,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5323,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z6823,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2836,(R Z7641 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u76 Z587 76),Z4956,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1288,Z5423,Z1288,Z1288⟩,⟨Z2207,(R Z7032 u116 116),Z2207,Z2207⟩,⟨(R u121 Z3046 121),Z7790,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z758,Z5056,Z758,Z758⟩,⟨Z1591,Z5584,Z1591,Z1591⟩,⟨Z2401,Z7242,Z2401,Z2401⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z5088,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1680,Z5734,Z1680,Z1680⟩,⟨Z2439,Z7279,Z2439,Z2439⟩⟩,⟨⟨Z272,Z3799,Z272,Z272⟩,⟨(R u28 Z978 28),Z5198,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1893,Z5831,Z1893,Z1893⟩,⟨Z2651,Z7478,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z431 65),Z4590,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),Z5373,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2064,Z6897,Z2064,Z2064⟩,⟨Z2872,Z7684,Z2872,Z2872⟩⟩,⟨⟨Z638,Z5005,Z638,Z638⟩,⟨Z1385,Z5479,Z1385,Z1385⟩,⟨Z2245,(R Z7116 u116 116),Z2245,Z2245⟩,⟨(R (R Z3232 u61 61) u64 64),Z7839,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3550,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z888,Z5138,Z888,Z888⟩,⟨(R u100 Z1740 100),Z5763,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u46 Z2465 46),Z7303,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u7 Z314 7),Z3833,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5260,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1924,Z5855,Z1924,Z1924⟩,⟨Z2671,Z7533,Z2671,Z2671⟩⟩,⟨⟨(R u76 Z482 76),Z4917,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1198,Z5389,Z1198,Z1198⟩,⟨(R u57 Z2095 57),(R Z6957 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7720,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z680,Z5021,Z680,Z680⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5496,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u76 Z2281 76),Z7162,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z912,Z5157,Z912,Z912⟩,⟨Z1765,Z5780,Z1765,Z1765⟩,⟨(R u57 Z2518 57),(R Z7381 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3881,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1067,Z5300,Z1067,Z1067⟩,⟨(R u7 Z1984 7),Z6760,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2758,Z7606,Z2758,Z2758⟩⟩,⟨⟨Z531,Z4942,Z531,Z531⟩,⟨Z1235,Z5406,Z1235,Z1235⟩,⟨(R u46 Z2154 46),Z7008,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3018,Z7776,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z723 7),Z5042,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5548,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7206,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3752,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z952,Z5177,Z952,Z952⟩,⟨(R u100 Z1848 100),Z5800,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7441,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z367 71),Z4290,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u94 Z1107 94),Z5330,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2021 71),Z6850,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2852,Z7655,Z2852,Z2852⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4960,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u94 Z1319 94),Z5456,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2219,Z7049,Z2219,Z2219⟩,⟨(R u121 Z3056 121),(R Z7796 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z780 u12 12),Z5063,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1597,Z5710,Z1597,Z1597⟩,⟨Z2406,(R Z7246 u116 116),Z2406,Z2406⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z5094,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),Z5738,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2444,Z7283,Z2444,Z2444⟩⟩,⟨⟨Z292,Z3805,Z292,Z292⟩,⟨(R u28 Z984 28),Z5204,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1900,Z5838,Z1900,Z1900⟩,⟨Z2657,(R Z7484 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R Z462 u12 12),Z4666,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1163 71),Z5377,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2070,(R Z6915 u116 116),Z2070,Z2070⟩,⟨Z2876,Z7701,Z2876,Z2876⟩⟩,⟨⟨(R Z649 u69 69),Z5009,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1389 u92 92),Z5483,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z7126 u116 116),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3254,(R Z7849 u116 116),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z895,Z5143,Z895,Z895⟩,⟨Z1746,Z5767,Z1746,Z1746⟩,⟨Z2487,Z7326,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z319 71),Z3841,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1025,Z5266,Z1025,Z1025⟩,⟨(R u46 Z1935 46),Z5864,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2679,Z7552,Z2679,Z2679⟩⟩,⟨⟨Z493,Z4921,Z493,Z493⟩,⟨Z1212,Z5393,Z1212,Z1212⟩,⟨(R u121 Z2117 121),Z6973,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7724,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u94 Z692 94),Z5029,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1461,Z5501,Z1461,Z1461⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z7168 u116 116),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z5162,Z916,Z916⟩,⟨(R Z1788 u36 36),Z5784,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2541 121),(R Z7386 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3885,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1074 u69 69),Z5313,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1992 7),Z6787,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7620,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z573 76),Z4946,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1265 121),Z5410,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7022,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z3022 57),Z7782,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z739 71),Z5047,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5559,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7225 u116 116),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3384⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3757,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z964,Z5182,Z964,Z964⟩,⟨(R u100 Z1855 100),Z5810,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7456,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z386,Z4306,Z386,Z386⟩,⟨Z1114,Z5336,Z1114,Z1114⟩,⟨Z2030,Z6863,Z2030,Z2030⟩,⟨Z2856,Z7663,Z2856,Z2856⟩⟩,⟨⟨Z599,Z4964,Z599,Z599⟩,⟨(R (R Z1338 u92 92) u122 122),Z5465,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2230,Z7062,Z2230,Z2230⟩,⟨(R u121 Z3060 121),Z7822,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z795 76),Z5073,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1602 u96 96),Z5714,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2415,Z7260,Z2415,Z2415⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,Z5098,Z859,Z859⟩,⟨(R u65 Z1703 65),Z5750,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2450,(R Z7288 u116 116),Z2450,Z2450⟩⟩,⟨⟨(R Z296 u69 69),Z3823,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z990 28),Z5212,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1909,Z5844,Z1909,Z1909⟩,⟨(R Z2661 u116 116),Z7495,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u76 Z470 76),Z4906,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1171 71),Z5381,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2074 100),Z6926,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2885,Z7706,Z2885,Z2885⟩⟩,⟨⟨Z653,Z5013,Z653,Z653⟩,⟨Z1393,Z5488,Z1393,Z1393⟩,⟨Z2271,(R Z7143 u116 116),Z2271,Z2271⟩,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z903,Z5149,Z903,Z903⟩,⟨(R u100 Z1752 100),Z5771,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2502 u110 110),(R Z7341 u116 116),(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u71 Z327 71),Z3860,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1047,Z5272,Z1047,Z1047⟩,⟨Z1963,Z5871,Z1963,Z1963⟩,⟨(R Z2689 u36 36),Z7561,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R Z518 u12 12),Z4927,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1224,Z5398,Z1224,Z1224⟩,⟨(R u121 Z2125 121),Z6985,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7728 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z707 7),Z5034,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5508,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2299 46),Z7182,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3691,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z941,Z5166,Z941,Z941⟩,⟨(R u100 Z1794 100),Z5788,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2548 121),(R Z7393 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4094,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,Z5319,Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z6806,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2826,(R Z7628 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u76 Z579 76),Z4950,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1276 121),Z5414,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,Z7026,Z2189,Z2189⟩,⟨(R u57 Z3032 57),Z7786,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z746 71),Z5051,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u32 Z1560 32),Z5570,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7234,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3778,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z5186,Z969,Z969⟩,⟨(R (R u100 Z1865 100) u116 116),Z5817,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2613,Z7462,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z398 1),Z4354,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1129,Z5365,Z1129,Z1129⟩,⟨(R Z2053 u36 36),Z6871,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2860,Z7673,Z2860,Z2860⟩⟩,⟨⟨Z620,Z4972,Z620,Z620⟩,⟨(R u28 Z1347 28),Z5469,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2236,Z7076,Z2236,Z2236⟩,⟨(R (R Z3092 u58 58) u64 64),Z7829,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z808 u96 96),Z5080,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5726,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2429,Z7264,Z2429,Z2429⟩,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3489,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z825 1),Z5085,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1659,Z5731,Z1659,Z1659⟩,⟨Z2434,(R Z7276 u116 116),Z2434,Z2434⟩⟩,⟨⟨Z267,Z3789,Z267,Z267⟩,⟨(R u28 Z975 28),Z5192,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5822,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2632,Z7475,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z424 65),Z4577,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),Z5370,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2059,Z6888,Z2059,Z2059⟩,⟨Z2866,Z7678,Z2866,Z2866⟩⟩,⟨⟨Z632,Z4978,Z632,Z632⟩,⟨Z1379,Z5476,Z1379,Z1379⟩,⟨Z2241,Z7109,Z2241,Z2241⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z7836,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3534,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z5108,Z882,Z882⟩,⟨Z1720,Z5759,Z1720,Z1720⟩,⟨Z2459,Z7298,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z305 7),Z3828,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1017 u92 92),Z5225,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1921 u69 69),Z5851,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2667,Z7518,Z2667,Z2667⟩⟩,⟨⟨(R u76 Z479 76),Z4914,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u32 Z1193 32),Z5386,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2086 57),(R Z6944 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7717,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u46 Z667 46),Z5018,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5493,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u100 Z2276 100),Z7158,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,Z5154,Z909,Z909⟩,⟨Z1757,Z5777,Z1757,Z1757⟩,⟨Z2507,Z7366,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z332 71),Z3868,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1056,Z5296,Z1056,Z1056⟩,⟨(R (R Z1976 u110 110) u118 118),Z6742,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7599,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z525 76),Z4936,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1232 u96 96),Z5403,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u46 Z2147 46),Z7003,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2962 121),Z7770,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z719 7),Z5039,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),Z5544,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7196,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3359⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3729,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z947,Z5173,Z947,Z947⟩,⟨Z1817,Z5795,Z1817,Z1817⟩,⟨Z2576,Z7438,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z364 71),Z4274,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1103,Z5324,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z6833,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2847,Z7642,Z2847,Z2847⟩⟩,⟨⟨(R u76 Z590 76),Z4957,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1290 28),Z5424,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2212,(R Z7036 u116 116),Z2212,Z2212⟩,⟨(R u121 Z3047 121),Z7791,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u32 Z761 32),Z5057,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1592,Z5586,Z1592,Z1592⟩,⟨Z2402,Z7243,Z2402,Z2402⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z5091,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z5735,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2440,Z7280,Z2440,Z2440⟩⟩,⟨⟨Z288,Z3800,Z288,Z288⟩,⟨(R u28 Z979 28),Z5199,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1894,Z5835,Z1894,Z1894⟩,⟨Z2652,Z7479,Z2652,Z2652⟩⟩,⟨⟨Z436,Z4594,Z436,Z436⟩,⟨(R u7 Z1148 7),Z5374,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2067 100),Z6906,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2873,(R Z7687 u116 116),Z2873,Z2873⟩⟩,⟨⟨Z641,Z5006,Z641,Z641⟩,⟨Z1386,Z5480,Z1386,Z1386⟩,⟨Z2248,Z7122,Z2248,Z2248⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7844 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z891,Z5140,Z891,Z891⟩,⟨(R u100 Z1741 100),Z5764,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u46 Z2467 46),(R Z7305 u116 116),(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u7 Z315 7),Z3835,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5262,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1925,Z5858,Z1925,Z1925⟩,⟨Z2673,Z7536,Z2673,Z2673⟩⟩,⟨⟨Z484,Z4918,Z484,Z484⟩,⟨(R u32 Z1200 32),Z5390,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2100 57),Z6960,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7721 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u94 Z681 94),Z5023,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u28 Z1409 28),Z5497,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u100 Z2282 100),Z7163,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3647,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z913,Z5158,Z913,Z913⟩,⟨Z1777,Z5781,Z1777,Z1777⟩,⟨(R u57 Z2521 57),Z7383,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3882,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1070 u69 69),Z5301,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1986 7),Z6761,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2761,Z7612,Z2761,Z2761⟩⟩,⟨⟨Z535,Z4943,Z535,Z535⟩,⟨(R u57 Z1239 57),Z5407,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2166,Z7010,Z2166,Z2166⟩,⟨(R u57 Z3019 57),Z7778,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z725 7),Z5044,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5549,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R Z2347 u125 125),Z7209,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3378⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3753,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z954,Z5178,Z954,Z954⟩,⟨(R u100 Z1849 100),Z5802,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7442 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),Z4294,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,Z5333,Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z6852,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2853,Z7656,Z2853,Z2853⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4961,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u94 Z1320 94),Z5457,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2220,(R Z7051 u116 116),Z2220,Z2220⟩,⟨(R u121 Z3057 121),(R Z7817 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z785 76),Z5067,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1598,Z5711,Z1598,Z1598⟩,⟨Z2407,Z7247,Z2407,Z2407⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z5095,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),Z5741,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2446,(R Z7285 u116 116),Z2446,Z2446⟩⟩,⟨⟨Z293,Z3806,Z293,Z293⟩,⟨(R u28 Z985 28),Z5206,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1902,Z5840,Z1902,Z1902⟩,⟨Z2658,Z7485,Z2658,Z2658⟩⟩,⟨⟨(R Z464 u12 12),Z4730,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u71 Z1165 71),Z5378,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z6916,Z2071,Z2071⟩,⟨Z2877,Z7702,Z2877,Z2877⟩⟩,⟨⟨(R Z650 u69 69),Z5010,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1390 u92 92),Z5484,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2268 u12 12) u36 36),Z7139,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3255,Z7850,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,Z5144,Z897,Z897⟩,⟨(R u100 Z1749 100),Z5768,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2489,Z7332,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z320 71),Z3854,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1032,Z5269,Z1032,Z1032⟩,⟨Z1937,Z5866,Z1937,Z1937⟩,⟨Z2681,Z7553,Z2681,Z2681⟩⟩,⟨⟨(R Z514 u12 12),Z4922,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1215,Z5395,Z1215,Z1215⟩,⟨(R u121 Z2119 121),Z6976,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),(R Z7725 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u94 Z695 94),Z5030,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1464,Z5503,Z1464,Z1464⟩,⟨(R u76 Z2287 76),(R Z7172 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3670,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z5163,Z926,Z926⟩,⟨(R Z1790 u36 36),Z5785,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2542 121),Z7387,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3886,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1075 u69 69),Z5316,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1993 7),Z6793,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7621 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z574 76),Z4947,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1270 121),Z5411,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2186 u122 122),Z7023,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3029 57),Z7783,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z740 71),Z5048,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1553,Z5564,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7229,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3385⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3763,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z966,Z5183,Z966,Z966⟩,⟨(R u100 Z1857 100),Z5811,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7457,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z387,Z4310,Z387,Z387⟩,⟨(R u94 Z1116 94),Z5338,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2032,Z6866,Z2032,Z2032⟩,⟨Z2857,Z7667,Z2857,Z2857⟩⟩,⟨⟨Z602,Z4965,Z602,Z602⟩,⟨Z1341,Z5466,Z1341,Z1341⟩,⟨Z2233,(R Z7066 u116 116),Z2233,Z2233⟩,⟨Z3069,(R Z7825 u116 116),Z3069,Z3069⟩⟩,⟨⟨(R u76 Z797 76),Z5077,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1603 u96 96),Z5715,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2423,Z7261,Z2423,Z2423⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,Z5099,Z864,Z864⟩,⟨(R u65 Z1704 65),Z5752,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2451,Z7289,Z2451,Z2451⟩⟩,⟨⟨(R Z297 u69 69),Z3824,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z997,Z5215,Z997,Z997⟩,⟨Z1911,Z5845,Z1911,Z1911⟩,⟨(R Z2662 u116 116),(R Z7499 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z473,Z4910,Z473,Z473⟩,⟨(R u71 Z1172 71),Z5382,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2075 100),Z6928,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2888,Z7712,Z2888,Z2888⟩⟩,⟨⟨Z654,Z5014,Z654,Z654⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5489,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u76 Z2272 76),Z7144,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3610,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z904,Z5150,Z904,Z904⟩,⟨(R u100 Z1753 100),Z5772,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7347,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z3861,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1048,Z5275,Z1048,Z1048⟩,⟨(R (R Z1971 u110 110) u118 118),Z5872,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2691 u36 36),(R Z7562 u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z519,Z4929,Z519,Z519⟩,⟨Z1227,Z5399,Z1227,Z1227⟩,⟨(R u121 Z2126 121),Z6986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),Z7729,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z710 7),Z5035,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1476 94),Z5534,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2310,Z7184,Z2310,Z2310⟩,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,Z5169,Z942,Z942⟩,⟨(R u100 Z1796 100),Z5789,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2550 121),Z7405,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4114,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,Z5320,Z1082,Z1082⟩,⟨(R u71 Z2007 71),Z6807,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2827,Z7629,Z2827,Z2827⟩⟩,⟨⟨(R u76 Z581 76),Z4951,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1277 121),Z5415,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z7027,Z2194,Z2194⟩,⟨(R u57 Z3033 57),Z7787,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z748 71),Z5052,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1566,Z5575,Z1566,Z1566⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z7236 u116 116),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3783,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z970,Z5187,Z970,Z970⟩,⟨(R u100 Z1866 100),Z5818,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2619,Z7468,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z415 65),Z4362,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),Z5366,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u36 36),(R Z6872 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2862,Z7674,Z2862,Z2862⟩⟩,⟨⟨Z621,Z4973,Z621,Z621⟩,⟨(R u28 Z1349 28),Z5470,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2237,(R Z7080 u116 116),Z2237,Z2237⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7830 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z811,Z5081,Z811,Z811⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5727,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2430,Z7266,Z2430,Z2430⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),Z5086,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1663 1),Z5732,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,Z7277,Z2435,Z2435⟩⟩,⟨⟨Z268,Z3793,Z268,Z268⟩,⟨Z976,Z5193,Z976,Z976⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨Z2634,Z7476,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z428 65),Z4579,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),Z5371,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2061 100),Z6894,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2868,Z7682,Z2868,Z2868⟩⟩,⟨⟨Z635,Z5002,Z635,Z635⟩,⟨Z1381,Z5477,Z1381,Z1381⟩,⟨Z2242,Z7112,Z2242,Z2242⟩,⟨Z3211,Z7837,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3546,Z35,Z35⟩,⟨Z885,Z5109,Z885,Z885⟩,⟨Z1729,Z5761,Z1729,Z1729⟩,⟨Z2461,Z7300,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z306 7),Z3829,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5234,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1922 u69 69),Z5852,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2668,(R Z7520 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u76 Z480 76),Z4915,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1195,Z5387,Z1195,Z1195⟩,⟨(R u57 Z2089 57),Z6953,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7718,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u46 Z670 46),Z5019,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u28 Z1403 28),Z5494,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7160,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3627,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,Z5155,Z910,Z910⟩,⟨Z1758,Z5778,Z1758,Z1758⟩,⟨(R u57 Z2509 57),Z7367,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3875,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1058,Z5297,Z1058,Z1058⟩,⟨Z1977,Z6744,Z1977,Z1977⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7603 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z526 76),Z4937,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1233 u96 96),Z5404,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u46 Z2149 46),Z7004,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2963 121),Z7773,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z720 7),Z5040,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5545,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7198,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3372⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3732,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z948,Z5175,Z948,Z948⟩,⟨(R u100 Z1845 100),Z5796,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7439,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z365 71),Z4278,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 Z1104 94),Z5325,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2018 71),Z6835,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2848,Z7653,Z2848,Z2848⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4958,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1302 28),Z5429,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2213,Z7047,Z2213,Z2213⟩,⟨(R u121 Z3048 121),(R Z7792 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u32 Z772 32),Z5059,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1594,Z5708,Z1594,Z1594⟩,⟨Z2403,Z7244,Z2403,Z2403⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z5092,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z5736,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2441,(R Z7281 u116 116),Z2441,Z2441⟩⟩,⟨⟨Z289,Z3801,Z289,Z289⟩,⟨Z980,Z5201,Z980,Z980⟩,⟨Z1897,Z5836,Z1897,Z1897⟩,⟨Z2655,(R Z7481 u116 116),Z2655,Z2655⟩⟩,⟨⟨Z440,Z4614,Z440,Z440⟩,⟨(R u71 Z1158 71),Z5375,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2068 100),Z6911,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2874,Z7699,Z2874,Z2874⟩⟩,⟨⟨Z644,Z5007,Z644,Z644⟩,⟨Z1387,Z5481,Z1387,Z1387⟩,⟨Z2254,Z7123,Z2254,Z2254⟩,⟨(R (R Z3234 u61 61) u64 64),Z7845,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z892,Z5141,Z892,Z892⟩,⟨Z1743,Z5765,Z1743,Z1743⟩,⟨Z2472,Z7314,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z316 7),Z3837,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5263,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u46 Z1926 46),Z5860,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2675,Z7538,Z2675,Z2675⟩⟩,⟨⟨Z486,Z4919,Z486,Z486⟩,⟨Z1205,Z5391,Z1205,Z1205⟩,⟨(R u121 Z2112 121),Z6965,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7722,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z689,Z5026,Z689,Z689⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5499,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z7165 u116 116),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3323⟩⟩,⟨⟨⟨Z87,Z3649,Z87,Z87⟩,⟨Z914,Z5159,Z914,Z914⟩,⟨Z1782,Z5782,Z1782,Z1782⟩,⟨(R u121 Z2535 121),Z7384,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3883,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1072 u69 69),Z5302,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1987 7),Z6773,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2764,Z7618,Z2764,Z2764⟩⟩,⟨⟨Z538,Z4944,Z538,Z538⟩,⟨(R u57 Z1242 57),Z5408,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z7016,Z2171,Z2171⟩,⟨(R u57 Z3020 57),(R Z7780 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z733 71),Z5045,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5550,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7211,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3380⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3754,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z958,Z5180,Z958,Z958⟩,⟨(R u100 Z1851 100),Z5808,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2596,Z7443,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z369 71),Z4298,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u94 Z1110 94),Z5334,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2023 71),Z6855,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2854,Z7659,Z2854,Z2854⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4962,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1322,Z5458,Z1322,Z1322⟩,⟨Z2224,Z7055,Z2224,Z2224⟩,⟨(R u121 Z3058 121),Z7819,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z788,Z5071,Z788,Z788⟩,⟨(R Z1600 u96 96),Z5712,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2412,Z7258,Z2412,Z2412⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z5096,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5744,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2448,Z7286,Z2448,Z2448⟩⟩,⟨⟨(R Z294 u69 69),Z3809,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z987 28),Z5208,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1903,Z5841,Z1903,Z1903⟩,⟨Z2659,(R Z7488 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u76 Z467 76),Z4904,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1167 71),Z5379,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2072,Z6919,Z2072,Z2072⟩,⟨Z2878,(R Z7703 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R Z651 u69 69),Z5011,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1391 u92 92),Z5486,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2269,Z7140,Z2269,Z2269⟩,⟨Z3257,(R Z7851 u116 116),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z899,Z5146,Z899,Z899⟩,⟨(R u100 Z1750 100),Z5769,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2498,Z7337,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z321 71),Z3858,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1044,Z5270,Z1044,Z1044⟩,⟨Z1951,Z5868,Z1951,Z1951⟩,⟨Z2684,Z7554,Z2684,Z2684⟩⟩,⟨⟨(R Z515 u12 12),Z4923,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1220,Z5396,Z1220,Z1220⟩,⟨(R u121 Z2121 121),Z6978,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2941 57),Z7726,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z700 u110 110),Z5032,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5504,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7173,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,Z5164,Z938,Z938⟩,⟨(R u100 Z1792 100),Z5786,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2544 121),Z7388,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4058,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,Z5317,Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6800,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7622,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z576 76),Z4948,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1271 121),Z5412,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7024,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3030 57),Z7784,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z742 71),Z5049,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u32 Z1554 32),Z5566,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7232,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3386⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3775,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z967,Z5184,Z967,Z967⟩,⟨(R u100 Z1859 100),Z5814,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7458,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z4330,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1119 94),Z5363,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2044,Z6869,Z2044,Z2044⟩,⟨Z2858,Z7669,Z2858,Z2858⟩⟩,⟨⟨Z609,Z4969,Z609,Z609⟩,⟨(R u28 Z1343 28),Z5467,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2234,Z7069,Z2234,Z2234⟩,⟨Z3071,Z7826,Z3071,Z3071⟩⟩,⟨⟨Z799,Z5078,Z799,Z799⟩,⟨(R Z1604 u96 96),Z5716,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2426,Z7262,Z2426,Z2426⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z5100,Z875,Z875⟩,⟨Z1706,Z5753,Z1706,Z1706⟩,⟨Z2452,(R Z7290 u116 116),Z2452,Z2452⟩⟩,⟨⟨(R Z298 u69 69),Z3825,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z999,Z5218,Z999,Z999⟩,⟨Z1914,Z5846,Z1914,Z1914⟩,⟨(R Z2663 u116 116),Z7506,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z476,Z4911,Z476,Z476⟩,⟨(R u71 Z1174 71),Z5383,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2076,Z6933,Z2076,Z2076⟩,⟨Z2897,Z7713,Z2897,Z2897⟩⟩,⟨⟨Z657,Z5015,Z657,Z657⟩,⟨(R u28 Z1396 28),Z5490,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u100 Z2273 100),Z7152,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z905,Z5151,Z905,Z905⟩,⟨(R u100 Z1754 100),Z5773,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7349,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z3862,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1049,Z5276,Z1049,Z1049⟩,⟨(R Z1973 u118 118),Z6718,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2719,Z7572,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z520 76),Z4931,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1229 u96 96),Z5400,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2128 121),Z6988,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),(R Z7730 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z713 7),Z5036,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1479 94),Z5535,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2332,Z7185,Z2332,Z2332⟩,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3716,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,Z5170,Z943,Z943⟩,⟨(R u100 Z1797 100),Z5791,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2551 121),Z7417,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4210,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,Z5321,Z1088,Z1088⟩,⟨(R u71 Z2010 71),Z6812,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2830,Z7637,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z583 76),Z4952,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1280 121),Z5417,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z7030,Z2196,Z2196⟩,⟨(R u57 Z3034 57),Z7788,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z749 71),Z5053,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1579,Z5579,Z1579,Z1579⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7239,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3784,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z972 28),Z5188,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5819,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2620,Z7470,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z418 65),Z4546,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),Z5367,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2056 u36 36),Z6873,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2863,Z7675,Z2863,Z2863⟩⟩,⟨⟨Z623,Z4974,Z623,Z623⟩,⟨(R u28 Z1350 28),Z5471,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2238,Z7089,Z2238,Z2238⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R Z7832 u116 116),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z5082,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1614 32),Z5728,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2431,Z7272,Z2431,Z2431⟩,Z3470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34897 ok34897)

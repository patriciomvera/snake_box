import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s44191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 6494001599448057430048) (lf 57349)) (node (lf 125906229502117) (lf 126455380754476) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 7379535399074901999670) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305037) (lf 1130514568150859812) (lf 15101305037) (lf 15101305037))) (node (node (lf 900799099506311300) (lf 3391829) (lf 7231952430489609371686) (lf 900799099506311300)) (node (lf 97318390292621) (lf 13691240524) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270277) (lf 102263038017594) (lf 14564270277) (lf 14564270277)) (node (lf 15504007367) (lf 6124949611188743929864) (lf 15504007367) (lf 15504007367))) (node (node (lf 11879456909) (lf 13422911560) (lf 7969885257028256448574) (lf 11879456909)) (node (lf 12550856883) (lf 864785690750451752) (lf 12550856883) (lf 12550856883)) (node (lf 7449731143) (lf 8265105231896812109908) (lf 7449731143) (lf 7449731143)) (node (lf 131407344877742) (lf 7231952413996934955016) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 981886983818403978) (lf 112159515082828) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 34638576050203) (lf 7084360466799689891884) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804037) (lf 1103490769484300296) (lf 14832804037) (lf 14832804037)) (node (lf 8523735103) (lf 7969822179145682452492) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1335429) (lf 3375405) (lf 7010510435711887654948) (lf 1335429)) (node (lf 127005338427555) (lf 105565330604086) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412670170696942895236) (lf 864791192469504054) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332287299617) (lf 1130507971483648042) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 80999653353768227677749252) (lf 3375461) (lf 8781587019075087368230) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 128657491050586) (lf 7449485359) (lf 7449485359)) (node (lf 99740291233317385788735498) (lf 1008911878103760960) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16711999689) (lf 7453160220494521352200) (lf 16711999689) (lf 16711999689))) (node (node (lf 1269907) (lf 16644137080) (lf 1269907) (lf 1269907)) (node (lf 1098979476296319140) (lf 102262098051112) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 62127843418185) (lf 9150566962934502342742) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007267) (lf 7969885227341442498568) (lf 2007267) (lf 2007267))) (node (node (lf 2080595991) (lf 1117015862219309152) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148527) (lf 8486367059599694495788) (lf 34638576148527) (lf 34638576148527)) (node (lf 118211661586583) (lf 1130507969470382092) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227907) (lf 7010483406417541988374) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 7231916400593078714404) (lf 4630585349)) (node (lf 31338833158153) (lf 126456320278586) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023044291) (lf 7379562422871689527354) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181492323) (lf 1130512370469748792) (lf 7181492323) (lf 7181492323))) (node (node (lf 385041) (lf 3342703) (lf 7231952435987167510576) (lf 385041)) (node (lf 16040583343) (lf 136355146301546) (lf 16040583343) (lf 16040583343)) (node (lf 42336231399437) (lf 954873080621727816) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900137643) (lf 6493992579054663139336) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 116558702723204) (lf 810742499986800684) (lf 116558702723204) (lf 116558702723204)) (node (lf 101717107859607) (lf 954875276826345512) (lf 101717107859607) (lf 101717107859607)) (node (lf 8265082710607389065360) (lf 1026943867859796064) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007253) (lf 7674521151578461880332) (lf 2007253) (lf 2007253))) (node (node (lf 123156108116112) (lf 94568469331996) (lf 123156108116112) (lf 123156108116112)) (node (lf 35738356228145) (lf 1035922479812231212) (lf 35738356228145) (lf 35738356228145)) (node (lf 12691792317210438565960) (lf 1130517865746268182) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244301) (lf 6494019608349008805910) (lf 3244301) (lf 3244301)))) (node (node (node (lf 188423) (lf 3211591) (lf 7969885242734605287460) (lf 188423)) (node (lf 102816082649251) (lf 116561655005256) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933166948361) (lf 918836586081779770) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676963) (lf 1130522266879852612) (lf 15906676963) (lf 15906676963))) (node (node (lf 1695879) (lf 3416479) (lf 7453340390867895566392) (lf 1695879)) (node (lf 106114751783085) (lf 8633913981795782049820) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510062301325) (lf 1035937873914544200) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 7969741112153366380552) (lf 1957999) (lf 1957999))) (node (node (lf 32437673631771) (lf 981886982408585274) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524279136297) (lf 119854284357672) (lf 66524279136297) (lf 66524279136297)) (node (lf 14430134419) (lf 128651317084266) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 6272640659568023879692) (lf 16577781943) (lf 16577781943))) (node (node (lf 15235080355) (lf 15033172008) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 9150485879449511854132) (lf 5033746499) (lf 5033746499)) (node (lf 1117015867454554312) (lf 1130494776672829472) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162395) (lf 6125057707475405668378) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548869) (lf 3260711) (lf 7231952427191074488352) (lf 548869)) (node (lf 1026919682631049378) (lf 11543756844) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747289283) (lf 8486340043499488362550) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832738461) (lf 1130500274633703462) (lf 14832738461) (lf 14832738461))) (node (node (lf 1138699) (lf 3539285) (lf 7969822193439333613606) (lf 1138699)) (node (lf 130304007577765) (lf 128657088397396) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311039013001) (lf 8265042170506912530496) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 7231754255613330292744) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026940553) (lf 14362402902) (lf 7674737355146901635140) (lf 14026940553)) (node (lf 12550824083) (lf 1053936877918584872) (lf 12550824083) (lf 12550824083)) (node (lf 16040730831) (lf 1008922873220038740) (lf 16040730831) (lf 16040730831)) (node (lf 1076488969238724782) (lf 7969822176946659196936) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 156132798865420) (lf 116557561593940) (lf 156132798865420) (lf 156132798865420)) (node (lf 105015911276715) (lf 810742499382820908) (lf 105015911276715) (lf 105015911276715)) (node (lf 47834326425623) (lf 1130517864806744072) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040481) (lf 7305793435686459179020) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1335431) (lf 3211569) (lf 7674593222366639472676) (lf 1335431)) (node (lf 1035923583015338118) (lf 117659958689846) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 47834058006599) (lf 918834387998048310) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101304993) (lf 1130517867088445482) (lf 15101304993) (lf 15101304993))) (node (node (lf 95118293082253) (lf 3506533) (lf 7010591503803715354666) (lf 95118293082253)) (node (lf 4228243495) (lf 125359358771296) (lf 4228243495) (lf 4228243495)) (node (lf 129206375243971) (lf 1035933475868033088) (lf 129206375243971) (lf 129206375243971)) (node (lf 15436906696) (lf 7231817306008113594376) (lf 15436906696) (lf 15436906696))) (node (node (lf 12013723795) (lf 837755301926486044) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 981890277923356712) (lf 31339772698647) (lf 31339772698647)) (node (lf 101553901283135817486237712) (lf 1035945569556414550) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 7969930263337716285448) (lf 2023651) (lf 2023651))) (node (node (lf 35736342749213) (lf 126451354222603) (lf 35736342749213) (lf 35736342749213)) (node (lf 96111964126363120197550110) (lf 900814490990870572) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076770979996205891734) (lf 1130522263121756172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3318163) (lf 6493992586751244533782) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 7969786163542802956324) (lf 9463472261)) (node (lf 10920724719606218129416) (lf 109964048269376) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8486466154191170060422) (lf 8486367067296275890234) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369789603) (lf 1130534360702631992) (lf 15369789603) (lf 15369789603))) (node (node (lf 253959) (lf 3359091) (lf 7969822198936891752496) (lf 253959)) (node (lf 35737416605737) (lf 16644030584) (lf 35737416605737) (lf 35737416605737)) (node (lf 1495239061920055308) (lf 9150548940839411433544) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9224444023324234498250) (lf 7305649318299359805448) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 116560313417860) (lf 1116987274916986924) (lf 116560313417860) (lf 116560313417860)) (node (lf 105015642742935) (lf 1035940071326973992) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229187940496) (lf 123153758945376) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147479) (lf 6789095450437302304780) (lf 8121147479) (lf 8121147479))) (node (node (lf 1335331) (lf 10469900316) (lf 1335331) (lf 1335331)) (node (lf 106115691389105) (lf 94566456623148) (lf 106115691389105) (lf 106115691389105)) (node (lf 136903762043093) (lf 1130494776270176282) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162383) (lf 7453340372176197894166) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1237127) (lf 3342663) (lf 8781587017975575740452) (lf 1237127)) (node (lf 8633859947400709554314) (lf 125357748158536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 963872583295090746) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 1103500669249847366) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140957193) (lf 94567060045835) (lf 7969876246530466807864) (lf 1140957193)) (node (lf 97318457409680) (lf 8043645193033766928412) (lf 97318457409680) (lf 97318457409680)) (node (lf 8707854109071898132676) (lf 109959619412040) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856897103) (lf 7231889363602151653384) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 50031738724379) (lf 900825483422728203) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023593) (lf 123153758814248) (lf 66524816023593) (lf 66524816023593)) (node (lf 1744981) (lf 1130485978969063432) (lf 1744981) (lf 1744981)) (node (lf 16712130777) (lf 6789167508031340363788) (lf 16712130777) (lf 16712130777))) (node (node (lf 1351717) (lf 917544) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 954862085505450036) (lf 15235326147) (lf 15235326147)) (node (lf 1558295504352788506) (lf 1130507970812559392) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293467) (lf 6272640667264605274138) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548875) (lf 3457321) (lf 7969876233336327274528) (lf 548875)) (node (lf 1026919682631049348) (lf 123157382692916) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907840344261) (lf 837769594705231926) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101255887) (lf 1130511269750145062) (lf 15101255887) (lf 15101255887))) (node (node (lf 614411) (lf 3227993) (lf 7969849215037097885734) (lf 614411)) (node (lf 1062946280693907620) (lf 119861129461846) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1663051) (lf 954868682575216704) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 7969624018563054534664) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7674638256168252833928) (lf 15301959780) (lf 7969930296323065118788) (lf 7674638256168252833928)) (node (lf 169328549208114) (lf 864790088797028392) (lf 169328549208114) (lf 169328549208114)) (node (lf 1695943) (lf 1035944470044786772) (lf 1695943) (lf 1695943)) (node (lf 7583965233) (lf 7674701293364533772296) (lf 7583965233) (lf 7583965233))) (node (node (lf 14832345243) (lf 117657073221718) (lf 14832345243) (lf 14832345243)) (node (lf 1126004372998078634) (lf 7379535393577343860780) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564384967) (lf 1130485979237498892) (lf 14564384967) (lf 14564384967)) (node (lf 991297) (lf 7969885229540465754124) (lf 991297) (lf 991297)))) (node (node (node (lf 1597579) (lf 3375413) (lf 7010528450110397169700) (lf 1597579)) (node (lf 26940786663461) (lf 128655075131446) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 981884782781349942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961617) (lf 1130507971886301232) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112711552835717) (lf 3424615) (lf 7969849217236121141290) (lf 112711552835717)) (node (lf 11879702695) (lf 15033417824) (lf 11879702695) (lf 11879702695)) (node (lf 8043708269824413548682) (lf 105561572900928) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925227) (lf 6493974564656153624584) (lf 1925227) (lf 1925227))) (node (node (lf 12147990675) (lf 1053928084040663068) (lf 12147990675) (lf 12147990675)) (node (lf 93696104730989123407855654) (lf 918844280247222312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912858317001) (lf 8634112174264247173210) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056403) (lf 5903633720499123699724) (lf 2056403) (lf 2056403))) (node (node (lf 87046201075363972919820304) (lf 128652189499498) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691372719) (lf 954857686519414828) (lf 106115691372719) (lf 106115691372719)) (node (lf 66526426882133) (lf 1130493676490096662) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 7969732112650693017622) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155205) (lf 3277119) (lf 7969822192339821985828) (lf 1155205)) (node (lf 90068884478223274941366282) (lf 123158187999296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 864793391492759610) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442819) (lf 1130517868430622782) (lf 15772442819) (lf 15772442819))) (node (node (lf 81605370723245044590002182) (lf 3539315) (lf 7305793455477668479024) (lf 81605370723245044590002182)) (node (lf 62125695672337) (lf 85770363011100) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724082829) (lf 8634085142770878251080) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444022773874507946) (lf 8781388844198808289288) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10256777044239291965446) (lf 837769590141796359) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 1026937269984591912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5704933395) (lf 125352782200932) (lf 5704933395) (lf 5704933395)) (node (lf 8523800631) (lf 7231844329804901122060) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422871587) (lf 12080021544) (lf 3422871587) (lf 3422871587)) (node (lf 106115624272048) (lf 819754095744565300) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709622493385) (lf 1130507970409906202) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293455) (lf 7674728322658879438870) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926016521) (lf 3244363) (lf 7010528451209908797478) (lf 40134926016521)) (node (lf 1417261) (lf 136352864600136) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 981886981804605498) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 1130522267282505802) (lf 1892455) (lf 1892455))) (node (node (lf 2214731785) (lf 1138728) (lf 8781541992974418231352) (lf 2214731785)) (node (lf 1466419) (lf 8633995046589074866204) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 9150566957436944203852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324303) (lf 6789194527430081380360) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 85232590831888008332066826) (lf 954873081494143048) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719541) (lf 1053968763756265512) (lf 106115288719541) (lf 106115288719541)) (node (lf 186922882998340) (lf 1130494775062216712) (lf 186922882998340) (lf 186922882998340)) (node (lf 2056427) (lf 7674611223571009454092) (lf 2056427) (lf 2056427))) (node (node (lf 55528894341157) (lf 100067101294636) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 981883683269722164) (lf 14161633475) (lf 14161633475)) (node (lf 14698569883) (lf 1130534359092019232) (lf 14698569883) (lf 14698569883)) (node (lf 3211553) (lf 8781415875692177211418) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 8781587015776552484896) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 12080513076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377182341) (lf 8486367065097252634678) (lf 125908377182341) (lf 125908377182341)) (node (lf 15034171598) (lf 1130522264866586662) (lf 15034171598) (lf 15034171598))) (node (node (lf 1663115) (lf 3473755) (lf 7969876236634862157862) (lf 1663115)) (node (lf 1433647) (lf 128657222615126) (lf 1433647) (lf 1433647)) (node (lf 58829979607107) (lf 981890280339488832) (lf 58829979607107) (lf 58829979607107)) (node (lf 135805189808295) (lf 6493929528659879837704) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5570224147) (lf 1106032) (lf 8781623065464292442182) (lf 5570224147)) (node (lf 101716973740197) (lf 864791188308672552) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523156041) (lf 1117009263874408532) (lf 44535523156041) (lf 44535523156041)) (node (lf 811059) (lf 7674728314962298044424) (lf 811059) (lf 811059))) (node (node (lf 990879889489084556) (lf 119856096477274) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738356244535) (lf 837764096207568940) (lf 35738356244535) (lf 35738356244535)) (node (lf 119311441649815) (lf 1130494775330652172) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 6125012669280108625942) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3506485) (lf 7969759141945038684196) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 105565599039546) (lf 26940786663433) (lf 26940786663433)) (node (lf 118210990497987) (lf 1035927978309894198) (lf 118210990497987) (lf 118210990497987)) (node (lf 1013430876934635680) (lf 1130517867491098672) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 7527046280383705464964) (lf 3457387) (lf 7969876238833885413418) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 128658296356966) (lf 12819226795) (lf 12819226795)) (node (lf 8634058124478159274122) (lf 9150503904843137646664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630363545429098538) (lf 7674566185375712411656) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14295474309) (lf 94567328481320) (lf 14295474309) (lf 14295474309)) (node (lf 101717107957911) (lf 1026930672914726952) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912724066449) (lf 1053962168028708954) (lf 114912724066449) (lf 114912724066449)) (node (lf 1728691) (lf 6493929530858903093260) (lf 1728691) (lf 1728691))) (node (node (lf 123705863938193) (lf 8456634375) (lf 123705863938193) (lf 123705863938193)) (node (lf 105565935583406) (lf 9150566939844758159404) (lf 105565935583406) (lf 105565935583406)) (node (lf 53332287332425) (lf 1130504671606538262) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 7010510428015306260502) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3195205) (lf 7305793448880598712356) (lf 1613957)) (node (lf 129204361732267) (lf 12885819456) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535120453641) (lf 900822187572265018) (lf 44535120453641) (lf 44535120453641)) (node (lf 195719848542244) (lf 1130512371275055172) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1695889) (lf 3449251) (lf 7969885249331675054128) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 7527091322972686172188) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130305886871693) (lf 1026930673720262728) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 7231871349203642138632) (lf 15906676941) (lf 15906676941))) (node (node (lf 117657878806662) (lf 100064887177270) (lf 117657878806662) (lf 117657878806662)) (node (lf 35737953558581) (lf 117655261069352) (lf 35737953558581) (lf 35737953558581)) (node (lf 14295916739) (lf 1117019159479058534) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 7305649320498383061004) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013838499) (lf 13422362664) (lf 12013838499) (lf 12013838499)) (node (lf 106115221553312) (lf 864790092018352180) (lf 106115221553312) (lf 106115221553312)) (node (lf 9150593986187843240136) (lf 1130517866014703642) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3227927) (lf 7674755344256643710998) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740205152082650513412) (lf 3211601) (lf 7453277330577507614758) (lf 9740205152082650513412)) (node (lf 26941055082509) (lf 123158993305676) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 1035930177333149754) (lf 13490512009) (lf 13490512009)) (node (lf 13208400242012121219142) (lf 1130534362850115672) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5436088337) (lf 12214951990) (lf 8781623057767711047736) (lf 5436088337)) (node (lf 12282405043) (lf 9150638988642703196188) (lf 12282405043) (lf 12282405043)) (node (lf 5436465223) (lf 1026932873683042380) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332299202606) (lf 7674638242969750470664) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 120407060603027) (lf 1053952273296474184) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565532897460) (lf 128651317035048) (lf 105565532897460) (lf 105565532897460)) (node (lf 14295916741) (lf 1130504670667014152) (lf 14295916741) (lf 14295916741)) (node (lf 2056413) (lf 7231952416195958210572) (lf 2056413) (lf 2056413))) (node (node (lf 99517413499043) (lf 116559775957036) (lf 99517413499043) (lf 99517413499043)) (node (lf 46734412161093) (lf 1053941276368257076) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853205) (lf 1130504672546062372) (lf 14832853205) (lf 14832853205)) (node (lf 3178789) (lf 6493992592248802672672) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 6789149504627947126816) (lf 90117)) (node (lf 125905692565637) (lf 128654404042796) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 7527109351664846848054) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101304989) (lf 1130517866685792292) (lf 15101304989) (lf 15101304989))) (node (node (lf 109960357789828) (lf 3424597) (lf 7305739406784581795878) (lf 109960357789828)) (node (lf 95119232770189) (lf 117661971955796) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 1116994970625966138) (lf 119310502109321) (lf 119310502109321)) (node (lf 15504007335) (lf 6272523563778688778248) (lf 15504007335) (lf 15504007335))) (node (node (lf 14026940557) (lf 13691314252) (lf 7969903271426765963326) (lf 14026940557)) (node (lf 12282388643) (lf 900814488306286632) (lf 12282388643) (lf 12282388643)) (node (lf 14027448523) (lf 9150548947436481200212) (lf 14027448523) (lf 14027448523)) (node (lf 1076488969238724782) (lf 7305739390291907379208) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 981886983751221386) (lf 1117004866834595916) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1414164371814629418) (lf 7379508371979579588652) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9003002018649834406084) (lf 1130512367248523272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1720444884563640382) (lf 8781478918390379118604) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597573) (lf 3440941) (lf 7231871364596804927524) (lf 1597573)) (node (lf 127005875298467) (lf 109963377180726) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172895966150788) (lf 7527172402059630149686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510223393) (lf 1130511270018580522) (lf 6510223393) (lf 6510223393))) (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 8781623047872106397734) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 14630649946) (lf 3154468903) (lf 3154468903)) (node (lf 113813212455107) (lf 1026926275673751616) (lf 113813212455107) (lf 113813212455107)) (node (lf 16711983305) (lf 7674521149379438624776) (lf 16711983305) (lf 16711983305))) (node (node (lf 1466515) (lf 1106046) (lf 1466515) (lf 1466515)) (node (lf 1499191) (lf 102263037575208) (lf 1499191) (lf 1499191)) (node (lf 62128917192781) (lf 981902374967394390) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 8781541966586139164680) (lf 2007251) (lf 2007251))) (node (node (lf 4228112411) (lf 1053967666459263076) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705591) (lf 9150449846254446313516) (lf 69823216705591) (lf 69823216705591)) (node (lf 16577650887) (lf 1130512367516958732) (lf 16577650887) (lf 16577650887)) (node (lf 3252619) (lf 7305631311597431685142) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 7305703376888051138596) (lf 2483134469)) (node (lf 31339370061833) (lf 128655343566906) (lf 31339370061833) (lf 31339370061833)) (node (lf 127008023109831) (lf 7527136375461634375738) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504023779) (lf 1130514569493037112) (lf 15504023779) (lf 15504023779))) (node (node (lf 647185) (lf 3408241) (lf 7305739412282139934768) (lf 647185)) (node (lf 8781505959783715651750) (lf 15704506474) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 8043744296414825070664) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962059) (lf 6789140484234552836104) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 116560313417874) (lf 900814492802809900) (lf 116560313417874) (lf 116560313417874)) (node (lf 105015642841255) (lf 963882476215304232) (lf 105015642841255) (lf 105015642841255)) (node (lf 941365585509941392) (lf 9150612004428334268512) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007221) (lf 7969669056758351577100) (lf 2007221) (lf 2007221))) (node (node (lf 123158188531868) (lf 100066027552796) (lf 123158188531868) (lf 123158188531868)) (node (lf 35738356162593) (lf 1035922480751755308) (lf 35738356162593) (lf 35738356162593)) (node (lf 12691900407449987498056) (lf 1130534358420930582) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260685) (lf 7010528442413815775254) (lf 3260685) (lf 3260685)))) (node (node (node (lf 319495) (lf 3227975) (lf 8781541981979301953572) (lf 319495)) (node (lf 129205167055019) (lf 117661166649416) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933703852041) (lf 9150503897146556252218) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369789637) (lf 1130534361507938372) (lf 15369789637) (lf 15369789637))) (node (node (lf 1695919) (lf 3359103) (lf 7305793459875714990136) (lf 1695919)) (node (lf 106114751766673) (lf 837755300114546716) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306155323533) (lf 1053952271484534856) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929895) (lf 8781397851398063046664) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 50029859676187) (lf 981886982677020730) (lf 50029859676187) (lf 50029859676187)) (node (lf 35737953542185) (lf 1117012562409111592) (lf 35737953542185) (lf 35737953542185)) (node (lf 14698569923) (lf 1117021358905032810) (lf 14698569923) (lf 14698569923)) (node (lf 16577650871) (lf 6789149493632830849036) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013887651) (lf 15301640232) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 900818889976905780) (lf 13356277955) (lf 13356277955)) (node (lf 1794139) (lf 1130496975696117792) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 6272631660065350516762) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286727) (lf 3309863) (lf 7305739403486046912544) (lf 286727)) (node (lf 1026915284114751620) (lf 105565196386356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311491) (lf 8633913996089433210934) (lf 125907840311491) (lf 125907840311491)) (node (lf 8265136760400524181660) (lf 1103483074916057126) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 106507) (lf 3359063) (lf 8781478932684030279718) (lf 106507)) (node (lf 130304007577741) (lf 14227996756) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399305) (lf 900825486107148352) (lf 14027399305) (lf 14027399305)) (node (lf 16577781959) (lf 7305541231908302716936) (lf 16577781959) (lf 16577781959))) (node (node (lf 11879587985) (lf 15033491552) (lf 7969885260326791331908) (lf 11879587985)) (node (lf 6863008549520194945170) (lf 94565516541992) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 13893198023) (lf 1026937270790029396) (lf 13893198023) (lf 13893198023)) (node (lf 7584211025) (lf 8781478916191355863048) (lf 7584211025) (lf 7584211025))) (node (node (lf 10805813403) (lf 1117009264881107028) (lf 10805813403) (lf 10805813403)) (node (lf 105015911276699) (lf 8633895976193365557292) (lf 105015911276699) (lf 105015911276699)) (node (lf 12618104419557713788998) (lf 1103500665089097736) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1040449) (lf 7674728317161321299980) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1597575) (lf 3244337) (lf 7969741127546529169444) (lf 1597575)) (node (lf 1035927981061849222) (lf 119858981978166) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630151028807) (lf 9150548930943806783542) (lf 56630151028807) (lf 56630151028807)) (node (lf 15101272273) (lf 1130522265135022122) (lf 15101272273) (lf 15101272273))) (node (node (lf 112710479126669) (lf 3539301) (lf 7231952432688632627242) (lf 112710479126669)) (node (lf 7449468967) (lf 128657893703776) (lf 7449468967) (lf 7449468967)) (node (lf 129207314784459) (lf 1053947873438023744) (lf 129207314784459) (lf 129207314784459)) (node (lf 136354878750920) (lf 7674539163777948139528) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 14161207443) (lf 864776894657298439) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680295) (lf 1026926274868150312) (lf 34638307680295) (lf 34638307680295)) (node (lf 101553901350691461298487312) (lf 117656200806486) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 8781587002582412951560) (lf 2023635) (lf 2023635))) (node (node (lf 53330676293661) (lf 126453166243942) (lf 53330676293661) (lf 53330676293661)) (node (lf 96114251527134608588390430) (lf 900814491930394668) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1777753) (lf 1130534357749841932) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 6789140491931134230550) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122437) (lf 3391803) (lf 7010591500505180471332) (lf 1122437)) (node (lf 1400875) (lf 116561118134336) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093574) (lf 8633941019886220738618) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15772475619) (lf 1130511271360757822) (lf 15772475619) (lf 15772475619))) (node (node (lf 385055) (lf 3391859) (lf 8781478938181588418608) (lf 385055)) (node (lf 26941055115281) (lf 981870486713860124) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912724082885) (lf 963880279876485192) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234498218) (lf 7453223270889304653832) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1237015) (lf 1053941278180196404) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1053954470104891432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728595) (lf 1117015861346893920) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7010456379322219577356) (lf 8121147447) (lf 8121147447))) (node (node (lf 2617548835) (lf 136349911810076) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389089) (lf 1116987274044571692) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622509769) (lf 1130496975293464602) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211535) (lf 8781505945485701529622) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1368199) (lf 3408201) (lf 8781623046772594769956) (lf 1368199)) (node (lf 8633913991695816810634) (lf 126457259802696) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13490512069) (lf 8486484160886587736122) (lf 13490512069) (lf 13490512069)) (node (lf 15906676901) (lf 1130522267014070342) (lf 15906676901) (lf 15906676901))) (node (node (lf 2214731789) (lf 10470121500) (lf 8781532985775163473976) (lf 2214731789)) (node (lf 864788446912544912) (lf 8633941003393546321948) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8117504253868195217548) (lf 1117002667207360584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574767) (lf 7674611221371986198536) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 50031738740763) (lf 918839882200645639) (lf 50031738740763) (lf 50031738740763)) (node (lf 11511056563710617616424) (lf 125351842578472) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1531272257522516036) (lf 1130488177992351752) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130745) (lf 7010528436916257636364) (lf 16712130745) (lf 16712130745))) (node (node (lf 29140078370853) (lf 16643981352) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624729795) (lf 8043744285419708792884) (lf 13624729795) (lf 13624729795)) (node (lf 14832853195) (lf 1130512368859136032) (lf 14832853195) (lf 14832853195)) (node (lf 3326235) (lf 6789149501329412243482) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 286739) (lf 3522857) (lf 7674737335355692335136) (lf 286739)) (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 7379562420672666271798) (lf 125908377215173) (lf 125908377215173)) (node (lf 14698602703) (lf 1130512369261789222) (lf 14698602703) (lf 14698602703))) (node (node (lf 1155211) (lf 3277145) (lf 8781505954281794551846) (lf 1155211)) (node (lf 1062946280693907596) (lf 123159664394326) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 50032947060803) (lf 963875881829974080) (lf 50032947060803) (lf 50032947060803)) (node (lf 127008828350631) (lf 6051207670890045292552) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1204243) (lf 15436177510) (lf 8781560015069509140550) (lf 1204243)) (node (lf 1387139475112869924) (lf 98963563118632) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16040714439) (lf 1035944470984310868) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792661942320) (lf 7969849198544423469064) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805813389) (lf 117657073336406) (lf 10805813389) (lf 10805813389)) (node (lf 1126004372998078618) (lf 7527109346167288709164) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16577667287) (lf 1130488178260787212) (lf 16577667287) (lf 16577667287)) (node (lf 925793) (lf 7969930265536739541004) (lf 925793) (lf 925793)))) (node (node (node (lf 1335443) (lf 3391797) (lf 7231889378995314442276) (lf 1335443)) (node (lf 31338833174565) (lf 12214730806) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 1008906379606097974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961569) (lf 1130511270421233712) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 112711552966797) (lf 3457383) (lf 8781505956480817807402) (lf 112711552966797)) (node (lf 12819243183) (lf 15301738596) (lf 12819243183) (lf 12819243183)) (node (lf 8634004080183119200394) (lf 1116998269160849472) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076604459) (lf 6789122469836043321352) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14295474323) (lf 1116978478823964700) (lf 14295474323) (lf 14295474323)) (node (lf 93696104703966975552176150) (lf 954873077803057192) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085573325) (lf 1035947768579670106) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056371) (lf 6051207673089068548108) (lf 2056371) (lf 2056371))) (node (node (lf 10625756967207516225552) (lf 1117021359777448042) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 105015911309487) (lf 954857687458938924) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332287348809) (lf 1130494776001740822) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211529) (lf 6272640665065582018582) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 8781478931584518651940) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 125357211287616) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933166964805) (lf 8043681238323460374586) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772442787) (lf 1130522266477199422) (lf 15772442787) (lf 15772442787))) (node (node (lf 1187979) (lf 3252619) (lf 7674728336952530599984) (lf 1187979)) (node (lf 35737416572945) (lf 6862963500321660567580) (lf 35737416572945) (lf 35737416572945)) (node (lf 121509793849541) (lf 1008916275210747976) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726117) (lf 6272640657369000624136) (lf 15906726117) (lf 15906726117))) (node (node (lf 84023517546408279781031942) (lf 837769595577647158) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 1053958868151468072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107619411) (lf 1117018060370149476) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 6125057699778824273932) (lf 7986798679) (lf 7986798679))) (node (node (lf 6644097059) (lf 12214255656) (lf 6644097059) (lf 6644097059)) (node (lf 106115624272032) (lf 837768494254080052) (lf 106115624272032) (lf 106115624272032)) (node (lf 136904298930389) (lf 1130511268944838682) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326223) (lf 7969876227838769135638) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740061023700435124228) (lf 3457357) (lf 8781415882289246978086) (lf 9740061023700435124228)) (node (lf 26941055131685) (lf 13422805064) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 1026922978078392378) (lf 114912455614601) (lf 114912455614601)) (node (lf 56631493189671) (lf 1130534361910591562) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288473609) (lf 11543830572) (lf 7674755362948341383224) (lf 3288473609)) (node (lf 3691421747) (lf 9150503880653881835548) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 9150593979034708475980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438291535) (lf 7231916385199915925512) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 85232590957989897477251082) (lf 981894679258415176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136901614297269) (lf 126451354222632) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311307530437) (lf 1130496974085505032) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056411) (lf 7969759128750899150860) (lf 2056411) (lf 2056411))) (node (node (lf 88253503491431971867082756) (lf 105564659515436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235375299) (lf 1008905280094470196) (lf 15235375299) (lf 15235375299)) (node (lf 14698504347) (lf 1130494776941264932) (lf 14698504347) (lf 14698504347)) (node (lf 3244321) (lf 7674737332057157451802) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 6272640672762163413028) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 136351522422836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 8633941017687197483062) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15034138830) (lf 1130534359494672422) (lf 15034138830) (lf 15034138830))) (node (node (lf 1155085) (lf 3490139) (lf 7674737338654227218470) (lf 1155085)) (node (lf 3288719403) (lf 14362214486) (lf 3288719403) (lf 3288719403)) (node (lf 99739700883462732043010058) (lf 8412724209487914467392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 6789077433839769534472) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3422773267) (lf 917515) (lf 7969930299621600002122) (lf 3422773267)) (node (lf 12416622771) (lf 864793387331960872) (lf 12416622771) (lf 12416622771)) (node (lf 62127843434569) (lf 116556689178708) (lf 62127843434569) (lf 62127843434569)) (node (lf 1666396739890462770) (lf 7969876220142187741192) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214846491) (lf 1117012563684425818) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956091) (lf 837764097147093036) (lf 69823350956091) (lf 69823350956091)) (node (lf 135804250415255) (lf 1130496974353940492) (lf 135804250415255) (lf 135804250415255)) (node (lf 3187075) (lf 6272586621870053474326) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3522869) (lf 8781415881189735350308) (lf 1089541)) (node (lf 31338833174537) (lf 109963645616186) (lf 31338833174537) (lf 31338833174537)) (node (lf 118211393167559) (lf 1053942376819408950) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859683) (lf 1130522265537675312) (lf 1859683) (lf 1859683))) (node (node (lf 7527046286980976582794) (lf 3162479) (lf 7674737340853250474026) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 15435956326) (lf 16040452267) (lf 16040452267)) (node (lf 1679437) (lf 918844283602698312) (lf 1679437) (lf 1679437)) (node (lf 1630361895557480490) (lf 7969714090555602108424) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14295670941) (lf 126450682626059) (lf 14295670941) (lf 14295670941)) (node (lf 105015777091751) (lf 109958679560232) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556881) (lf 1117012562409291866) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224480056518695862450) (lf 6789077436038792790028) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 123708011454621) (lf 9329164400) (lf 123708011454621) (lf 123708011454621)) (node (lf 105565935550638) (lf 981879285223211052) (lf 105565935550638) (lf 105565935550638)) (node (lf 66526963769429) (lf 1130507970141470742) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 7453232285785140805654) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 7674728330355460833316) (lf 13221798021)) (node (lf 102815948431523) (lf 136352327729216) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166964745) (lf 900822188511789114) (lf 48933166964745) (lf 48933166964745)) (node (lf 1603336999258325028) (lf 1130514570298343492) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1433739) (lf 3473785) (lf 7969930285327948841008) (lf 1433739)) (node (lf 91882494582086001678942224) (lf 819740902544556060) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510062301381) (lf 1026930674659786824) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 7305658325498614562824) (lf 15906676909) (lf 15906676909))) (node (node (lf 963870385950048390) (lf 1116992772475125814) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772813353) (lf 117656200593448) (lf 31339772813353) (lf 31339772813353)) (node (lf 14295916691) (lf 126452293828710) (lf 14295916691) (lf 14295916691)) (node (lf 16712130775) (lf 7453223273088327909388) (lf 16712130775) (lf 16712130775))) (node (node (lf 15235063971) (lf 14227767336) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 864790092957876276) (lf 1597507) (lf 1597507)) (node (lf 1008925627905638600) (lf 1130522264061280282) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3277079) (lf 7969930271034297679894) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205152083120300038) (lf 3244369) (lf 7969786164642314584102) (lf 9740205152083120300038)) (node (lf 1351106279510458404) (lf 126457528238156) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311039013061) (lf 1053944574903140410) (lf 119311039013061) (lf 119311039013061)) (node (lf 13208400242012121219110) (lf 5534653800828964536328) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5436219409) (lf 12483387450) (lf 7305793463174249873470) (lf 5436219409)) (node (lf 12550840499) (lf 1116978477548830748) (lf 12550840499) (lf 12550840499)) (node (lf 7449747535) (lf 1117004865827897420) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 7969786148149640167432) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 120409073885339) (lf 109960491827272) (lf 120409073885339) (lf 120409073885339)) (node (lf 136351858475188) (lf 136347495825448) (lf 136351858475188) (lf 136351858475188)) (node (lf 121510599237829) (lf 1130507969201946632) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007277) (lf 7305739392490930634764) (lf 2007277) (lf 2007277))) (node (node (lf 125905692565667) (lf 117659287601196) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505183301) (lf 1116991671688364084) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832853197) (lf 1130507971080994852) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 7231862355198526914592) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 7674593220167616217120) (lf 155653)) (node (lf 125906229436549) (lf 11543642156) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943859833552900) (lf 7896044233139708969014) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14832804045) (lf 1130534359360454692) (lf 14832804045) (lf 14832804045))) (node (node (lf 109960827576454) (lf 3473749) (lf 7453313359374526644262) (lf 109960827576454)) (node (lf 130303739125925) (lf 123159530176596) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490495625) (lf 7527172407557188288576) (lf 13490495625) (lf 13490495625)) (node (lf 16577847527) (lf 6493884492663606050824) (lf 16577847527) (lf 16577847527))) (node (node (lf 10805715081) (lf 13691347020) (lf 8781623061066245931070) (lf 10805715081)) (node (lf 12282388627) (lf 981879282806915112) (lf 12282388627) (lf 12282388627)) (node (lf 14027448519) (lf 1008922872280514644) (lf 14027448519) (lf 14027448519)) (node (lf 131407344681134) (lf 7453313342881852227592) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1286173) (lf 1117004867103031372) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 8043591158634331406380) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1761367) (lf 1130514566271811592) (lf 1761367) (lf 1761367)) (node (lf 1040505) (lf 7231979437793722482700) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1138823) (lf 3522861) (lf 7305658340891777351716) (lf 1138823)) (node (lf 127005875364007) (lf 112162400469046) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167501956) (lf 9150485880549023481910) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15101305049) (lf 1130512369530224682) (lf 15101305049) (lf 15101305049))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 6789194546121779052586) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 136354072559706) (lf 4228243499) (lf 4228243499)) (node (lf 129206509478091) (lf 8634112159970596012096) (lf 129206509478091) (lf 129206509478091)) (node (lf 136354878750920) (lf 7969669054559328321544) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1728659) (lf 1032203) (lf 1728659) (lf 1728659)) (node (lf 34638441930791) (lf 900825483422728232) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192777) (lf 9150593984532266614870) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007219) (lf 7674755336560062316552) (lf 2007219) (lf 2007219))) (node (node (lf 4228112407) (lf 125353654616164) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705583) (lf 864785694911365164) (lf 69823216705583) (lf 69823216705583)) (node (lf 14430036119) (lf 1130514566540247052) (lf 14430036119) (lf 14430036119)) (node (lf 3260675) (lf 6125057705276382412822) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3178809) (lf 7453277329477995986980) (lf 4630618117)) (node (lf 10920724719606218145828) (lf 12483166266) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7896134315035445444742) (lf 7896071256936496496698) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772459235) (lf 1130517868027969592) (lf 15772459235) (lf 15772459235))) (node (node (lf 385035) (lf 3457393) (lf 7453313364872084783152) (lf 385035)) (node (lf 1450033) (lf 16643981424) (lf 1450033) (lf 1450033)) (node (lf 1495239061920104516) (lf 8265105225299742343240) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411962027) (lf 7010501413119470108680) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 116560313335940) (lf 963864887317676076) (lf 116560313335940) (lf 116560313335940)) (node (lf 105015642841239) (lf 1008918473160097832) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229322190992) (lf 1026943868799320160) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023543) (lf 6051225687487578062860) (lf 2023543) (lf 2023543))) (node (node (lf 1008911880453062800) (lf 109961632350236) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4362592305) (lf 1053936878321745964) (lf 4362592305) (lf 4362592305)) (node (lf 123709622509781) (lf 1130491477735243802) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293453) (lf 7453313350578433622038) (lf 3293453) (lf 3293453)))) (node (node (node (lf 581639) (lf 3260743) (lf 7969903257133114802212) (lf 581639)) (node (lf 129205167022243) (lf 119860189937736) (lf 129205167022243) (lf 129205167022243)) (node (lf 12101460473106039095364) (lf 918836587021303866) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15369789605) (lf 1130514570432561222) (lf 15369789605) (lf 15369789605))) (node (node (lf 927837190414745734) (lf 3383707) (lf 7453367412465659838520) (lf 927837190414745734)) (node (lf 864788446912544912) (lf 837755301054070812) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121509793800333) (lf 1053952272424058952) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574827) (lf 6494019600652427411464) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 32437539397651) (lf 1053944576715079738) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524816023605) (lf 119855223881768) (lf 66524816023605) (lf 66524816023605)) (node (lf 14698569875) (lf 136347898544240) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 7231871351402665394188) (lf 2039929) (lf 2039929))) (node (node (lf 15235113123) (lf 15435874344) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 918833287546896436) (lf 13624713411) (lf 13624713411)) (node (lf 190221619183690) (lf 1130500274231050272) (lf 190221619183690) (lf 190221619183690)) (node (lf 3244315) (lf 6493992588950267789338) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 7305793446681575456800) (lf 155659)) (node (lf 1026919682161262724) (lf 109963242962996) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377182403) (lf 837769593765707830) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101288663) (lf 1130504672680280102) (lf 15101288663) (lf 15101288663))) (node (node (lf 221195) (lf 3490135) (lf 7305766428382346068006) (lf 221195)) (node (lf 130303739076749) (lf 136353669906516) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564270217) (lf 900825487046672448) (lf 14564270217) (lf 14564270217)) (node (lf 16577781927) (lf 7453115184498247565320) (lf 16577781927) (lf 16577781927))) (node (node (lf 14027071633) (lf 15033524320) (lf 8781541999571487998020) (lf 14027071633)) (node (lf 1482805) (lf 1116987273641295912) (lf 1482805) (lf 1482805)) (node (lf 1695947) (lf 1026937271729553492) (lf 1695947) (lf 1695947)) (node (lf 7584210993) (lf 7231979435594699227144) (lf 7584210993) (lf 7584210993))) (node (node (lf 88521223397517) (lf 1117009265149542484) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911211163) (lf 819749698637578284) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384979) (lf 1130522262853320712) (lf 14564384979) (lf 14564384979)) (node (lf 991345) (lf 7969876222341210996748) (lf 991345) (lf 991345)))) (node (node (node (lf 1204363) (lf 3260721) (lf 8781397866791225835556) (lf 1204363)) (node (lf 1035927981531652230) (lf 123157516910646) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 56630687899719) (lf 963870384271835190) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101272225) (lf 1130534359763107882) (lf 15101272225) (lf 15101272225))) (node (node (lf 112711552868493) (lf 3359079) (lf 7674674290458467172394) (lf 112711552868493)) (node (lf 7449600047) (lf 15033303136) (lf 7449600047) (lf 7449600047)) (node (lf 129207314768067) (lf 1053947874377547840) (lf 129207314768067) (lf 129207314768067)) (node (lf 16644882632) (lf 6051252706886319079432) (lf 16644882632) (lf 16644882632))) (node (node (lf 12013756563) (lf 900805696709787676) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1116998268757737512) (lf 34638307581975) (lf 34638307581975)) (node (lf 101553901350691461298454544) (lf 1026940569324912730) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 8781623031379431981064) (lf 2023603) (lf 2023603))) (node (node (lf 10625612834976808796176) (lf 1117019160754192486) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691405495) (lf 8633995055385167888428) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332287348821) (lf 1130488178931875862) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 7010501420816051503126) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3440955) (lf 7453313358275015016484) (lf 11074084997)) (node (lf 58827831877675) (lf 117660629778496) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486466157489704943750) (lf 864793390553235514) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007363) (lf 1130512370872401982) (lf 15504007363) (lf 15504007363))) (node (node (lf 647199) (lf 3424627) (lf 7969849220534656024624) (lf 647199)) (node (lf 62125695672361) (lf 1053928081825529884) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510062301387) (lf 8634058121173113978952) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224444023324234301610) (lf 7674584199774221926408) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256632915856606773254) (lf 98965375549492) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 112157702848552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167571) (lf 1053967664647323748) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 6051252709085342334988) (lf 8523800679) (lf 8523800679))) (node (node (lf 2885984291) (lf 10470015004) (lf 2885984291) (lf 2885984291)) (node (lf 106115691323553) (lf 7379517383576880857140) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904298930391) (lf 1130500273828397082) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244303) (lf 7305793441184017317910) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1630343) (lf 3162443) (lf 6494019617145101828134) (lf 1630343)) (node (lf 8633913990596238000266) (lf 128656283091016) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 110514274869385) (lf 8634058113476532584506) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 1130534361642156102) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288473613) (lf 1105960) (lf 7674737348549831868472) (lf 3288473613)) (node (lf 105564995960976) (lf 864776898818342940) (lf 105564995960976) (lf 105564995960976)) (node (lf 8707800064226900869260) (lf 954875278705459276) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324327) (lf 7969759126551875895304) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 50031738707987) (lf 918844284475113544) (lf 50031738707987) (lf 50031738707987)) (node (lf 94300641436780481776877608) (lf 1117018059967332392) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 186922882998354) (lf 1130491476527284232) (lf 186922882998354) (lf 186922882998354)) (node (lf 16711884985) (lf 7231889365801174908940) (lf 16711884985) (lf 16711884985))) (node (node (lf 55528357437477) (lf 1032232) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161600707) (lf 963869283820683316) (lf 14161600707) (lf 14161600707)) (node (lf 14832853147) (lf 1130514567882424352) (lf 14832853147) (lf 14832853147)) (node (lf 3490077) (lf 7305658335394219212826) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548883) (lf 3162411) (lf 7969885240535582031904) (lf 548883)) (node (lf 56628540153895) (lf 126455917625396) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377247941) (lf 7896071254737473241142) (lf 125908377247941) (lf 125908377247941)) (node (lf 123159933796558) (lf 1130514568285077542) (lf 123159933796558) (lf 123159933796558))) (node (node (lf 1269899) (lf 3359067) (lf 7305793449980110340134) (lf 1269899)) (node (lf 1062944631225090188) (lf 125358687682646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 58829979623499) (lf 8634058116775067467840) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726941383) (lf 6124994647185017716744) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1812127763) (lf 15704342539) (lf 7969930297422576746566) (lf 1812127763)) (node (lf 169328347856932) (lf 98964502642728) (lf 169328347856932) (lf 169328347856932)) (node (lf 1958095) (lf 1053958868554301524) (lf 1958095) (lf 1958095)) (node (lf 974947) (lf 7305793433487435923464) (lf 974947) (lf 974947))) (node (node (lf 14832378013) (lf 1035947770391609434) (lf 14832378013) (lf 14832378013)) (node (lf 1126002723126591642) (lf 8043618180232095678508) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564384919) (lf 1130491476795719692) (lf 14564384919) (lf 14564384919)) (node (lf 925761) (lf 8781587004781436207116) (lf 925761) (lf 925761)))) (node (node (node (lf 1597587) (lf 3424565) (lf 7453250307880231714852) (lf 1597587)) (node (lf 22542605918217) (lf 136351656640566) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821735768226848774) (lf 1008906380545622070) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709890896033) (lf 1130512369932877872) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 6346382602072256233604) (lf 3539303) (lf 7305793452179133595690) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 136354743648356) (lf 16040468655) (lf 16040468655)) (node (lf 8634058124478226456714) (lf 8486421118188385828936) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 58830516477995) (lf 7231844327605877866504) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14295670931) (lf 94567060045864) (lf 14295670931) (lf 14295670931)) (node (lf 105015777091763) (lf 981894675969933352) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573321) (lf 1035947769519194202) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 6124994649384040972300) (lf 1859795) (lf 1859795))) (node (node (lf 10625756967207516209168) (lf 128652189614186) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 864796144299327662) (lf 8486484153190006341676) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 66526963769431) (lf 1130496975025029142) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 6494001593950499291158) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 7969849213937586257956) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 126456722931776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 40136939708425) (lf 8486403096093294919738) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 1130534361105285182) (lf 1876069) (lf 1876069))) (node (node (lf 1187975) (lf 3375481) (lf 7969876242132420296752) (lf 1187975)) (node (lf 62126769446953) (lf 7379472334386467536924) (lf 62126769446953) (lf 62126769446953)) (node (lf 130305886871749) (lf 9150593976835685220424) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 6494001586253917896712) (lf 15906726093) (lf 15906726093))) (node (node (lf 118209782145171) (lf 954863185621057590) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 116555749425192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430150867) (lf 1053968764158951526) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 7010501415318493364236) (lf 7986798647) (lf 7986798647))) (node (node (lf 11208532131) (lf 12482723880) (lf 11208532131) (lf 11208532131)) (node (lf 106115624206496) (lf 7379562419573154644020) (lf 106115624206496) (lf 106115624206496)) (node (lf 136903762026697) (lf 1130512368456482842) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162391) (lf 7674737329858134196246) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9740205138888510980100) (lf 3490125) (lf 6789194543922755797030) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 116561923440716) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270279) (lf 8634112156672061128762) (lf 14564270279) (lf 14564270279)) (node (lf 61029808136231) (lf 1103500669920936016) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957257) (lf 11543863340) (lf 7969930289725995352120) (lf 5435957257)) (node (lf 3959857203) (lf 8634058096983858167836) (lf 3959857203) (lf 3959857203)) (node (lf 1695823) (lf 1008918475173527628) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 7305703361494888349704) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85232590957989897410068490) (lf 1026930675532202056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 126452293746728) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368595) (lf 1103478674856214536) (lf 14564368595) (lf 14564368595)) (node (lf 2056379) (lf 7010555458514021908492) (lf 2056379) (lf 2056379))) (node (node (lf 88255274378863047984037892) (lf 109962706092076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 1008905281033994292) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224362949183415074970) (lf 1130496975964553252) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277089) (lf 8781587012478017601562) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 6494001601647080685604) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 12080627764) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7822338331541218279556) (lf 864791191529979958) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14631485646) (lf 1130500274902138922) (lf 14631485646) (lf 14631485646))) (node (node (lf 24740152582149) (lf 3318163) (lf 7969885243834116915238) (lf 24740152582149)) (node (lf 3288719399) (lf 136353804124246) (lf 3288719399) (lf 3288719399)) (node (lf 99740291179273090748661770) (lf 1008911877164236864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16711999717) (lf 7231799291609604079624) (lf 16711999717) (lf 16711999717))) (node (node (lf 5570256915) (lf 1138800) (lf 8781623067663315697738) (lf 5570256915)) (node (lf 12148170917) (lf 981886979388424232) (lf 12148170917) (lf 12148170917)) (node (lf 62128917192783) (lf 1117009264277127252) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023669) (lf 8781532959386884407304) (lf 2023669) (lf 2023669))) (node (node (lf 2214846487) (lf 119856096591962) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211759) (lf 7379562415175108132908) (lf 35738356211759) (lf 35738356211759)) (node (lf 14430134471) (lf 1130500272888872972) (lf 14430134471) (lf 14430134471)) (node (lf 3195139) (lf 7010456384819777716246) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3359031) (lf 6789194542823244169252) (lf 872488965)) (node (lf 31339370061861) (lf 112162668904506) (lf 31339370061861) (lf 31339370061861)) (node (lf 127008023060679) (lf 100064014762038) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913040483) (lf 1130534360165761072) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046286980775231620) (lf 3285391) (lf 7969930282029413957674) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 15436071014) (lf 12819226791) (lf 12819226791)) (node (lf 44535388921925) (lf 8265096218100487585864) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407546245323) (lf 6125057697579801018376) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14295670917) (lf 9329049640) (lf 14295670917) (lf 14295670917)) (node (lf 105015777091735) (lf 1117002666804314152) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085524113) (lf 119855224062042) (lf 123709085524113) (lf 123709085524113)) (node (lf 2040053) (lf 7231799293808627335180) (lf 2040053) (lf 2040053))) (node (node (lf 123708011454609) (lf 136348771008632) (lf 123708011454609) (lf 123708011454609)) (node (lf 105015844192430) (lf 1008900882987483180) (lf 105015844192430) (lf 105015844192430)) (node (lf 66526426865737) (lf 1130512368188047382) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 7969741119849947774998) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3342661) (lf 7969876235535350530084) (lf 1105927)) (node (lf 129204227498147) (lf 12885934144) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933703852101) (lf 8486421110491804434490) (lf 48933703852101) (lf 48933703852101)) (node (lf 1603336999258325028) (lf 1130517868833275972) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695883) (lf 3187075) (lf 8781587024572645507120) (lf 1695883)) (node (lf 91882494649641645491191824) (lf 7379535384781250838556) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 130306155323589) (lf 8634112164368642523208) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 7453232278088559411208) (lf 15906480301) (lf 15906480301))) (node (node (lf 117659959222406) (lf 864793387331960839) (lf 117659959222406) (lf 117659959222406)) (node (lf 66524279136309) (lf 1035947767908483112) (lf 66524279136309) (lf 66524279136309)) (node (lf 14698602707) (lf 1117019159881777254) (lf 14698602707) (lf 14698602707)) (node (lf 16712130743) (lf 7674584201973245181964) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476983971) (lf 14362001448) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 8043681235024925491252) (lf 4765294659) (lf 4765294659)) (node (lf 1117012018962530504) (lf 1130534358689366042) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293463) (lf 6125039693076896153626) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79174032212100) (lf 3342673) (lf 8781442903887011250214) (lf 79174032212100)) (node (lf 1351106279510409228) (lf 13691125836) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027399365) (lf 1053944575842664506) (lf 14027399365) (lf 14027399365)) (node (lf 13208400238163494748198) (lf 5903588682303826657288) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9731940489) (lf 12885426183) (lf 7969876249829001691198) (lf 9731940489)) (node (lf 12148170915) (lf 1116978477951549468) (lf 12148170915) (lf 12148170915)) (node (lf 5302214727) (lf 112158642667596) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994799) (lf 8781442887394336833544) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 837755303000948874) (lf 1117002667811340360) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 136352328261814) (lf 8456634408) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832836821) (lf 1103489669972656136) (lf 14832836821) (lf 14832836821)) (node (lf 1941725) (lf 7453313345080875483148) (lf 1941725) (lf 1941725))) (node (node (lf 125906229436579) (lf 123156845821996) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042054213) (lf 98964503134260) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832853149) (lf 1130511269615927332) (lf 14832853149) (lf 14832853149)) (node (lf 3260709) (lf 7453223284083444187168) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 7231889376796291186720) (lf 286725)) (node (lf 810742502000967812) (lf 136350985551916) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853827) (lf 8043618185729653817398) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832803997) (lf 1130496976098770982) (lf 14832803997) (lf 14832803997))) (node (node (lf 109960827576452) (lf 3490133) (lf 7674674288259443916838) (lf 109960827576452)) (node (lf 97318390243469) (lf 125358553464916) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564335817) (lf 8043681241621995257920) (lf 14564335817) (lf 14564335817)) (node (lf 16040911047) (lf 6789032397843495747592) (lf 16040911047) (lf 16040911047))) (node (node (lf 11879456905) (lf 14228217940) (lf 7453376426261984362564) (lf 11879456905)) (node (lf 12550824099) (lf 1035922479140667432) (lf 12550824099) (lf 12550824099)) (node (lf 1712335) (lf 9150593983432754987092) (lf 1712335) (lf 1712335)) (node (lf 131407076245678) (lf 7674674271766769500168) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 18143888236557) (lf 112159246762060) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 810742498443296812) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 48934106488855) (lf 1103496267042521096) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040497) (lf 8781505939988143390732) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1204359) (lf 3178801) (lf 7453232293481722200100) (lf 1204359)) (node (lf 819750800901554310) (lf 116560447045686) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 900819989488533558) (lf 1630279) (lf 1630279)) (node (lf 15101305041) (lf 1130514568553513002) (lf 15101305041) (lf 15101305041))) (node (node (lf 81000834017453136398098442) (lf 3457381) (lf 7969786166841337839658) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 14630764634) (lf 7449468971) (lf 7449468971)) (node (lf 120410282221763) (lf 1035933474928508992) (lf 120410282221763) (lf 120410282221763)) (node (lf 16644882660) (lf 8781325793804024987656) (lf 16644882660) (lf 16644882660))) (node (node (lf 10403111059) (lf 1138814) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 963875879145439272) (lf 34638441930775) (lf 34638441930775)) (node (lf 101553310987325458780586000) (lf 1026938371241181270) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056439) (lf 7969903241739952013320) (lf 2056439) (lf 2056439))) (node (node (lf 1318945) (lf 1117018061242564708) (lf 1318945) (lf 1318945)) (node (lf 69823216705567) (lf 8043681230626878980140) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577650839) (lf 1130517865075179532) (lf 16577650839) (lf 16577650839)) (node (lf 3285391) (lf 6272631657866327261206) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 7674638258362913259556) (lf 4630814725)) (node (lf 10920724715757726105608) (lf 12483280954) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8486430125394151096454) (lf 8043645209526441345082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789635) (lf 1130522266074546232) (lf 15369789635) (lf 15369789635))) (node (node (lf 647179) (lf 3482023) (lf 7674674293757002055728) (lf 647179)) (node (lf 62126769446959) (lf 1032304) (lf 62126769446959) (lf 62126769446959)) (node (lf 1495237412451287052) (lf 963880278936961096) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411765419) (lf 7231862342004387381256) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 954862087519223940) (lf 1053936880133685292) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 100617327796375) (lf 1026932871938015272) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008921229322158224) (lf 1117015860944175200) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523817079) (lf 6272586616372495335436) (lf 8523817079) (lf 8523817079))) (node (node (lf 123158188531856) (lf 123155772080156) (lf 123158188531856) (lf 123158188531856)) (node (lf 35737953509409) (lf 1116987273641852972) (lf 35737953509409) (lf 35737953509409)) (node (lf 119311441764553) (lf 1130493676758532122) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326221) (lf 8781478923887937257494) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122439) (lf 3293511) (lf 7969930278730879074340) (lf 1122439)) (node (lf 6862972516324592599178) (lf 123158724870216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455614661) (lf 963872582355566650) (lf 114912455614661) (lf 114912455614661)) (node (lf 125909316706469) (lf 1130517868967493702) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187857) (lf 1105931) (lf 7674728341350577111096) (lf 1187857)) (node (lf 105564995961004) (lf 7379562406379015110684) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886822541) (lf 1117002666804641864) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574823) (lf 6789167505832317108232) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 50029725442067) (lf 102262098051079) (lf 50029725442067) (lf 50029725442067)) (node (lf 66524279119913) (lf 123152819290152) (lf 66524279119913) (lf 66524279119913)) (node (lf 8043744303020015894674) (lf 1130480481410842632) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693419988264353848) (lf 7674593209172499939340) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 8338730055520019054755) (lf 15704342568) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 954862084565925940) (lf 14161584323) (lf 14161584323)) (node (lf 190221619183642) (lf 1130504672277626912) (lf 190221619183642) (lf 190221619183642)) (node (lf 3277083) (lf 7969732114849716273178) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286731) (lf 3408169) (lf 7674728328156437577760) (lf 286731)) (node (lf 8412526040113556504708) (lf 117659824472116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 9150422830154240180278) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101288655) (lf 1130507971215212582) (lf 15101288655) (lf 15101288655))) (node (node (lf 352267) (lf 3178841) (lf 7453340380972290916390) (lf 352267)) (node (lf 792728653582860428) (lf 14228111444) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7969930299079227113608) (lf 954868681635692608) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 7674476113383164837896) (lf 15503777959) (lf 15503777959))) (node (node (lf 14027202705) (lf 15301927012) (lf 7969903274725300846660) (lf 14027202705)) (node (lf 1387139475112869924) (lf 94566456066088) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16040714443) (lf 8634112170965712289876) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 7305766411889671651336) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537361549) (lf 1053959969877868630) (lf 10537361549) (lf 10537361549)) (node (lf 102816351084699) (lf 7084387488397454164012) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311441748119) (lf 1130534357481406472) (lf 119311441748119) (lf 119311441748119)) (node (lf 991329) (lf 7674737324360576057356) (lf 991329) (lf 991329)))) (node (node (node (lf 1335435) (lf 3309873) (lf 6789167521225479897124) (lf 1335435)) (node (lf 8486322024707295297670) (lf 126456051843126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 8634058111277509328950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101206689) (lf 1130504673351368752) (lf 15101206689) (lf 15101206689))) (node (node (lf 112710479093893) (lf 3408231) (lf 7969822195638356869162) (lf 112710479093893)) (node (lf 11879702699) (lf 136354475212896) (lf 11879702699) (lf 11879702699)) (node (lf 8634058124478226456770) (lf 1116998268758130752) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16644866248) (lf 6125039683181291503624) (lf 16644866248) (lf 16644866248))) (node (node (lf 14161240211) (lf 981870490002604060) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161703) (lf 105561572507688) (lf 65425170161703) (lf 65425170161703)) (node (lf 101553901350691461164236816) (lf 1026940570264436826) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056419) (lf 5682272791614206427148) (lf 2056419) (lf 2056419))) (node (node (lf 10625756950164884652048) (lf 126452293746699) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691405487) (lf 9150503889449974857772) (lf 106115691405487) (lf 106115691405487)) (node (lf 48934106603593) (lf 1130491477466808342) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 7231862349700968775702) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 7674674287159932289060) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 119859653066816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 9150449853951027707962) (lf 1646665) (lf 1646665)) (node (lf 15504007331) (lf 1130514569895690302) (lf 15504007331) (lf 15504007331))) (node (node (lf 647215) (lf 3506547) (lf 8781505959779352690736) (lf 647215)) (node (lf 62126769446957) (lf 85769423487004) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306155323595) (lf 981894678385999944) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224435015574619766954) (lf 7969732104954111623176) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10256777031044682629126) (lf 1116991672963498036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925142) (lf 112158642372648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107603027) (lf 1117018059967430756) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 6125039685380314759180) (lf 8523800663) (lf 8523800663))) (node (node (lf 2886000675) (lf 11543085096) (lf 2886000675) (lf 2886000675)) (node (lf 106115288670369) (lf 8043600170231632674868) (lf 106115288670369) (lf 106115288670369)) (node (lf 136903762043081) (lf 1130504671874973722) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260687) (lf 7453367393773962166294) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1122313) (lf 3195211) (lf 6789167522324991524902) (lf 1122313)) (node (lf 8633913991695749628042) (lf 13422690376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311039013063) (lf 981886980865081402) (lf 119311039013063) (lf 119311039013063)) (node (lf 9003074083391570215076) (lf 1130517869235929162) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5435957261) (lf 327691) (lf 7969885253729721565240) (lf 5435957261)) (node (lf 105564995944592) (lf 8043681221830785957916) (lf 105564995944592) (lf 105564995944592)) (node (lf 8707854109071898132620) (lf 954875279644983372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076833871) (lf 8781415865796572561416) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 85231410240267290920763402) (lf 954873081225707592) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11511308769138242388008) (lf 125352782102568) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 186922681647172) (lf 1130493675550572552) (lf 186922681647172) (lf 186922681647172)) (node (lf 1121531563521802424) (lf 7453250294686092181516) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 55528894308389) (lf 98967589650476) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235342531) (lf 981883682330198068) (lf 15235342531) (lf 15235342531)) (node (lf 14698569931) (lf 1130517866417356832) (lf 14698569931) (lf 14698569931)) (node (lf 3178785) (lf 6789167515727921758234) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548899) (lf 3195179) (lf 7969930276531855818784) (lf 548899)) (node (lf 88858040197222780681601030) (lf 128654940913716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840311429) (lf 8043645207327418089526) (lf 125907840311429) (lf 125907840311429)) (node (lf 15034171606) (lf 1130517866820010022) (lf 15034171606) (lf 15034171606))) (node (node (lf 1400971) (lf 3440987) (lf 7674728331454972461094) (lf 1400971)) (node (lf 1062946280693858444) (lf 126458199326806) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 58829979639883) (lf 981890279399964736) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143297191) (lf 6272568599774962565128) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3422740499) (lf 15704612970) (lf 8781587036667273412678) (lf 3422740499)) (node (lf 169328549208100) (lf 837769590141796392) (lf 169328549208100) (lf 169328549208100)) (node (lf 1712209) (lf 1053958869493825620) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 7453367386077380771848) (lf 811091) (lf 811091))) (node (node (lf 14832345229) (lf 1053962168901124186) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 8633913990591875072044) (lf 1564735) (lf 1564735)) (node (lf 135804250415303) (lf 1130493675819008012) (lf 135804250415303) (lf 135804250415303)) (node (lf 794689) (lf 5903651740395191353366) (lf 794689) (lf 794689)))) (node (node (node (lf 1597603) (lf 3473717) (lf 7674611236765148987428) (lf 1597603)) (node (lf 31339370061863) (lf 12214845494) (lf 31339370061863) (lf 31339370061863)) (node (lf 98531217821735768159698950) (lf 1026920779055136822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709622460577) (lf 1130514568956166192) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7526974222789667537028) (lf 3359083) (lf 7674728333653995716650) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 15301853284) (lf 11745452199) (lf 11745452199)) (node (lf 8634058123378647646346) (lf 918844282663174216) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630363545429098570) (lf 7305631303900850290696) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12147990661) (lf 94560953106443) (lf 12147990661) (lf 12147990661)) (node (lf 101717107957927) (lf 1008916274136809512) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556937) (lf 1053962167089184858) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859763) (lf 6272568601973985820684) (lf 1859763) (lf 1859763))) (node (node (lf 106113677893777) (lf 136348770959472) (lf 106113677893777) (lf 106113677893777)) (node (lf 105565935583414) (lf 8634058105779951190060) (lf 105565935583414) (lf 105565935583414)) (node (lf 66526426882121) (lf 1130500273559961622) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 6789149499130388987926) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1351813) (lf 3178821) (lf 8781505953182282924068) (lf 1351813)) (node (lf 90068884532267569981440010) (lf 128655746220096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933703852103) (lf 8633977048683239768122) (lf 48933703852103) (lf 48933703852103)) (node (lf 195719848542276) (lf 1103490773510832196) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1433745) (lf 3408249) (lf 7674737344151785357360) (lf 1433745)) (node (lf 62125695639569) (lf 810733702350274588) (lf 62125695639569) (lf 62125695639569)) (node (lf 112713566560397) (lf 1008916276150272072) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 6789149491433807593480) (lf 15906726061) (lf 15906726061))) (node (node (lf 100065692762246) (lf 1053942377691824182) (lf 100065692762246) (lf 100065692762246)) (node (lf 1515577) (lf 116556688949288) (lf 1515577) (lf 1515577)) (node (lf 14698586323) (lf 9150639029324633423974) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 7231862344203410636812) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476967587) (lf 12885426216) (lf 11476967587) (lf 11476967587)) (node (lf 869299194036617376) (lf 8043645206227906461748) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136904298930377) (lf 1130514567479771162) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211543) (lf 7969885235038023893014) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760605864921497911300) (lf 3178833) (lf 7305703377987562766374) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 117661435084876) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125705) (lf 1035930176393625658) (lf 119310502125705) (lf 119310502125705)) (node (lf 65427854647335) (lf 1130534362313244752) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 3288604689) (lf 12080734260) (lf 8781587028970692018232) (lf 3288604689)) (node (lf 3959873587) (lf 8634112140179386712092) (lf 3959873587) (lf 3959873587)) (node (lf 5436465227) (lf 1026932872743518284) (lf 5436465227) (lf 5436465227)) (node (lf 110621361578709332567638062) (lf 7453277314084833198088) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 102814874558611) (lf 1053952273028038728) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184565) (lf 128650377510952) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832804051) (lf 1130500272620437512) (lf 14832804051) (lf 14832804051)) (node (lf 2056429) (lf 7969786150348663422988) (lf 2056429) (lf 2056429))) (node (node (lf 88255274414891845003001860) (lf 112161729380396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1026919678603984948) (lf 1613893) (lf 1613893)) (node (lf 15101305051) (lf 1130500274499485732) (lf 15101305051) (lf 15101305051)) (node (lf 3326241) (lf 6125057710773940551712) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 6789149506826970382372) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 102266795671606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 9150449851752004452406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 1130504672948715562) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 3514795) (lf 7969930279830390702118) (lf 42334217805837)) (node (lf 4228259887) (lf 14362329174) (lf 4228259887) (lf 4228259887)) (node (lf 99740291233317385855918090) (lf 9150593972437638709312) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15504023753) (lf 7305586267904576503816) (lf 15504023753) (lf 15504023753))) (node (node (lf 1237139) (lf 16644104312) (lf 8781623070961850581072) (lf 1237139)) (node (lf 12416622757) (lf 1035930175722176552) (lf 12416622757) (lf 12416622757)) (node (lf 53331750395977) (lf 981902374027870294) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056437) (lf 7674737322161552801800) (lf 2056437) (lf 2056437))) (node (node (lf 4228128799) (lf 123154631360608) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956087) (lf 8043645201829859950636) (lf 69823350956087) (lf 69823350956087)) (node (lf 14430134423) (lf 1130504670935449612) (lf 14430134423) (lf 14430134423)) (node (lf 3219847) (lf 6125039690877872898070) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 7010555471708161441828) (lf 2483101701)) (node (lf 26940786647049) (lf 119859250413626) (lf 26940786647049) (lf 26940786647049)) (node (lf 118211393151171) (lf 1116992771602710582) (lf 118211393151171) (lf 118211393151171)) (node (lf 7181475939) (lf 1130507972423172152) (lf 7181475939) (lf 7181475939))) (node (node (lf 253969) (lf 3309935) (lf 8781587021274110623786) (lf 253969)) (node (lf 16040452263) (lf 15704391786) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921869) (lf 954873079682203720) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407546245291) (lf 6272631650169745866760) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 98966516678788) (lf 136348770959400) (lf 98966516678788) (lf 98966516678788)) (node (lf 135802505339063) (lf 109959619084328) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008921229322191048) (lf 1117012562812010586) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007269) (lf 7453160222693544607756) (lf 2007269) (lf 2007269))) (node (node (lf 105563922071696) (lf 10469310492) (lf 105563922071696) (lf 105563922071696)) (node (lf 1581121) (lf 8634112148975479734316) (lf 1581121) (lf 1581121)) (node (lf 66526963769417) (lf 1130514567211335702) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 8781397859094644441110) (lf 3195149) (lf 3195149)))) (node (node (node (lf 73735) (lf 3162439) (lf 7674737337554715590692) (lf 73735)) (node (lf 129205167038635) (lf 112163608428616) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120437257) (lf 8633995063081749282874) (lf 44535120437257) (lf 44535120437257)) (node (lf 195719848296484) (lf 1103500669115629636) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1433735) (lf 3219847) (lf 8781623053369664536624) (lf 1433735)) (node (lf 91882494649641645491159056) (lf 7527109337371195686940) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 114912724033677) (lf 1035937872975020104) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 7674593206973476683784) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269787) (lf 900822189384204346) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 1053962166686400552) (lf 35737953558569) (lf 35737953558569)) (node (lf 14430134467) (lf 1117021358502314090) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 7969732107153134878732) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013854883) (lf 14630469672) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 900818889037381684) (lf 5033730115) (lf 5033730115)) (node (lf 1117015867454570696) (lf 1130493677161185312) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326231) (lf 7010483408616565243930) (lf 3326231) (lf 3326231)))) (node (node (node (lf 900799099506311300) (lf 3375445) (lf 7010591501604692099110) (lf 900799099506311300)) (node (lf 97318390292645) (lf 136353133035596) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 1116994970223247418) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911075) (lf 6051162634893771505672) (lf 16040911075) (lf 16040911075))) (node (node (lf 10805715085) (lf 12886040640) (lf 7674737351848366751806) (lf 10805715085)) (node (lf 12148170899) (lf 819749693805658152) (lf 12148170899) (lf 12148170899)) (node (lf 7449731147) (lf 1117004866230616140) (lf 7449731147) (lf 7449731147)) (node (lf 131407344877774) (lf 7010591485112017682440) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 981870491076804746) (lf 109960223506504) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1531963) (lf 136347898544168) (lf 1531963) (lf 1531963)) (node (lf 14564368581) (lf 1130511267736879112) (lf 14564368581) (lf 14564368581)) (node (lf 137455329968348) (lf 7674674273965792755724) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 99517413499013) (lf 125355869110316) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 1116991672091082804) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305045) (lf 1130512369127571492) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 7969732118148251156512) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p44191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee49248ddd079237c490792471c7920b63ba882d249248fc71e924b87920ee2924c77507960ee291fd2331c5a25041398e0504ea36ac0298093053620b43ba87731be248749218d8f248e061405a920903020c8c19e833b1bba370c70d8115039e48fa923c29b011e1dd41de83b906760efc70d81cf0a35490e02991a381fa01f2416c941246638b4047877501ae036c14c82bd0566386c71e81cf04e609d47028dab00a602d40c291a3076e0efc1e58df12486146e11c80f7243a018c0d687ef0fe61fd43cd87a30f4e1f2440187b5105a034410c807b00e60b7c338842b0a3601047368e772276398a922c063042e200c3cd87b101e6487491f800500e5490e03e8d8ea47f018c11c814d042e1f6c45e8808a47b0534039923b8faa23743d851a38676386c4a092331c5a1dd43b880d7056638f413982751c0a36ac029807d1b1e08e44ea824d13cd25063ba923d247e25041b8920524760ef24a0d23d247e0f2471e89cf234627fc3ba82091c0a07bc11889411c3648ec920c33b077948fe4e791a313fe392491f82091c0a07bc120823d1282363c71e923b23c148fe72489cf23461ccc38f832100ae082c0ea8e1b046e08ec6c791a71c7948ee4e780d7247548f63ba83b9139e035c06f923b857a0acc70d8e3d047208c46c78e052473013403e52378976126a91ac8e5119148ce3ba87712443025c910523189a212d28f4c113022a47a2917d1391ced48b604c9178a4571ea44055229809201f2913c33d02ad4896159810105d1488e40580d10f521f4290cc7750ee64862910c2b904d5082610480210421487e3ba833d07960eda241c48323c948763ba8773033606746ee8dc32437025490c40c9819603248f7c1cf042d468e8d1920523dd48660938182a42f0b6490ac0d1104e484e46e87c8a4231dcc3b880fb05b2209c3cd87c901a213dc27c920aa41f06140c38dab241b014405a520b9cda468473952058eea037c1de51efa3de468c9049205057a0acc70d8e3d24162c343c28b0ea41708e49058d8ea40b468c9048775076e482c6c789cf240a39241e48e3d047208fc70d91fb1c09482e8fa807ca4131dd4903c0d707794816120823b1c0a386c900c06b057a47ee0ea8226a3df1dd48d183b70d3a47bc00d801f004247d41158d8f1c36480472491fb15fe0ca4901c1571b8548061e48e3d23fb08e44e751ef8d3a1a8c3ba91a3076e47bc8fe83770792081c71e802903aa273c0418e1b0472363a8f7c775076e38148f791fd9c9247948fe8d8ea3df0f2471e89cf047e363c8f2c0670105468e8f291ef1b1e019c8fa91a2a3ff15fc0a251efa3de47943b6869d1c9247f68fd8b0b0f0e2c3a8fdc23b0482386c70288c580d60af40ea82288f5b1eb446251f981ae041c8fbc3d9077147d63bb872f0e3e0134027866ea3db11fc6c751e5a3de47548f287270e3e1dbc1b9869d13ea39e48f68e7708ae11747368e6323e701b41f191d0a3db39e43bb872f0e3e47b4736806d2276474433791f1804600dc10351ed88b6114c8f68d8ea3df47548f151ed9cc647ae027847ea3d3476c6ee51e781fa02028f2c6a323c72f2c3c38bc6a3c3041c17451df93f616dc4fa51dd94121e1c50251db8eea1dcc8ecc0950305475e288861ca3ab1e148e9c78d17914746288844690871d0420786050b051ebe3d78842a387470c42451cf8e8217243b751cd83be078439d51b38c1246ca8e5c0ab09e520ce4708832a3931d4c216858aa38f1d7439e83750edd47168bf8038907b239441e51c391ca20c28e0c54f0ad92336466871a9107236444151bf821a0f628dec3d90eda18e244dc5e7070a213e44d889f109d46ee43f889591ca22528dcc1bb0c71222e472888a906b236441a51b78c1202ac0dc8198a36b079415d8268a36706dc0558198a3630ae41334549856e09a229fc53f01b215228d7c5af0a9a15aa8d6c01f006a10728d5cf8d04f243528d4c393072a025c0eb82b904d1469e033810700f9469603391a3891a020a8a0c3eb2281468604c850b07d612e28cfc11f027d4676340873aa33704fc019820ca3330b6c8cbc80311ba209a1cac7750729465628885a50c29464e06c81c0a32301b4223875f0889463e033810500fd46360048005000213e422b8587085e053c8c5c865231322f43ed5187888e4616340868b0e75460e17d8320a30303740708038a2ff07640ed873aa2fb01b42858444a2f702643b891798a1a12e28bbc75b0c2d45d618f813ea2e714540725171824a159a8b7c60109dd45b62838614a2d704140e05169820a459e033807ca2cb0c7c0a451638bc644e28b0c11f0281457e30084f2a2bb019c8adc48b0101456636e877ea2af141c2a351558ee21dd463e51538d5e1aa43ac876ea2a3019c0838080a29f019c8a6c4850101452e08583cf05d945262178527228f217c8a2c8dd10ed450e15a8706a283026428584b08c6b18d43bf513f8c4e1dfa89ec1c10c521dfa89ac09907ca44d289dc50500da119c1f18446a27318bc89bc5070c3111fe033810908fe01fa89ac4cb0a0612c2899c55f0ac21ce43918321226308140fe8038a25f1b743988723225b18243bf512b83ba099a451c8e1114544a6300877ea24f14d429e80e491c723944715125825e05fa891c5590ab600e2117c1dd056e08ba890c5530bc933ce290852519e5) (q (ReplayFast.packedGroup 6 0xcec11347e7917a1f9a4efc07d1b0925063ba80ff23ed226e3ba824d16461bb458f47d78ee22c2458786ed160d05963ba8771113500963bb87750ee20094931809302ca48bc15e87d70522226e0ee826e8faf48bc15e8775077a0094138926302ca38141408e2d039a48bc93983230692370c03091f91be248748f4814d0faa1e6c3fc80510fae1e7c3ce808f0126226c73b894113be011c01f91ed1cc5277e3b9877103ea006432a83db096e39cc1ef83e11cc639b4233841e9283073404784df09a2398c739804707be006244dd22f057a1dd444d83bf0771226e91782bd23f237c490e926f0692370c191806123d205343ea879b0fde03e493183971282059403592731136398c02a87db0f4e2194399871f06421dcc0d981ad0c3e18840c28e790afe186430b85110a1a051c27a85851cda39cc01983e1045219c421b489b9be203e46e187330e3e0c8490e8e05008e226a4eac0490101226e03087750ee627444ea89df05ea014403e8d8f00e61ec43cd87d5029a046408a889aa4e70594917926f1c9201ac7029263128209049148d8ea4df1dd41e4924786760eda917c1651c0a498c4a08e1b245e08d4923522f82ca381470d81cb00c6009413887770eea48bc05f80cb243a37c48fc8e3d05220ae41de83b924cb0c8c1df9196a45f05947028e1b0396018c9318093128200943ba922f1c7a0acc1408e2d011e0a8c93283bd07720c8c1e48217100e234c41687cd01ca13d40685265a4c648bc71e91f91be2250407892479b1e01248b3522f82ca381470d81cb24c6024c01282710eee1dd43b98771058a0a4415c826f0066476c6ee808d248e491407b80fb245e37c2923c77505721dc4931809304de00a44a084f501c9491614e80630eea034490b87cd077e1e8c1db88070646085a28dc3bf06460eda0b2d263004a0a1c71e82831c5a0a6c04782710eea146c0c2924d1bba49940b282bd077a0ee419d8349077e0f646e18061034249ca0b2c51b030a250493781651be20f2c0df4165a4c600941438e3d248e363c07982831c5a386c0e7806324ca146c0c2924d1bba014c4a08093016e0a6c04782710eea487492283b7077e0b6490888271cee1e6c26f84d10f3220547318e73049e01041ef8165003149be9238d8f1c3649bc6f89245247d49be7249263004a0a1c71e92471b1e0a0c7168e1b039e018c932851b128209c493752738ee649ca937c185249a377414d808f0ee606fc93783bf0f362054127816124e748449175265a4c600941438e3d00a625049398e1b04724992939d263004a0a1c71e806b057a0754113833b1c92090c9238d8ea4d706840a6451ba4c6146c6f8894124da498c28d8df124e237749358323004a0a1c71e92471b1e03cc02f82831c5a0a6c0478093128209c41df83b107963924416824324de03943cd84f51006485c8f781a11c360d246e15271831a4932937c24301e6209c16c83bf24db064c0df526ba4c600941438e3d248e363c079805f0a3637c41418e2d053609c43ba83b7240a0ef41df83cb057a392470d8243039e0b64413879b1006085c1948dc324d3047c0ab5247a4c6014c03392688a37491c06f851b24d6363a28dd263004a0a0c7169247057a386c0e782871c7a0a6c0478775248a0edc1df851aa48b498c01282871c7a08e41418e2d039e018c07b829b04e20c8c10b92451006370c3cd833d104e39241e382d8a4d7498c0299269928201f28cbc2d9232e085a933c8dd1005491e0d39263004a0a1c71e82831c5a014c4a0877507720f649239265a2ce363a931c02524be47e46f882b31b5609c43ba83b9077e498c0c28187249a3772931c0eb243a022c0d687f10f3e1efc050803b007a469c6c7526191be1f8a92fc7770eea1dc41498297012e0ae492d4941804a1ddc3ba877101a6035c1dc82e312820a4c92ec29724b7075c1374941804a1dd406b83b905c638f41df920901b2034c13887730ee202b408180ff01fa12d473b8df107b2363c739921d0676017c0488e1b053a08e49084025a46638b44a0802523f238f413a8dab01fe25049198e2d004a47e471e82751b56024c1398e0500a6064c05a514989761dcc3b891a109ae13447368e631cee019427c83dd08a2143430c861d0c3e16148a4525991ba217a928c8df0f95493e3b99138a3f31dd415983cd077114c63f781ae804b37c401287750a620614927924d07b237741dc80d7241d24a63ba91f88a6348cc7168025247e49441a48e1b0546073c03183231be2487472487750a62035c07383b9077e0f640d681070fde363c3cd823b1006085a298d2331c5a25044948025247e49441a48e1b0546073c03183231be248744168e49011e14c492c9257056638f2494c7790eea1dc40498095033224c41268928a4b3018c11b83c7042e06b440188dd0fdd495e3ba83b901ca0efc27a81ad24ab0344929d2130fdd14c66f88025105a03ac07880f901ee36ac6c78e771c7a024c02482b301ca02e4298807ea4a3009491f83231be248743ba87330e4e370c0308351057a0ee41df83d923d205343ea879b0fde493c0d680e705d1493e0c2924d1bba483c0c381011b5549363ba8773030302540c0520fa41e061c0498daaa47f1dd41db83bd05660f62416c7330e4e01a40358351240900969198e2d0eea20b4012802700ce035406f91db1b1e) (ReplayFast.packedGroup 6 0x4c6a990d30f00c21dd43b9814d029e0c8c2c283b7077e06cc30f8616a63f1acc70a531d8ee61dc427f85011c2a4684709531b80c203449478152a61f044c08a930ea63303ec0685317861e470c1c2531591ca2122989c27104e648cc713531181e603b493e92311acd4c3e8ed8dc8a61b1dcc3b88099234212d46d184d11ccd4c2e07b80f31ad94c26048877324ee03443e687a30fb2054c983c5850c394c1691980e701ee03ec07980ed1bc638a46b98d9b0796019c024807f012602e429b81c6a60704848ed5301833a06846e252ff84e6365a97ec7750e661c9c924835107794bee70a86751cc94a8695080a4a5f3237c3df5215a42a0b6a97bc32323dd4bd63b987711b92375c33a91a11ba94bce3b980f701f6378489c8e16a5e34aa473352efa552368a8b1d1631ad94bb632c92358e3648d44504d398dce1b8c69c52eb82064ba602980b4a5cf09c404880630eea1f2c3e6879f0f461f8c4378807043a08641918013002e48241de81710936036c0c284bb013e02ec6cd52e5811e018c0e792b704a22014971c8df102d4a2e9458806a5c306ec1ec52a98a224aa2956c7750ee24ab46aa52df8dca34d28ccc16b18ed2f0e70a8d85256e03cc8cc4bbf8ee22efc5e186e500f14b760cd818701a2028c96dc7c911ba1ef296cc093009202d296bc7750ee231e43728c74a5ab01a4969c04b00fd4b4601e928100ee08643d880170f36217c21852318a0648c295ac4ff0a0239923d4d2d1256e202c94087a91b0a219c95a52d18eea1dcc3b88dc91c2a1acc1f08c751a6210c40b592cf90d21eae06887ab0fa54a06401880b0f361ea43d8886725014b363e680d0a59749f415087750ee649fc6e58e251c5235cc280870f1a6631dc0b592c981a21f243e6879b0f461ec44319281a50201da963c0d108621f34962c8d310c54b0e141826aa583202c44e8866a57f018c0328e12a57b023c15087750ee61dc495e84fb0e1e35546998c77049a0b6c413879b0f92200c06892b702d6372295ec7731c2e399c95b850110161ea44338431086a0f842c28e6f2577143430e52b9839209ba95bc1cf04314ad61f08430a56738d4958c675255f0f8421b523181261dcc3b89230a55b093463b52ab8eea1ccc393835107b20eda954c77325054a9e8ed82b9254700cc137529f80c61dd43b8821723de072470e82b904dd38be3ba832306520edc1e58e2ea53749c46f2528d83761862941c5a50c3949063b9877109fe140490cce37234238d25e0c095243101e63b88bc100f22f128f4cabb158e1bb455f40798dda2f22005c00b24be48cc15e80250eea47a403c8e1d1b360a8404580ed24820ef419183491b6a251c8fb924f253649da927c061250547de3b984fb227238a24a3c113022a476c6e54079a3d20af43ba91f7253e009400591e924be0af403587750ee20ee41de8323069201e46cf894704e6365c9278da70e1e48e46b3824325132ddc1268b20a473041491c528780e64a16002814ca2bb01348ae527381f613ec94349478ee644e46d3870f140901e63b88275128e4a8c6dc806b00f208f408292391b61251e13a83bf011e01ac030927303424a949428243128e043408289dfa51213ec6c4494781da09d4153808f0ee24a34072801d0132251c35989dea51b04540d0806109ea4a0a942c06101da09d41df82a7011e4a1495380e509ea4a32953c77301b206f430c52858ee202644a386b31c8549ce939929b1b9d49ce035929b254a090c9398d6b1b8e04140269284a54b1dc4951cb09161e1b9458552a18f7e237c414529f804a002c8f482bd0eea367492083bd06460d246db8061054e023c3b991391c7203bc27d929b1b9a49e494ec11525054a6e0c5924ca533012c03e52978096463a93dc0990a060392920c2bd0eea47da8f4c2bd0eea4902005c2bd00d649ec0ea91e900154a0e94180d0a52b234c3ec4ca78ee232c465586ed194d4a4e07b83c7242d4a466f583c71c814a3e3ec928b91a61f32941c7cf0f4f46240a6400b857a250493d81d500a6024c0b2806b004a1dd41dc83bd01ca0efc1ec8323069213d4938920d04e249fc00582290ce24a0c942928b1c3a36dc1538061022a1a3c03e8e351aee05343ec87db0f461e9c3e6886501a203d40388e390862140c1f08e36a5170a8427a806b00fa01e4030928b01e6090c946c0d10f921e6c41382dd0e1e141c722528b80c213d42839289854249f46c4928781a21c3c3e882dd105f1ea441752859b9e3734121807d1ad54a0e93c807d00f206846e782431ad501e66dc82431ad1002e3ba87730ee2002c93b92792272143403c81a11b8236fc38786b318f605ac69b40798ee237646eb870f0d662dda005c323001637346db81150a2201e2940c009086101e671a80611c5e0754035807d1aee05343ea879b0f6221141b5830d041a19b4719804108aa01e2005d27f09ea002c07d80f3250235cc8ae8e28a50303cc03587730ee201f493e850322c636143598b5e80170a843b9877105b2485c413800b00c201943cd8db51b7a20548d082510d6636fa93fc08d011e372a93ec0fb01e6362293dc2bd012605943bb877505220ee41de833b128248341ec52799b9a06846db52779b9606846da520d8126064c906527591ba1f52939cdcf047a3732931c073243b0344909d2130f6147b615e806b23d3))) (q (ReplayFast.packedGroup 6 0x84e3b887048423084410982c1177f012c033877100fa03643824211977e084c160924924664c2c108801f23b649fc8fe8dfd00ae4cba49bc069244d0846919893723b649fc10982c124924c2c5df91fd1bfa084499752458ee21c02108c7790e3e1cc45048785140e1db418f8145042219b42c151fda3fa35ca6fec2c10ee2073c6fe9244a4a30c7c10349378066084c160924926162efc14e80630ee21dd41de83b9077e0dc4103932f126e485c6fec4f50e092efe10982c124921dd41de833d176f4c0c90f42138f4e084c98188ef8096019c8b4921f067a482403e47d785ea4c5a109c7a70ee61dc43ba8213176e2c245cb823902d64c0c6b542138f4e009414e821300c648cc3b9872f0e4e1dc43ba8dfd23ee1acc3eb921f012a476c4778033003e038c1de83b906e2081c9978bbea43f4c046d6819b1b5d1f5e01292330f4e37f48fb86b304261dcc39787270eea0cf45e083bd01c6487c0cd8d6d0c3a169411c87d6a43f084c3b9872f0e4e1dc46b58dd7047246843ebc69b0fad47de6f1819b033a372c5e08db49bfb1e9c0129233243e492406d80e311de4c0c93b48ef853a084c03187730e5e1c9c3b886b311de08e45dfc7d7161e19c434d86e523422f0a477c7730ee235a46c281a1097235ac01a91da8f4f0b1406346f38f4e018c3e7880901a21bcc10f481584a21e8e0689251102d1e6e46e8814818f00945e2930f00c60a84005872f0e4e031c07b851b11de1e8c04880d10f921e6c3de8bbf0d3647dc01d8049009a013c92f9233255a1f5c1188d971bfa130405252ada65a4bfc6cd51f78e4e146c9878bbf00ce1dcc398807d0106036424691e78b5218725dfc067177e11e40414bbf88f247d40338775010a035c90483b906ea1aba3d1c51b00ce00945e2806305421dd43b98771177e46843d18479010a020c06b80fd009a0ee46d29313077e022c9394bbf80ce002c01287790eee1dcc3b8872f0e4e1a6c4a38bbf23ce026425c84b500460f948d184f2a3cf39bc97d870f1575469602691a4977f019c3ba80d901c601f41de83b923ea0dd4353494780ce0424245808491df1dcc398872709ea13ec27f85010f46399c30e86190c5616a23d1c0670ee61dc48d08e6f021211cc042479f8a0213fc27d84f500ce4c3495a8da51cde11cc02491e68a37031c0128bc511de146c27f85012641146e0128bc5018e23bc07b80630542002c4a38d73011e034416987cb0f9a1e7c3d18817100e146c1508bbf059a47dc6c286b30ee22afa8fbc7730ee21cbc393849123424c8434d867525592efe0e7808f0ee61dc4397872704a21acc6c29321234219d434d8bbe8a37073c047806305421dd4138925f04a21acc6c29321246219d44ef851b043d251e3ba8771012e0ae4135826f04e2497c141803303924cbc8ed9245011a35aa477c2390ee223bc4a389ed0de2279a8b1c7730ee2389c8d08e24928f08e407b806305421dc406887c90f9a1e6c3d187b1100e01cc4f689e7000e1bb410c42d380c60a8406887cd0f46201c3e4879b104e1dd43b881cf256e47bc92286710646226c1db8b79077e1b9c16f40c7978a018c01282a100161dcc3b8872f0e4e4ca4063930b1ada08e41698ded23421a6c6f585010cea24ec5b88b750dde1b946f1889b24290b4e03182a1012213fc06887c90f9a1e6c3d18827100e0b4c6f186ef812e0ae43ba877104d609bc13881c924890b4e03182a10eea1dc435991ef256e2de419186e7076e0efc16f40c7a6524c3c15087750ee61dc492483cb01ae036c07182b9076e06fc1918185018e251c92f80b324e212d437791f701e649f46b991630d6632541698b5ea3ef49fc99146efa4fe375c6df8d85022a03cc98240c78ee6030c06384fb09fe14048fb93210dde1e6c3de9337227239ba99bc7730ee212d498684bb007a028a4a3c77507960edc19192490572038c06d806305421dcc3b889470922468425c9311006a476c93f80d10f9a1e8c4039331047235cc9909333839e19d410f533180c647bc10e86751c49251e3ba83cb076e0c8c92482b900c60a844a38d851c4e03cc11c808f01a24a2c8f7530991a6201a4a3c77507960edc19192490572038c9878063054202449999271128e1acc9849323a66208e46b48d6b022a4c12984c7730ee203cc93e916316be0b2c5db53058ee64c8a4a3cdb5128e4c1498453338122018c150933301a21f2c3e6879f0f46205c3ec8807266e36d44a39334a66f024403182a1039e47bc359823904a209d46b35335829a36d2999c0f301da359a989d3131c014cc693f806301a21f343d1880723de36d44a393091c4d4cbe11882391add4cb613c82751be94ca603393292657041494c532980ce018c1508775009601f406b80fd02120ee492f8d951bde0efc919808b24e609d46f153278fe64c9646987b4a4d301a493446ef80c60a843b887c91006034427f8501264208e495b86ef0de62de2990c7730ee236148d08d82978b2f14987c069254f0cf49344bc580164a9c97980250ee61dc46d9930f033a06846f08dc9249202548ed92712272038c15c803524be366470b8e07097209d43878e150d662f12953c7750ee20224046808f1b924a9c703530f801636cc9878061004a4c7415087750ee603443e487cd0f361e8c3f787d92642378492483cb01c60edc1919323a60e) (q (ReplayFast.packedGroup 6 0x1dcc39787270ee21dd412b8c75102e1a6c46f91a10f9636fc27f80d0a7271dcc3b884ff0a024e4a9c8d39101a14ed63598e20a7672384465c8cb0e354ec61cd8b16a75f073c1c08271049d4e563b98775272a0e641cf8c70982f1dcc3ba8c1719320e8c623517580ae45d29d6c05f046a00fc03953ab87020ea290ed21d00f54ea62c88e52a74f03c411c829d24794e963388708a74738b49b18e04a7430a9414d8e308d2f1a5c384539f855a38b29cec3c305bd4e6e3388228a7330eac1df82eca50f1a24384523d80be4a1c44e880b042e004c003923ca50f017c3dc87dd250d4e5e945821ca72b1dcc3ba8c310736301a9c9cded234237aa9c8c7cf271f22f44284ddf9bc64d8c6ef525381a2494c0d9538d9c620cb46db538b8eea4e2615983bca70f4a543f2481d913a20729c2c7710eea37dc70e925b812e496a9bed37d1bb94d8e0eb9362a707038c2a3538190c610ba9bfc0690b2a05629bec3811c59216e469885aa6f7075c149486990a621a29bcc0930ee21dd4140826aa6ef0ad438252dba5b603429bac7cb01a14dce926921ea6d738741c08e30a48f1dd49235365812e2efa6cfc185030e4ba46cf53638ee21dd404b827f04d94d3602f8de11b3203c40d6803d269a1fd28f6c1d523d94d7e0348156a69b01d445e87b6a6834c943e052a7822a0532946c381049d49163ba936ca3f701ac8fd5213811e093a8b2d2a701a132ae16482cd1955373e3bb87710eea0a5c14a8d4d855e09ba5dfc7710eea4d8a425c8e110951c7e02f80f1033a06b40a692950fe5059698180c7818e4d340b28dcd0e3e2efc6b582430472373c6e4833b1ba20f549b24bbf82ca37343b88067009601f406b8109177e37646ee870f157d1c7e38f8aab9ad62456033932a8e3f05946e680c7269a1de438f87730e4e1cc4121823f0472373c6e38dc926be0c7c02b81d506823744106866d122a2aac2c185a922ca1444946936495574d340b28dcd0486373c3b8876d1a9a2b0a521c689057e491248aca4302ca37349a6823f1b8e015c11c8dc903aa090c6e7831f041a19b46e98041018e4d7c6e883411b5a069414f805f0ee224543169212948705946e6934d047e371c02b82391b9207541218dcf063e083433680c726be37443bc871f0ee21cc46ed858322ca2a249b28a99037616b4555416582ca0e96033915482cb031c9a68d6b00be4dac1df83a507920ec48fc8dcf105a3714120823b01e2371c6e481d5069208a46d6921f0d1e1a246ea8ddd0a02031c19187730ee2245448b81651b960a9c06887c90f9a237446987ef0fb206cc0a8843f8c3e161430b43a5a6d6031c39987270ee20e941a7837526c10e969b583a505624d021d2d36b023e01a46e8805f018e4d343b987710eea2b0c5218915122e0e941d393410682373c1e982410216371c0ac80e500ae07542c284f5230210fc11483db1baa19c421b886311a61f3489c80d101ea37629a0c7711586031c3998727069a0dd49a0537182020a1c174536f90fa214c3e3536b8eea4dac9b6c2b307714dae6e893658ee21dd49b25369903a22743e2535f867647e49af52e98126040414392e8a6cf47e46e64a5795861e2c52b47ab8f5621f29b2cac314860e6c52b536383ba0adc1375361a6822b0a9afcdc9047237329adc2b1044d4d66122932d906e20464638810a4271dcc30c913909ea14446ec8dd501ea1164068921300e94c0692a81b0a54f22f43e740c79082031c3b88a3107462b0a8fdc2b123f535561188dfa90831dd43b88a42818f1dc43ba8a430ee228c49ac80c70ee2295a063d34d0ee61dd406388411ba223be04a920490831dd491f91f9077a0af4981932d1b99031e420934d0ee21dd46aa8bf907920ef415e82c11092085406391db0066007c106837b0d3a2ae2063cdcd047235ac47780c6a40b04840c14d5586ee4d6c6a6c771268121265e28e0890834d649a6871f0e662104190884917f20f2c981920507924a9c9808dc71b9a08c40638dc905821a241164bf9a6063742424c37d0ee20ddc52b484190824d343b8835b142d21069ad875105ee4d343b8878517f20e14424884d11ca23644188841061e0cc40f782151a9a1e1c6af4d4d8ee21e1c6aa869d1a992fe69ad87710f0e2fe29aec4710a854d6e3b88ac2a6b31dc43c58ac2a6af1f440685355a3f2497a953d2a7260636b26dccdb91782373a440c8e111014d4e17a8310a6a30bd41c2534d8ee2279a8aac1072531306e1df87710eea306c9a69154a69f1c3c63d52b980c61dc43ba91ef042e4ae46e54c1b8ee2306c1cc83a31959306e3b88c3b0736306a9a6c39f18154d2e0dd83d4a6934adc9a3c6710dfd4d1617a830ea687393c27f8e54a67f02543b88775267d4d063c28ac0a67f09b499ec03323b54cee0e4826ca6730f64906c0ff24194a963b882c10a121c1203cd329004a01e495242119b961acc6eb4079858a4ca40058025042220b43978727267208dc11e82431be635c4026892922ba020403c8e16a6730b14994800b004a08444168e0d046208e46fc8d79267224a60828928a6730134397872722ba0204722807988f21c3c34d8078a65b372411b8dcea6530b043b893238a2a1c1298bc7710d121c02989c11526354c1628480e4a5ff0a6c14e8e06a44f145430c421184220b145e2851504220b145e291fd8582) (ReplayFast.packedGroup 6 0x234c3ec83c51b63017c3b98e13255214446d986f98c3a04549fa43c5812e0ab402f80d10f9a234c3ec87c911ba209c1cb87730e661c9c3b88775078a037c071861d0b0a51c49548355271a08e46d8826d04e20b6416d8c1b0dc61b9437c4db18f9a234c40387c911ba1ec402f80370392075c10c82170ce20cb48e88db1089e50d29c6c05f271a05446db5471812e1f3446988070f92237441382ad00be1dc43ba8e350472505c138826d0066072410b8323065a055c6de5417855a1dcc16c82db07861c3c6f591391ccd0f1604b87790ee61ddc3b8877504d609bc138802903ae0a5c1e285110c3a186407294010b2203fc31c43c58f92237441382ad1c6a08e41e282d88e1b025c156808d0346017c06887cd11a6201c43187710eea109c8ff8e1525f638dc11c8219043a072400b8323065a09bc21b8dbf01be1c328ffc08d00be03443e688d310c61dcc1f08d971c121fe4071861d0c321614217845b08b2386670c862b1c2d1fe604b87c911ba1fe43d8805f0ee21dd4135826f04e2008401981c903ae37cc01f823f03e601dc186845b08aa38648ff8e109b2f0f8404b805f01a21f3446988630ee61dc43ba8675283e10dc2c2861d01c6141c1378e390392505a249c097011a017c06887710eea0abc9b1937904d609bc13880290392365ca3784931cc951be3bc87730a22187430c80e50b22043ca1dc10b0c71124e3e588df0f3a1f2446e87bd011a017c6ff8da3007e124a6cbc08d00be03443e588df0f3a1f2446e87bd1b2e00fca368e151b320f84a1d546d80be19d411a92229b2f1f2c46f879d0f9223743de808d00be38046cb83e1007a50eea1d80a0a8cb0ab404681a300be03443e688d310c61dcc7138e0728d63894954851128ca36d2a35c05f0ee60f8433a8437283e161471494698a0e1872a33d44d072e1dcc39987270ee21dd47168e73012e2efc70d9467256a13dc24b92a91cee0d546e19139183604541968df1181605a438f54679c5a025c5df8e1b072e4ee40d1808d00be1dcc06887c90f9a237446987b110c6480c71e8239258639b495485111b86519630e8115065a518e2c2931aa5871dcc1f092c308b6116473c8e772747141c3158618a587025c02f87730ee21dd421780770b0a00f401f861d1b56381407192c2a4071f3446988071c5a025c5df8e1b072e4ee402f87710eea4e8c1578235039609bc10b802900660c8c1969202a89b1dc428a944d28c30afc943544d8a2a068ca249457289a516c95494511c0e38746da945f84725176196923ca8b751647328e2509ee4fec733545989fa13e471393fb1cdd515e14f82a91c115136a2485150346023402f877101a21f344698863100e5134a298e25289e515615d93a4a8a71dcc28a861d0b0a068c04692a928a2381ca228db4a8a31dc415d86870e11513e02f87710eea384c7128e35012e0aec137823903920862a26c7730a2a18742c2861900be1dc49fb83e1086e10bc338845b08b21c2415d944b9c5218ac71553f79c4e4fec9fb54498a2a511e3b89376a88b0454196931aa8871dc43ba870f19021bb463d54418dce31eaa1fc69b287b19d463a5379855e4de2249c7d10142124ca1dc167003150de13a9436a8734a9c6e05437a7aa1f42a1ac03f00ed50cea1591f91bdd50c63ba8e0f077247e41df81ad1bc150be19183bca85702643b98771285550b61f2810109e550ae281810f2817502c25c4af78ee21b9437392d702d22bda72ac0251ca950a602f8e1b1cda38f473182390082115403b47d1807a0292386c58502b91be606887d1113a22fc38686f8a82703c407994131bd9509e06c82eca84b39cc39787270eea1a6c97d8c78a847143c10954158ee25052a0fc4f700be0f84a0f542180be507e22c8430a83b19c4380541b81e603a46ce541990ee14a2a0bc239244550569a39222a82747e471b54018ee21dd404b826f00525002a08cda50526503e13a8b8ea8031ddc3b88775012e09ac13780e503ae5002a06c58502b14e6e02f81c9002e073c218939b1c29502e01580e4a8131424109540784e601e2a02c50f0e09500e1608704a803040c14b53ff8eea025c3b882bb04de00dc3b9850f09714fde02f87710eea389c7378097177e0aec07a93f6a7fb0a6438253fb8a121dc49fcc2bb0e094fde13784591c2a075c1548e0101a208d401f87cd264a01da9fac585029d4fce31b8546a7e336ac9188e76a7df370c72a811527db0e040ba53eb9cda37ac95a84fb030e4c329f4cdbb1b7e4f9e9e384a0a7cb37c472a920f070209c40ba8013049d4f8e3e980d0a7930e043b8877527914f866e184ff1b7d4f7e9b28e250d2e4f6a9eed3dd054a0a9c72686971ca94f769b28e211c4a1a5c9cf53dba2c613fc71653d7a73e4f5a905c7730ee2482a9ecc6e518dd4f5e71082a71ca94f5625d84b4a7a7017c0a753d1845a0b9419183bf07514f3e0108228a79b05941088ddc89431acc250539f854a4e7a9e5d32510f52b760c38adca7931acc3c08c7c8d2f1dc434b53c7854a0e0400a801702ea126412b52c980be4b2295ad2b51cda13f473953c58f9203425c7c3c307022e3a9e1d3a1053e38829e0c0d1242a1f2446e8827273a38841398dfaa77f49fc6e581cf24454ef63438e34a777468472653b9a7720aac1568e0ea773386c1548e54a447488c10c53b79b86)))) (q (q (ReplayFast.packedGroup 6 0x1dcc28691a10922057c3bc872f0e4e1dd4905869b09f64c34733809b22724fac0cc8ae315ee2b92420c1670df214341e283810ee2140427c884128c21e6604c87730ee2143425c83e507b600d40158619096a0e0412583970eee1dd4a238799246244e4315853705260f5456e8e6118b22e441678c409cc3116c22a8e6095bb1de40af81990eea38cc6ce8de508aa2b723ccc2a5011a017c70b8e391cba073c11c804108aa01dc3d888dd0f32200c00c91ef022a0c8c0ab8dc0908302643b987710a1a12e41f28619096a057c3bc87751cc645249f88e7708aa44e429b8df103322b720b3c7730df2143430c861f0c3a161404c877109720f941ed84b5097646841e282a50346023402f80d10f921f3446e88d30f7a21dc43187d91082396402081671b6248f471a9337261a09d4052533788be149a91ec0990ee61dc425c83e5005612d43bb82b128560394080915e82cf1be404c87730ee2143425c83e52342186425a84bb07b618742c283c5054a02340d1805f01a21f2446e88770f9a234c43188411cb201043e588df0f3a1ef430f81cf288a00646de81670b2a4cdc73584630a4d210602f843f085e116c22a8e610c56397237cc3c50702068c046805f0ee61be427a861d0c32161430f93cf1082399403692a91b7e04540a787d50fb61f6446e88bd11a61fbc40d87e502de48f434b8e7309f639bc89c8ded0366061c1e18da51c6e024c158946e8d2f0afc34b523d9b7e13d415283970e661c9c3ba8e1506aa073c1968257182248f437882391ce6511c71b4841878a1be41c084971081520e1cb87730ee21dd47338e35227237ac1ea94818786312a9e7c77309ea186430f81a300be109c27e84f9256a39c47379139281237b415a82bf1c6e385411c83c3254301ec99381b28df30f1415281a3011a017c3b980d10f9a234c3ec92a1279e4f2473292a90a221be46df53cfa5420f14152808d0346017c06887cd11a61f649cd947d279e51fe3b89460a8fb1dcc9cd861d0b0a017ca38947b822a053aa3cc2b104254f3e3b9939b0c3a16141e282a5011a068c02f80d10f9a234c3ec83810ee236c40e7944528e24f3ca3bd4730dfd51d69788dc0a8e7017c338922304724ef29e7c2b5279d51c673692a91b8551160d1808d28894f3e9cd83970e661c9c3ba82131cda01b4954946f06aa370c1968952a737144428a8e6ca5430f14152808d0346017c06887cd11a6218c3e588df102e1f2446e887707021dcc3ba92a127924e6c30e86190b0a187c738842f086a005c1ee82571cb61e043718c5b0a5a11f47374e7188b61164738862b1cdd4e6e1e282a5011a068c02f80d10f96237c40b92a127924f3c03587cd11a6218c1c0877501c6141c73784592736093c13894671c6e1c3c3c08c80a8cf036407182e8a847187c29653cfa5421b8421383c507021cbc39387750d364f249bbd2fb18ef4b5c63b52a18ee24ddc9508e730a2a5182950c3c5054a02340d1805f01a21f3446988630f96237c40b87e30ee64f1c9e780e3057e187430c8585085e116c22c92a0a6ef4ddc1e282a5011a068c02f80d10f9a234c4038771284639cc70a8e370a2a512e11c9348a8470f14152808d0346017c06887cd11a6218c3e588df102e1f8c3e488dd10ee0e0412583970ee61dc49e394231c22505c30e82c30b0a4d1c21b53778ee24ddc15893cf264639ca9e7c06b078a0a9404681a300be03443e688d310c61f2c46f88170fc61f2446e887707021dcc3b88775278e505c22c941f087e10bc33884bb092a12fc2c293cf12ca094c30e827101b2145405c8daaa6ef1dc4a258e730a2a4ddaa25c3c5054a02340d1805f01a21f3446988630f96237c40b87e30f92237443b83810ee64f1ca118e11282e187430c82b50b0a39dc217862b286b116c73c542380be1dcc22c843f085e12542c282570c3a073c28a8e1aa82f017c3b987711c22187430c8585085e10dc22d86710e124a8673b862b1cf1384628385151ced10fe02f877308b210bc21f8526878b068c04687730ee21dd41e284910132468428684b5097212ec01b83e51c222b9c5df93ff04de09b415782712846482c7098e351cb213ec11c8041261a4a84a0b54238ee21dcc8d0850109f2398c9f8942900824e669a080a495cf02643b987710a1a12e41f28619096a12441cb815f0ef2458c711850109f211547168e292462508c89c85371b36066415a8de307aa061c70e83c315cd38463b9850d0c3a161404c877109720f941ed802b006e46841cb805f0eea4e645df93ff04de4ee415780d10f921f3446e88d30f62218ca148e1128e2384a708c05f085e10dc22a86751c214e663b9850d01321dc425c83db0922017c8b1939910c6234c3e680d10532508c9cf43c583461dcca269467078a140495a84fb09fe4f6c03692a91cde025c5df93e122724c741968ded274e38dc9fac2af28dd0f16a3382ad0346023402f877301a21f243e687cf11ba234c45e887710c61f6442883c526ca389c3868e252552144437c8db48e1b4d9402f877307c24e64283870d1c52387438784590a5a10fc217539980be1dcc30e86190b0a10bc22d845928951c3615883e126ca01ac156805f0ee603642838e2908b2507c21786710b0a185c30f822d0a5a0c8c3739398878b519c15681a328ca124c38681a3055a023402f80d10f9a) (q (ReplayFast.packedGroup 6 0x109c3b9861d0b0a186402f8b7307b60f8496592fb1ce210d2965c7730ee24af604c84b8a53b1dd414c82a705564ee41dc8e071c2e0f2404b810f1c3320b40724b738a021dcc30e85850c32017c217843708b619d470c47bf82ce05b4a238e550a021dcc30c861f0c3a1614046805f08b22dcc25787bf0cea4a7470782a723f203440cd8de08f7f017c0b687730c3a161430c861f02ce109ca238e5508b22dcc25785010e4e1cbc34d808d086a358442f816b02d2237406887ef0f7d4a7621387730ee21dd497d8675013212e470380371a99358628092d718fb10d48a3852c895f140421387730ee21f243e688dd11a621dc4318527085e10d425d83db095e4bea5b9c45902ce109c0b694471caa1404393872f0d361dcc30c861f0c3a1614046805f07c210bc42f886311ba234c3f788770f9a14b42938495092605ac0b480d10f7f0a64155943089271dc43ba8c7d0dce31da0b6c1670e5e1c9c3b885110a2a39540b68e4d15ee124c71a800b0e1e384c34d82390f532dcc5bb86ed16f9124e071877502ce14440b68e4d077a0c8c28a8e5509ea023402f91f91bd6066c2499365069238943df8dbc892714440b681671c9a47e46f5819b0eea038c1dc83c91c820ef419185151caa143427a808d00be384c155823b09260344945933082db059c28a8e550a22141c39787270ee205b472887a91c72002c70b869b0cea08e45b8cb7116e61b945ba47a981c61dd40b3850702da39441de83230a2a395427a808d00be47e46f7819b0f524d941a48e291b821efe153929c8f5305b428381671ca247e46f7819b0eea038c1dc83c91c8a145472a850d09ea023402f8e17055619d411d84932446073c714416d82ce145472a850d09ea023402f87710eea11643df82a702da1ea40058e4f1c621acc3878c7b1ac205ac06887c911ba21dc8ffc7890a591ea628a850702da059c72a87bf054e1164286851109ea02340af805f0e5e1c9c3b887750d361c2c359825301a205ac63b944118f91c2e02f8e371c2a4bec11c92bc84a71f3446988630f92237443b845900be1dcc1f0941f085e19d42c28e090c2e1c3ca11416d82ce145472a87bf054e143427a80e3011a057c02f87750f5205b472783bd23f20d24191921f253a36fa0b6c16d02ce145472a87bf054e0364071808d0ee21dd43598c7d259619c4a0f886105d2237c138881704a505b63d4850d01c6059c3ba816902da1c2c72783bd077247e41918349077e37b438f8dbe8e1713d404681670a2a39543df82a700be05ac06887cd11a6218c3e488dd10ee11643b983e1085e161430b861f0e1614b23d4c1670a2a39543df82a708b2143428884f501c602340af805f00de1cbc39387750d3647fc9bb8e1525f6393c3d483b904760f2472153778a2a1c9c288872f0d36059c72a87710eea1acc63e92cba88231d28ffc1670a2a39543df82a70a1a13d4071808d00be1dd40b5816901a21f243e688dd11a61fbc43188072862073c33a941f043e50bc72747bf8a2a059c3df91ff26ca002c71051ff8a2a141c3df845902ce3954286851109ea038c06e815f0e5e1c9c3b887750d3631541358271229205ac63b91f78cea510c7044c778eea31da8a4cc5d011a017c8ff8e371c2a08e4387921498bb0a841558e0898ab017c0378e1d1c0e08e433a92ca8f7f143427a80d901c603740b3805f0eea1efc9b28e271c420f841de83b923f20c8c1a483bf1bc647dc6da81150e3e05340c281870faa1f6c6cd805111ba22f405b887710ca12ec21f47bf82ce145472a850d0a22141c27a808d00be1cbc393869b18aa317c62e87bf26f2388470391f9055651ac8fb92ce8f7f059c6d087bf23f2066c6ca4c5d8ef21ddc04d84bf09de317262fc77526ed31763b8877518be31943768c5c98ab059c28a8e5509ea036407180e101ba023402f816b02d2315437c87bf26f2388470391f90556495c6f147bf82ce145472a850d09ea366c3df8d9898ab059c28a8e550a1a13d47138e150f7f0aac24946f9807a0f8425f80a30f821efc46988df10c621e421f41678ee61ccc39387710eea0e5c0b380e701e203cc07480f510821c441c08ae301261be457b8ae5261a315489c8ded1bd63784954944706aa36bc6f88c59865a1acc6054c5595ee0e5c39987270ee21dd473792f128ea385c1aa832d288e302c3598e7695ef141c2888e668df3059c07880e901ea2b8c04980f310821c441c080e700de1dcc39787270ee21dd421386f90c322b94a238add27e21a6c91884b51bde385c26b862d0cea39842478c5495cb01ac15880e48df3143437c4ae38ee6369c89c8d9495bb109c3b9872f0e4e1dc43ba94470d362b4c89c8ded1be23784359943c95a739bc73b86b3078921063b98de5227238e2388c7730e2244e46f193791b291c466d393791c511be60b380f501d203cc2838e111cde38e46d39379279238a21e2c4270e5e1c9c3b88775287e385a0b3c7730eee1dc43ba83c504960e0437c84912342143430c816710821c4491e8e350f6a4c34a3f9483013609d490586f105262e6a3dac77109f65184905471181321dcc3b8850d09720f948d08e590c32187c25a84bb0496057c3bc87770eea384c56e94471c6a1c449868e67013609d489c82931bd606640c38ad28e2308e4020805f08be01dc3da88d310f61c442974add8ee2) (ReplayFast.packedGroup 6 0x12ec25e84bf02e6398c6d5818500aa02da58fce2526f209ac6d1827101492b8e15480d901ba023425d84bd097e39646d1937900aa38949d780b891d7068c046805f00124f1c03b8e25046a4d8c6ff44af894212fc70393791b310b4e213842f086a0f6c1f092cb25f639ca0b6c05f163d059e0d18163011a00541f0817507024fda0b1c77502ce058c07380f101e603a407a8c7d10822b8c15991f90772024c6f783c90a0e38620b1c77102da0b4c2578163057a4a1c0054163895e0b4c9b2816302da059c3b987711c9a38c48d0869727864d0c8fb44af85a612bc0b1877302da186430e816702be1de43ba83c51c5e043c572809311f606640b488ea9c5f1de473385910c710b4e25781630ee605b430c861f0c3a16140af87710eea38bc37093bd27fa3174a1191390c564a448d092a9243e4aac42482d3272649049f08115274e4f4c19187d5076e23741df851b8fde06ca169c6e1011a017c06887c90f9a237446987b10fde1f6428d82b9286208e416980731b6a00140a754319b6e50be08a93d28a3701bc3ba83b9077e146c0d98840a5231c9c3988e131c6a16a411c930f25220f644eb5423811a1dcc3b88e171c72399ca3a82392342068473784ff05a61bbc71453fda77a12bc0b1877302da18740b3815f0ef21ccc3938775078a4b5c159810f07720ef41e4882d06a203942d280931bd6368c0cc818711d54ef671786e102c6059c3b987711c9a4ef48d093429c5f05b40b38e5523fa38ba9f8d2a51ca938be0b3816d0ee6187430c84af288e058c30f8585011a1dc47078e4d1c6231f48d092a928a24bfc0cd8e4f1b7638848fb8497022a073c9e987d50fb6237445e87ef103606bc0b48256895f05b40b384af28fe395427d8e2f001638c415091f69c5f059c0b687730c3a18640b184af28fe395427d93650a2e161404687790eea0ac471783bd23f20c8c1a4929d262718e42c88e251b7a0a9c9894e2f82ce05b40b184af28fe395427d93dd23ed12be28b81630ee605b430c861f0c3a16140b387790eea12bc72a84fb277a4b5c62e87a92552164431c92fd057238bc38793f1034205ac6d9823916414fc638784fb011a017c06887c90f9a237446988770fb214b46d8846304720b4c7154e2f811a057c70492791b6e0454717931a8f531cbc39387711c2638d434d82390e1e1ea29ded3b923ed4b5e3b986190c3a1de439987270eea0acc8fc83b9077a18e41e4921d8b2a0d428fbc1630ee605b430e858502ce023402f8d619c9a4aa46dd811503422b56068928f029d12be0b1816d0ee2511c25782990e121a1c9de829d1c2512be0b3816d288e058c3b9877123fa393425791a109ee393a257c1630ee605b430e8167011a017c7078e4d1c6208e495485911b76394c0d084632439058e3b9816d0c3a161430c8167011a017c0b184af15aa51fc72a800b0a0238c48fb8c7d0542116c0cd80d10f921f3446e88d30f62218c58fc075001210ba56ac4af02c6109c0b68167011a017c3b9872f0e4e1dd456a8e550d3614045b98c5d10c6234c3e680d1033605ac4208d612272378433a8239163d358639384270e5e1a6c70b867518ed31f63b98c7c95ab12bc3b9816d0c32059c3b892d702da058c25793771ac213f43b9861902ce057c3bc87770ee2084c06d82c1057639447188e4f1c4248c489c84b51b420a4c0cc8de90a6e061c13a8ad4a6ef1dc49fe4d61895e1dcc0b6861902ce1dc46b092d788b6500c8fbce510c56394a6b0c4af02c61dcc0b6861d0b0a023402f8d6101a21f243e688dd11a61ec4431842f07b600241f092cb00ee38dc11c8e149ac3059c3b9819b04260b0463ece51227237a2257c1630ee605b430c861f0c3a16140b3808d00be13e422c84af26ca51fc72a800b1c4238c4153870f0a5a21ec43e88d310a6218c3e9843501a205aca2144af88b213e40b1877302da186430f861d0b0a059c046805f15c2395462e8c7d02d6034412984ae98fb1c9c213872f0d3647dc6b04ae188b213e402f821305320b0415d8e211c1e38c40e782390dd610bc1ed83e12596393a375c77110ce227440593470431058e213877302da186430e8167011a017c39387750e62058c91e82b10dd60f14a3c8e55256a315c153929d01a231f47278ae11cdd31f63598c7ca53b057c3ba819b243e37a472ec349077931f61f082b100d6161402f87790f961f3446f88d310de218c24e842f086e12ec22784550ce208a4010802f006e2b9408786391cba171420e4c57a6ca1dcc30c861d0e4e1dd43988e291c422b8631583bd069216a2375c16305621dcc0b68619247a4d9430e858502ce02343ba84f9042639543758e4f1c4e47e41de82a71bda0c8c1a4819b262636fa375c16700be05b43b9861d0b0a186430f8163056211641098e5509f2145c04687790ee21dd41f0842f10be218c46e88d310ee1f342968527097e125437580d102d6259462b8ae50b9650ea375d3650ee20a9c3758d9b136a040457247bf8ce231f20b1c16d02ce023402f94471caa14043df929d16e6218c46987cd01a2066c0b183c51bda37a456ec2b328650f163b9913923f239420b1c16702da511c72a8501011a1efc94e805f16e6218c46987cd01a2058c0b5819b10be23743de815f0ef21dcc3b8877509222b74388809b007a028c24a83c515c244e40cc4b738a02))) (q (ReplayFast.packedGroup 6 0x4f5c0b1808d00be03443e588df10de37fc72a850d1c9e0f848fb4dff843a4d946f393d7011a017c06887cf117a21443e688d310c61f2c46f88170fc60364158806b02c637e41c08175002a004ca10824f0ce209c49e84df98a1a1c363e788bd10a21f3446988630f92237443b936524061c347134de7843a377e158931685a71f3446988630f96237c3f1941f2842059c727421d8e661c9c3ba82d305660ee41de83c906a2087427a8995288e2b2e15980250a024bc4a1592a92569265627a8aca843b0b4c3ba82b307720f2441681630ee61dc410e8ddf132a385c087942b288e039470a8025012e265c3598e06932b377c10e82d30eea0acc1dc83c9105a1c9c39983bd06a247e40b187730e5e37fc0128de7033637bc30e85a5021e37ac34d80e50cea26526f3c2d302c608746ef8dff004a1dd415983b9079220b404687730ee237e46f38e411c8a46840878e4301ca025c4cb86b31c3d37fe15982129bf3377c10e82d30eea0acc1dc83c9105a058c04687730e5e1c9c2139447004a1a6c6f386751c8a265408780e49bbf08741698acb8a2e4b5a10ec2d323f20874565819b0a0e37ba565c21d05a61454012877505660ee41e4808d1596377c6f38e170a0a384a6f3c2b30eea0ef4191805f055603446cfc7c90f9a237446987b1100e367a6efce410a0a39126cfc05f1bbd2b2e10e82d30a2a00943ba82b307720f248fc816302be1de43b98de71c2e3784706942b1c2a0f846cf82a71c0e4d8c9bc8df31b32066412081871595379e39385150e5e109c34d82d3004a058c3b987711ac1087606e82d30eea0acc1dc83c9105a47e410e8de7033651bc6f54de7843a0b4c28a802501ba1c9c399877505660ee41e483bd06a2379c9548e129bcf1dd415983b9079220b41de8323011a017c15580d10f921f3446e88d30f62201ca378e411bbf08ec0398007042d314e1598775077a0c8c1dc83c923f2017c6f3823b042e47bc0e58dde843b0b4c28a802505661dd41de832307720f248fc805f08b2314c065819b1bc2379c33a823b25020872629c51508b20b4c012877505660ee41df91f918a637842868e1507c2367c1538e0726f236640c3934c9b3f0b4c8fc8de10eea0acc1dc83c90a2a009406c80dd105a058c046805f01a2495c3e5818711be366443793790942381a629c2d305661dd41de832307720f241df91f9011a017c155867501a2146c3e4823b046a23746f38df90fde367c0d6451ba72e034221fc2a323dd0b4e0b187730ee20b4c21f84f5288e4d0c28d93ba887f10fc1698e5102c6023402f877318fa141c0cd94470c3a4ee428d858501a239343e692a911a636ec3ec942e985f1dcc3b88097276a265a28dce551c1e1dcc39787270ee2109c9de42d3887e058c3b987330e4e1dc40d182d309ea1864a23861f18a6368c8d092a906aa4f849ca851b263a0cb461886f1185d146e3b98e7728fa44e43ea8df111ba146a6d1c77309ea18640b1815f0ef21dc495a8e67013212d49189135227218ac29b81991cb24fac735846115dd314e3b984f50c32058c0af87710eea109c28092b51cee026425a942b226a18ac29b82af1cc24df462942d3834610fc046805f2846511c9dc80d10f9a234c43187d905a62dcc6d8843f2846068c046805f02c6511c9dc80d10f9a234c43187d905a62dcc3e488dd0fde1ec43b986190c3e18742c287330e4e5114a3a91391b464aa41aa8daf272a06ca6d1cdeb035e4eb40c281871bfe4ba46d142d38ee618742c2861900be39dca3e862b286a0b4aa11c1630ee61cbc39387710a0e144428a8e1115ee385c9dec69b1ac319d46988d350dca34ca475c771283910fe475843f1c1e058c046805f0ee64ef430e8619288e161430f93b91caa35843b9872f0e4e1dc42138459095e19d434d885f1a6a34c446e93fd8dca21dc29653bd82c6023428885150a1a393472a8e4f0cea0f84a0f91f7275f2184964c8df10dd10fe21f88eb89ea13e427d84f7288e482a21fc1a30a2e058c046805f0ef21dcc3b8843f0c3a18642c29447277203443e587cd11be234c3f1881710de218c3ec84af11d651f46d8806d23424aa42c8944527d218e4a32810b163f025c15780e491d71dcc30e8585288e02340d1805f01a21f344698863095e1f2c46f886f102e1f8c3e488dd10ee1ec430c861f0ee2384c73694451b7a165473584630a4e12ec4758e6515c7026425a48eb82c6023447584bf0942368c9bc8e24895f017c22c82d2887f068c0b1808d00be144428a850d277203443e487cb0f9a237446f88d310ee21bc4318ae31c26385470d83e1095e10fa571c08d0346017c06887cb11be21bc40b87c911ba1ef4286851101c603740b187710eea4b2422c939b1cca2b8c24f849b0d66002458f52c9811a068c02f80d10f96237c43788170fc61f2446e87b10e4e145439785110d36143407081632592399457188eb09354b2604681a300be03443e688d310c61f2c46f87e302c61dcc3ba92c9070205d46358113002a045433a842f281a370a964c08d0346017c06887cd11a6218c90194650cea4d8c964941f046a3802955c05f01a21f2446e87b100ee001c9115291821607028fbc4a10936388425f93791b4138be3e588df102e1f8c0d1808d2416480c9e387cb11be21bc3f181a309ea036406e8163011a482c901849b0702) (q (ReplayFast.packedGroup 6 0x1ec43f1881705a62f141c08e0f047201ea169c08d00be05849d080d10f9a234c43187cb11be1f8c12581630ee61dd49b5896102ea044c00a8115085e50346db421d82c208741699457053a383a169c21d04a61164046805f0ee2034437c93ff05764e9416946f9811a1dc47038239268e4aaa10ec1611c6238749ff82bb0439094e0b081630ee61dc412993650a2a002c38586f903463954710850d0e1e315e72786b31a6d1be60b1816104a64d9428a800b0e164f5c22c808d00be1dcc06887c90f961f3446e88df11a61ec443b87e3102e218c37c8bc50702395438791ff1a792f160b1808d00be1dcc3ba817518de00140098077059a093a385c7730ee21dd49b58e3d18da4f6463846f98ee61dc470e8e2d0e1e34f469b86ed283e1434713425388b2109c28b816102c6057c3b9872f0e4e1dc428a869b18aa094c0d18e5515ea1c3c7188e090df219d42868d310d661c2a57ac7730ee234f469b86ed1a651be6071805f1c124e1437c8675046a4a02129c1610a2a31540718163011a017c3b9877501a22bd43e688d3100e094c1de922f06464ccc7048bc50e1e38341218b6084a7058428a8c5515ea092c046805f01a2109c393872f0d3611640b18c5d18ae383c70d850d0702094c62f4c5d884e1c9c397869b0ee61dd4704936b1c7a19d46354c57811a017c06887cb11be1f8c3e488dd0f62058c0af8239255601dc33a80051caa4df40ba4c55a77231749174af58eee05843b880e301ba1dd40af851708b2145462a826b04de075c14b8271006e023402f80d10f921f3446e88d30f6221dc4318af518ae452470d8e7304724b0a62bc459084e1dcc3b884b70976135c294870f2851315621387270e5e1a6c62a8e2c95eb38249c28e3d039651b24cec0e301ba1dc43ba826f04d607241389196932f4bfc1518e088df3038c3ba83bd064603747049385046a4a7a1e2c381163908760b0808d00be1dc4a2b80d1283a0b4a0b0c1630ee61dc410e806b0562058427a83c5125e4f7c1098af51caa13fc37c810f01ca2674378899695eb058c3b987750702368c4b1946e925f0f1427a82b1084e13f437c942b288e4ad237cc7731cde48f430c43c589ea1dcc27c84fb09ee482c30c8697247a39920b0c21d0562058437c81a3078a4a7237cc161043a0ac49b2806b02c602340af805f0ef21dcc3b887750df237d48fc83b9077a0efc191834915ea084c0128c57054e03443e688d30fb237e4087942b01ca024c4cb81990d6624bc6f681871b49315e7148de31b6a043c08a80e50e3e024c0c38d9a95eb023402f8af518ae0a9c06887cd11a61f646fc85051c8137e602f94389beb1be40b0821d056201ac0b1808d00be2bdc10993dd01a21f3446987d91cb2394472a810f285639ac0724de79ca214147264c578e1a39dc2828e6c95eb38a42828e248e1b14242898e668df3058410e82b1011a1dcc3ba84270df20e5c1de83230e1a084c0128af5022a187462b8585054e4c6a386c6f9043a05849b28163011a017c28a80250a0e14347148e6f054e1c3257ac6f9043a0ac43ba83bd069205849b28163011a017c6e08db528560a9c6df870d81a238bc96487ca8df3058410e82b126ca058c046805f0ee62bd410993d701a21f2c3e688df11a621bc43186f91c86186491e870d1ce20f84717941695eb058410e9365011a017c28a93d701a22bd42838e5095eb1f2c46f886f02c2145410e8163011a37e4283850d1c2238bc73746f99c42394472a942b1c5e393a0b0c21d056201ac0b1808d0ee61dd457a8de70346068494e91f9021636ec072861d0b4a024c04c89631c9a368472781610df1379e57a8517043a0ac49b2808d0ef21dcc3ba8df523f20ef419183491bce51fc012861d0c3216149894de79bea08741588775077a0d2457a8163011a017c3b987270ee21cc421384591bce51e401282a70c3a186406885a90c3e1f242e588dd199a4ff46674df595ea0874158806b02c6023402f87730ee237d49ee80d10f9a234c3ec947f1cb2395472691a128de39ae6178e4e9cb30ac49b2806b02c61dcc3b887750c3a1864a3e923d1c8a0e0463689630d6651bc7324e458b0a017c71285a528f636d26facaf5043a4d940b1808d00be1dcc22c8df527ae03443e588df10de390c7108e551c5e186491e8e4e9c871f3446988630f96237c3f1821d02c6023402f87730c3a18642c2923d085e1c3400a93ec9beb51e410e4af5843a0ac49b2808d00be1dd457a839723f20ef494e8323069237d428a80251bfe0a9c06887cd11a61f642888e41a54e36f26facaf5043a0ac43ba83bd06920c8c1dc83bf072e47e494e8163011a017c3b984590a2a00942868de7054e03443e487cb0f9a237446f88d30fde21bc43187d91bea161430b861f1c5e06cc6f64e2f87c212826fac42f002a0f840a98dbe9bcf08741588775077a0d2419183b9077e0e5c8fc929d24de4d9402f8de31c3e36d408a92a70e3e1f540c2818711ba366c3d892e900f609046fa4af595ea379c0d18e2e9bcf2bd46f38e2f8a2239326f3c21d26ca379c9eb808d00be034457a81630ee61dc43ba8e2f1bfe0e046368c710d661bb4635868f0a1a39926ffc5111c492bd66f3821d05624d940b1808d0ee61dc43ba8dff03464a747108e550a1a393c3598c6d02c21be457a81931b4137fe10e93651bce) (ReplayFast.packedGroup 6 0x4e840b3870d0ee2047470b46978236094c0b3870d0d2e393437cd4511c411a5e3d4811b04a6059c38682d302c2023402f829f01a21f3446988070d2e458c70386f9089e023402f80d10f96237c437811b0e1a05840b187710e0a1bfc06b94730f7f150c00b923684a7068c0cd8c7c82cf059c129816127420b4c0b1808d00be1dcc3ba80d10f96237c3f188170f7e383c1c0896302ea05cc0098185049e09c413a8273109336649758df28f7f1f3446988070a12017c3b8944a84a70b4c08d81630ee61dd470b82531ca1059e1698163011a017c3b987710f5214249fd93771c42068c06886f90f96113c22a88df1c461f8c437913502ce1c149fb80d70f6b126c25d85428f530b4c08d87710eea385c7148e510552025c15d826f04d6068c1e2c1c904e22662169c11b02c2058c3b987711c720b4c1e28e3d0d6a38d410e85050e9a38743598aa08e9b0ae4a0046b58016382471e87730e5e1c9c3bb87710eea109c33a869b1a6231ac5ae82350d6a092c359824d1c6e2ed491882928d6b387415c9384878b0b4c08d8161254a38e2169c11b02c238e40b1808d00be38c40d183c51c7a0ab406887cb0f9a237c46987e3102e21bc3ec82d31c6a087435a936527ce387235ac5051c62068c35a8e0885a7058471881a3011a017c1e28e3d055a03443e688d310c6046c71c87730e9a4d9470e82d308b64e8c71d474d9c7a38e42838b72878b058408d8e390ee21424a30811b02c238e42848e310346023402f94571c1203443e587cd11be234c3f187d9078a1ad471a43c582c238c40d1811b1c72058c04693fb1c3a4dac169817502e6116c22a8113030a38ec71980590afe050208dc16102c61dcc39987270ee21dd408d84f509f213ec27b920b0f6a47f410e83c523424aa47278e150e9a51321e2c4fb09f213dc90581630ee61dd47098e4d1cca08e49ff83c515cd1d361aa8dbf07020cb4603425384720f1210ec7730ee2486208dc16102c61dcc08d8253001648bc10e870f16c21c2e12182391092383210ec21d02c2046c129800b245e1ea462a808d02be017c704870b01a24aa493c470b80be1dc43ba87cb0f9a237c469886f100e1c2c70e8097057209bc1de938503920c8c11a82168e171dc43b991a11c6e058c04686b30942127c69b83df0a4238cc2358ccc84a7046c10e8163011a017c3b987750e162f14129936527ae315c0d180d10f9a234c3ec874d0e1e31bc1c08e450c391d3608d825326ca4f5c046805f02c608743858c57034603443e588df10de205c3f187c911ba1ec40af87730eea1efa129cbc50e16046c10e81630ee61d3462e81a30342094a62ec11b27721c2c10e8163011a017c3b8877518ba39547078c570e1e2b8411c80970ce2485491182712675317608d93b9011a017c06887cd11a61f643e488dd104e1c2c10e81630ee61dd462e870f1a7a31bc1cd82df047236c262ecc5d012e046c9dc808d00be03443e488dd0f62058c10e870b0e9a01b45e2920b1c3608e462f8077089e118c22f8e791cc60f8c2228df58b0a1664a228dc298bf023402f80d10f96237c43787e302c600ec0048005000e00f424d8171133236ac25d818504e202f262ec11b2772023402f80d10f9a234c3ec87cb11be21bc40b87e30ee21dcc0b1821d0e161d348d08bc50c3a36c4a3e94650b4a1614a2293e8978b1c2c08d821d02c62f149b28c5d18af1dcc3b88e551c9a388438791a118ad31769b2811b043a058c28887730eea39b4712870f070231ba5e2c70b023608740b185110e992666046805f01a21f34469880702c608e490b821706464e523dfd20b1c5a4df49e38bc518de148424d474d8e5e1c9c736869b15c11c2e0b0811b043a058c046805f1c6238d471e870b03460ab404b8bbf01a238243e688d30fb2144435ac7730c3a16942c2938c82374ca4521821d0ee6145408d81a303423934129d2831b75046e10e82530a2a05840468771023639347079451053a388408ec1cf28ed046e10e82530dc205840b1808d00be1dcc3b88775053e03443e588df0fc61ad41c08c6d18e205d4009811d02361efc63586410e9a238633c88cba76622ba3dfc68728e6384a35ac161011a017c10e8253053e03443e688d3100e145434b8e250df201b4343844f08be111c1f18e228d2f1dc415d94510e1219c4a2742538dc205840b1808d00be1dcc3b887751c6238d40d191a10a26514471b86971c3a4dac7049457039e31b4638947301a21ad463587cb0e9a237c33c87e3115e05d4470811d0236232a10ec16102c61dcc39787270ee2109c10e8253001648bc34d8ae115ea382433a84afa5be34c2129c161043a094c22c816300be1dcc25793650e1626640d18e550c3a18643878ae10b0a187c3df4999843a12bc9b293d702c60584385825308b2023402f87730ee203443e487cb11ba237c43b886f18ba3954710870f1c5e266429493d51c9d317610e84af26ca4f5c046805f01a21f2c46f88170fc61f2446e88770f62058c0b0870b04a6116462e8381178931763b98e2d0e1e14b430f8618895f058410e8253084e058c046805f0e5e1c9c9dc869b095e03440d18e5515c238c2257c7730f9a234c4319307095d2b863878af4843b094c3b8940302c2094ca3f8773043a068c30e858515c1087622c8161011a017c10e93a101a21f243e588dd11be))))) (q (q (q (ReplayFast.packedGroup 6 0x311c1aa83c3255237aa3ccc849078a005c27a811b02c6057c3bc87730ee213f43cc8e4f0c3231f489c8099246244d425a862b0a6e06646d08e61030e2bba3ccc01702361e649e74849878a005c27a811b02c61dcc39987270eea3944a3f83811c2e2124a3a92f1065a0d546034849802e13d4a3f811b09fa1e6473747b5802e13d4a3f81611c62046c71c83c502c61dcc39987270f6a38d489c92a907aa0d543fcd395182d1ed600b811b02c213f43cc8e36878b005c08d816102c61dcc39987270ee20f1438587a90f6a140427f93db012e2efc89c8da307aa4e4c8d092a906aa393c3dfc3c3182d1ed63b98e551c5a025c5df91391c360f546f8823907862ca23d4c01702361dcc3b88e770a0213fc6d191a11cdd1c2e9208e3c878b005c1698e21078a458c248944c878b2b9ca2c42d389ea4ffca28945a82af38e470e82bb2801005e0b0816305a6005c0ab8025001631541e2870b0943017c03787730e5e1c9c3b88775163a2d945af86ed049a1acc3728b5d1786127e8d0869a878b058400b81570016315401282d30236058c046815f00be1dcc39787270ee204741e2874d1c0e08e45b28b5f0dda1b945ae869b084e458c954927701a24b9c90a43c582360b4c00b8507023905d602f82391339047671482b90239055e9948016823b1dd41de832307720efc02f87711c52025c5df923304de385c13881c904720a748cb401785a6046c0b08163011a017c3b9877104a604749b293c301a21f2c46f87e3102e21bc0ab83c50f7e05d47288e551c9a46847278c2f0d66128424f8015002e12ec0b88251030a09c413a8da1020602ea0bacaf72786094c04687730ee21dd41c08c6d12c605d40b987a9002604540c2824f04e209d4139930d0f6a4fa435992a91cc91efe1e281570236094c046805f05a6058408e9365278603443e588df10de1f2446e87bd02c61dcc3b887bf1ca239547178e4f013248c428194371b411efe1e281570236094c046805f05a6058408e9365278603443e688d310c61f2c46f88170fc6058c3b987710eea0e046368c7112c605d40b9801500260614127827104ea09cc3d485070f6a1bb498384368f6b36ac9758e048f531dd43b98c710ee231b49ec8e76878b055c08d8253011a017c1698161023a4d949e180d10f92237441381631c5a0f1471093c30ee61dc41e88e1f0782090c64a8c990dca0b7a1e2c3c5023a4d9408d8e291c42094c16981612786058c3b987a9272a305c89c83d48f534d94046877306460d046da861d022a518a1e2c11d26ca046c0b3c5071c51055e08d8253011a017c1698161023a4d949e180d10f96237c40b87e30ee20afc0b383c502ae39421e2c2bf0236058c04687730eea0e044b1817502e6004c0c2824f04e209d413994091b4e380ca3f805701b202d20b3c2bf26ca1dc471481578a124a1a08ec11b04a60b4c0b1808d00be1dcc3b8811d277203443e487cb0f9a237446f88d3104e1f8c40b886f100e059c1e281571ca239347078e55234208e472792b7094219c41ef870da276392a0abc16302362bdc9dc8253011a1dcc3b88775070231b40ba8013049e09d49868157095f4c7c70d41578236094c0468163070205d408987750ee62584638805f047247bc95b83230ff2055c9f743c582ce046c129808d00be04749dc80d10f9223743d882d302c2058c3b98771078a39447268de71c1e388403691a1280208e472780d7095e44ec725804100ee113c23093a9089512be06887cb11be21bc338922308e21efa1e2c1670236094c046805f023a4ee406887cd11a61f646d881670236094c046805f023a4ee406887c911ba209c16981630ee608e438687a9012e0f1425780df01c619c43da8b650ff31dcc3b887750dda1b9c636839b05bd1ed61698239011a017c06887c911ba1ec49058e6d18be44ec03b8e63089e11842258df51cf11ea60b3811d1c5a458c24894648e1b1dcc3b88e291cee12bc3388d3915e912be04b80d10f92237441387710eea146c911832303924e54136827105b10f1604b82d30ee21dd41e241678236094c046805f023a4ee406887cd11a6201c3e588df102e1f8c3e488dd0f620b4c0b1842702ce12bc38683811c1e395411c8675256d1c36393872f0d3605840b1808d0ee61dc43ba8c6d18e2258c0ba817318d6004c0c286ed049e50a4138827500b236ac08180b4895f1c9c08e872f084e1a6c9dc811b04a60b4c0b1808d00be1dcc3b88775095e383c7108e550472025c33a8d31244634d40e486e50d2f09b41389214895f046c08e8253011a017c9dc80d10f9a234c43182d3095e386c7038b7301c61fe2257c16302c2046c08e81670e4e1cbc213869b04a6023402f93b901a21f34469880705a608e434b870d2802035c393872f084e1a6c0b187730ee21ea433a84af15e91ea60b181610236059c213808d00be03443e588df10de1f2446e87b10ee650a489a8e7307c211f43da470d884e1dcc3ba8e2d266219d463583a31a691a5e0b1811b023a141c0b343c584de0f1413541678e4e1cbc213869b0ee61dc470b8d611ced047608d825302c202343b881670e1a1a5c9d087a9109204747074849811a017c06887cb11be205c3f1811b0e1a0b4c0b081630ee61dd41c0896302ea05cc0098185049e09c413a827310921dc4a3b47a98236094c04681610d2e) (q (ReplayFast.packedGroup 6 0x3e3b8877300e24684061801700be003c05f80cd0a1a187496587990b0a0f6c1f28bc10b2a374c6e68dd51b923984020823902c601da007c0c328ae1dc43b980712342124400b800f043a375470980f317821ed2007c0c300e21dc43b980990eea003c28dc183006a45e2007d4570656124400b805f1bba37346e492f50a0203cc11c850d25960f946e9845525564a04007821886571dc43b991a1002e017c28793ff259600d41f291db1ba637346ea8dc91b96010422a80f3047201dc3d888dd10064d22038c32b0aa20cac9dc80c300e24c0c00b8ddd0e2237346eb8dd51b92024427f851b034a4aa46d6451b847203cc04b801702ca017c3b8877501a21f243e688dd11a61ec4403874d1b5a0cb428d82170dc6072434b474d847203cc08f806d012e005c02f93ad00e6371c01d804103ae00e41f18dd280e30cac0388551a6ca4c0c38844af878606b21d3c4af1b85033e71b8e1d0d6638f2038c4270656030c9dc83a71782033c3cc80710d69033e061832b27720e9c3b98775012a060c08980330e661c9c5e08355065e109c95a8731019e187430c85a90b9618ac3a684591ce239dc70b80911b2e1542067c7710eea038c13780ce874f109c393872f0d364ad400b87731bba1c446e68dd71b9219d43d4819f1b8a44e46ec8c770e1e0e9c6ad47a98122005c6e680f31b2d0cae28a947f0656145406187730eea23bc3d447d5865a054a3dad45f1b791ea6a2b80170ee637346ea8dc901e608e430e85a51b5a0694a2e432ba6060caa3ccc7730e4e1cc40d2819f1b5e187430c86eb8c5a16a2197c0f101e64a6ca0d432b8a2a005c6eb947f07c213f406180171b9a0a7c3b987330e4e372411c82130576372c0e7861d0c320cac6ed85950c56172c3168dad06aa37641ea8dc5065a11641e18c1286571dcc30e858500be116c108c6eb085d04769d093c31c39030e00b81650ee61dc43ba9449023a374472a8095030600d406186b322f2393a061c11d01860abc710411da8921de43b987770ee20474195936505624c0c10887110a2e026425a84b9285a2b92195c11d002e1dcc3b8877506560cbc04c91a10972375401a8182865f0caca249303065d15463b98775012a060c0898bc1002e059402f809109fe1acc7038db5065a05343ed88bd0f9e034407880e91bc649c46cd432f802e3754388806d012e4fd2195d4492772047400b805f0ee61dc43ba861d0b0a1e642488099096a12e425d8037006a0f6c1f291db1ba637746e492f500821154280843710be218443388dd11be227442b879d1016100c2008d4d002e059431f805f24fe372c0e792b72666006411a832f065615449764799823a1dcc30e858528924ee4981871e8e9b1dd45118a73074628ea38fc427256a005c02f8ddd1b92375c388867507c24d8c21b8dc710ce072c11a889d10160862388c0172799047608e86b48de736d438f8de28423005c0b28dd91bba50ac10846b581c6037400b81650ee61dc43ba85071c2214346ec8e6f03061acc019826f1c51047635a80e301c2037400b8165273651bc286811d0d663992067c4f5002e059402f80cf011e03443e688d30fb21c443598e150de636fa388c05f1b861bcc70d40cf89ea038c06e805f019e381c6da8091065a034494793348d6b0374a2487730eea481435a40718eea038c3b880dd0ee6060c019826f02262f0400b81650e661c9c1aa850d00e206946e18dbf095f1acc6da4071a73e03d427a801702ca017c038870d011e03443e688d30fb212bc02f86751b861bce196814c80e3109c393872f0d3603d427a80e301ba017c0388e731c2a033c6df81cf011e0cb43798c388e1b38b433a8e068d6b005c0b28ddd0e1a4d9435a470d802e3774156845901ea13d40b28dc90cea128435ac50d0421128600b805f26c64de46e38d93046a4b421e2c2a91c0d058e2178161a4b21ec20abc509288d030e00b87730ee21dd46e88e21012a030a08ec0170ee61dc43ba8dd501863892067c0170ee61dc43ba8dd71c4e030e951818280e3017c04892cf283d005e3b9877102c6005c07380f101e603d406780c32836379471c80932462504c08e80250d6a38d4282874d1c3a1acc5af807108e2333208ec2c10a12492470c40c3819e005c07a80e901e2030c05f80c101ce058c046805f0eea0acc8fc8add07720ef46f78ded1b2a0f24191809326f220b40728de30a0a14246f580251c5e21c446987d9100e314c6f08349254e36ba067c01701ea03c40678c7c8237383c72a87730e5e1c9c3b8869b1c9a19d469840cf819e005c07980f501e2210400b80e901ea03c438840cf8702058c3b98775147d005e0b18161002e13d406783c502360094005870b0f52140498e874d27b608e4250411b878a4a940b0811b002e0f1408e877109ea03340b1808d0ee61dd471c947f1c2e08e46fe8b1d049a2d7a08ec6e1072e13d40ab93f102390f1600b816102c61dcc3b88775078a1c3438587a90f320e046368c710de244e41ea8df10786311a3ccc0170e1a046c3b98771268639548d085011b451c36424870d057e5022386c8490f6a0f1400b80cd019e13d402f87730f321fe47078e4d047218742d285851b7604549e987d50fb6237445e87b1101201cc95b80410ce21c323fcc79910921ed41e2816102c61dcc39987270eea0e0489c83d50ff2) (ReplayFast.packedGroup 6 0x41c03387730e4e1cc430c861d0b52172c0424173870205943b9877502ea084c0b98c0684271c9c397869b0ee21dd41098e1b1b661acc1938c1b1c1a0f3c62542138ee21dd41968dbd1b860e9ca1e417587021dcc3b88775042631b460386b302ea386a109c38102ca05cc0ba8183a792386a0bad2bf039e0cb46de8daf1b82370c1d3867501f24eda0b9c0d901c21de43bb87710eea302c24a8c0309de13a4024914c82cb003c3b887751ae235a462c8d8e819751249e687330e4e030c1aa8071001e1dcc6b98e211c4e381c6da8e2d00ce041c19684ff0196144430e8585288a059489c84731bc603ac4ea8d9a82cb1dcc288861d0b2218640078d73020e019c3bc87771c5218e40778d9b00920594274846d010105960248093020e064c05b40cb9c5a1cbc3938e250d361c343c08c388187030ca2493cd01964aa40b24167830e36820b2c16500d24cac0b287270e5e1a6c08380690ef21dcc30c861d0b2a059c31c40cba892030c065816500d24caa065c0c328924aa40658e4f1ce60e043c094248197512493f80c302ca4aa495f850709ea036403881731c1e39340658e5507c219d406887cd11a6218c218844f25a905ce95f84f501b2052c3b987710eea0e040c1817518da1acc6f880f901a21f2c46f87e3102e4f940b9418395a651d20bac381257e4f2427a80d900d2386c6f881cf01f203443e588df0fc6205c127825704e21254907816f000a4b7405f8daa82cf122c35491f501010596007872f0e4e1dc43ba8d711af636146c783810d664aa434d943d1b05032e72880f91bd103160078d6d01f23622061c06900e249fc00787731ae6389c7038063289238b427f80c502ca030c0658e2682cb003c6b98e271c5a13fc703806300d201c43b981650187034489c80c31c5105960078d731c5a13fc7038063020e01a43e688d310c637fc1f0870d086210dc227858500fe007c0ac40c59c4e512471684ff1c0e018c0078d73020e01a4038927f1bc6031406580d101d648a46cd40cb9c5a13fc70380630ee61f34469886325521874712858507c21c3421b40c59bc6389c71684ff1c0e018c03880c501a203e40b340c59c5a13fc7038063001e35cc08387cd11a6218c6ff850707c21c347148431089e11447118087809e021a061c0ef1b3602fe02491a280e301c415282a31c1d01c61e28e20802f0ad4176400f8eea003c0388017057a0ef41a480bf23f22eda05fc0bf002e087400740bfa606005c9b28a430e21005e3b987710eea031404c851b018a02640618071017e032c00780170ee61dc43ba8dc91b9a05946e582b907720ef413783bf064600dc0ba84b882cb030c00b8dcd1b9208e43b88773018a46846ea849100e2033405f80cb001e059402f872f0e4e060c012869b25ea226c58392b724be4a0491884591bb1060e007877105825012062d303018903261609322818b030c03880bf0196003c00b805f0ee21dd46e48dcd0472031404b9233057209bc13883b9077a072493240c58472005c6eb8071001e1dc43ba87111b960b041de83230192202c3828701113a1424289867110ce3764a0f8dd4818701c406680bf0196003c00b87730e661c9c3ba82b304260ee41de83c906a22f046e492a91baa512401287110e3e19d4250858508b21ad430e4071801e01c406280c3030608760b1800a83074c0c038800f018a030c15e942b0eea0ef41a4832326ca1dc43b991a1002e017c6ea927f1b9636b46ec892f08b2060c06882a7264637720c1c05f0f921f3446e88d30f621f649428074818b003c07880f5018a2b7419740c380e202643b987710eea084c10e8183006a12e407184f50a1e3154061421d80e2084c3b887732342003c00b805f0e5e1c9c6e48dd51b9a08e414e832b004a1a6c2808675277e24ec37742138ee21dcc8d08099001e005c02f87330e4e1dd415983b9077a50ac1e4832306a2052c5e08db91b9237546ec823b08b201ec3d888dd10064ae415182ab1b964ffc6ee4071801e01c415e936526061dc4991871080e3003c399872700e203145e0832f029b49149c583c906a1031607980f1001e005c9b38dc480e3003c3b987330e4e1dc43ba807105320ee41de83bf0646031404a8bc1249a060c97e8351030a00cc08983c904de265c37940c5801e031400b8dd71b920a7415182ab1b9a372c6ee936326f248cc0ab8dc71b2609c46ec803f275a12fc9cc4071a60601c2061c7730eea02540c18113006649340c28bc1001e017c3b883b9077a4bf413783bf06461bcc04780d10f921f3446e88d30fde1f640d6814d1b5d01c6038800f072e005c6e68dd71b92030c27f84f727e23762061c239002e375c048800f00be1dd406886ef0f9a1c446e588d30582201c97b83bc80e3003c00b805f0e661c9c3ba82b307720ef41e4832306a2052c5e08db91bae37240488d9f01a213d44ca82131595003e00b8bf90186005c02f87730ee201c404c91a1001e4d9408e8163043a02fc066819f0a1a187430c92cb096a1e642c283db07ca12ec5e085951b9a37546ee8dc51cc218bc2178dd910be451434b421d8ee21dcc8d08099002e1dd410e851b1ba908763b8877301321dd428d821c8d2f11642a8c70f0a51087600b805f0ee6373493f8ddd01e6140406887cd11a6218c28692cb07b60f946e98455260e10ba0b1c50f28fd))) (q (ReplayFast.packedGroup 6 0x4ac46f54437834602341e180f7086e36640c3892b094110de0d1808d00c612840c38dab09fe51140688d910f9a4bbc46983e10cea218c21b44a18ee61dc425043c5a8ae38246f2870b1c7a12e403181a3011a1dcc6ce80eb01a21f3446988630306038c30e8585288a36dc95492b28307025c3bb87710eea497413540c380e20f5410e9457034602343978727058611fc28c80670186024c07e80e50a0e144495f869b078a0e0434b84990f96237c40b84b5039e060a25ac0fd0092024c3bc8777049e09c405c914f09d10f167168de31c520f0c12bc70f194d030e038821d07aa11fc3bc87770eea0a4c0cc84b5078a01c41ea94570ee6030c28386190c3e095a061c071043a0f5423f8779033212d43b987330e4e030c0e780630702515c0d1808d0a22146c46f87cb06561a5e5698e668a370e0404688172792093c13a8daa896b515c7038de31b36018c1e18187096a1e245764519801e1dc43ba8d8f1ae635b43598381290111fe70e93c91c7908763bb80710ee2087404b82bb0eea09ac13781d7052e11fc07f802922e511fe038821d0eee1dc404b82bb0eea09ac13781d7052e00a4138824b28ae068c046800f05a6145407280fd1aee003c6b88d6d26164cbc03183c3242d0f166f0940f1b310876038945703460234007821d1b0a38547138063039e0e0423f83c51c4e38dc0078d850ef21dcc3bb87750526369413a80ed049e205c46f87cb01a244e473784ef09f22e4c732851909862e442368e5a88ff003c6c280670ef21dcc1ea8ded08fe03f402485150c321874197915b0c710cbe033832e88ff389c71b87770eea504210ec773043a44e410e850900e2515c0d1808d001e1dcc3b8877507aa11fc6b88e071c123784033810907020f0c07b895d1896311c24a8497188603443e4861911ba187c29b87ef0362061c4ea8d9888ff01c41ea821d0a12515c3b986190c3a187c2c2825708fe0e0428d83a70d2d1ad629b80808d2f18ac00787730ee21dd46b68d8d26160f0c6258c47092a125c621944509be14dc6b48d7f18824aa42298d828a3701c410e945707aa14243b986190c3e095c25cc00f074e35da23fc00f074e35ca12bc063034602343bc87770ee21dd41498199096a0e040e784b904ae11fc6ca827501da2e5c12784970f4511fe28d838104ae1de43bb87710eea0f0c5c78c4b255a12540268c4308fe13c228dc00f0eea35b4a078d668973003c4a38d76896b068c04687730ee238746cd8de3030e03b41e184a183622bac57487f5092e4592239c7cf01a1095e3b98775188e2e541e182751b290876038821d08e6381c1c08257078a38247038e170ef21ddc3ba829309de366425f8275172511ce038821d04ae0f14239449989ee4c62239c5150ee618742c286190c5a187c03194570ef21ddc3b88775052613bc24c838108e638e46d38275172e2e5424a8b9288e7018c0d1808d09ee12846ce8da901f60344a2287cd1b22234c23992ee894313dc1c0810500c6019c0d1808d0eea03bc25f80d117261f2413a827711ba37dc43b804d0a4e113c03f44998a2a1dcc30e858528ae068c0468e1d1b3638a471580ed09ee0344a2987cd1c4a234c239c3e108ae4e021e2c04922d10e9e024806723450e96026916884af01c410e80670ef21dcc12b80fd0092145430c861d0c720cbe2e5807e865713dc06880fb01f2379212bc7790ee61ccc39385150187186430e86390b2a0d54061421da8ae068c046800f1ae236246b98d7700c603ec27b8381039e03443e587cf11be22f440b8851049e09c413a8d67241a068c00787790ee635b41e185150c3218749d58639065a16546b441659ca2393c3bc87770ee236842778199097e061c578411b809a469a061c7790eee1dd4277819902ca0e04061821d065a385c6f0811b1b3108763ba8daf1b82046c6c841659c52378c7038d9b1b6a12fc0c3832d15b1046e0c384bf15bd030e3b987710eea302c6038495180501c6038800f023635aa038c071001e046c6bd4071811a51243ba80710ee2025c157826f005209ac138937926c6068c0b2821d0236003c0618d84843b043c28280e4823701c404b87750ee20abc08d826e8187003c6c784ff1ae2018c0614165811a068c0b242138f1a34f20b2d449256a4afc3ba80710ee2025c157826f005209ac138937926c605d408d816482eb043c0b9c50701c9046e083811a82cb003c0618d84823700a4065c02100f9030e0078d711b1235bc6b382a9008612fc077809da5b60292038c72f0e4e1dc43ba807128924f340d181a11c9e383c7108e551b764aa4359869b1c9a046c33a816b18e901c693f800f018651249e680cb02e601c46bd8107001e35ec036804b08f20202038c7330e4e0d5403887730ee21dd41c0809d1c2a36fc7398063039e04541968c1118161bb410f85110c3a202c2c2889d0fba054a04ec7330e4e0d54038842707020594083809d03060cb49e48dc2813b0e043b987710eea25444a98c071816125c1d386b30932045470d939b039e18742c2944502a61f6c3ec88bd11a61e9440d87e50032093c0b7803b013a09c40c280b51b5505ce0078173074a35ea0b9c72728921cbc34d80cb279a1ccc06183550eea0e040b98e151b7e39cc97d832d181105ce0659449279a0e04399872701860d54038927f02ca05d4283817282eb) (q (ReplayFast.packedGroup 6 0x6846dd92a90d363934570867502d631da108c00f1af60e946fd8231053a018c90a8273086e38820b3c1a71c1e38c40078d7b00ce1dcc28a8c7d0c3218b47298167247237ea0b3c7730a2a18742c284f7053a018c04681cb0462059c0d08dbb255239341f084570421059e11881cb01f613dc14e80632829030e03f8e0f00e238c414e80631c9e02343b98de9033603dc0618e55268603443e488dd0fde209c0b38e3f078e08dc16f870f1ca244dc30f81b282cf38c46f480f71c1e018c14e80d10f96237c40b8e55001e35ec033821d0212122c12780811c4200740b3424f853a003c6bd8067039e1acc128827304ea37ec9218da0843b38c46f480f71c1e018c14e8e5507aa1dc43ba8e510e1e087404b824f04d609bc13881d71aaa4852127c0e3049d087607b8063053a03443e588df102e1dc471081cf0d6609446558b7682cf042403387770ee21dd4245915d01020084024829704d9030e7188de901ee066c707829d00c602340b38e3f078e08dc28a821d1ca2030c06884fd1c9a0cac0e786f886570a7424c40c38a2a03dc14e87710f92237441382df01861c1415d8e20843b0cac3e688d310c608720b3ce311bd2383c14e800f1af60f14084848b02ce11fc6fd81cb092613f424c8e4c8927003c6bd810908fe37ec0e581670a2a03dc0cd829d00c602343b8922328aa124a23fc06708fd126628a819b00c61dcc3b886ff0ce2187495482190b0a36ec4058115113a1f740a744939c42003c6bd810901ee066c14e8063011a034406180f7053a018c0078d7b00ce059c9e0847f809a02020b3c00f1af6019c1188081009a37ea061c7cd11a6201c3e488dd0fde145407b819b001e35ec3b9877101861c1406d86190c3e12d40b381b0878b14541ea824f8ef21dcc39987270c32187431c85cd0b2a0d541be421d89ee14543b987710dfe19c4343861d1c9a033e2c292ae81870a74031877105aa4d2203fc08d00e2003c3b981a328ae0874061913900fe361470a8e371ce639bc03184fb01f61c3c06887c911ba209c43b80cf020a019c0e3804b0c3e093a067ce37001e36141df82df074a08c470040cb8eea313465883a3183901fe038821d01861dcc89c80cb019e11fc1e284ff28ae068c046800f0eea124c25c8d7125e6385c03381050e1e071c025861f00fe113c296887d10a61f4c24c8967073626e225cc08d034601c4a2b821d01861dcc89c80cb019e13fc23f83c50926245403184ff0ee644e400787330e4e1dd493e8d8901a21c3c3e688d310c612e407f851b06aa35a41968c0d073630f228dc00f0ee644e46c4806309fe4aa46c181c707c219d4218862d08ae363225cc00f1b121de43bb87751ace13bc25f8c61073633f2249c437092511fe038821d018611fc3b99139019e2454161432f80ce4a62067d4570346023471e8e1b1cee018c27b80fb01a21f2c46f8817019e003c21b8d8e849f01fc227852c819f0234716937d039e093c1388275241a36aa065c7732272515c0d1808d077e0cbc27f80cf078a124c03380bf074a041403380970eee1dc43ba80ca8927025c00787710eea35c493e8d8900c6034438789df0f9209c446e826d104e075c99782de819f02340d19457065e1ddc3b991390eea033c16183a50522124c7038df31c2e0e04139870f1731124e3b9913905860e9403384ff077e068c04680bf00c64ab49398da71c0608c428d42c3801e1dc43ba8d731b120e04359934e819f0b0c007872f0e4e1dc43ba8d77019e4dac033810512ca31ec07284930943144434d432f877e1dcc89c800f1b1e38f470d8e77020a0e9427b80fb1c0a12e41978dab04e209cc96c8e2d0376128430c4437820a019c04b87710eea0e9421b807c81970a5c065826c8a3709e40769216897338140768279065d0f1604b800f0ee21dd46bb8105074a0f1421bc0210092373c13643c5801e459c6bb432f9c3638140318231242d030e03883d5043a515c0d1808d001e1de43b980c31b0a385471b8e731bda018c1e180f7078a025c21b809b009203f425c86190c3a0cbc31c84b50fea22f43e7879f01a112e627a8696886f38dc6f680f7011a1de43b987711b4a06640c1818701c62bb457586190de2187c98043c59c6e37b41e18e7307aa1dc43ba8e270702312c62882578dca3132061c07107aa087406183c5086e095c00783a71ad9095e04b94570346023400787790ee60f0c07b84b91c3635c498e804901fa095c30c861d065e18e425a87f5117a1f3c0688061257e4aa46d942579c361cbc39385070a22385c34d8256897303dc1e18097034602343bc877300c612e427f80d10f9223743f7851b009203f434b86190c3a12d419786388d2f018c04b87710eea038c283826b04e20a0c93992170462380a28dc1a3011a03dc03184ff01a21f3446988630786003c3b9851b0c3a1614a228d6925524ac46c1451b812e003c3b8877501c6141c135827113bd12e603180f70786025c0d1808d001e1de43b98d8f009203f425086190c3a16141978639096a1fcc3fa88d3117a1f643e780d109fa51c408a87d4896b187c07e804900ce06c40c286b5016d128603180970ee21dd40718e1104d609c414192110462381221bd457034602343bc87730332060c07186190c3a187c2c284371bc237c49c98d9500c603b406894450f9a36bc46992a910c6) (ReplayFast.packedGroup 6 0x1082403c8070f6922ee1f18420917302849b4825085b70b6c3ca82d8916f04340e048b387d20f9c39d48b180a60a3427380b8915b1c3c27d8528914f20f441848a5851a1dfa44fc1450c0e066244ec35302b1226e3b686ac86a71d8c1a6434b86961cb41a94893a58210c216fc05f05bd0276045809c9123018c911488d81d64b72443c06d230d21f6047928c90eb03d499b487380da51ba438c065266521be03691d090db015c8cd48638eea46a2169c24b05a5217e0ce93d290bb06749d347d181161f4242cc2a325c9215602b925090a7035c4a048518ee645ea03bc05f00ed01ce02f807280eb017c03a407b80be01ea0b7c08d02dd085e0318216814b022c0524255811e0952128c08f04a105c6046817088670194219443180ca10c2050c08b01411276048849c885f0194217443580ca10d210dc0630435087e031821e8433018c10c415380c2054a0a7c061029d054603081508937024424d40a38116028a053c08b014d21260349298908f2364466484191b222c241dc8d911491e8646987a0905b234c448482791ba4f12412c8dd1175206e46e886c902f215441d481390aa2092405c8551025201e44f888c9007227c44347ff913e21d23f6c89f0fd91fee46388b88ff3231c45947f5918e21ca3f2c8c7114d1e9647287a48fc7239445b47e191ca22b23eec85311811f6e429887c8fb3214c42e47d5913a22fa3e9c89d0ffd1f3e45e88928f9b22f442347cb917a1fd23cec8df0f391f2646f88588f7f237c3fd471b91a21c6a3dac8cf0e351e96464871a80331e9400c47a18f4200623cec79d00310ea61c081a3054a0ea221fc063087d1ea608a806124d51e8e035935a8f3f1d6c8e74799812e46d22a4c0970a911e0604b91b08963026425840bd812602f205cc0930171089e03582268967026425944b7813212da365c7710d9508ae035822a845301ac114422d80d608b2137c09704dd099e04b826684d3025c134476f812e44aa136c09704d90e4e3ba83928d9f1dc436745f58ee617d2223c06d088d0576034815c810b019c04240b7812602da05ac093016902ee04980ba82b701a40ad415980d20562337c73f0cdd160e3a085828d9b1dc436646d18ee21b42364c7710d910206033808086431d0c190474d8e7a1dba1c8c77507211c7e04a912482ff02540bf417d812a05f2224c06d0891112e036844a888b01b4222407d892201f2061c09701851c4600793208e1b1d0c8c146f987d645f2379c04d22a11bc6084915c845f01ac11746ef801e363a35ac00f1b191a5e0078d888ca3003c6c2451b801e360a28cc00f1afd12e60078d78896b003c6bb4499801e35ca24bc00f1ae1124e0078d6e88ff003c6b6444d801e35a221bc00f1acd0f160078d6a8657003c6bd42df8c42118c95042c38ca200e2135c6d50efd095e36e8290849f1b74274421d8c5a0702108c06d0899072630c861b0aba17d20b3c10d0a85053611b823b1ded03460688fbb064e4212068c32d064a3f1203ec0710e661c9c03e8bc1029901f603882b30eea01f41de40cb801e35a46bc83291ae101f603e807102ce20b48aa407d8eea01c41598167077220b48fc800f0ef235ac6bc8d6d1ae201f404b936326f248cc6b781991ace07241718233030e03945688acf0dca14546c7407d801e35c40318d6b00e247e46b6819b0566059c4168323012235cc15180cb0392024c080807d01ca009427a817528de03146c180d125164cca0e4c07123f2003c6b68d6b05661de43bb87710332359c0c3893102ea362427784bf15e1032e0078d731ad635b40cd877101961acc06e87051b1d059e03882b30eea492a0b2c8dd0fc1032e0078d711ae60a8c359807d1b1d031e04580ed04f2010c0504071a60601c2061c7710eea353205fc795036501f60488063001e1dc43ba82b502ae362406284f701a21f34469880700fa087c0e481cf04de35ca03ec2b511d501c6038936500fa290c9e6407d817e01c403e800f1af6041406140bf80fa02fc0828071018701ac94c40bf818601f403893651486003c6bb8d850ee6363c89c82c280ff042c15882e880fb01c4035800f00fa35ec03f810925a6003c2458d7a80ff01f4727807126ca38845218e550d6637a40078d7b00d602fc0b2407d80fe0f5403893650ee21dd403e8e371bda389c1e1838118a2312c52182571ce501f6038807f07aa031c03e804b00d6032a067c1d50415020e27b84ff1ced01f6038807f07aa031c025806b00fa1de43b980d90c3a186431c85cb0105032e084807c818f4d940078d771486146203fc071001e030c03f8d7a8187030c0078d8500fe01c2061c071018601fc9b2800f1b1e4f246b940c39bbe01c203fc11b020e0ac49b2806b0eee0ba4914829480e301fc038800f155501c603f8dc900c6375c04880711ba2515c6e680c70ee21dd41ea8dc5033e0f0c07b80cf279a377404b84ff01a21f2446e88270196030c90b939d04e21b8c13681c92445032e6ee8dcd1ba21ccc39787271bb21c3c65380cb02ce1a6a067cdd11b92031c3998727019e13f424b8dd50f7e059e9548354819f03dc0cf8063012203443e688d310c614543b987710dfe19c4343861d019e3752061c00f1ad60424118915d1b8d01fe038808d00fe393c7078e310186069c0b38e55268631f407d870f04223954707872f0e4e)))) (q (q (ReplayFast.packedGroup 6 0x2640498097132e1b548b786cf0a6e192c3524985963a036c04c8093012e02544c2809f1cca09344d98997131a266c0b48f491e5e0c9c1de8f4a931b269c4c280db012600c400e8e17131a108c1de89bd07fe0e8c7c24e65963a036c04980971ed23cdc19383bd1ed5398e20785469cc307b432f4e5b8d5239662e78e009ca7394c7a084bd1e79394e25f84c11fa135561fb8d549ca3036c01782269c9f0ba41ec4e4d8b9a3802725c5370c7138fe04c8097132e024c018801d0daa38fa6c6c3a31b191ed63da8e45900615aa721c60909dd390638386d09c3f387c71e89209c7f13c42778537084138f63c6891c9c7717442c14e378fca20da717c2f30621389604980951c491f563ea93569c5b08fc8364e2b84ee09cc7ba4e299eaa09d481f4e2781b602641de80709c4b180c0dd81989c3307b470c4e1f9c4a387a70cc0971c3138961bb889f03763882711c4950d6d386670c8e23070240847628239207d388e8188fa7065a406a710c90d0f26247270fc02d06ee007409f4e17813202542fc8e169c3b00b400e81409c37205c444489f812600b400e8095113d38660498097012a3d147f182751fc9385e2ab85f4934326843c489bc9c2b19fc39d49b583da35ea4abc957074626d2709c63f0cb1384606d80d305d1383e017820a933f1e3c3c6899e9c0f1d0c3bf4e058a8e13ba701c03d00ea4d043e84e018eb61d325a8c2b703ba08a25a0c2b11bf12cce5a88b4107f62cca2c5c7150e2e162a6ffc1e303ca1cea6fec73b03ca0e526fdc08f05364d5a6fcc1d504510f9e1f3855508461a7c20e4df78c5a186a6fac10f0a892d761f18b5c9be703b407b8e7c9be30e340be4def821603926f6d0e908be43d26f5c513089537a615782e89bcf14142a14de3855e09fc6f0c1d704cd376e01a8da5224605026ecc78d0f0a33a26e9cdd11ba61e1c3c58cae9ba735943ca8cb29ba31e343c2879119610fbe2af85a307de1cea6e7c63f0cb9371e02d89b898a7314c2174dc58da21b542584dc3839a3e926e0c03d097e028a6ddc2751b7536fe14d829d1ec136f602b81449b7702849b492129b731f9c3e180a29b6b068408a816e9b67025c15c80e49b6346848a08daf8daa1b2a6d6c38b076d36ae2718d6a9b533a9c3598ea095ab018456a4da780b600e26d2c64d1b471d8439d4da181b2035c3824d9f8cde1b6436d80bc9b3b0a6c0e6827304a1366e07180d9045200840404d998b22365e288844a884b142c2124d95871a1e026c9c75d06e61d326c8c5c50b9610726c7c28b05df040405c42e785de035c1734d8d849a1b948594d89832a1dfa6c2c3ad06020e426c1c3d902ea18e26bfd089064e3ef26bdc63d0cb135e62a685ad0ad935de3f088a09ae717fc2c14149824205f20a1c149003e050a6b8c557108535be15c83ba9adb155c2c1442587d6111a20dc41b004610926b5c103017135a602a84d707ca10726b3c817061d26be39b866e935326bc3c389a89ac30bec1ca4d5b8ec60d3a6aac8830ad5353620a866e9a73470c9a94d3784be0e52698c6450d9133360dd83d29957225c441856c992b19243238038988f097c3654c4383ae09a2068cc4701a2310c84746bb8c7e1aea63ec54f0bd131ee15c838d077931d604980ff01c9081e00f820698e318248d980e501260662234c3e308d21112465c8cb0cf531be02a80b698db2b8c95e83e522bd31ae18f80570419318697c886098bf1d0c39f820c98bb192c3644c5981da130402280a498af010422a843118a7058403a4c4d9896436423090d09897115422d90d4988f03447e44c43865a0ca48704c2f824e05f260ec6dd09e1306e2f8871e982f036406b88df0c961c124eac0a113aa06ba608c12d05f605f2606c1071817013c8a74c078242062c0be4c0387c6169446648b98546073c45c4bf981de011426180a4932f1b4c4cb4bc5809a12340404bc385d2038c2a14bbf977e48340c9805105160a1c0e18ad30e8218d2244c4890109226e243889a8d2b043c17442c38ca60b0a348c0350246049410886910d2a1cea5dfc3cf021648340c9805105160a1c05b8ad3176f18143a0877e976b181c3bf4b998a6e02025cbc3ef07da1cea5cac8b308392e4e2828446919f0a2c4674b918566042c1e682e4971f0be41904b7388ee02025b2c10f05d92d7e288821096bb11ac2234b2985660ba258ec02d26bd2c1e019813e95ef047c9bf4af5807a117c2618af180ea2bbe9a080a28a6349d42984adf87722b7c1dd4aed856a0b92575c2b505d12ba6087854295bb0f340858adc95b32b641724ae78702068c0b74adf86020e5256ec2b305d905d6159817495b30a2c3bf4ad382820524091832095971c1c3828aab8c961b3a521c5c70aaa210a51fc6210a4d277e1ee842e93ab4be43f849b9916610824cec51511bd26661609172932f19143674995a64e06ba466c511088910fe466843e92cf00f403949638986028a4b0c10d0c5e071a4aec5050889254e31081ae92a311ac22249418206065c27080b692770f8c20e4931806e107a497d17f041524ae39e877e91d7209c29848e5904e506246fc2c10e0d23760a7938702e1236628983e3088d22b607984631159234e3d2883091a30f7421848cf89c602e2466c8090f9a0daa464c3e308d61082463c8770a4d230616083ba917f0b0407248bd8cda) (q (ReplayFast.packedGroup 6 0x242c7b081d103a6174c7a5442981c20354267854283a7115422f83f70c5601b40358069004e006c7a2909b1faa18b40a2814120260c7c0c280f1033a3eec82f41d1921618ac007844f00da00ac00d81d11ed639cc87341d192163d84315862d1f8a189400785ab1f961d042e285d30afe24243bf891f0e92239c078806d00d601a402e858b22123f4484b842d085216243b388db11aa1eb40e881d305560a7438989188b171d2422c876711ae2354451888b0b16195c487866b1f913f2e078800f089e01b40358069004e006c0a281410e860c7c0c2877f1cd63f7422c8fcd212a3f2c82c4fdd81e201ac0348fd1212e416c7e5c19d1f753f2606f80d5003600a436c86db0da6240c48c80b911e609a42908f8b216e09dc82d4fc5801e113c036802b00363dac7e1d00d08b2403a7b5c57f1ed53efe36c86ae9f7b00ac00d8f6a9f7726549d64fb98e7e3e1636c912c9eeb08d48274f6b8842107436c86769c7b01b4035909d1c7a426a0e9c19d08e64d5c3e5922b033a087c191837d077e06ca0e8c1d303a21e927b4c5871211003643292c523124b34006814e9ec3187c485479d8e6a1ca42d44677804e006c0a2867382821d0c89641198d5e1ab4321866e822f0a7402e937511221e7433b8673022e04643d288d50ece247a476c23511d92236046888c9eab19b46354e218ebe38827a5c91f0f0a248a419c833062d3d260ce8fdc9e8b43b47a0c45521cd22f6015801b11793cbe36e80b309e53b161f0849a9d4f07c432f4ea19ce63c0a73cc04100ea100c3e487b29cef18f432b4e7388b2117c8714e718bf6381a737cc61014539ae015801b0cd21082733c7db1ccb149c3c985289cbb1b6c3bf4e518b0e3e9262bc3dd18ad3906812823f20ed38fe3ad8e209c7b01b4035806708ae118c76d48d391a60c3a713c231046a3bea710c06d00d215542d4420f803600a436c86dd041d36ee2fe877e9b1b08e411a903c9aff1b6c10089af935e0c82485c9190f26242a403c753100e47226b3c48d010905b63db886508b205b2448c29d11212f1639a873903cd2c762cc815895570f74229842e8433072c155821885a3051409f86070b05012602482d08907013c24149c3a302111a4ddc513088d26de32586d0935b03640e34819857a3972384c0d901ae1c223d0c3e50961094602182a7039a09dc3d0881904a121f615080ed25991fa62f891d882df47341134013870209d43f4816f000a004c4d647e98fd21f9c40e87c310fa001c05049b384e209d41348eea936302d489680b8935b0a6c6dd4153834204540a949ab87960e424d2c55f13470fcc39d481f8246008417e813e901b035406983e500b200e23eec5f322811f56151821e8deb063c0a442d181fa0202165c0910d66073c16588910432216440682d10fba1bd2165c2cb04a2207c97187dd26ea0b5c37a42cb859a0b2c3ea86f493271b0c39d48ef91de0662361c50f0d860fcc25948998ff622624c8c15906a9263e0348159005a03924c4c06b045200bc072498593e2027c4e149818eea1dfa4bdc55512b71d8c39d48898096479232ec5d510850c4e1fe8571110a22243f288170cba1c64189495987fa255e31f8656929b1dc401282c10e01252e3be819900a202e2255c4ab09e124fe3ff88a8927b1b7405982929227015405e48cb8132025c555463b91e223e448988fb05ee387c493893f127a1cf406d802f044e389c06e80d30132024c018802d012e1d5410a863b132e1b6c4d3894d052a0c2c3a6866d178a1a8c33284470e76152c4a586e30c82232a4a5c94b12f20d6c482ced721021154841463b842a387c49388fb127e24f406d802f044e18ec4a689050c7a19044d1494d924e037406d87031c3e23ec49f893d005e089c58e8031012e1d6c10883bd0ed225644ab894d0dc641ca4accfb92126423484886e30b0e263a4a6c09507460e046bf89931f32161c7f649058c7608543a686a90902121c2eb85d5129a1b744888905121a241c29183ff212d253610a87550126025c14a81e9122235ec45087e10cf61b3637189168c7708543aa80990126025c36b86cf052a1b3431d81e90dc219ec45788a31af6244249ec099012e256449e89ab05ee08543aa895b134a253431e86d7130a1b343a686e10d52173c2ea88cb132215344c4494d934a26ac49e8093012e26c432089ad114235ec32b81e903de0a544a686dd0642260439683ff07f61d344c485d512f526b64d589b10c821d5449e82150fc219ec37689ba92b7024c04b86db134e0a4c14a894d058a07a41ad9359268924fe06d802f044e249c70f80dd0132025c3538997134e1c0c49f8959127a26ac4db89b106c208544a7d06f210a1acc845493f81b600bc113878d135a256c49f89b3129e0854371835b211526f631f86591ace22aa4d3c093012e1b6c100829493371acc83e4927924e23ea4c6c327204124ce7e58fc7064a3efa493c8f91c4224cc49388f49293178c30e49279c3e38944938949049a245c4c2874d0ba638724c2c0dd01b6026404b87290eb23902493c3a3124d25267288b1d01b6025c1de90711f860ca485449339c42389447c8e3d1c3e2c7406e80db012e252449989850c0226dc4c6899b1c2e38fc1de89bd0e0a36344d9498d9292389449980db012e00bc04a8169131a26cc1268fef1f360ca41138fe8931b) (ReplayFast.packedGroup 6 0xcb442e46c1932a01ca295c279014910a63d5852a841f083c781846121c5083e22d84531e01045e22a90e880571ad43bf4027889e037c4858027041e1b0422c845508b610a4015811721ea452c31c4117889e116422a845b0852003c08b80e101be035447385428853224431391108057083c360890b004e00aa128c1f103a70c5c02ece370cbd00ae227845508b6045c02e802a822f094472f405d88b61154007844f01c2037c06a806b00d20174014877f03a63f4c84c8c4b0c5e10a4079829d2022150c887819d09761b7436a84e309fa09a47c68117217100ae22d845508b2003c227802b003600a473a911121ea436c3bf8f550cd2419c20f86dd09ce236c7c946c19216009c107806d00521b0471e87ad08c2118c88490ed1eaa23b482f47ad80da003c22780df0056006c01490ef222a39a422f910b11223d5431c90610efe19a48a5841f21b21b7427388db1f211b06107802700da1b04485862f202a03c4734806b213a43bc313800f1ec200a43d693ad20c2215472e8c6a8f5b01a40368fd70c5e40540ce80f100d6427406f87b70f9606cc1df8b6521b221741e18323077644020e9c0e101aa074a360c20f08c2242c013862f0c4e003c7b0844f01c2037c06a806d0a861b048068e570f5a3134473d15905d11eb603680691f9a06740788e5700d6425406a80e10a86003c42e823906460cb487d87ad077e06cc3bf87f309c64c944b38f888f5b01b40359095053a395c06a80e10a8612ec00780df00ba00a4460910d0efe10a436e86d509c6441c1348f8909fe42d408bc03d022d1b0606a844f01c2150c485820f0c4e003c128858989ba1dfa107c0271216113c03680670d82083c2c487ad1e423c7c22e8f1500ce01b40148f551d9222446c080df0056006c31c877f0cd2452c20f8ef509ce1b7446d8e8a8f5b162403386c1089e037c015801b00521eb46c58f2908a23c6c4488f551d9e18e43bf86692296107c77d84e70dba3a4446dc27911e51eb62c480670d82113c034845708a63a8c78c85871122019c6c380df0056006c01486391f7a1dfc334914b083e1eb477c84e70dba1b544a289b31d1d2246015801b0b02180420e458980da019c7818f0908ae3c1a107c90b004e01b40348067041e3c0c74d8f091ed239347a5420f841e1622414c7bf1051162606a844f01c2150a107c90b004e1624107806d00ce362c6c084531af9083e10784bb0c5e189c360844f01be0354036806900ce017401488911e423a9475d8ecf1e360674023877f08521b7436a84e31e4e0ba41348e9109fa3bec48180eb11160272448c20f0c5e189c3608891227e019c0368ec900d63b6c06f80d500521b7436a84e305d209a47458ef5111608c449a4891889e037c06a806b00d2019c2298ed91d3a3ad476381cb033a1dfc21486d90dba138c78b86a905d23a2404884fd0ce23bcc07582311121083e360801b00520c7c1078c5f227d1b06070806d00d21cc4393877323cd1626227825109ba137c26584bb121618bc3138f6100523d542c4898111b644fc03386c10969236e1df82c5052e236c0338df301be01b4034805d0052099c47488e71206243c7648e931d5a3b2c0ce890909fa4952487c06b00d2019c02180a50f861f143e5882f05b208c47578e95121306740d9490380d6019c14e829b1da5239e0338df300da01ac034805d1d1639f473f8e8d1d0239ec6df819d046213f490b48db81be019c014827104ce222c73f82731d051626227825109ba132c4858589227d222e13a82791d7d1eb67108e3f0d4919de7428ec104ee3b922c4c0df0eea0ee403842518056006c3a0873f0841074e26e8542804f242c315802683a3011408bc2750139009e48581d103a6113c316862504a21144033802b0036045c01384b91ed63c0208bc06b00ce00ac00d84971ed63b62013c0e101be019c0158027003600a408b888b0f5a15fc20e81450cee0c7c3ba877125961b04249826f00e20a442c488bda80e12623d6c7ad00ce14643bf488b81aa019c00d888b0eda1abc36c86db0cd602e476380431d11045e0348067022e222c74e8eb5033a03e43b684f900ce017445e8ee9011e0a8c41387bd11b61abc07080d500ce00ac00d86d90db619ac05c84b31d8e3a2478b8277097e029245ec0df005222f413488db8da61aba45ec6db0d5d222e2bf8e6a822f037c033802911161dd43b8826f0eda045c24c47ad804e006c3a187ac822f045c46d8588822f073c04784f90b56038403480670056009c07d888b0a321134965865123b6487c2bf88bd07c24cbc08b488b9c0e009c00d888a91b7009c00d86c11c0e222e3bf87ad8e820512360c0e100d6019c01592cb0b1701f4328458980ce12d46ba877e84a3242c31281d100ce1a5c6c3877f03a2019c783876d089e3efc0e981d100ce242c78385890afe3c641ee85750eda01a475186250c5a038406a805d0056006c2c587ad02760c7c05b8ecd1d1e022c4458f250be612cc75586b10d7a1b0408a8f2b04a23baa445c4c112051eb60338027003604fc3d6888b0be6063c46acf2509823a3a445c0e101aa00ac2fa894b0dae12ca3d6c9830f0a261a2c5c1d100ce242c78385890b8a038430e458980ce1db46c386970c4a113c013801b028a17743bf831b0b26163439d86610d5d074e03381d100da3c0c3b68f4a83a3))) (q (q (ReplayFast.packedGroup 6 0x46ba8bed17d155d1fd60eb9178898b13143fa888480331f9c00c4da3804200dc20e498b8e7e190c6d1496f8b7616f4533495592de25541ae898a9a1334242df8cc0a3470b3413d4e0586ca0d9c4eb4d25955e29c42dc8a8c9a0f0d8c4f54cc58a1a186a65ec0930132034c06e8e0484c300a40f3826101c916b665e85ad0b6a2a3265eccbd198a3492680d1a3233532f66808d070b6e32f2662c5b10b7a33128e4ca730f0a29c28e1c095005e4492692ccd50b5e34928d3d1a709e546ee1d691b582b20d2a8d8c50d15c546a632086e30d71469e2518546a347037c13445b58b6a16fc531519b860e00e48cbc1772249461e53385b71525460e06c8614860f0c1c1848038a2fb1e4c562517b9532125453b484f909e13c28bcc2af04d145ce1bc874ca2df0fd401c46c587221b1439d51698f0e45963c48aaca2c706dc1ea515d83d60c3a8adc6490c86270a8acc5550b92160a8aac73f0db242a24c8c75d06020e441c984db02ee26424d9c77500720c1c4d9515187ca12da8a7c0510169453601a8023027d45263b0864f0e754516028913b820202d2895c4db072144961ca8393057209a2582c1f11609448639b8390a21f016420f510d8ebe1cea883c30107660e42870c73d0eea0c043ae873aa1b30eec1c84b8b83e22e2a85dc54f1c8b0ff44ac8e4511512c060f881ef160142e630491ca9a8b1e3c6a250b786b60c3a854c775225940f681e88850ad542463ad873a8d77092c35d4fef9fde22a2847c1ef161d42363ae83750699195e1ff8656a0fb1904376867892df009c4b7507785e60c3a827c76106a140fe39e898086b30bcc1ac81f1061d40f63f2895693470fc44d144c7813e131a172c10f05c940c640b83149a87354c3c48d42a04b0c041d68392a043143c34d500f80a602da453c331114e38ba806c103016d3fbe40185709fdb140c2594fe98eb21a6a7b4c0d701b23da27f2c0d925793f8e3af869a9a9304cc01c484fa57a140c2794387909e0e1a682cb370f2e2c92650cca10f0e1e1468c4ca19a361e3468e4c9f993e1e1c3c48d04993f346c3c98d0897eb2fd464f87870f0a351a64fcbf51a921e346a54bf58f121e4c3c78d6497e7327c5f9878717e9327e3c4879317f91e4664f878f0f221e146504c9f993e1e2c3cb8d4a993f32cc3c48c9e9fbb0abc1374fcb806600d413780e325793f2601a802302893f16011820c9f7f157c01c4fbd8a8e04340cc4f918c0224aa7c6c56f1f13200c4544f6b8a1e0aec7b4c26f006e4af27b0c34f1eab049c0bf4d79a24246ec6bc4f45821a151a4d2c9a5257934568dd856e9a1f34543738d0e99bf1b943768cde9a231b943768d109e5f00e41848f258ac21cea63ec54f18fa3bae8dd856a91cb03ec4724ded9bda3c2275ac0210289344e171829699232c7c1ea4c8f9a2632443c38c8e9a271e2c3ca8d1a99631b8c6894be997d21e1c5f34679885a19e264ecc9d0f2a1e5c75a4c9d99621e243c38c9c996332c43c98ca09d730ff48d74e2b8d361a842224417882e2f6e101866e97b32f643c3879517b52f665fe878b17b12ffe71587870f1a2ffa75bcd450f0e350275acd490f16327271dc1dd056e09ba715cbfd0f0a2fea664c121028d16b62dc85bb0b5a3322714c5b90b5a298a6eec78514391b0607886c09baf180c4774013853e004a4d8c7751361275607589d485bf03d416f4d6781ea359a4a2c0f1128905b607a816c9bab38ac714487d811621f26e5c0f1035d1a4628986909aeb024c6ba452b808614aa6c6c23b1b1912ae2fd84aa92f71d044bd496381de258a57ac0ef15e921c61538870866f17fc71d41df83be0cda4c1c4f7130537263048f2e919f040c46747d181d21f42429c10110a526a604687710ee602446eb91a11baa023c6e593651b924ffc6ee872f0e4e26a271fc2fb072134c63698d30900b1a0c40249418b9238fa3ccc05112811b1636287988edf0adc3b74eaba17642dc22a8eea9d4b3a9405c8021004609a407184b29d4b035c06c8269006e12ca74dc5151cfb0aec07249a98cea1a6c4d444698a2216442344e7b83aa089a73ac301069939ae0f786589cbf1df472f4e698ba61d3272fc5830e561d3272bc5c70b053906158822c9c7b00cc00f820c866f0cdc1154e2183aa08aa10bc329042d37166e286ca9bf71ce41a84df38a1e0aec3638702842f072c11982168fab073c3ea4dbf80ae051a6c5c3ff1b9d361e5598a7d07fe2a2a670c7630ec2112266eccdd19c21b8c6724cdd8dce1b9466e4d81872a09fc4314d7d87fe0ff459847e98b3a475a097c12f0fd135d603380fd1331359e23186210a59317e0259160989719b44ddc1d7041526ce39d88b3132b193c01c498787c625724c1c3df097a126a2a4c6871375136e0ee8548850b19b402d820b050a18c43bf84db0a7d224672082391121252e0828d66928b068429887a8926b03fc936491f81e201ca487c50d0be61862380c02307ca269417c82d08673047c19c935e8dff1bfc0718700900b1ca4390872f0e6a473415882288f7f072c10b81f70f7e2012484c1071acd038607080df0e09240e2a7856a91e7178c30a48ed8be605fa474c19d01ee2b5240ed213103a37ea473c5d30d5d18c6318877e91b717ec27748078a9a201a448c2352085217675a8eb908a23ada42ac66b0d5d1eb62288ea28f57) (ReplayFast.packedGroup 6 0x49145dc42eba4220c0417d872d05e2323c26c82eb0a9e205c33c81b983720fbc955878b179106e62a781f103720ff49558ce90f16322a40bc5d722e50bae48182eb06b30d6494f83ee86b307c44d283fd1b9e22ac40b8a2b06b2293a4d2cccf0f16321a175c2eb1775240e5f882eb09b51366301877512560c0417d872d0e7205ec2fa84d9033218b48b947b59c8a2e0a35dc79514dd19e62a7863f0cf22fb45ef8bd10eae1ed233cc7951c8a2f5226dc63f17d62f3c5ee854d0eae48d44ac418d8dc619e206fc0df25364d849088b6301be4a6c306818d19fe34cc35d878719f5063686f80df96c6037c9b0818d1ba6136c908863f1942240c29b895786f2153c72287fa9207484426d81bb232e180c31c85930b964dfc905895702be2a942a785e7112e220c48183fd19d6309493f8be092af36141d69280831b374c26d8ca106f21d0c90881bb23863d2c4ab853b0a66063494c49578a9e48440dd86030c7216342c985cb1bfa057c2f388971106240c1fe87fb99d61e1c67343799a6634fa0dcd25d1205037e8cb91c32422180c2e680df0376495431c86110a76051400d80e5031b0ebc648839081bf4a3c64780df14ae4844726837304121dd4301875b0b9a0d5c495873d031a14dc27181b90332057c1bc83138626153c5eb4313970a2e9c582831287df2e7c85d8b9c86f3079494f87fa84c346ac82e41e58a9e0fba0dcc62f2421063690886030eea18e40dc8611134a07940c684eb07ee255c45488031206325a0f2d1c3072644941ca833b03ca098206fd21101be0de25ebd03d0ada0ff443f91ef174d1fee5eb87fb190d0fbe81e856d07fa221443f87e5112a384c2f381f117b90de61bc8e4c81bf34849088e4d0eb6173430187750e7a465c8e192a90c721aa4308853b26be0fbc09b831f0e6a157c06f802904c2088494c4d21831635ba1f7c73b0b520fbc3408b929773475c5d84b639aaa4a6c88c8ea5158229fc35d83ff177234842a6856b110a1f945b18d8a99ff34fc35d8cfe9d4b48446aa929b1ba606ec301877502f60e540cc8ea50bea1c8c63e51199aaa437e94d8a8c9957153c65585e69aab355469dcac91a6b1e1c5624d338f0e34ea615c74f0ea230aa64cc37707a50bae17586ed0dca1a8469942eb8c3a144428a850d09ea14dc2eb844f0976187c175911d223e446407d83e10a4e126c964887885d7180c2eb92a903721874071851505d6437a5ddcd3d1776326416786030bae4aa40dc861d01c6145417590df0dc61a8469a4d55a422180c8cb92a11aaa06ec95491f502be48a45448eeb8a9e3bac5365229a4224a846aa81bb0c064aa491487871516153c93952ad8c3a14cc31c51f5a42206ec30191f5241549ce7228a6ea453484430181bb25522a3c2a78e4514e5355652b92a12422323c2a792290eba355495592ad0f1639146455229991e153c2f192110e7a48a40af927325564ab43c58c8b1dd70ff477585e6a55b391467452ab8f2a1e1c7228c8c9aab153c2f186030a6e4aa46b7861d02be063428685e709d6355444b52738c0614dc954861d031a1434939903ca5434a849518aa2a553175c72552a781b21872551caa30f0e2a9a951c17b07260ebc8db52a1a54226441d991b7192d4a869418c97992e4a7e3c587951a79325e64c8787192d46de8e1921102f644948db80290c1e039294ec74318f92d8e0f68b629cc30fec730529ba422180c3ba86df1255340e2a785531a054a6629d853301c94a3e3ba817b0aba4a0c8e89125072a1d8c3a18dfea4cb4994187528d8ebe1cec4cac64d13294a2e43f856ca50f00dc1055285831637f28e8d19702f647428cdcda52292466a941c17b1add184e2f1861689b7470c0bd8863224a0e5426d8612a503136c1aa527f85e61d44423461382f60e540f280370bfa157430985f504c246cc259527986b62dfa895c2fb232e44aa7f7c3ff1fde362a8ddc55f1b4944ae6c283ad06e2136c8958763237549de9b78526a4e70fdc2754f899f12240a937ceb504d148560e7881d85362072469c0fb0e1e0a8490a435d85e60d74469526d9d6e1e243c98d50a42349b4908508f83e2423a65bc3ff07fa32da65dc3fd197549b63c9926b8f122b1a932ce371b9d49767c48dcea2570c048958e74a32f00cc8cb52578132502a3dac3fd0f692c160f78b04a4ab1d6c39e877505f60ddc09d91f5064239640bd818f026e062c0c883d907a62604159869504161b7c174803701b210844d284eaa11f423c5c452518c0e45626fec7751bfa4492662ccc50be9492e26c8198a49307b44e8524583e226f2921c6410eaa1b8c920c2150cf5226628789a325791ade44c86b6a47b0cbc24752398ade3e244ab4c7d8dbe1dfa3fdc1f106251aee24a83ff120631f4442815f0ff61aec1ca52379166107a917c5b91c8948a63ba9125072a00cc01b85671bfd488e7c4865ea43316ac2b652138b52144430c5211955a1e1c558520f804200cc0a251f585f60ddc8fa520b8332481602881448d8b1dd43624d019a0229828f3d1e714cd480e06c861aa3ff157c89851fd8abe1cea8fbc50315c547d64318320a3df22542f351e78b5e2a4a680c5b31505037e17d91c30072340406f83bb1c7d42de17990b6a3af1e1c5d950b783d642da4bbc02712ed35be1ca8d6f0725474675a9124a39f143425951cb87f2)) (q (ReplayFast.packedGroup 6 0x2f760989130973b1d845d3873a92ef25dc5ce4bd98736300235cc7e30d712f5e1f18ba8963731441268cac96332c6c9d88b189437286c7618d8d203d16d62da918697ab07ac1224bd186a22f3e095873a979b035c1dc4bcb8ec63c925ddc13100712ee61be832097530bf417f8038974f0c0c5d3459b8b36296e2c7873a9437296c50d4ba7860a00e22a0c5070a812c6e1cf83a316352e7e53085bb14cd0b2e15582ca973b313c1d18c1e94b708fc1188ed6805300a452d4b638ec61584182873a96a72d8c5a98d08934b26948724b8b8166390a5c2c39b073e30125b1cceb1a3a16e46a54b538b7a16ec66b4b1f8732291a525ce291a01286e83a8d8d1de1274602c841d028a0be445949b19436341c52d497f86d227424bbc39f0736303a4acc75d0ea12556301892a9023048c092873a8fd31b5c3b8877e8ea30c141a6463f86c6297226cc60918390fbe1d780e486b31b5c3b883118c061dfa175ca8f14e616bc54f40af949629242d78a4c8053292c2d88a4c804f009c2d58b050fd20bac01385ab160a00a43b280af26c2484430185ab03761d443b286390a6e14cc29d87e91c4a0c442de8be912aa4a641d783d309b20d5c17883ee8623484430185ab03761d4430686390a6e14cc29d87e91c4a0c441e984d906ae0bc439290a909c606640af8359248a18fa26cc3d507220abc26c8b1e8ea3484430185ab037618e43f487510b7a1fee547878715151d469088e25037614ec18883d51bd238fa188c537075e1e144bf9298815f484430181bb0c7214cc29d87e9015e48443018b628053009c58289b100521d449b092110c0616ac0dd86390a6e1fa47128e4d06ae25dc94c83af07aa0b143fd8a17140607c418888370fca204475383fd08c209245a947fb99c61e1c6724751a4aa2b02014d2110c06009c2d58b05037626c430686390a6e14cc29d87e9170a1d440148725194242a41bc84e30a9e06643fd815f07fa211e68a85e68053484430680291942057c1bc854f0ff6179c44b883b12b11d4690886030b5606ec30686390a6e14cc29d87e91c4a1dd44958e4d09c60d5c0cc815f02ee051400d9299075e0f5458f839105e20d6492291dc8c7f2eac3c38ba886b318fc1ac8be90a9e179c91c889707fa211c5e6875117c52e160138b051362495469d4b838f0e2b224d8d2110c0616ac0dd86390a6614ec3f48b83015f18740bd91d103321c9405784e313612e0e90886030b562d8e0dd86390a660bec951861c960b2c143ca878b158d2c1652c878714b91ed63da8a8881bf037c5464a838b7a2a0a550c4cf0efd00a61c9912500520e523daca990b5e29b21d9cc8f06ba16bc54f878b14990d76537830f8f0e29ca109ccc70f0e332a06fca710b5e2a72013d2110c061dd406f87410efe009c36f41e580ba0c3a013c7752422180c06f874107661dfc0dd87e90b8a07940138d85075a0f5415792a705d1009e908860301be0ecc0dd87750e821dfc0f287e90b8a009c3da8ddd0eca4d8431f87850426474c1ae878d18790d760f8874b06ba1e342a98d2a83cb155c0f240278eea484430180df0e820ecc3bf8aa1004e1b7a52bcfd11d3a11647e64027a42238940dd87e90ba2174c58283011b0a40941d692a307aa0f4c1578357004e4a6452b4b05a4221fa42e98ac10ba62c1469a9279187d2c162e98d35179606e461f4aa18eea484430180df0e820ecc3bf87b50dbe2a843f4c7752422180c3a0877f037618e426e85830aae15543f44aa1a422174c5ff4a4fa6be16a24c8c7650d5d0c46188831705e62e2a4a0c17b0be90ece1d98dd28fd3180c9564029805236ca1d9cb050f6a0ecc396830122e50ece90886030eea24ac36f8b0501be293c4a08991076646dc95692110c061dd449586df128226441d991b70eba1d3419d87410c3a1454942873516c61aa43f48fe892834844301877512561b7c3a085551282290c09c8aa10d512d8e20785370fd224542474a4fa422180c3ba892b0dbe2c1406f8d6f149e45640c58b3589ba18e2527d2110c061dd44958b050dbe35bc0bd861d0a66293a1ddc0d707752c1606f92110ba6374a550d1c30eea466a52bc5c50c0615fc0c792bb09d5293e0c58638945740e483286b320d5269625f90e692fb40bc82986b32099255e1f184489207143c92b47b58276037a013c02712f90bae180912b05d5037e06f87a58f1a19e63c28ac689b7153c2a68d1e89b300a413442eba32e48440dd8d85075a0f54157926e83730bcc92240df81be06e439292110c061dd463e82eb1ba632849b092110c1a180c0dd89570627172c72542eb86021c9417887392422180c3ba8dd303761dfc65081e526c218fc5648c2b1a66340c3d2928a83cb05ec92585f483734844301877512561b7c908830905d618340dc8a5723ea057c5448cab154106e690883011c9a0d5c306860305f60c2417881b9037647d4954815f03ca0fbc922831283cb2fa41ac854f03ca1ed21accbf10f0e2fba0dcc72d102e323c5ec83590a9e06e2175d2110c060c2417584d9037647d4954815f02f62a247758aa089b3295c175d2110c060c0417d830905e20bac0dd91f525520e2c0bd83d306ae136426d8679120628142a78e450f0e2eaa481c2f1248919e6582863f061e499441b83fd0fca39ac59a44db89b6153c50c8e450f0e2f8a26ccbe907df) (ReplayFast.packedGroup 6 0x212269c4d30bd649ca7b7c9d70f1627b2711c6411c453d1e2aa910c91ff1b6447f4965849a02640498097012a027c7b78f47092a05a44b253318bfe381a47fc605082a352a1b2c8f706ca23fa35bc01d005e08322f2c4950d6e1792995ce7b051d44b636b88ca90431b7489646b984f6093435c88208993027c2644e858db232f42088d4a9d073a0c9958e7f04e63a12995c27504ee3b02993c61b264717dc2fa4da99b523a5a990ced30d663b8a98fc5550b8a16a298ec187035d4c6e2bf84209ac3025c04a8d609d073a0c75f82791dc94c662128b9309dd4c5e01b803506154c4e04b8099132d2f6e36d841917b54c3614a9307820202da702c73f1c094bd6386805725e94c1608d83d8a6031e4c55752ff86ce278a49fc5f30c29086e0e58235043522d6264893f0cbd06d603a932703691ebe3d788b482c30584817525789a2040c92b4d8d94321e1c50e42db8582363210cc2ab05b6086242bd25910ad4bf626f8c6e9cdf03bc81784bf1cdd3a7607a8e9ca5f73f8c21e86aea5ef1b5c32586caa5eb097c132820aa5e7181485d52418eaa49025ead32d17a91b161c78c1b0d894bc609088ec976b1d045da479186e21e42977c1ef06b60bcc4de52ed8d364b941a1873aa5d74b0c30a52e78b221be2972c2bd02dd4b8e1f885ef25794b7e4088038a5bb1d041a88bd112f6056296cc39707054b5e766845b20bd24c60108930a5ab014405e52d385fa0c82968c45f21a941a630284150b052f2e5e580389b1714546c54ca58aba307a624c21505ee0cc25d0cba1194a0934624506380be418a665c7770522332a831c06100ca3a7a414c82920c613ec82f482989f2140483441f381e60a6c0e6803f04e608fc16c882903e54b3e3be8198a5871d043b985f90efd4aee2fb860302fd4ae63be8292a0cb181c8324bad898209dc5d652b780a635aa95acc2507ca01c2959c5ff0b8a395e02c858290570e8c17b838285b709e4076930910560b6a654c5551cad30666548c4907463062958c2bd044d4abe0748076a55b067c07c93e2a5570aec13752a98a0a112a951c0230101492e01f924aa54300fc03a529f863e21b294dc03d01414a3e3c28ab6a51704540a7528588fa18e2940c811027d49fe08a8170a4f337fc13347a18a1a17cc3d052738a1a1e82937c19d1ee549966ff8780a4bb0ef406b8542a4af140c2a14f9d833e3e728fac7850f1a47d292ac41f006a04fa925c23f00e5491692683c4a4731f2c0d952358b0e1702914c467130d0f861f084fd086147fe01e80749ed73dac0d951fd8b0e298a8e8c01f23a147d65e4809f19f947be01a801f0daa1b4c20f51d7811e02347a351d38daa36828e8c035083d470e4e5878d1391424e7d583251f4941c683886b3212546de3ec87c68913042424451ab8dae25524a9c0f912a50ade0ee82b7044d466e73d804d01ae459a8cbc12702b1461e0258144a2e7142c1f58210a257015c067512194ba2ac40d589cc947f115c51f511d87ca473a7ddc6d31f75446615f822ca1bf13dc29450d78e6a17d41f991cea19314342584d038e86340a85dc7710daa24aa853c60509e541968918582a0a715842d4504d86e22e3a738c7731ce1411602d8c508aa303ec2a8503d831e05fa49cc09701260a3c49c4aab89f2161c55541738212019c0b9502f89fa0f842174fd188ce300a578c46109822bc27e6c12711d93eee32286ca90d722044354c478c96311a7bbc6c709653dce07881ad1ed74c9c03a4f5b8e823c962ba873a9dff311c12f9120988f1b5c623416d89f205b226cc0b309b13bae30092a8928317f44a044178dba105a761c6c71ed5353636c8d4c8a5703b429544ab8daa12aa6b6c5f91ad93a9e08f81589cdb1dcc3b88e6d004a3a968d080709bb700dc6ed470187e21c02142c47d050913b60788fba801b018400644eb89da1df42754e9d88be010403a4c5382da11648c4885f002a00146294e4b809a4712714c2e305c20392702c6db130137f602c91ad028137a6451865e9bbb05a42f34dcf80b210726c6c10d2609362e15a8dee9aab0a5c14a82e104dd344e0548d12995732ac1744d4b812602642784d3f82aa0d425e5cba71795004e07680129a6b47e40384d338e6e1ca41a74a1f8736287a695c4b700e1348625b858a9a3f06640908dbc996701640a24beb97d632ca68ed07f1a1308d477f4a0b8abe0fd24d8c76323f925fe4d88a0b1c0a25fa683c9ed0f12278267fc199026233fa681c2f91b4909ee126827a80f312d403c84369a031d7c7924cff812a00e2675cbcd038d338e7ad904504ea40d2628c09918a1330e2a68cc292b71dcc4ad4ccf999e429c7bb82772091333e667827304f23dca667cf5f04ea40e24adcba712b5332e25a8071117a124a663c5070c35256e2ae895a995b31f43bf4cab855e0ad43654c97855e099a648c04f23c901e6919807904ea12624b1c04512c5322e0eb826c990f1e1461f42078066081a63ed303033131461f28038987f30fc50e4c4f896e191c1f2866e987f0d9c4f64c2b857209ba45ec771244222f2612d2cb00e1307e1f884b0981f05641a84c058e7e2fa439f8bcb23fd2ffe78490c9047242225f8c2bd0451282e7028a0a97db178435a4beb99060e6461f4be985f2256a44ec89d06952f8e77c90d308aa435a0bcc5fd0aca05e45f0d1cf0be9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9cc46187131502148453942739146212c1c28c6518e62e6c7308c5a84ab1e1c3c68ac884371e145be41738f0e2dfa036c7632786066400d8121075a476430685f3025e01ac56f9303012a14544ce80c9182e01b4343868918f22fa41a283030b5203548c38dbd196612ac07081111c5205ca0bbc76517e905ce3bf86d302e64594563417397ea39643c3879317e63adc64f8cd719ea2ef45b481f107fa14844d288b481c3121c29f40d5827215fc8b7406ba786066400d930300d63d2a036c2c10be205ec63c8335077901ae06a93c30a2a24ac485899d01c21a8436a86d715d6150c8de40698c3a05ec1de401b85824f0c0cc851511820ee4180817b02ee1874913876302e6006c034806b00da4c7c1a8814506e63d2a0b9c99d15be230428a82c1278606641dc817b0c3a1d8c3ba830127c61dec60b873b27860b040cc809511820ee43ba817b02ee0e3428a861d244e2b7c9f183010ef646ec8e990c901ce187c3b1858506fe06142c6859f0aaa18e40b9810f0a7a274406486b10da64f9401c803b00ae1a24338832304e6086c12a85310d820674276867713a91b067588b33200d13b60ce86c109da38b2298d0351d7e40e4578903284ab095429888b90cee09d46718ccf15e24102298cebd2046409c578902a84ab09dc0e680a126d2095210dc88b01421f043de93090f36086c45c8dc304a9086e7d38e9704363eca139cf510a623cd47998f3904e63cda7a8ceb116663d42298c19d0a6205429f2c223178a4f541a853e385824f0c0cc83b902f6489c46085150c3a0e340bb877506020254064864b12f61b3c9f1929909e60164628822303ce4f549f24c5389f2314a9f3c19d035d4f963b1877506020d442cf81450e8631e29f1cc1f0962340c7e453c38bfa180c9134adf858214544cc8db3012a2b7c0cc8e250bfa489a38dc63d0ea61c6a9acc2f503c9446634491189afb14349e14bd780da2f5a4d2cfcf1afa26927e7cf19097e3c5a6bec2410476408a5a3ce531f9d2cce6be8b33168d3f0602c8fc90841222e04d93591f4e09e47e046778136222c33b53e194460d7c52453df807a010c0228ec6a7bb2e5c22253db804200cc0a04faf81ae06fa59ccec71ff63ebc0ce86c096672ccc6be83f916714f6609b813113294f5e02c89b8a7ab0c7c6de4d7d9afa2cca05dc0ff01752b9e1cc83a31919006604681cd00322b9a8d4c05103313efe12691a8989304947df47af98921ebc92053d38dae24aa9e8cc9504024eca806c05120194f3e090817ea18f03fc05bc051016d40065cb8448982b2e1460a4e3783de38dc18b4ff99de2431c22f90c09d633fe49e78eb1046a40029e7c23f04623aba7fccff91d5a08e47fb4db9808a03ac0c38db902e14f36019801f0415097e36b825f05294f2602b904c9c6f38dc32d53c7a09a1c345e653c58dba0a5a03fc2f906e20f441e9807f06994f0e1f292bc89a3140c2688ae2a78314dc8af53bf94ea29e42dd8a7ea77b464c30d4f218e561ce41a74e5d8e7e397252dc96f08be3c82352c64b0c8a1a92402c73d0eba471c846834f07a2201452d9196a7771b742a1539d80d64e729dbc10f22ad4ed62aa9068a7671b6c33748dd822a2372415c24d10554ec636b825f0d9d4eae08180b497171b745c553a98e6e1ca41a646b98dc6190435c53978642048c0288197016e18140a0503d89ae454252ec121207928e607b939693af275c52e839f074628e25b9c04b16e54e9e27586dd234217ec27953a580aa31429d1c6ff0e0e143c36744a5894a4e8636a8c5c92a30f8c4a8539f81ae089a9cec1d51b4d4e6e1f18444a73311c437c4deb8d0e37aa2f6c5ed02fd4d36265854280ef116403b47d3855e0bb20fac235039600fc03b81f50fa61ee28e6d1cd0451366e0408d9b26994e5e15092cca72b01348f248d189f2114446853938c8a19ba971c10d0a124b8a5cfc3e3173d4e362a186010a8d24fe286893e8d331a4c34c873aa71718943bf538788e225729c2c5010cea10c29c0c0f100e90036006842ea6ff1f6c293537d80ea0024218537988a2277a9bbcdff04dd492e079924aa6d71a3c11452e3890e4fca6e2c5ef1b8a4b8a9b3c4f707be1272472c70f11c90b2e27f82ca979f04a45e753278d8e4c9c30e536388f21a3c6cd8446a6b7067c14f8826a6a3023c15292cca2231424315861a9b4f22cc6d34f298b2a465a70ac485192101de07a807690b314349714273846209cc42c4d3988da0202692cd3926a131e63428e1498331a7c36d8118973f11ac2a4496f92de3c6c22c911092df114422a8f288b7f34945cf896f0b7e2a12604c32117d7015c0a04b1f983231e41cc8c38873730641cf839b181129764eb8b1f14b9275e4eb8a3692ef25dc5f5467d8c7a19f29acd35904ee09cc79c53599e6609d47d45357804202dc14753538e7e1d0c0ea820ca69f13e431084570a594d360118446a693064c0a3442380b6108a701c0e91c05051e0288146a1bf01640a34ad5897a437a449c50110e219d44494a2181ea118c29693cb00e9287e56a800d002a10ba4ebca1f144126fe4f089d7035626fa9a3c12d02f94d0e1148354992704240424bd9873e2f62634cc69185a0e646494b1196222c04595533b94e61e2c524533794e61e24533533586b62762644cc89191a1e5c66b4c898f161e246445333820e) (q (ReplayFast.packedGroup 6 0x19c408480e7074e046c1d28485089e4d4c0ea80670d3e033c106827105f20d3c0058e2b07b646ec68187010ab20fc40c28dc90332469430183d90052029c7298b470863130c7ec40a7814e4efc7ed8b0d086100a679d8f431e6200a479c44318f821f1c96287db0862149c7eb86211f4538ae8cd804d22ce035c6fc876101a64d4c0ea868316292cb636e93c080530f1c0144b0d89f213ec27b9112859f2dec58682cf1659386e27d870f0a5936065b280e31ab134de69b8d808bcb190437185e49b7f36fc86f866e8e3707bc818871a9bf714fc83344e589ca31ba6edcddb033606847cf4ddb9e923e626e1cdc3034206740d28fde9b87370c0cd81a31f41370e7ce8f969b371dbc910834c9b07143c7bb4d6588f24d8c34780371b36035c1144c6198ca31845fc4d63812e3a6a5dec38b268d2e2681b8f5d04ea411a32dc63d03de196a4c6c32913192c56033804b25bd2bf65de8b1503da07bc5c44afb95fa1e1c57d48e589f623926afd18b16713576047829b259935660878546911716d453848479116211a6abcc81275e40ba6a8d32d049121ae05986dd109d11962d791af10d6119269ec0d9037d34be9ee869a9a5b097432981e69a331e4c50c4d1597b2316a686c2c1077125160c389449a1721bc3ce4cfd8dfa317267cc1ef26b133de67b87f292df3c8415e896e9193016c33688c899ef4a5459c496781d2259a677c5551ae52d763408b5c99db1cdc29440ed81da0272665cccb14a5286652c89e906c62862152c2a9054a41ba671caad14b206ac4e4455b8ae2386c2ad43159c360c52665c9e306c6284a392c72d0e4a1ccc39c9376998304a40ad474b82fa17d23a3c74b0e8e30b25bfc19b16fd32fe0ce8150997703e49a74cb78e823d1a64fc7751995154627d8550804f195401340138346004a640c4fd1d8931ce25e9366902b043c40a4c678ee24f4a632c4f926f130fe36e8e7095db043c5764079a4be01e2602c77123552ff607491fe97f700f49574bf78326431a5f9c18b279d2fa604591d697cf15549594be582064bf2380c0311bb50a163b1870083af075c1424bdf80ce392a5e8c30517a1234e27d88d297931d647154bbd861a423a165c063059522f63a18be88b631dd445e436586ca248206fc5b101bd2ece323915a86070c0c8a449878df2261c2774bb18d921b3c2898e7c9737015c8e24b7f81d64c725b4c13f028601646b64b3983424a2a56fc6010c712b2e13a929a954f01541f284d7083d17b6281934c832304840c885ec85770aec3638c4292df1cac6fd48a3914625bc22d845708a63c62451c8a3154e118422e8f1e954f44242318f149147228c8854a839d4243b252dc2bd0459292e2e483390f3d27463038ca8934b02a4088490f8baa35c2485c6031b063332471c6032371236e37c824e9183190c6a648b98dba260245ac63d2481228e52d9114912f1dcc2ab8057125d222e4458d590dda357a445c6e50dce355a423cd5d1aca1b8c6b148318bf61b64253840b09e1205628485468f071d7c2d445b18b6216dc54145b194c216c4531477b9496479c542471d8c0a160a38ac08f10291b0602c931a8cef16a408f8a4e8bcf01642bf91ad0289156e17a83148a6305ec8924529869e0d4415e91cc89db0dcc5c744ab8cd21aa21f4c377070b0c84396874c86871b4c2ac855b226215e49c943398aaa160c02c841f006a0fa41f283e30b5224dc9af833900e225ea19ac2f918090c4e36a90a884e71b4c9c942518d3e37e206ac4f90a5101b60228401236e028a035d01f20960cb47d5401b80da1d043bd874300d62b7c16093c30332048404a851500360354128890f196613c2128c73f0e821dec3a1929906263f0427940d5812a186c95392990be6236a00dc06d0e821dec3a1806b15be0b049e181990036048428a80d5254e17cc56581451b7a00846898d9481ab09444ce806d0e3a1d043bd87430e4601ac56f82c12786066400d8121012a145406a843d121e2b2c1398e291d6a3652139c3d9261e16a48c380e102210946036873f0e7a1d043bd87432786066420d81211b7a046206ac7410ef61d0c09082c10a2a18348ec838d15963f24258406d80d62b7c16093c30332006c981815f072e1454370806d077a05ec1c5861d244e26744c0875f23a6305c39d8f470a9616346528639021e14f41ec80c927621b4c06a82510f0e336c6868cf904e634ba128c787154e179c44b883b110609446608cef16ae39845d942518ade0ffc65d40d581aa094467b8cd91a1634b4139c3f9108d09461288255996e32fc1fd8cec84a30d5c3c28255176234641bb825117cd095653e856f110a21fc3f288e30cae1c543c140d59a7a33a467e8d511a36179c1fd8d1480db01ac56f93c30332006c090930302be02541cb85150dc206141d6812f23b217cc036861b133a1dfc3b091d3182e1cec178834506860cd418182f907b20324083810f1c521b4c31c868701aa09541c282731aca2f2467e8d5117fa346c6408b7d187e07b41ff935884e71e145e38bfb04e62dea1c2c2090c3e1a847e0814500762b1c1c28b1316162dac59984aa870b28141398bdf17ca2fdc1fd81ed134a3d5a139c1eb062a20c447193150f060e143a78c6684ab082430f83ad0f0e09543508fc1028a00ec1398b33161e2c545b784ab83e22ce2139c2c5072e) (ReplayFast.packedGroup 6 0x17c9314f2f8eea3cba142c0350509292e3ad8a4a98130be460452998a2a4c9a472c2a111c92bc60228af0912f1d0444b526581ee4d6a6e2c3f11b8948ce9199264947f13e451f4343a6260d0a7d3c9a71f4d06363a9818c97bb2f748db528d80b22b4a945c72b19494a2601180b100b2213a93dc7370e5a1ce41fa94050d3529d61fe83fb14e949e62848542a46f1d0c09e9236a4bf1cec45985791b9d48ee8eb8336a433358417d81351efd019e06d8066a3ff343434d51e78a8e13aa8dec035088246f28ebc4071f9d474e2c191c58ab23f3a8dfc3a526092da60dd8603024206624f4ca3306c227a25a5c12102890bbe14382ee8ad704845b444db89b615aa58fc40f09e50e6e1cd8b1e959b2b34584809f1695218e38682fb10c52e962aa867696372c6c5d251bd8abe293a8dcc73905fe293a8dbc321026e2ea2512c27d150126164c28a2497d70c849e68beaa35f008c05a50d7a1ae0a428d5c0ff05250e1e17b8386a3371b745db518b881a45be17e8fce9eff1d047bf5165a8d218e28adc05902810c5617a8314a29306ec908510996a24422899c811028144c671481bd07a9439620690e49fe309340b48ff0a24f4a24585512387a605d431c511593da444e3c389e884371e3410d4ea18db63a82886c6470c923f3a885c5991ab5442611482b10521439632184191fb137d66fa91bf0a89437e7ed8070a1af403c14950c79eba191c19a4d0b8c8e342a862c159069d16ee55485bb150d42a62038d48a12717dc3bf508f806e4196011820aa08f0be41b8904d22560d32822d04d2792082a820c2f906e20d3a81bc5570bf21d2c09085f4a06b44ac819cea706a140c606c8618a00f4bfc5094fdf8e821dcc2ab873a9fb7162c03c4fd98e823d245ce470180461c022dbc5b713b93f3e09e8fce9e8f0c047a383929faf14149ee4f6186020eb47b090248f3b30249ed81550f393f3e09a80389f832f4460743158a9a0c542b64d1598924432677c1210281310690381c0984f17146774c13816618240cc4bd98c020c4a485c1bb1c4a242a573c6fb0dfa03921ccc39918260e645738c40873334541cc8bd9184d3eb68a691ce9bff37fc13645e986c628321c3c4950aa605a41c385e890c74f3c4314fa394460d844ec4f7f8aaa3e8a7bec7391ae519fe344867f25b92ca61ec8b2907a52cde59d8793166d3ade7bf8e8d9d1a12fc25e8f789d1b43942618f7c91ab3adc46a84bd09863a327bfcf7f21e613048734faba3b20662697c2ed051d329639a87391a5d246648c8ca49ac724646b1479d92321e722b1c9190ac50d1e48c8346973724645cd4bb192322ec21a1c91906850b6e48c82da921724644854fa792324f42624c9191891265648c89949f4724649464fa192324f627cfc91924f53e7648c93a49b4f24646d34f999232411245fc919117d2e7648c8b9c992b246464a4f2f92323cba7cbc91920c938a648c8e289b1724646c54c51923231424adc91912b533fe48c8cfe97bb24645ee433592320cd21f7c91907dd352648c8d48975324645d44f7792324a625d3c919174d0c1e48c8306936724644d9470192321c026f7c9191bdd36ce48c8db298eb246463a4c71923231c24ccc919133105d648c81749ebb24648984f51923244ca072c91901c93d2e48c91268073246401c4f499232448a7a3d197069d0c4e36e8e06804f22e418980269e870a9c4134cd38f1a334a79fc6dd12553cee30490ba8497092c365427b84f6384a79cd2191b253cde36e80b3052909ee13d88aa922702f4489805304e53cce161873a86130c2417d813e9e4717e470b82c321ad3c7e0d58a66858724641614f199232024c0a3803922463c56204871c9777246409b8bba8fa7042c3e94ec5821e2b925e7cbcf02b11dbe32586d70da21dbc7f44eb79f9e3a224c6c455212d0636320818c80d701ac4c690931f593ad61ee84009d43080414b4e978db23a5a74dc6d51d2f18047034e7d8dae1b2a3f6c5d7238d0626454809f0fda0622738c42d0dc63c8a13ec09f04f9363e6c792ce9cc308d47da4923822a248a729c4f9085d248e2f18170923324643c389229c9702cc9e24e2d8db62552715d23b1671359611b8ec09aa71aa46a7c7590e99351611f8ee09a071cec1c7927899a71e3c669472585721c92652c741102215e45cd4bcb8f0a35125e3c6b321892d1e0c3801284f7204c13d4a1f8a16329437c49b1801601c2014c029272917be22885648023130c022845107ba234442b8402801b287c008800c891b17bc2868c1e82970e448ec40679ac20ee2014d19b009a459c06b8df90ec2034c246802902964d4c0ea80671aca1a7c341879d041a0c742b192a68f3b1d8c2d4879d0e621ce44d8474985920b545e347478e921d1a58ac4f7097e149c9b780a48acb0f742b249b193622f2a586cd530f0e353a2b2c0650a024b1a2b1c7730e760d1e2b28563007100a6026935303aa046c8cd9167074e034c06b8df90ec200a41a3869f0d06033c2188ea723762c52014c04d22ce035c6fc86a1005201348b380d71bf2075434f8c6a88631ddc9b28292814f394c5a384311e7d00a68cd804d22ce035c6fc876101b2034c9a981d500ce00a46b2869f0d061a2410682f9069e048498192ed007231242b1861c805301348b380d71bf21a246b2919b009a459c06b8df90ec2))) (q (ReplayFast.packedGroup 6 0x3fa2312c69d0eb20d5c15984f50c4a0ba45f580d90e6e0bf48328bc88c4b07fc14487590d3a13d43a181410c4a1be4340858b102118961ab87590e9a176c7f4872f0c4a381a27ac2b3079a4ba41ab874324021a0c1a48323181244ac01681130242204413f82e301ca2fa421b86ef093211fc9b9844d09ea0a9c075924e9c933b642288eda829b053451dcefd0d663b9235cc1e9022e0d5c3a186a90cda08043358205192a392416292e90dda326408582e901c607042258e730e9a1c9c31a88a314de29ac4fa86b9147539ce31b86330efe1dcc63680708ddb1bb4727c3cd261139261ab8c950e860f641e886ed016a1d343938c4126b618d42258e4791460d7205ac5db037a18cc05a80790efd34a611d898d931a117c22c9094931b263484d4ce99ece117c7b24cdf9d123a3c2288e8a93372cec3c38b3e923f41b44cd9078908b3bb479686b31e4d085e9908edc818303c40d9407386de21143e692670f6e247c039896701823d3479882171e9d33767748f1d0d663c5a61bc36f0f9a1edc039896701ea3e3c22a8f8a986b117c22a8fd4978701e41e84b8387b22a9662083d0953b16ac230845b189a08fc82c4a3d9ae61cc43958889147a228a547c3710bfe1d0c35784150cd2381c961898122a201c41e5920926b6150c31c45098a121872546c10f17852a0e08b874f1a75290636f913b09d528f63a1831b140314449ee48e18d2e1464228851a915f2a0c7398f411e0d16ce55785b31539218e87b90f30d6642b2426c6d9176d1d3e1bb874f0b56364c1f4874d02ba1cac393875926361bfc4268a6f19ba3f1c53185871b2e43c2426c8890d52080433690690a7e228c225884b81c6220a3a7c37710c61d3c425874d0eb21bfc87c87af99ba29ba33fc3770eb220ac34e8da1038232641ec87af0cfe4e22425c863109a0ddc42586ff14de337442683771c921bb4457870d075e15f4495861b2326220c14483d8915f4d8c426488381b2464c727486386ee174c723931a8e9f0ddc3a1874f07d21d34395932d22a51d3e3a7884da77a326240fd1fb0f46207c190474f86ee1d3c425c759111212e4415869d0f5e19fc9b1482b8e8620aa33fc743209a4f2417c87011d4e0d440fc8575026a19fc8c084450d064bb2420c79318691d3e1bb874f19324a441e8474f86ee1d3c1bb86ed18824c22415cd6105f6063479247af86ee1ebc9b1870d112e218a3d7d04d05f240d23abd3270d511d3e3ba870d0afa4d3c49546ed86ee413417c875d076237e481944c586ee0c3e64c83d1021608720c6c64d0c9e3f3a08bc1170b56037c6c983e906ee05743a6875905d61bfc02b8141006a1124444818d19be3f1c8fe90f0831b06349b48f0a831b1b9468886ed0b5e34a208bc117031a2e0c187449598121d8440843f9951a2a7453f8aa50a420fe48e5849509890e0e87790e8861f045c562818d831a0c3c3a7418d8e9e1ebc0c6869d0706153472283858f0e2ada0c6c74f0f5e0ddc1c286a9263a325498481bd010a12e474b82f7031a0e0e3c38a9e831b06341c142f78f0e28da0c6c54d0eae0bdc0c683a3157a190437188e08f5f1e1c54744658f0e30da1c1ca3d08ca29020c6c2f70f5e09341c1818d10991ebe4e787af14010636441884103191d3e5378a9b070a2a2c2a68377158e28cc722874f156622bc98e884b192a28144158a448e9f1d3c2a68e4520fa2acc34e8aba870b4bfc8e34117822e0ddc56283772601045e6748bf50ef6176c3a683850eb21bfc08b8cdd21f133a65fa877b0bb61d341c287590dfe045c87c8cdf19d133ee28f8cfaa6d3118422d90eb12ae43c29b3cd591e8a0f62739ce7308a23c029b1c61b26b7038c1de48e1885a23823d7c6410dc61eba911c0c925d93396190805722c11a4e349835099a333943c48cd0a1df3c2422a90ee9d730ff49118eb8a53719b494d4f7d8cd619a47be8320a6a74c9c357534f8cd61aa29a6d1931e894cb63369069272a14fc6f653278afe35fa98fc7430eea0bec38686651e494c766bf820125194c6e1bb874d0eb21cac2ff8d730956381a08bc057028200d422490ef11121aa4784866d022d4c169828abe88cb1484232530987b24e241e953058f0e2b0a97fc3770e86413417c875d181246949ed8125023e12e482083510e7645663418bf09b7717fc2eb85550eb64564235867688cb0fe421684649b4b1dcc6dd4be18aae2f841f285f48e2f36944ca8b9c8bb31764844456f8e2e15ba920c6410dda49026ddc6db0e7e36ea97ec7731b753c167828f0b0d663b9a96fc0f500e94b760248c0d052d46be8d784eaa2e745cc24752cd8db6381a963c6d902312f862ab8be0a0ef07bc83b52b397520c82957c643196d4a6e8c58320977307f45dc510d8bc246e23e9ce4b0fa63cda7eec2951fba0a5a64ad3db05f61c34892820519dd2e0609c813319292c4690082b71c7d2c066e48c51171529ee5808b1103da2e020c6d1cb14fa063453d4e1b9a9a23fc8864e05826a04f47d34dc58c0e3812578c0e915e1342e3218d0a804f182401340fb81f6386a565c0e91595350e2868dc4947f03e451f4c5381e2314a5e5cbcb1a853a6e3b88e9a82f300d40bc4dcd8ef231f2392c3890e4933061a28cc09b6f066c6e6819d178236da061c777052e030c14a46c5871a1b12402c37510091ebe3aa87aea4c7) (q (ReplayFast.packedGroup 6 0x421a15cd3a30d9505de37c86871a6102d618f84950cd619943368205040202d403987710e861a1435685dd01be05dc8998b110d16131415c88b71356250a262c5dd07b213145a44685816a125433586650cda081410080730ee21d0c34e868504c6050489980350ed211243b388b71c8d1d9e4cb86951c8d1a1671f8fbb075e4e8a24ac0730ee21d0c35786a90c961d6402b9132863301041948f3c8573042c65540b580e61dc405a86af0d5a1a940fe82010cda19ac2ee82b90632381c24a826701ae038c67e938d1969125610281fd26261d0c7dd86fb0d0a158c30e42b9892a02d42ee86af0cd608040fe80730d4a1ab43b380df05721b2c3c083d085731a244d58baa816b12543b380730e860ddc1e880b5238e1d34394875926b60ef48a988df057219ac36540b5892a1d9c1bb83d10e86334c10082050cd602d2669c37700e6176c3198c671d111d9e03983cf0216378c3b386af0d521d647398cd30e991d9e100876699a70f3408587710e86176c3b4863320821dfc63391fb0da62bac354864b1fd21be4368476795d63eea24ac0730ee21d9c4cb86af0d5a1a949ed8201092a0f543c08fbb0dfa0ef24cbc37707b11d9e0398de30ece177435784c50cda265c65ac6f916911d9e1bb8767238e4c223b3c3771ce601cc2ed8769196a1d9c9844cb58ee21d0c36b938a9943333c4e749439146250a64ac7a325620f525ffcbff1c4e3b3c11c904897ff41ec6a2902a978f3b3c833845920c12eae10d89ea967b016421048b78c6a22da4b9d2d121b525966698a70887f10fc770495f80ae45fc39d8b9b0c8e082a4a1cb3f0f0a2cf2496c97912da257c4a1892d12ca25ca21fd09908be427a1b5c23b087e0dac3e687b712ce3db422f8f708e8f19b43a34b3181d6494a0a6c14d046e08e4782414d829a42945e390ca829b08ec0a64acf959e3b7c22b8eda959f116c231909a9267085465a4327a0e20c9c49986b31f6526ae5ff89ab046e08ec77d49ab9dc2090c83d488391063b824c8cee1213a116484f498da186430422a8ef085530a8c15582a92165235e4c68e48892b0dc424a48818c5a4c223b3c37727920be41a8834f27b6082c34e8bf080e701cc9824747a50e108226dc4f315c50b6e8fd920107a101ce444807282ef4f246779024817700d4011814080e701cc4c887650bba037c35a81771d2e2cc416d86ad0c864f6c3a180bb05f637f460c912502420504011805109b606f44d5826901c6150c2228b4889b71d9408c877d0d5a1ad431c8a8d12ba3fb460d83d5244631e46f8868d108a1e146678bab159e2c3a05dc0730eca037c16d835706e21d1c3b388d7110226442ee86b502ee3a5c59886ad0c864f6c3a18c9504da02ec1fb86691c0e17dc3b2878d09b6328205dc76501be177408c877d1da60f3c05d8ccf23a93b4e31c8a8d0a0e376692e83d4992b4ecc36d877f1aaa17dc95384e49693228c8e44b31863e0b6a0bbc17700e52c0e34593dc959f313411c8883a132115484e42db80e626443b286ad0c864f6c2ee80df0d6a1d0c98e8495192a09b4567832115a60b6c39c872d004601640288119258e1df44418639037a05248e785f516620f449ad84452445220e190872d0e721ad43a18883199e0f441ec92e516923e8c5ff8b0291074a441e982b3110611144518dd8959f01cc4c887650bba037c35a866b1da62b3c3148e06959f2b3c76e83d09dcb035c0e04edd9da601cc4c8931d192a1d9435686430bba037c35a849518813b4e1ec8acf80e62644335931d192a1d9435686430bba037c35a8ed31c0e18a45674ed3a5221d942ee80df159f1ad424a9308870f1e348938b5916c22b3c5908387169939ce0ae82f919c91fd613f87f49ce314146ac4b49a3264d3422288a296870be408bc761206501ce08b835700e60fe602592970102041c1ec407380e61abc356811706ae1d0c1fc83210e1a1ce4399872d05b62b4c2ee80df263a008c02c80511bfe26bc963877d22fa052431c91cf037a4c8c5988ccf140d2cc617480e30c390b6e190872d0e661ce4321874315a64c7400e802300b225749638a8d07b20f4416d92ec87f301cc357811706ae19ac1fc85dd01be1ad48be8e070c520f6246ac68b172e46049ee43f980e61abc335866d25d213142ee80df0d6a2fd48af8e070bee29c41fc8ac4892b1d0c24a44c58d5e080434a8a8d01c6356474b85dd01be1ad2039c889098a39cc35486ff00e50c3e121824104764072039c11706ae0fa41878655077e045c1ab832105fa2e3c11583e90e660c346608725263a176c5698e97004600ec02c80511da618b422491cf00e639fc10b88d504662d245988b4d1ce22d0a039c62500e53b4e546863707b13a061198ed304ee3a0273fcec91da239fc75e8ecd1d8e19d40084ecb848208ec7fb8f532052408c7f0818715e93afe7658ed10d663afa745cec91d9a11447634e73898a0fa42ed8e8b019239ca724ce491dbd3a3e16083bc9d17045c1ab8ad300462e3c1f485db06421cdc39687330e721c343a186b91ce718b464c46b9a5ca4d6c5e44625848208ec816901b0d66409a262c11706ae1ae43ac874d0bb6131431683d8898b045c1ab86b90eb21d3426281170d7203241ab87590e9a176c34e8625193218cc7398e0705123a2618e8bea9ce71d64397873300e2339437c904123f6) (ReplayFast.packedGroup 6 0x370c00c84a91cfe072c2be832d043e20249c78785075515f678784511e2115ee8fa91c28953115422f90ff1f1e3fcc809832d128900665f488d70552102466f8f0d1d523ba473f885d27be04540c3801888133f0c07880c10fe61fbc9928827275a20a2202c4551122086a1b5c09f06ae0daa1a1c31f013f222404f41f7a32e0d2a0bbc853155a148453c409f82ee027c03981f70d5e4c4c94d827283ef01cc19082fd0e6e1cb439c870d209a1dc43a183e9092a174c2bf857d04e6319c49586a90f9a3f3c0fb86f90d0e1b4413392331dca32620fbc7370e720fd435e8fe882ef07dc04f877100e605dc33686af0d52353c204857b27a505de03981f7013e1dc420287cd0b6a1abc35286ad06861b4c0fe81771f9e0fd425493310d5e1ab40bb85df0a7e228c99b46cb856e44647dd45b583ee1014039809f0ee2102435486d312564b0c2ff85b522ee1d322dac09f00e607dc20284090d5207f43b886d3125617fc425844b25e614fc48982db0eca05741df830d0ed24c7c36583d10f0216d2365c53f1bc616d699b8319915e1eb446b83190652261466f440985b61dc432587591a9e1a7441585d3211e212c5e4930918820f440858aea880b01cc04f87710e861b5c3b3836e83ef027c03981f705f21dc435786ad0686262a0fbc2f90ee21d0c8e3875d0afa15d439d917f18ce1914822409f880a413403985b50f9a0c8404f918b03ee17fc3998e0705fa3f3c20486de864f13ac0538a3501a20ca419346258c4a1d3c11e89ea813f07dc202904d0e1a4c2403983210e7218b46b94047808e1b2c4f34047813e3afc66e8da9042e011c11983290f7d027e31289d30f1a027a24ac743103e4b941e84169892a3b5a04fc0a70652272c53f8a07013e33a2053c0a715e6318c5d78cf1049a05a47cd47fd9f4629c23d6ca57186a1eb23a7ca3b1ded10162da8073080a1d3c3e6894300e610142bf874322a51d3e202866d00e610142bf8d930d5d101603981f7080a1d3a3e6cd61124d1d3e6b9872b0e9a17fc39888551c0d1b2e5188361158119fe4628b4107a1101603981f70ba616d42ff84cf0e86101433f88e70cd62604440467f8d5e195433586ad1c0e19c45a185190d2e10dc008868f0a35133e9749338880b18dc1ec83d305661a520fbc0730d960c8417e85b5209a1c344938fcf0e6607dc8c5858108124a720fbc6cb06421ce403981f707d2160c3be811883ef1b2c19087390e6e01cc17e813d0b6a413438689271f9e177c3a187330afa1dfc267874f0eca0f6c136815d0ad20efc186884b0cfe1b7c05e86550d3a112c11581f713ea1014741830f13b11016425929107a60acc5de8703166e0db67658e811cfd07de46b83191d16337c11981cb27be07dc3fe88010f9a1f641b6832914ae3a8c26184048cff1b2c19087390e6e01cc17e813d0b6a413438689271f9e177c3a187330afa1dfc2678e1b0cfe1be42758a41241a265a33fc6cb00e6177c70d86a906420bf482687390e6e1d0c399872d0cfe1a123d6c7ad1d3d133e29f9367099e14141fa441f80b6107a18cc8d71a520c62365c6cb00e616d440a463b9ac218ea40ac84b0cd64baa365c6a90d96225c33688148b6716cc4454a838e3a23fc7a4494383fa22de2068fce912f1b2c0398d6d0c2d1b2e2da80730bbe1d6434e88970d960f648c986148eaf235c11b8d291dea2f8c2288ef28d9701cc2da85df0d3a15fc3ac889725d21b2c36f813d0afa082c067892b006e3482365c605112e1d0c09e8575041600dc8bf8777109d16d603985b50d961d5c1f486ac8d9701cc2da83210e661b2c2ff8e5d116e2a0a365c0730b6a0c8436586db0dba2a0c2ef8943132e0f445fb8725051d2a0e1f486ae928716d419082fd209a01cc3d182e10afe250c04c86f924f63f3a3a7c74f00e527ae3128ebe928701cc2da870d206e185a46fc78713d91b2e19082fd0e5a1ccc39c870d0e86355436582910e4a4ddc77283d68d970c8409e87370e660b8c98393971a9a3cfc35745b78b6e27aa2dac5b504021aa22dac0730d9616d40ff81f901323f3c1f28f491ae622de2e993528b6b1b2c03981f901323f3c1f285b525d2237a2dac07303f207fc04c8fcf07ca3d244a185df0b6a265c3bb877d116d250e6b6871d15c6464c1ec48df85c60a240fc80991f9e237c96191b091bf18148d346cb84022054365857f00e5214e28f852514f91b2e365820100e6214c3bb877d07b222dc46f8e5f0d5d237e4738072916f07fc0fc87430382034c0c68f49063a160c39d87590bbd214e36581f900e61d0c45b85ff0ece0f641e889810e624d544298c2b1ae6435c31b84e8916f1b2c0fc85b5040220566a786ae8b6b01cc2ef89970eb20f44772919318ea0a4c9aa882b185516ce2da85b28ecf17fc3bf46cb80e60a2410086af0eb21d342e9836fa586185a1b5ca8326090c661b787cd0f6e0dac61b896706311ae676d84531db118ce7d28fb304ee3cd2262c53f102a3e7c9d040b5816a3b7c2309096816b118c22e8ed880e7222403984c50d5e02d41398dfd1d362fd2262c0b527b6413403987710e860ddc1f483210e1a4a343b485db0e721cdc5698273003a008c35484c50c6606f46338ae70d0a1ae437c83d1192e1b42342cfe925da1e8c1e844c5816a0ddc386904d19324e244cb417382e62dea24ad08308b2)))) (q (q (ReplayFast.packedGroup 6 0x265c1e88ee5038249a41de80571bfa44cc0a08665182e4f343548c4703e629b45308a691fde297a0f9c8af11ae1eb4352832913a505f6008875b0f3e1d0c0be82fb00ae44cc0a08665024234dc9e6417d8e8605f41718289227a4e2464c417d80221d6c3cf87431c2205f435482051ea21994335866d0e7624ac5d4860b0bd6282a0bec2db0eb61e7c34e8beb0e6e152434d40738952072c008879f0a7e0efc186870d27b62b4c946802300a201cc34286a91afe09cc425826d096605f44cb8ee524d21c0c0f989d914da189450d41f3915e235c3d686a503e60ca457f417d895200443cf928d0d5235fc425827306420bfc386817d27b609b4039853f061a152418c8ee50566326218cc79f15a6008c3548273096619540288765077e0ba40859269063227d44ec8a6d06da218c4a78e8d07551a1619087370e721e7c9ed870d0eb61d0c342868d154a265a346c79f15a6007438685490d1a38a22a4caeb02164c221a1cad3004621ba0e5c6ad068600443a186af0c86072c02b831d03fa08047088d1483971d0c008875f068612a4190873902de1abc37681ca85533b341198ede83970bf438686550a7e17842df8dfd15a64c748dc827300460144a338c970a9212cc15487fd03950aa605a8ded055208cc11d8ece85530aa488f8f93217a446c3598acc8ddb1ab41a18011027a4864376874f863a1c1695786ae8ddb12a4357832105fa004437684411f9e269c49346ed86421cdc09a80110ebe207c2aa8a4f0d3615fc99382b504e6519c38246a58eae22ba1a1c6ad00221d7c1a184a90e8617842df8dfd0d5e35fc32187cd102244cc7a8805700a2293c39d82730d1e0f4439289ab19410d0e25486ed0d4a0c7417e8135095200443a18fcf0d5a1cdc39685550882293c2bf86af04e60d0a352c4a906421a9438fc2010d5d1bb606981c107b11a9609a813d00221f347bf86ac8d1b4d6c8c98c988bbf0be43a185e10f3917763af89950d3510fe02c8bd6816b02d421f45b794f21e3c53f45b58b6a16dc230846321a516de77c845d1de516d64b98efa8b6706ec23f857d0eea4d2c25a8e8f0f4d15f60cd819d078a2f04226457b827616fc35a4567a6b6186228fc639021e1426283854289530ddc253c7a51a75128e8d08a4f006a48b2158cab307fa2a2a0b7c2b102dd10263af919d0ced101632286d317610eae4998c22872b1dc43258d1486e307f43218d1486d71dc43258cb683e73a0c1b5845f08b2434485a81f320b10dae7418be31d5607cc5c442c3806a1082154c2a90a3e14945a642a996ce14845a240dfa09a1c341de401191120044154837701be0b0c09d85db199a4b841b591550d3a1bb21b5c01101be0aa41bb813b0bb60dc466692e105664dc400880df05520b0c1bb813b0bb604dc1b892e10c1242ec66682b3063a04c471281bb0e8606649818f7717b20daa1c3c38515650dae3b489b912be216427542c380220aa41bb874306d606ec30192e1026e0b0c1b882ef0cd632b21b8d04d06e10b0e00882a906ee0dac9708e2501be1d0c09881370586413417c82ef070e265435442c3802204dc09882a901be0dac1bb92e10c0638940dd874306e20c741778cad05121b7c16183878ba61da49708603037606649818cad0e760a2484785f10acd0dc61bb8ccd25c21c349c4436b8022037c09d85da8687488c1e842a98022037c09d85dc81bf004406f837707d21d344858727055219ac49585fd22ed0aa606f83771aa5086e3a1831117e9072e78490f520a242bc7c0908904ee07d206fc01101be238c90840df8d5e004409d81cb0376180c48583710a0e037c35a8e971cba150c08181990c0606ec30e817b1da5072e008813b0b5a1ad429f86090d5e1b6470341118a0a151a05ec53f006a129c92b84a323b23ef204fcce71972148c66a401191120042039cc951dca089a015d3cf224900660f38d630d35004604f83772392027c00c8377002207f4357401180e6027c008857f0b020ddc3578669017a16cc01540bd86ee1abc3348e070ee22a3a015c7430055004600c82fd006e008404f837706e201cc35786ad0232306470d82730efa02f41b580111ada160c25b811103ba1a3c88c88a3151a1c7c1ca81cb04362a7474191de8437333c10d8f1b1dda21147938e91175a3b3a10dcc4d047e28ac50141cb8b6e333c584838715fd044604f837702321df403980110b06006401b86af1ada1ab4330811112ba28f45fa41118e56228c284869a8023027c1bb86af04e60dac0398e1b003200843568c19017a04643bb86710cc2195417e87430bbe15d47ad8c790d1a1a2c0f3821b00222a3415788d705d2039c088857b19bd044611a857b10523d6462b8f56802318ac46b80111122072c11c845921a5004646b8cdf1cfe08c45f18ef300223bd200cc09f00e6044400c421f94de297c2918a6684331b4436f41119c3e0ddc45b86ae8033027c1bb91c9013e0ddc356874300e6387c357834302321df418d87770cc204f47a4873b0d1a160c2ef813511aa3f3c1fa8c7907b6386c60c80bd0ce209cc32a837102b60dac31580190c5a04420e5c8d708aa117c7c7889117c6417c10c91168223056c3d688d70c3e418c1df83d5022223b428680e50f0a36cc14c8a0917d23a0c2028409033a3f0a00cc7ad11ae187c83183bf079e0f248bc82a911da) (q (ReplayFast.packedGroup 6 0x33fc8fc8c24817b10dc22080bd1b9a0f9469a40bd8a361de439787750b0a14645058c61017a1a5a0e5c7730ee2519c84780cf257a162a0becbc30326265a0b9c58f06a105be085904d03d200443b18047095204ec17c93c90e8605bc10089b902e6026426c86af1c0216ac354912d02fa25b44ba89711fde25e20bec2f902fa1a0c45e854b121a241c488922f122d05f63b1921c82e7042c17c8011008e12a43a1904d02de080403f91bb0d5105be023810b02620044254813b209a1d0c0b790c71c2205cc4cb866b1b1105ce06980dd0a8e1d8c17c85e10cca19b435688bd1202228c34785a106a105be08593c9209a383c08593c905f200443b1804709521d0c098904d12be033c39a83510b36471c357410b808e12a490881bb199a48fc0238011242212a4726860301be397435740df8e8638949708ccd0566242c174810116d216342c980df063a257a068c5e10af501fe8db81f9177501ce5168793146501ae5308a5f07fe29a2023c4a9002201cc72680470e660c8438f806b0952011c399832100ae1dcc3b8877500e6004472684cf191610dc5e184990d5e07f4a338e1101a201fc8d08071076221ca03fd24d1352491439387310c3e146c03f91610dd501fe0328771077e11fc1e9857d01d6061ca0181b10dde1fbc2808f4280d712a40238733064200440398e4d0e3e12a4023873306421dcc39387710e6201cc00884cf03964684035923f07a501ae93486ea808f01cc2548011008e41349e4806b07b201fc3b182f90e862f64100810b181233942b086eb055214a2085d237184d01fe03984a900d60f4400880470ec60be49e4904d0e8601fc1a881d502162fc43218cb72265042e023904d00221d8c25482f900e601fc895835080ff0044826876305f24f243a18ce50aaa309c4bd917f0cce082a035c011008e1d8c17c904d00e612a403583cd021601fc6138bd9040248da035c04700e612a4008874300d6042e3b182f9279241343a18c092266339401683511682190c13686111c5101ae2e285ff184e085c59a877e808f01cc25480111c9a011c38f806a81a322dc613406b808e015c18e87cd00e612a4008806b0686029e72686ac808f011c25480a71cba4c742c08e04814f01cc254801100d73934357404789520c8417e872d0e721c3403980111c9a1f3402383d107b212543c092690c1a1bac21f86af1d2e09cc8a086ad0d0e01cc00884a91c9a05f40a68baa808f12a43868e4f09524514386832105fa325c3a1872d0e7205bca3387cd0e6e01cc0088e4d07a649a408586eb05d210fc14c82b5184e44cc011803b088e4bec74b8a8d0caa12a4190873700e6004438683d3180e1834396873924d21bac6d886d10f9a10fc726830d02fa011c51a8327014e05cc035894f065a3422023d1c9008e253c431897d1d1a27dc06890ab08be3b9a068c0d104ee08d47434047808e19e210bc5c50bfe147a068c2a30f7e034413b86b31f0505f6254801100e639349b040738952004403987270e6612e4190817d042e1e7c9ed8ce51ab60d445f886890d3a13d40054217895201cc39983210d5e08043b9884b0c3108163bc87730eee1dc403892b509b505f603984a90eea05f20e5c0710ca201e48fd807c80e712a4008874303961d6c3cf807327920be49ed913319ca34cc8ac835080e712a400881cb0f3e085c98e807300b21d1c94640738952072c10b80110f3e01cc36c875b0e8626bc10286652265085e35484a90022072c3ad879f1c0201cc3a1869d06e21b7461f82e306424f5c9ed81ff05b63454194864d245a0bfc4cb934d042e0872171c073039600442548371187e1b743ad8e010e721cdc17d82fd092a0e540ff80590162355414a8297055e0b8c26284eb1d8616447f4439580221d6c39b879f0e8644ca1b8c69d0f3e2fac17d817d82fa2e0a16dc09305b632f2194c8cb0729072e0e5904d0e3e00440e593c9209a01cc254876305f21d0c1b8826d19ca0ca489943718e86155409a917f12be23fc105436d8126026406980dd23cd0b6e04c80d301ba4e34275426d85f22faa10bc0ff09d505360a6891f129e090c10b41cb8d5a01cc0e582db012e024c6b08927257209b216dc01105b601cc1d58057063a1abc1a1c74306e1072e03981cb05b639c42a4836d084a0d0c9748057077a13aa2a4c01d012602646b0892709d6269c45d43bd87c622ec223820128cd0d0e254834286db0b6c0e58073095200443a1875f088635641d592e900ae0c741b681f904020e544dc93a686db0c743af836d17d50eae2548321087e4b1c357436d863a1d0c7a8895f0e76047c194c5e11a150c66a338d5885ff4ba49db84ea85b70bfc16d86ac85ff358449389a70d5d0b6e00881cb09520bfc190805727b60b6a17fc0110ebe443216dc75f1892178433b426d9ac209b449341cb80e61ab4008874f039509b636e8cbc8397386c3574073895200443a18073209a4f2417c876303961e7c8998ce506a21a0c33f41cb802201cc3b182f90e86072c5cb886f002212a403993c9039609b43b182a985f21d0c8998ce50d2509b617c897b026a2ecc35741cb8d5a004403993c90952072c17c87048397050401685de80e712a400881cb1c02164403941f38552090411d902882fb4a449844073839600442548e010b561d6c3cf853f0e8601cc0f482db02fa) (ReplayFast.packedGroup 6 0x9569089115128a0d5c3ae874d0ba6175c2d58e4d0e7a19544ba89db143220142a792e10e0a1efc48480b30836095428c454f8a9e15b443f8895062a27bc5f7431583de0c524f7cbd31bba2b5a4edd211222a276c4ba454f8a9e153454849db86ae1d743a685d70b561e1c539878706ae39344f781ef143925d690883570eba1d342e987fa928b0d5c3ae874d0ba639344ba835705f219544a2497586ae25d42ad878292eb0d5c4b6c75d0e9a174c0a1495f8eba1d342eb80110ba6249a4a2ca3b17d51e0e50c87870c7d156e402897483db0d5c3ae874d0ba6175c72681ed1432276c3c38795191a257c3c141ed8eba1d342eb85d30b563934402896d03da2c4c5aa8b21128a156a4b6c78715fa25b2528c78716ad27b617c875d0022396435089f6862b2a6c18a8a44900b1dd4402463f93da18fc50e4a418f0e1e4c55847839d722c9a0f6c1ed0f062c2a0f6c1ed03e22c4a501c2f91476280a51ecc0f118a431251dc2f9171e04dc09880cf181d28ae68c8a0793c229441b18a1094074f6c4fbc9f717e240ca4fbcea7069d27be1fe8eb90cbe3e2469149eb836e2e444f549b9a22a0c3e4dc830e93d70f444ac946715c9037e3258ae701ca037c34d4633a4de08ec31949d39fee08ec756430f861e359475e49cb8bfa185a4dcc23d0466090476a497392e626e20f9c21f03e526e64e781ef13dd26be641878718fd0c161828d3e900b0c041d68805204925664ac91b4934f174c8e349878eba1cf439a87391f81261641481391a9125f62a685af1c89014e02993aa92f71be44c384f092f32f142c1409f813e351c67d8ce692eb4b8466692250e0925ce0f8924892e33ae418a8c5a92db2cfc5ab8eb916b5257e32a8a7a90af215c75a494596760ff45aa4943821213ca49cc28718f924ce17c802d00ce4312493c76105f21d0c6048ce5024a413c1a782250d121a3c34192ed0eea0ee22e3c0670d064ea22c9c43d0b8e04d42c99031226e459c30c848f080e460248fc3ad1e8d245e6158e3b06991b3e97b86cf0df6307a489c3b91e41241e1d68e7491ff42a47cb48d58166182446a819884b302cc36a86090fa63cdc725819904b209745b2812105da390c40684f291cf02cc5ec81bb1b991d465ba87511645236626e84df1b9a0c422d8c5b1096923560908cb291973f24659884e918f12042438dc8912f31ec49e488b806e3f12440c8a51a3d21ce5ec8bea90d714dc300840f0ba20cdc31c8859241a13aa431c81b118d09be1378fdc80d729d403545358ba217fc1e586390dda14d4654852090bb395c92a858286871cf41a14855882a2a0a202d3130809214e2fc8be0908b0d6c83b482b8e6a350a414c5591e29207e3bc87730c2e18e429a861c902b034c898480980a23c62400d33f1a051ff62fb86388edf1dbc62e47cd833636e23dfc70505160c423d6cc7b259d1d063a087710dae1d9a3c1c1ef170d172e21e85cb0f051e7616083d48f2f03646d08ca48a530554294476581de2c522dec5070c7109be028826e85c70b8c2de87ae8ebf038c1dc47578aae301c66246859c4a3d2c34247519f7e2de23a7c7350e5e33b23a4cd85204a2d447aa834a8e3f313c03847078ea246d2382c1bb0c062da47d546ed89024a12375cb8127651b9636987710e7e0c42352c107052d14866b6861c8737335c2908cf485530bec1cc842d073509be15480b701ae09ba349c0111ba51a36323864917751a162e588e28cf345e41e483908ccf34748254235a0e640ec11a8eee8bbf1dc4799436993c60da452942cf8bbe0b3a32bc09317fe195a332cb250f2a2cea32bcccf1271193604b809301a6036c69743ab87562222312c743125d182e4a386388bd7224476d82311de9177e3a48caf0e92177a17ec2fd1771179672083d485df014c17745df859a2e8a2c9ce1723ae35b22c7c22b1c424b4a2c6c32103f23f3a1d5c9150756459a2bdc13d1efd158e304886a89eb17fc27a455f8abe1e543cb8d4085b70b6c01c455f99361e4c651402ba7b600aa2a9c5530bc9152618d925e843f05dc10f4513a54e14240df4077807e01da1a3c051028107de0fb839285b70d1c16d44f5a54e06fa26dc63d0cf5133e8b984e882fb1b540be44c5881e429a1ffc3ff1f1a195a256c1911add12a621288d90d91125628a861c887f2b0456286e515910fd6808901708be3aea1dec0bb16790eae29e8638837f06fc31c4395827a09b20b7c3ab072a05ba1d5d0fb1e1a116c87e439588c2114c78743718c9633f46f086ce83ab3acc0ea90088687157c84842e385c63444687432981ae03643834327852a065c70342fb85f631a217fc023006e02644d185630ee22b8a17dcc1507462e1462242e39a3632c468b42db895a0fd2154d30d0521027e679809e84ef2ac43c98ac684db3d2491d426ba20642c43599104842f1dc4135420b8ee6424a0eac4552015072e78f8a4882fb1dc45db416f9e261154880410b8a26037e28586d081a3211c4a640bd8f1230ca023c7871465004644480110e8612a4023810b017a06ec712860325c233341d880d10eee32b4080861101c90346970904d0e860c4414480de817b042c8268011008e12a409d816f01a205f43b9877102621d8c17c93c9017a080434e94670cfe0d342c583b126060f346388ae2817b1de435481cb04e207e414380bd2302))) (q (ReplayFast.packedGroup 6 0xd5c9e4904d0e8646ec119c1f91a2a00e4341830481bf029c10d818105f20c54008843d06ae1a849e4904d0e8646ec3b181ed0c4a44ac82393cd13762fac39a855d209e241c7f183b104da47642cd80df28063684a339167046626ac2dd8ab484370d5c053818104360da43b182f905721dd43b88d9b171e015c180837105ce0cda1b8d167005224a41a643378ee21bfc24c84b50dde0cdc1e083c7065611fc9068078866f1dc43ba8b1b17421b9c6534301971e0be43b183690eea1dc46cd85850646004433f91bf089e0c141a6849709323d744a683db0872146c280842f258221c215cc357014e086c0c0843f04ab015c0fe84190669086e10d818103da0d5c72d82e08437060405383570022396435341f78cda2e3a0c0cb050302029c008869f03da4a3c05381ed030200443508b0c83031e94053818106ae2e3c0fb866b06ae2e3c17c8131147a1d74393821a83ef0d5c5c782f9026228f43ae837083031e94216833706ae029c0fb843f0cd60da40fe874317ea082c33f830104aa06041d887810572211c37f91e315f626bc9b08ff106f110fe0538357171d10b619b8dd286d308045c7433783ee029c1ab875d05f227dc0fe8b8e84672dbc3c28b6c83ef029c0fb81ed06ae08cc170c369156908ce17c875d0a9e04d451e8b8e83ef029c0f980110fda1a9a0f9c357014e41340f981f903da27b45e541f380220be40f6835717d61a145e541198dd61a5419b41178e521d3a053c0a7022e07b466586a312fd045e90880a70fda321c69d40a783e6029c1ab92111c9a25fc0f6865f0e7e1b6c08b860325c226041708232822f07b41ab9211014e393432f897f03e61cfc36d820b04aa050c36d856d184e2f9c3a0866d027e00cc13740a7814e1d8490881f303da0d5c216865f12fe1cfc36d8117199a0d641888ea70e660d443d28689087e009208bc0a7085a07cc908814312fe07b432f873f0db6082c1ab81f70ec217fc3a0876702321ccc92691e5078a18fc3a48499229a045c25b86890ca201c401289b10a521acc983847f190e2be40c384368e931ccc9b289170066303a31fc7330db61d844608415229a04fc08b884f023e1a24143800b069d10b60f683638d3a0e1a053d21106ae029c35681f30d5248441ab875d09621d5c6028e2d0dfe1cbc399874906c6090450c834b0c7e10b43738e6c8e931cfc36d86031302369497081bb05c2375c7538749050e0d443378da304511d5e1ab896d24211d460e782a30e291d2636e80b30c1232b2342c5d5238d191e36d82731fb9106639f87350e5e191c20c4529879a1a121cdc787073510663b18ba70a5200e208cc6db0406106408c46eb8db619240fd866e8d2b1cd45ed8f488d0b46ac86b465fa00e2ad2320c7730bf63cfa319c96f12250c163b183048ab7105437541f3990e07ca1b1c9dd141e0d8c52641f383e61e0a120c9e514aa0d8c50a42338c1a1844382810101c907ce69d81f3077e15c439f81ed06ae1d7472691c7100a269c34e87ed0b56197c0c2860303764b84666855b28ce450c48483b10ee64bf46cb80e50d2a3e1436986610cd219ac080817924422f3c0cc81450be200ec8e6873b05e21904120823311ae1ebc4fa86331dc519064f389e50c82237c5ac8b3b100e2d5232fc1f3134e050a2b8c1ed070d15b62e293b489631d74734437183da2c320f9c371096207ca1b8c78f03e707cc557879306e112c6508836713c10ae632282b886e307cc562436f80b600e20f9c1f314550d2e2b689d883e707cc34e834a83e707cc1038dbd041219ac8e385c906dd0c6699e920a83e70d5c25891c70e7a15c41a586a306e20f4c1ec83b105d204042d889091a0e0c640f9920f17e116c630486d919590dc6258834b0d46471c39e894b036e16c4a33831917222b9484687331f0a0dc2119c233047639fa2d8c57106961a8c39e91c712960d5c1e8857b0bb61d742ca874f16c605140108bf1137115ee2d884928483274c11982411d5d15c61ab84b1238e1d7439e85c90baa181c354857112120c644f583d307620ba40808cad0aea1ddc36c91cd06e115c68e386070b9220141ab83d90eae471c2e486168963050c8e383571096172430d43ad961e1d445be437183e6341a1a5c1ed24d909b67d0813702622e3c3b082f90e86423c067904f069a09b41a5877507720b0497d434b8ec2167c5cd426d80220ec434241ff971e07e40ff826d0d5d0c5609a857a86033a9c1a540df81be1bec0db91b309620dc46c783d884ab0eb43a487611ec107b63d281ed1a7507de180891f1b0a0eb43b08b5103ed07b63ae835724221d342eb81ed00222c120f6c78324220d5c3ae874d0bae07b412a85f70ba616ac72688050ae2319c3fd8315141e28344be8a16862b07bc18a457186ae48443ae874d0bae20140f685d31c9a15c22f4c76f0dbd15c63fd85ab12e60c545078eb914190c5618a878712e22a7a0f6c3570eba48443a685d703da00447b741ed83da48441ab875d0e9a175c12a85f70ba639346338571133617a43c38b5b12fa2de22f4cb5912fa2dda0f6c1ed242115c65288b548adb17a4524454f85f2280c4fb81f9171d09561ab875d24221d342e985d70b56393432a86a9128a09544af8b8f180a07a42a78571110a1f942b645718ae23ce48e083fd198515b6709865f07fa29b22a7c011191d) (q (ReplayFast.packedGroup 6 0x1a743ac874327ae4f6c444801102de18045ec877f042e0b9c0ff84e3224a306c39d868303da2ffc4e7826111be0ac20b7c74327ae02ec4448011046625746b78121257625842838c1b0a3e150c39d83bb0d0605bc11a8bff11060a8c5998fd31e361eac86a4235815e0bac1cf804684672224451868f0d02037e06f844480571a743ac874327ae02ec9ed8889002200ac0e1877b191208a44ae82a3137e4edc8ab939f17fd08a60e188a307ea1a3c22289bf17fe083e071942680571a743ac874327ae02ec444801103fa00ac300831303fe257412041ed83da02ba0ffc8a304661be4275402b8e864f5c05d888900220edc01585130c1e111411a402b81764f6c3a1877d0bee45c48c2873b0c9609bc01541fd80224cea00ec011003a22243ba83b700e2124419582a90e210076008837d0eda00720fac0db01a60bb200ec1f500220df40fe831f063604ec06d8031089200748f2802f04560374069809705da19343548657262608a47dc877b0a86180c0ff41fd80220df43b6831f063607d4008837d1ac200bc00e91e51c3a385c06e80d30e861934354931310aa24b42a1820f03f90a8e808901508aa3aea0fac1f50d5109ce00f82c284db0e9c352808484d31d0c2a4421b935a3d120fac21b027607d4008822906f909469088531224a062c8b2422980b20c6c3a1876b1f722e5210dc1f500b200441be8743041e1dac3319132841f1d0c2c084ab0efd07f6451876b200107d6008837d0e860c6c18f888904e607d409d8fb9026204dc346876b0eda3e9c33790010efa07fc6b581fd28d24a0c12041fd85ce1bfc3d789f503fa4a0c1db8399219e415c13c8f8683ff222445189f524221ebc17386ff0c72062c3328d6f076e0e6488290cf059202ba0fac01106fa1db4008831f04e6222418d8743041e07d4954853f1c361b649ed877f09c217ec9e78d6f0c8e00ac0ff41f5841e0c7c139888906361954008837d0e861dac80086ff11461ebc0ff82711c0a1bac3bd822b223e3cb483581f5214507fe444801104364f6c3bd822b03fd086e139884d1ada07f2107c31f063600441be87430ed6083c112821b201a1b6c7508295055e2d9210dc743044a0044114900104e62224173821b0056082c33085070e76150c2f883bb1ade08d2015c02b04830edc11ac9d702dd086e11286ff0f5e086c4fa42258db244a210dd3db25aa089410586610a0e1cec2a185f101ae0eec6b78269043508a62ff884d1ada144a107c011063e09cc444831b041e02ec9ed8449114608a436d92cd17b212b4137422980220df4119831f06361dac1144233a41a2b7c96a422993ea004417387af0dfe4f6c11588890e8608942fb8639037e3ebc1dd866504d208d486c83991ba9089605d9171005637fc1db821b87323754859420f9ada13d20ffc1c305ce07fc5ff89be83ff0b9c758866483fb29b45358a6314ca29bc2a98a5e83e7460c8ab41ed8f2a2a2c2d78a9a838f17ac82141818896112406c92a282a7083c1c141179ef63a1c22a8f7881bf145425040a780c61d42044c0a701b602243ba809900e20ee406f801106ae2e3c0698093003a15c48b382511fb5037e053857102a6029c044809900e2034c049801d0d46037c0408fda81bf029c06d802f0d3a08a2044c0a70ae2037c044811705f20d5c3b08933131635842cf8632822f0be405380dd01b6034c01683571312019c44e408981be029c2b883650d3a037c05383650ae24c4c06e80db01a6024c0448031005a007404b802f012a0d5c381898922ce09041768a19022e39343518a07038e151c1a589c30a4a1b3488b90a1217e3cac7fa90dd1f2a4064032842b054608ec0cd82752525045e06f80a706ca034c06e80db131215c439f8357131e25644c3811721c20ee206fc571014e00b41ab80df002206047128c090ba217fc7be8e068303037c0538357005e27b44cf89a081bf029c06f815391e224841b388f681bf037c053801d005a0d5c3cf814481bf029c016801d01be389409f40df814e037430d40a7814e060406f87790ec60d5c17c872f04361dd40a98b8f03fa07b40f9869f0022249c5ee844103fe47fc1a641ff86ae029c17c81810ec6037c5c7872f00ae086c3ba83710ef2054c0fe81ed03e61a7c008836905ce12d4493813117ba11048ed83c50cda282c988851b00ca1dc46cd84990536023c19182250d120ee4377832b0a020f040d19391075107ce45b85c523a507b605381810436037c3b1835705f22e3c02b81530d3e1a741b881ed0b7e2fb20f6c0a70302086c06f876306ae0be45c7805702a61a7c008869d06d20dc409d81c308fe0b9c89084b50f0a0b3a0a9c357030207b40a982e11c9a157a0a9c357014e0be40c0876301be2e3c398805706e21dc43ba821b0ce2161400886a1087a146c11981f9122e12640ff815319ca172c0f941538022113c1df832302622eec8ed83db078a10cc432886723124e3c91581530752113419583490faa125a0ffc1ff0b2508ce008843d0ec62e3c02b93cd019e411c99485dc81bf086c0c080a706ae037c3218335171d037e0c080a705f21d0c10d91bb06ae10fc02b823303da029c06f821b03020be418a8a87087e015c17083571c9a1d0c9e682e7019e2654827859b0d422224534826d135616e4554426d96561e545b540df81be029c10d818105f2) (ReplayFast.packedGroup 6 0x2cc36d873f040204c47508f370d1a19bc09b82af0822102c00886ad007209643e9820f16ca0bb412d82fd03ba4fe46e68e431ed22e744ad928a864b200c2b7431f811228d218dc4cb0bda24c48e8880c836b03c40da43198e7e19bc3bb873a862b38f402b83150632083218ac88104110c3e336841a81b7036c5ff430595022b1c2918ab0860317cc86442fb8afe32ca165c021160d0afe5678990855735d400d423d9332024c00d41d18fe249843f99295022a2ce40b885850c25032e4ef843521d619d4840401d8596008c17d87730ee21dd401a803703a212e4065822b25621e8c195807107a212d48d08c511ba200744bb823d11c21a7424992570862033a065c02305f6074425c82cb0ee61cbc3938771006a00dc24b82ab0dde0afc2c5807d23423144388869b0a32238433a8453021e140c2a386b50d5a17340ad80cb145d0afe01182fb03a212e424b82ab0dde1dc43ba8037096a08dc15f80710ca230ac24c86b316ee1e1c5bc42bf8dde125c3b9872f0e4e1dc424891a10e221a6c33a8b7085571dcc3b88775006a00dc74792ab1b420cac038849923b6240c19283c5056a0e0425a8237162d0746165802305f61dcc3b88775006a00dc0e886ff1d1e4aac6d08687065601c424c91db1206146c62883c5056a146447084b508a6495c35a843725c62d1c23f41d183a20b2c01182fb0ee61cbc3938771006a00dc155858b00fa0afa155c02305f6074424b86ef0556018c16587710eea00dc25a830100e219441db8c2b079613fc0088499193e11fc98581cf0d6647c42be82710e290c063b9872f0e4e1dc40118035006e124415fd1a118a21c4434d88e10a32114c44d86b483a30b2c01182fb0ee61dc401a803726ca1e8c9588227093212d408e832b00e2038c15f93110922468462891db15c61bbc38888e10a320f1425d80650a02495c0d181d1086d0b2e01182fb0ee61dd401b8a6f059644643d192b10dde12d4195870f07321a5c89c8c9485971dc43ba8035006e125c1658e8f25560cac24c91db078a0e049af8c01065a1132165c49705b612e43b9872f0e4e1dc43ba8035006e1bbc3d786710d36109c22083eb0e2201c42c583b7185647641e5815b096a126490f82ca85f71dd4024808101b20424903820485d7180c0dd934b1b2a066216dc2db0022283499a808914450b863018d1e85b71aec04493e116490b260dd860311c6147c283946907aa0fbc0bd810303310b0e9a581bb0a3d0af63038a4a857315542e4875b24a21034154c86f0ced00661b9801885470b3410a8bd5216d09be0c1893c84d707bc8d18823106a20ec8ae87191cd509865e392d708c6115c7644251840607ec01c424182b2256c9af423f8e7645fc0968f98811f023c15385648473047c4598b9a846b0664090918684670c3c50d42299132127a112c093013213ba110c4470d16221c2ce93dc83ff167444341fd8df24aa44ab84e883eb1cfc11241f38a6e2c7a0f6c59f0b4e45fa0f3c5a30b3a45fa0e3d2b7051a44fa0e1c8111b7a3d7418e834282df13dc25e887481ab114406a4167808201d474e80f12009037e2668aa081b7036c06f8167046217ac2c38e9482cf3b242c38e9281bf224411f82391ca1036e0e385871f52398474c40af8f0e2a6a00cc01106fa1db400880190eea0edc038849102ba2224226832b0e221ad42c382fa805733643c38cda803b2c64597879516f90066008837d0eda00441be801d00320c7c18d869d005602bc06d868f0e861d64444813b27ae00440e1824081b702bc34e921102761d643a193d71112004430180db1fae037c2998821042e059c128824081bf1d0c3ac888902764f5c06d8fd701bd036e50088a2815f1a7409d88890022036c15b91190d1e1a0c057877b038605bc68241c3856e436415e8e3e82df0e641db90cd20aa08fc78940af8e861d6439d813b27ae00444aa816f104227d40e184e3199e1aec05741c395be064c41584ea82df00440b781c30dbe123436841c3851e02a4284416f8c0618e40c58193091a35bc14785e882cf00dc32781e727f22f2206dc0db13b1037e4aa81370eb200443a180df1ad61b7c325873b0d361bec35f86fd02ce436409792ce81bf1d6400887430c9a30147d0873b0d361e5c93c40db802222245ff813b076500ae00c813b00220df400e875906361d0c34e93d711120b9c107882127ba00ac57488a28057006400e8011063e07d47d0837d0e860b9c410820f02761d6418d869d27ae04dc098802b056e1e8c88c822121b20c9c97b803722960e641db877d0966147c3bd826b19a100ae3a187590e76004410793dd03ea0b9c7f480170f2e34b460282db0c310066444815d063e0074008837d0032358401780db044e0ed4069864d05da1a7447c88fb11e2244470c88f4803300441be876d00220df400e831b005607f400c8759026a04f44ca8fdf03e61d6409a813d132a22243a1873b0af21564451868f01bd0066008837d003a0c6c18f802b0eb207f43a18135027a265439d85590aee15e48e28889002205bc31c895d038614ec7bb82210031070e3a1873b0aee3f7c008851282df34f42228961114500ae008837d003a1a74444831f06361d643a193db01764f5c015816f03861dec99b822912ba0a8c4df8d8117fe0adc9588e3e82df00441be801d06360c7c0ae81fd0056))))) (q (q (q (ReplayFast.packedGroup 6 0x6740e68fb72112118422d90811fa2420a050c7b325f2047484581091dae040c7b1803d021a400c087907501ce06cc10180a1018e2b2c13881e6840706140c3813083e723b47f541f19c0614ac138827503cf407c15d906e836742140f3908308e242140f381b32105079e3d89259023a422c0848ed700be040c7b1808b021a400c087907509fa0f849328671133a41fa0d9d0850f664be408e908b02063d8c087907513b22e7c84081b314dd073e2c88dea839b06747db85952221060e257907e824f3a9c7db411d82123b5c0818f63007a039c08e8183120a01d40c190830a02043c83a82a102123b5c02f81031ec6022c086900301ce1ec4093882703363faa0c1c183211218ac2c8920283670b3462c418381ce043c08481031ec60434801811d21023b5c01e84612702060c3db87cb0f664be4992805f20ea036406b8e0b1c1a049c7f5818703362bc456580a3014206b443e908520de12ec13883c30a0212346f0907f21060e241f581a988e2221a093c7b325f21ec408e9081021e41d415081091dae017c0818f63007a022c086900301ce06a4932882720fe06747db81270366130484285f31f9a486c0c28acb071a41ba0d9c0a5014609d40c28df120dd06a608781031ec60434801811d2102060c06c80d701a6382c706850109fe420c84283eb0fba17cc7bb8539230610948c8859d0d0220445cd41838f664be483a901f0a56031c260816b830a061c8428131a5e23faa08ec10f20ea0a840848ed700be040c7b1803d0116043480180e71c16383408e90830a0204c4844845b27021ec43d987b924ca209c97c882f20fe066c0ce8feb1f6e05ac80f80c704f206a411982d882d7049c069935f232e1d8c1a2815783da369a098c11d2106140408790750542042476b805f02063d8c04580e708f604c49ba92f902ae058e01e866d0d82423c13880a5097615fc187415781163b5c01e823324c504c60869003033606747f58f291f6d04769148467021e41d415081091dae040c7b1803d011604348018e0b1c1a300c7db811d09fe421426591350c1a14fa08ec19d0b0a0f8c07380d324c623a4119811303ce0dba07bc8770fde03cc31081b305aa359a076c4f901ea149c43d92c5264a4df2062c8e7037602cc36e860103e6235459640a785ea07c4709824d04f626f445082c506ae4c5496c83d0812f1bac3518da2811f1d741b98e5b0a9d020e5d38352805301c47ed920123da009604484b880171de43b987710eea030c25d86db04e2002c71d802503f609fc336828318564aac60e84f3277212448d085170de21c4495f8519248a12d421b86ef0a02011412980ec804b1dd43b8800b1c76030c92689a90e661cbc39387310db60c64208840b25ba49142498025052e21442c540258eea1dc471d849700c6025c3b98271207a02b426f828100e21a5c25a8231004a266437740258e1e234c5b0816b1641002e39784170ee61dc43ba80c30db609c400582951b3e095c81e84df181a34d4038858b0932194424980c503ba0e5c40c8ddf039a020c72a844d0d660a9c030871480171de43b9872f0e4e1dc406186db0cda352c0058293183a13cc0ab91a10a06043c37886ef0a360394762924509320acc24b869b065619d41c08c7680171dcc0129139015a030c97486db0ef219b46a5872f082e09c4274800b0262459c3b9877123424afc2489245093212d434b871124fa125c37784f9039e143c45f832b0702068c40e400b8ee61dc43bc866d0db613a48d0849101864ba437080a7001600a428c9245093212d419588e10d2e1c4493e83810346023a053c7730ee21de433686db09d2468424880ad01864ba439784170976459c37087270e5e1a6c95f924d13521dd492284b50d2e1c4424b80f70e1e2b8433a9198804b02b439784170406030c97486db0e5e105c0568271014e00943b987710ef219b427491a10922047409892bf22ce12d4922849906561a5c0628711092e0e0427c92148263058c01486ee823b4ba408e87730ee21de433684e92342124492689a9030604c40148519248a126419588e10d2e03143888381011f510c04741838dc212d471a8e391bca38cc3858e31005201941ee8451255a38244349384804b1dcc3b887790cda13a48d092e9249a26a40c18025001631541078e351c7237946db8e331c1219d407c85ee841f00940988203a2ce07762be847e83071dcc3b882c1120504c63b987710ef219b427491a1257e49344d484bb22ce03de47088e50d2d029e97492310de201c49228499096a11fc32892a5033603dc377800b0d6613fc053849681871cfc05985b10c121cfc10b9211018604c401b80350046102c58084d90c6e0fc41684131a42202cc36d873f026214cc31a93551849030e06182010fa504c605986db1c86484409880e30e7e030c107893d03063e12098c6db0e7e4bf463640c38262030c101866d09b2372428182510376077401a83f105a2231c7a241dd83ba030c336873f0db64bf42b14251818604c412c80b31826048412888311b7a37148ec40c3826209640ee86090166392c2ad80c304b504c612c81310d46004212dcc13024202cc30486db11aa232c375817b0c8d030e36d873f0efe0f3c39887270e5e1ccc0618321063200cc65942598132034c06e8e2517161364208854683bb182439f82168263) (q (ReplayFast.packedGroup 6 0x4a9c3fe861a82c701b484480651dae02947b180ff200602848438621020241d408480c702ce1eec3ed8162814b0944840816b01a6036406b80a5200637bc83a80651dae01b484481090142421c5fe8e030f621eec138827904ea206c3ed901f20de22b4621908b0d621b1c639908484a305ac06980d901ae02948018def20ea019476b824d82120934701422189ee42120b5c0d301b2035c05290031bde41d40328ed7007a01b484481090142421c25d84bf09864214840911d0d6205ac84584fb05421c3c5fe87b1104a1bdc3c48a2082d712ec0509087097e42142619081223a134c35e8e0b1c1a1dfa052c0651dae00f4036908902120284843862127021ecc3db87bb25f21f2c3ed8b7f1fd60294840816b097612fc140416b8212028484380e70146149c27b816a814b019476b806d211200f408493810f761f6c3d992f90142421c310896302de05aa032c06d21120424050908701ce03f40828f63200618840329081098602940c281871fd6080c9e790850bc613dc4318982814b03f47b180a1210e019484084c300da422408290030c42042407389630f861f1c3e587db0a4e03344a9406580ca420c06c8e0b1c1a0f8c236822080cb03f47b1808b020a400c083907500da4224050908701ce034c70580a52102013c12884bb097e42141f2848d223a49cc18085e31fd6061c0cd806502e2044c08a85df1f6e169c0ac406589f2019431087eb0fce05943ed84730fde32ec16381b084a3028484384f9020a400c0369089021228fc43d8879258a4b2497c80ad001210bc107c58501ab161c09340ad81fa3d8c082900301ce028c12d8185030e178c9e78fea814b041480180fd1ec60424050908701ce130c0228a3f10f621e4962885b25f22aac75a80a31f6e15a40c28c5e80db094c84180ad1ec6035412890810142421c261810720ea0424036908b0aa221e497c80a480db028484384f909860424073806d244e4a9c30f85850a4e451c632406d8142421c26183dd09f2019408485e300da3fac2f990851aae1614107406d808a028484384c3020a400c08390750212039c0c3888d0f9a01b414f81130ad241fc155804b0281094624180d4841f041480180a1210e13e408480e724064a9c30f85e30a4e21e493092c925f2096c6408005210a17cc1018ea71fd6376c0b840d5815a3d8c050908704a6420c08480d901ae034c76b81e7200618b46f7820f04b203548408251210a37dc30c85850bc6355a06ac1e901a6036406b90031bde41d4050908709f200f408480e707ba09fc5fd80d50f821f1c962885b0fb6319446884030aa21d4c26d8d771af5035606980d901ae37bc83a80a1210e039c3e882cd01aa21ec9628df70b0a319213fce670f75096683a901f00ee4d04295425187ca120433686c0841f034c06c80d704a6420c05681e7200637bc7b180a1210e12ec25f84c3210a42041f2820f264a094403b420f815a3d8c05090870986420406980d901ae094c84181e7200637bc83a810910f6083c2918258841f12ec0568f630142421c2619081097e421488e848d0212035c7058e0d01f6422c361820f18f21af49d141e79ec63b5c050908709f2042407381e70fe621ec12b908104fe149c5bf84bb097e0a4e7f582818f42421213fc0a10c46421a12dc0e7014632040b5425789f2130c73240ad84a6420c050908701fa0404063908100aa095c03b84810afe0c3c056874684af094c06390810f62095c12d427b8b0a16546298fb684b7042412cc48114dd095e92c825301fa03fc06390812006040483a8ed70142421c84184f900ca04247058e0d0e1e422c240825720fe26743388c79283e15cc6b4908484af0e5c1e1926507ae25a2063c0ff2006040483a80fd1dae0284843908309f2019408480e701b2035c0208c5700ea19c43d887bb264a206c3ed80c70e1e422c4ce870320fe1ac40cf935118e641bc3639084818f0284843925918ca161407f9003020241d427c80650212039c7058e0d15aa14b4842861f127e3fac046819b24ca28e46ae907f2116031c837425381b2382c706859108ea2c0c6cb42518cda120420f424d84e209e413a901f20de016c625420f8976130c6c183e52101079e084932517f9075e3d88bfc80ef3b5c1198077203d073e0049380839b061c7f541638212028484380fb21161a1c194411d973e4202086c0611f6d04260509087021242242318ed7020e41d422b908308ba42045cf908b054213ec22781052006188407e8f6301161c3c0738c031f6e01840ce842911d612fc0b541098212113c0e7908b0142421c27d8109089e039c06c846925ce16448409085088a117c04884bd006a008c76b918f020e03f458e900320ea3d8c7db80a5054201840ce92da8213113c050908702d2420c2288c912101031e363872510b231e438440a58a56469480f40a181ce382c706810f0206043408490751ec6400c76b808b007a017c08e908b0142492c03a8967203e113c06381cd13560294841890502c619b40eb92f920de0c6c14d908509fa4dd2052c11d2116042476b81031ec6028401e80e703ce01d2050c11d211604240818f63021e41d407387b325f2028476b81cd211200f431581e7120a016407084bb0a56029480f827104ea19b44dd906e83cf0734844844f039d0736230845b210206ce5cf9082818f) (ReplayFast.packedGroup 6 0x10e050908701fa3d8c000908112c61f0c3e5810720ea00fc00180a5200602fc0738182800f0004840803f0006029480180bf0212028484380e7030a001c7f58043020e03f483a8f63259e0114261896321721f0c3e387cb0fb6154484582ab20fe0f5c1e1829f12d606c4642888d0c4213e484484772105010e0038feb030a0004840803f0006029480180bf0212028484380e71dae059c0208af50f621edc7b98f6302ca1f2c08081af20ea187c1e1918320fe178c6608171022a3eda003c1850002420401f8003014a400c05f87370e5a1ce408480a1210e039c06b8e0b000e3b5c02f816715ea4c947b18101018e02a4055907510021f74837908509ee3572003c1850002420401f8003014a400c05f87370e5a0424050908701ce382c706810701fa41d47b180450986258c02787c30f8a1f1c3e5882f0fb6154484582ab20fe0f0c14f81b105ba14745e7810d0139000602a8ed701fe015476b80fd1ec6041c83a803f0006029480180bf0212028484380e70c42010c0c2818704063fac842804f268e13dc3b2837f071e0004003881d20dd010e02a8ed701fa3d8c01f8003014a400c05f80a1210e254c3fb87db00b6010c1f183e52106421425f8a3e80b7028484380a5200600fc00180bf12a61fc497c862100aa3b5c07e8f63020e41d407389d50146016c25f83e5210902fe0cf819d20fe02b66608fb6808703f47b1803f0e5a1ce40698e0b1c1a010c80f812317bd015605290030006028484380d9015a3edc02a908900ee254484140778b0e314a02ac0a5200602b47db819d00de017c01f80a1210e039c234908309f2079c080805520ea01dc9928d5d20de078c05f8091011a42147f5812d1f3902fe01f806f014a400c234908303ce040483a805f015a3edc0ce80a1210e13e4073805500ee4c946ae906f00061ce405f907f1472422c39283890dea4a6203bc06f007e0284843807703b219b407d40bf80de029480184692106079c08090750142421c27c80ad1f6e067402f8003078649943f780c10c3e480a056c003007e04a40ac40a5814a420406980d901ae37bc83a8c751ec6041476b803f0e5a1ce408480a1210e382c7068bfd0f621e6c12684bb097e42141f291cf0d62048c02c80391736078c80f8d9d20dd016e01f80d701a609c413c8275203e41bc0ec805b060e099a052c0d301b2035c6f7907518ea3d8c0828ed7007e1cb439c81090142421c0738e0b1c1a130c701827104f2407c0918057173624bc1ed86551cf101862f180ac809f00fc39b872d0e72035c705827104ea013a001c03f0142421c2c280032102018476b8e9d0f621edc3dd925924ea206c3e587db18ca420c2c885a521123edc0a88b3920fe3fac0d2812d014a400c5f985e30be602b64c19084814b18846e5816f030a23b48424061800642042c2803f0212028484380e7020e03f408280a520ea3d8c80190830116130c2c885a521123edc3108061033a2394845804b015a1f043e19295105a1f2c59c85c127ce3fac2b4818518223322056c03f0e5a02848438e0b12c62fe40c2818704e209d47f5906f0d8a0522052c003210203f47b180450142421c261858518ca218496492f90159000e0509087000613ec27c81b32115013e400906e8007161401f80a1210e000c02790890b2216548418fb709063b5c036816d200646243168b391fd62ef41c581b719d5013e00180a50b5600fc396873901a6013c05f85a907c60c1c5d39206817f00fc3968739068a04a42d28a4e814b000c01f8ed7017e02947db40bf8142421c08e90030c42039c0ce81510fbe4a543ed87f3017e359a0a8c11d200606742c2803f0212028484380e7197e217c59c8323000a3fac6d683bf00c904762c2803f0212036406b8c751ec62ff43d89275023a3edc59c8feb177a0e2c0db83b8823b00fc052c34502524d7a001c585007e1cdc39687390212028484380d901ae034c7058e0d20fe000c7b180a5200604146f78ed720ea0a7c08e81a3034a3fac7db85a521062ff43d892591ca640bc1ed9085060208fc25d8258823b3b5c02f808b0212039c41381d681f70c7410640a5a0fe069c0528ed7020e0f5c07d80ff8906422207dc0a51dae041c83a83c3053e067c0018f630142421c310808b11fa2cc2052c19f00063d8c0458585007e0424050908701ce017c01e806d2112188403293810f621edc93a88270f960a941ce8b7f1b9605447f581851f6e0e3c61740038212028484380e701fa040407f8ed720ea400c1e1819f00da422416f8065000603da036c59104f6420a032c6211ed500fe08480a1210e039c036908900ca3b5c0528f63020203fc83a90030c42058c840816b023a00fc07d938120fe1edc1e1819f247104767058e0d09f613e427b908b210642142ce85a309ae264a07dc16b014a3d8c0b1908100aa01b484480651dae03fc80180a1210e188408090750212039c7058e0d007e4e0451087bb0e1e1f6c8458527133a12ec1f38c78807f05ac2c28163210202947b180ff2006019476b80a1210e034c7058e0d007e407c07d908b023a420c6298fb70b4e167c11c411d82c6047207dc0050012000c0b5858500da42240528f6301fe400c05090870c42040483a8109054203ec474887b1f6e4b142d2842f210503de02f819f24ca03da0b5c0a1014a3d8c03680ff01b2))) (q (ReplayFast.packedGroup 6 0x186069806100da400a030c087210616140b6918901ea116427c80a500b2010c030814110d2064c3dd8bfd1ec5034e2c280a5010e420c02180012112034c76b845b01fe12ec06a9189020a421c27c811d01ea400c03088690f762ff47b18193269200440e2406189760294043908300b2010c000902f085e42141ed80091ad213546288b3d00ea3d8c32487b300c24be47f580a316720614096d1611f6d047627c845b147e21ec9629325039e10ba082c4df09963d8c05f908481ff021c841845b008600046e783e5210a02fc8178f6310ca2fdc637818f0f96400c0c28feb0336254c2a0908681a701640008080814b021c8418043024a047c09091ad1f6e3fac25d81a1014a161459c87df252a46243ed87f301a642242d4875b16a6035476b9297200628fc84384df1ec6061c075878b035903563db845b02da2ff484384df1ec5034e052804304e617847058e0d0eb6031e3318810814b010c08f8fb7010e420c02c80a50bb64222056c7af0dfe422a052c0010b0e084c22d80c6810f01640218e0b1c1a22ec043915b024647cc3218d0110221d642d685d8810f010c02c83e3083a22ec3048e85010e010c02c88bb0cc6016445d83e3083a1b647058e0d10221a2c5cf84490952422c2cb875b21120b8c42340878086016445d83e317ba0512030c121031607140088dbe8087029484380ff211202b4030804314cd013e2c288cc8087010c84180d307c615e40529087010e3b5c07f9089015a013c7db80610002382c31090030a2221bc22291910b0a03547f58b3923121edc5fe8f630326070206ac059012a062c09089b30291034e0438ed7014a421c07f9089015a010c841804f1f6e01842b490811ada3a743d8927501a6188409990030b0a04b2069ce9d0f761f6c3db87cf0b8205bc2c2811c810f02b4000808480c3000422e8463210201560438ed6809f03fc05680432106300c6b69194808702b407f9089014a421c2b48001084e115c06985850aaa058408f80d50c42400c94b806124d2169c76b8f6312020704082803d017e061409c9081009e42145d3805500850586069855501fe4224052908708ae109c05685a90eb6259203bc16d00ee4624801812d96722fcc7f540d581fe4224052908708ae02b453340d381fe4224052908708ae02b406a8212815b03fc84480a5210e15a422780d3015a42046b68133210603540828f6301fe02b46b680d3025a420c099c5110c2904b60569081089e03fc84480a5210e15a42138c65091e21943e785c10c42400c0c9916a815b034c22780ff21120294843840f080e12142358ed7210602b47b18bf72006188406a8a92815b03545fe87b124ea02fc8428ea7060202b47db40d3889e03fc84480a5210e15a40008e0b0b0a290c0699083025a04e409989d11816101c76b816d23121f3c2e0862120062fdc0c58f631fd602fc59c90851f6e02648648f23048104b605280ff01a6420c5218585089e42248438569000202dc7b181052102121476b816d0f9e170431081c12005041663280450986215a069ca43089e421c2b4800108f211ac76b90811ada27440208e9d228202dc3d990851d6e1f2406940ff814a421c2b480010afe420407f8105097604b40a8c32f1dad04b608380411d3a1ecc3e48eb5021b11d484140ff821a12ec07f411d8df24212086c0a5210e15fc84081070ad200040428ed700823a743d987c91d6a100484183df02134b9c84241078002114422f908316e63b5a082c0a5210e03fc2ea85b70afe420400084c31ec62fdc02880b7200606140c78feb020a459c76b4105833603e474e87b70f96188c0d740ff814a03ce10f9086814b029407940fba2f62a42079c0010a0e1512073cbf71ec5031e0408ed6814b000405280c72106141473188290e3a15549c340d387be1002063c0a5018e1c746b6855522d9031e052908909be132c7b1908523d63b5c05f8585198d02fe22d80aa815b2ce47f540ab82c22ff2052c4bb0ad23834244857f1dae420402080a50156420c4828eb50fb21eec5fe80751ec603cc5df9074815711bc2828f44814b42042448ed70002400c07880ab014a044448240ab81e2029402080750f621ecc93a87c91d6a100484183db002a141422285850b32217c7db40a58082113c237807521061ecc3e48eb4814324ac2f0409d922a400a041c487210d01860288193126a00448cf405b9a723b5a02ac05915ba020a027c5851c16383414283e3210a39bc84140438132420c02c8e0b1c1a2e6c2ef82590976447201fc4fb1b16422a003c00122cd000e261927712c5000601f81090142421c0738003014a400c05f80012102010c76b816700821ec43d987b702ca4be43e580551fd6001c4b18f73035e3d8c30f8101230641d42f183c302e241fc08a80ac800f000c953804f1ec60294028803f024600048408043018e04240508ed702ce1ec440d8007210e034c2f18983210a0fac5d4813e80ab00048408109014202940218ed702ce1ec440d8007007e421c096817f11da0182027c0012102042405080a500863b5c0b387b11036001c801803f210e061c1018feb210a04b40bf85e31305010e00380a5200600fc07e8f630086061c7f5934700960c22021c0012102028484380fd1ec6001c01f8003014a400c05f89630f7a05940218cc1177a4a9c7db89231fd5) (q (ReplayFast.packedGroup 6 0x1fcc3f8932525f22ff4051844f0976142402fc6030c7211a40b44015808a3b5c01e8003210201640c28005031606ec7f5805f1f6e3a9c306862f210e018400a84bb097e49cc8424061a10e3b5c23181690b32422202fc62f022a068476b80e900be022c843807724ea01840a784f909ee1614841908508d61be203bd0871dae00f407487bd0f6237040518bfd210a12ec227846302d20f948448d910df101860d0927502ca209c3d48db505320e84191837f076a41fa022c09d008a001400190810906180c0d38638808b000c8f59080802f47ac8434003800603a4075809d1dad000e0c280050c3e000400b908900ee3edc022848916e602148439083089e13e40014045808a0fdc0c2861f00023b5c57a90870c6e400c03093e680ef005c57b908880c31fcc3f8932525f22ff405189050976010e282935c802f061400080171f6e010c030806d9fd6001430f846115ea2ff484387b70f962dfc31790028087005c7db811f07ee0614002861f0002382c706818b2006010c841845300da12ec26184c1210e42147cf88491dae2ff43d887b7227e17cc92c87cb23b247dc0d782630d7a033488380cb0b0a0572036c04500020054030c8491dad010e00b8fb70b4a3a9a00bc045030a001430f80170b0a161c84180430316400c9f387f125f2028c25d84c10fba4212021cfeb022a06842888045030a010c05187bd02ca25240b840438986130484393992109005e00285ab121601140c2804310ca1f0c00b80a3210612ec26090852282178c3ee8feb03422372021c185000a187c8c487cb16724f9c7f5818b2005005e1ee8453008a187c5558433085e40bc8438671019a1404842862f2116400c4ea827115da41d413a8df320dd00565fe80e915dd001600280150a0600042a28015000a382c70680de802b000400b88491dae0054840908507be0014030844f08e2420c27e80431ec62ff426080ab0f62161440d849b0a0e23ca021d08500c20014238908309fa00548408001002e212476b804100be024422780930086064c0c790031fd603c49c0819b0f62209c283829901c9010e028804322c2005e842800500c2113c0008fb7090e11c4245908921063b5c2c38017015640bc7b18865016e462425d8b391aae3fac2f18a5c802f0054840804100c2113c0c28af11ec6064c0c790031fd638ac9c04015800a11f403040058086382c706908700da422400b908100b200143109003002a047c8b092691d4e062c0ca81450ec60be45c781ed11663e648c081c8802b3edc843806d211200143109003002e4204030844f010e420c2c384851dae01dc0b685e323122ce47f585f3210a355c05584bb01cd001600b9081210e01840218e0b1c1a00547db800509f2030200ac059023e49a47538145121a1d8c17c8157171d00160369089000a16142c390830a22186a002c005002e420402c908700c2113c02180011c1638340439083002a06847f5812103162fcc603819111da33242f1870d0efe42144588d5701ef12fc7b14087802e42042358060802b01b4844908700c2113c8c680150f62021c96f8ed6810f2454002c017210201842428004802b496493a842f002a053a002d0872006005c840805900da4224030844f1dae001407b80871ec503de07c80010126453c05b84bb09ae421404884f70a4e21ec43c932525924e0403d92a10012407c24e92e90506253c83a899901ee41fa002ced7210e400c00b908100da4224030844f030a03cc7b1818f1fd6066c4a9800503a23eda079c0f9007a2ff43d987b725f21f2c0518dc116fe12ec1494005830a3b5c0369089210e0184227818f1fd6066c4a987f30fe21f2c9929261270200140b885e3232a420c107816c818311ac8414087808633bc0e689c6802f005c80189150002005c80190871dae021c0e0401787ee01b40308001002e3edc424848f0a22169430d4017802e029676b80658096001a00bc19d210e01b4844862101f20184227800100823a7403287b70f760efc3e587db27ce061407f88750a5e278427d82d52116005c83a406da10e0004052806d02a102366af8c6480db03cc801808d00da030409340ff800212ec26180b71ec503563508b5e818306748408e9d0f761f6c3db87cb01f20184227800101aa3d8c05b8623097603043ca852e81ab3a743dd87db01f2113c12b810c811b03cc8408e9d0f761f6c3db87cb0f62059493a806f200603e4030844f0086061457a8f63031e065c7f5808d033606bc0368ea71f6e2ce493f80d515162b546bc40f389020182052d08700c20294069c4812101029605289151dad0296000821d010f06140c980fe80c3010c00080612102021c0428ed7014a400c2ed858501a6421c74e87b124b249d463290830b323edc59c8feb03160702052c001010a029407981050022072c4e2410581e6010c0a140f38002021c0428ed700c242040c280d3210e03cc07fcaf51ec503ce0838185000201440c781971fd602340cd8a6f0102035607c80011c16383476b805f00823a747b987b10f6e0efc3e581af0a3a209c14c82c715b241d2069c00122ad029604380612102000408389050222421a043d089008616fc700908900861dea030c087008601843bd9088810f018402185da80c3034c24180610a7e03ca030c0a50086383476b8061210e137402c86731965) (ReplayFast.packedGroup 6 0x6a2003c0651dae00040908feb002e420c00490811c1638340038e9d09f61ec484592750d22161459c40018012420400a9089000200f42278461010a3b5a01ec0451fd6015405290030012420400a8003000a187c000803d0f6e1f2c5bf8f63012601448a780b7028204fc414916f0b1901560049081002a000c00280011c1638343178629210e03fc48a8ed7007e001c7b184fb229e02dc8458bd9114a358c9a489791011013e0018005000238345fe8f63229e013c05b4045801200540018005183605246b981430282015c386403d80824e0200bc009210200548448003000a187c22980170ad217fc2c18125007a3edc2c39235111e496493a902f167207cc842403d800a005c2ff8009002a160c0928c2702b1005e00180050002383402280171ec6453c01e8fb7023e013e5ec8146807b01140008005002a4224004908108a6109c2c3803d042614dc91e403d802a42242c380450002000c00b8f63229e1b740049081000a382c706860d14ba44fc7f5808d210d005e02280152112002484084530006001430f8017210e14dc01e8fb70b0e084c306862f279e400c0278fea807b01140028017210e14dc004809b0c020054844908108a6000c62f803d1dae421427880e909fa1b5462b86710159011600a90890006000405b8f6300aa421402d8fb718be3b5c02280be80b701548428001000602dc7b180092102005484484530b0e02ac0a840558002000c05b8f63002e421c00a9089000a187c01e8fb70b0e18bc8018131009f33dc5bf403d802e421c00a908900124204001800518be3b5c3178fcd2006080c0364017802a4224004908108a6000c002861f000213e407f80ef000e149c76b887b10924b145558fb68013002401e9083009e005c2699084809f00f484180152112115c22d805f210d00f600280090c0216041f1846b1b9d005e000815109fa000c000800909ca3d8c0028bfd0f761f6c0278627210d002600a908900060024841803d210e2f947b18055210a005c76b820f017d005e01e801680ab00f484380092106005484491eb1dae116c01e908723d63b5c1f284cb00062f947b1800921062ff43db87cf00aa15a423e8dce80ab005484480050c3e48d42e08fb7008b1614753403d8012420c00a90890006000422b803d10f64c94022908500aa3d8c5fe815080ab135c05b403d8012420c00a908908ae001430f80651dae00f47b18bfd0f6e1f3c3d2820f0b85013e002861f01ea00f407b8526808b00548448457258a083c817400980b2000402d8045002a000c0028009210e48a42338e4d22b615e402790690d5d013e23385050002150a004c0091ec601141f18005007e12ec25f90850a164504235860d088900fe00a908908c62ff43dd87db0f6e1f2c3d992f901d2000c002861f0a4e13ec27b908b210a23b404c81f11fd641d45bf803f2005002600a9089000600048a780b717ca135c25d9087210a13dc0278ed701ea118c01e887b10f24c9496492a100ea01ec80f800925d20a0c24e8b9f0299013e0018be5002a001423692970c7101161f180010226047c0908fb71fd606840228f6308d6013c0a787df0fb6015401ec00317ca421c00080b7002a4224002861f01ea118c01e404587c611ac08f8fb702423fac0d081250246044c00a9089000a187c7058e0d009e053c94a91890fe61edc5bf9003252e3b5c5fe8463210e14144434015800600147058e0d002a01140378061210201642bf83e322b622ec6e781230c021b644bd93190c863402030c00500c201bc00a8001065e3b5c00384f7021101be23a8014808b001402280618c56421a022c0050002000c05b8601229e005428b80450ba217142bf88da808b00140008003016e18048a78e0d0626050a00ac001000a0cbc76b861f1c1a420c00a8045210e05a427c80f5000e42042bf8061097603b4293867110f64c945fe92a11ec6407c27386010cda24ac3554061800e420407a8003000a187c0008c6f1b9e3d8c1f28bfd210a1eec25f937e808b18ac0024015a106020c000832f1dae13e406980078006001430f80ff1d3a4f2c43a4003800a187c0c280031ec601440c9818f20063fac0cd80152102011484380f9035e1fcc9928e9d000e3b5a022c0152102000c7b181932006063c7f5819b000a061430f80011c1638340228ed7008203c40d787f3264a01d42278461120a4224282854309c618c2022c0031ec60144002800117320004283848b0a8500560018f630326400c0c78feb033601440c280050002005426f8077008a017e8f58ed6808b420c30f8e0b1c1a03c40d787f3264a011480f92a12496116c83a9089119e18c2022c4df1c1638340e3401580063d8c0c980050c06005476b84830c7100560018f630326400c0c78feb0336001430f8185210e03e40d787f3264a00047058e0d002a4a8480f88b1062100f625d84d70442149a00ac06f00063d8c0c9805f0009000e00281850c3e000c84080451dae0054801803d210e017c079403d807a3fac00a9003008a3b5c0019081000a382c7068061211215fc23d863109ba19a420d4061812a03a40c2861f0002018403b908308b62ff43d987b725f21f2c0d7819f20fe141c6d9817520de2b2c83a407788ce379a030ce0b1c1a137489f403d802a400c0228ed7007a03a40019081000a061430f800116fe)))) (q (q (ReplayFast.packedGroup 6 0x1d6c35487311f7215742b087390e6a471c15c83770e7a227c44481c324be0514902866f00424b3c8ec92110cf20bac6678e830b3a2a741ae40af94b61792026c6710d521cc47dc8735238e1b2c36986e5009a479402d404d8ce21aa4026866f1c2a016a026c04d00b501ce33886a9238e0ae4061809704561b6c004805b238e38943088e2d1c5202fa02dc35d0a7e05dc02d821500e5016e1ae8671057e02d42128b9f214234c48f486e700b5005606080150d4602bc50280c10d4600fc00a91c706ae113c05789f1001a27fa057d1c7015e034c17b40af946642dc41b87e5136a2aca027ca9b1452034c4fd4029852e1eb41474015815e00fc8e3801506ee1d6c0728479230e049433b4015818200fc1ab91c70e7a1dac35180af01ca005455981ef009e208479d912f0c8202cc24984a30051013e0278397146607bc3aa82f3042a0cc46c38de9107d013e51981ef0ce2361c9ac804f148a1b8477f91e8802b00fc05786a3089e03041ab8015001a0e12062d1c70e7a208479d912f0c82128c0384015802a471c23240158ce2471c31e8e6b11421f8c3c381190c1a03146028a31186230a400a8e228233471c07d40af8d46113c0578a9b018200fc1ab91c7185a349c006c21505e61d5431e81ef1cd62284455883d0fc2202c19883330cf619f412281a5055a1ba416b800c81f71e4c51640f5a38e1dc43b9801d096e222407d865081cb1d6c928846b1749030601f83771b19029695480b4807f04dc3a687450e52353c70091c7007e051c00883e90d460294060815d237e237c51b81e9156e35ec45087e101ea490c45a811915861b8473e40c1814a00fc8e380c11082051c3a683e900221a8c05281e91a9e471c09b87451c0203944cb89151d4e2adc6bd88a10fc203d488a40e58182051c3a6872d07d2015c00886a31376423c05281e91a9e00fc09b87291c021cf4a3391430422039408d8beb156e35ec45087e10fc604746fa8423091d04766d78027075a490c56140e59a9e38040a380110d460fa4847946704221d3406080a503d204dc3958843027646fc55b8df51af6123c45483f71412273454083050ffe1322060c1470e9a1cb41f480110d4602940f481370e56242c5f58843156e35ec455881301820f441628a09144a2732060c03f026e051c1f481e9238e353c00886a3014a2adc6bd88ab102622a43ff88a10fc21d34395890b0e5a2fac42187270bfe381c36f8d7307ee18ec06091bf1c02057402b89bb0e8a1ca44ce83cd0da2124407280f5171a2b6c09c8c2881cb2b4458784c701c903d62c78215135603d433e8a9f0b0e0472052c787007f04c401f8d8d00221a8c559403f828e0fa40f491c71a9e18ec008926b026e18f43a6872b155a242c4e48133151617fc01f88430182281453e81a7014904ce9358aad028e04dc31e81410ad215341ff813314f9051e0988d8c8283380454d4131826205048e38a32828304c48e382f68263471c6a78131026d04f644186b908c2116c84a4139859a09f209bcd4f157a353c3c38aba82670044351874d0e5a1c9c48588728263445410a835b0002296c72083d0825b4534222412794660d7c52c411d823a08dc11d8e98823b3a541218fb48233378c97a87f4822b3dd4783411384020c82088c109137d043617c87430e021632084cce3059a27044f981ab13f9041e1458b28820b0bcc45340ff80be23fa07cc5ff23ae474a07bca470f0e291207ac58f000103ce39e860111721b7472687e91f22082c36e8655061a445404181ef0926222c71e922d00e200a449b91d9050e11341e284b5019206843d340f183de0c5c71b8325107103be10084ec81db1dcc9238ea481d7002c42640e98f262a12073c2271cf64d5a063c059229a04fc063910e8033174c0738d730bfe1d3400c82690cc6292a073c72b0aaa00643a640e5a2262d3a06fc2550c860cd2056c7230159034e1ad82a2819b104c08c40ab8e5202aa065c6fb0949030689183d8817f16cc97040b780960eaa056c731251502ae390874e814b062432c40a38ba60b2204ec775004e3ee401540998c0617341614095a666458c04240918ee21dcc00e8d2a811f1d0c3ae82f906e6364c2768a3b111204dc06784b9011b05cc497408b924e023a043c6370435020e02480851922250a03dcd51268901de0f781e480bb0fec0f7805d108901d63b684b880df155c2fc85f509aa214a036c5f90aae160c3b98bb511c606ec30784dd0a3e3762032c5d30ad5017e02f85d50ba245f2030c08913d1017e3c7878d0ba22ab202dcac30dc62af202ac6011171013e45a8d771ced001e4b98006808b1e1c55e403f827a0e5401b81f9256500160cc91a90206001200bc0490469005661e8c390dc630ea004d39504d9001e4ff8a1303d6278a002c4e3277635aa001c5fd0c2900060028003001242040008fb7023e001c84380ff002a317c76b803f068e3d8a00acc271d4d001e00b9083001200540028007008a17fc61385830ab24e1a022c0011f6e047c0049081002a42240018c5f1dae11840274007802e420c28280011f6e002484080152112000c002861f0f6e1f3c0038045088a16146138c5f1dae11843d285c2808b000c00280150012005c84183ed1ae6008c000812c800f005c23890828003005c8418e0b1c1a000401a8123024a001c843803d8a0a) (q (ReplayFast.packedGroup 6 0x3c00d814303de0d5c4448ba5253e20cc343868f0d02124c4078ebd1022092409f82c5009a2f9c29f80728037003c8e3803f0eb21a7435083770e7a006c4448a6f03de0d5c419880f048e0924026802b07f629f2026c5550c0a2e9494f8e570d024cbc940402b91120ce43bc929f018e3b1a00dc03f06ae0134537400f83de1d6434e86a1007e0ddc1ab91c70e7a003c00d8a6f1466247417989bd00ba2afc53e802b009b2a2c15880f08057192c8de855506d6181472b82cb10220c1c185401b8d420d7400781ef0d3a1a8401f837706ae471c39e801b0aaa102494f82f1024601dc09f83f708c2117c5f3871d1bf5006e01f837706ae471c0f781d30d3a1a8422a83fd08c229d451392ef15121b5400d80f301d1006e32581ef041227e4830826b0d0e092a00ad1c7007e0d5c006869d0182006c1fb8a29002a2a5200dc03f0012003434e929f0d4222241bb914d0182084c1ab91c70056006c5148a9505e601dc22a846108be41844ae906680570034060869d03de2a5200dcecf1d8e114c22e8ec912ba3b32006c01b0d4600fc015801b06ee0d5c8e3844f1b1a28a454b8a95001a2a6a015c01b238e1d6c0158dbb174a11ac21d8d6d0c3100ae0048029807e0ddc0a1401b80361d6c004803f06ee471c0158028808b19b46e3402b801200fc1bb914d10dd00a65d28142803700fc1bb8357238e084c54b8d8d14521d5410a8105003600a40c08957014900a68e3803f06ae28a454b875506ee363410a81050036084c01488890279006e1cb8a29045e077c54f8391003500a601f835706ee363400491c7145238bc41b87f90fca2a5c10a83f70cb62a5401486cb153e490454c4029807e32441bb84970e7a050c3b58415018d006e1d180f6801300fc8e3804d0182002400d802907960f240158897182500ae39e803f06ee1d6c34e86a10c1222241e583c9261e00ac44f91c7237a08242bd892b00d601145278555025e2cf404e9211075e3ddc4514045807e0ddc1e5873d0eb61a74350860911120f24987802b041215ec495806b02be227c1cb83570886001c3eb80f724220fbc29d88e28057158471e812320a6392c2bd9184805345243ad801b1e76031401f8377238e387c8de8609008a1cf41ea946700523094495802b004201ac02d92510289016e3ad91bd0d421a7439e8b3d0aaa26cc02d406b8c12482c96784e724a1016e8ec860d148100aea33875b237a309439e860900521a744c29179241600ac204855d029500ae1858027070d00a601a856102463094204401b8d3a1a8401f8377057a106c00d9149012e00a400f8e3d23ca00ac04c80bf00b500ae00f8035006600fc1bb889f0eb61cf482986811e5e05e491686a123ca1a7471e83c91856327c4084029a292006c34e86a1057a106c01f8377012a00ac05a80290412222402d40298d421a7400d9149012a02d429f803f06ee227c15e841b06ae471c444802901520d74451844307de01aa014c3c927aa00a205ac03f07920af41bb91c70e7a180c47186110c1a0c54069402b807e02541e4914900361a7435082bd08360ddc8e381e903de00ac05a860311c6184430680d3a41647642a18c7b207e040c14786de816b14fc44488a30b6a1a3c11880b4812b1a8404c80bf0d42026404a869d057a106c02d803f06ee1a8434e82bd229202541ea80990a7e227c20d820906ba228c2218e2880b714fc1ae817700b502fe34e80d2812f452401f930f07aa00fc8e380970d421cf41e48091017d034e0f7926c812f471c39e87350e5e1cdc20440739da23b343878ec080d703dc936806b19f1006e350875b0d3a0af401f91c70e7a1dc4325801b012e06dc70f8ae7017e01cc3f486d725ee17f436482b701a6484a039c03f0c960f2c35080950d3a0af400d841b06ee01ca05fd35f02523402039c20900e5025e350875b0d3a0af4325801b0a7e1dc420d8045007e0ddc1ab91c70e7a222440893d5240a05140108c95012e0c2c204855d017e1b5c3678297058a034c62e86e10d0e228c01581ef1066230c38987930735034e3258a1f0d8e1a6a05fc73d007e1d6c3b883770c962044350869d057a4f54444801b083601ca04bc03f06ee1a843ad869d057a1cf43b8864b102248149ea88890036106c12f80738a7e0d740bb800700b73b3482d846120cd006e3b8803f06ee471c30181bb11c6184449580990a8600149038fc902060c041c6801b0da1011634e86a1007e0ddc8e3873d2422180c0dd88e30c22183402282bd0a860c54087810322c61c146568199003600a47e48301071a26dc36f4045807e238c0dd8a6f06ae1cf446c92511566009c55982b119f203da004c009008a2aea027c1bb1dd5013602680090d422a5a026c03f06ee0d5c8e3804d1e76016c027873d25fa185a02dc03f009a182444491c7037616f402d8f91003a02fc1e48c2480b701348e3803f1e760ddc1ab804f8dba1b646c68a2913f62a540dc8a98809b084c004803f06ee471c54b869d1b1a28a453b805d1529005617980768013471c39e8671002a013402786a901861b6c07a8bb500120c4404b805a809f013406091c7009d013600a8671007e0ddc8e3875b0d520ae40268fc90551013600a807323ba471c338803f0d520ae41bb87310ac23ee402683cb0376025433886a9028a008402dc22b00b50136338804d007e) (ReplayFast.packedGroup 6 0xbe43a18089004600b40ac85a100261cea016c02f003e0f8c67082f900221d7c016834e805f0f8c67082f9088e088c1a8802d86e6129a011c02107c60be40118447088a0dac210869d094d008e01780d90a1610145d886d51261007e016801f0ca600d4132810a803f00b46b0877507c61d0c011801f23de00e42548b631fb24e6c065893a8073191409a8272805b0f8c17c802d0072008c090912480730f8c6b0877519c21a4c27681db1232232201ac77507c60be43a18447088a0c0c11185a10012413a016c3e30d26358417c837301de01fc2c683bc8047358402c8038801b00b43a182f907d600340388042801b00b401182f900221d0c04491e5006a0034021c043172d00d61f5803500620be43a1833f06760cf45cb8775089a476c2c58bcd078a12d40d089990f4d013e213877125961c440768c2500fa437c19e84b5089a013c1e281a128061e9a027c77524e234340ee87a6807b0dcc357402d801200b401e868f172500f65c9895d0112324c25c874305f2413c2d0803c805b33840278049010a0364223844500a200b49ca93c6805b0be43a18d5b005a0d32028c0d912520812027c08909720be4008804f00a21aa4224844701ba038c06f870d1b260ee48854051811212e467082f90e864614340868f17a2413c2d08158809f022417c80110d5e044c1738ff90f4a0b3a021c75d0d161ab2020c0411b1a010c1b08d3b160a01360088047800a175c908400b8db61dc4005871e8087010c18f878d00c1010e044804d008630f409380050bae02f2021c04700850136044804f0112013416d80050bae03ea027c7950f0e3082026c043089e011e008804701121e1c0934047811228da021cd8d00830d6c0448a3706b60224023403f8eda22ba01dc5d3000900de0fc822304ba2f12016c5a10d3100ae27392cf02420bea014c9250f0e246a013c02d006a16349e6401da6f60a5a00ac9a307e609bc17f40138ee635f425c893700e1003625c8929010100261b98692800b484401f8377000a00740048065279d002600e803f000a17fc0068889001216148e3815d002644541bb801507960f3c048892b004e1a743698d971f5a00a49a780da805308b40ef839301c640dc30e4027800a17fc8e38013001a00fc00a83cb012224ac1e7801d111200242c2815d222a0ddc42e872b0e6a15642ab848d119a009c104849501b60adc10c4027837a0f3c35484950c3a1a6c07182b701cd005600e803f000a17fc0068889001216148e3815d00260ddc31c85bd025a005428f854301ae009c08188150e823974064885d0d5202b415b932a804f00142ff8639001a16f4009854301ae00fc0048585238e0574444801d06ee04b428f9115004e1a7411680db040e45d2013c0050bfe18e400685bd0026150c01f80090b0a00741bb885d0aae4a9a00ec00d002600144718e25001216148e380a300da51a2002c03f001a00a430181bb0b7a471c004858502ba2224471801306ee1cf47e488cd002a0c4428f8543000a0f5406b8068801b00fc1bb800d0c0617fc0a1401b81aa123a006c6a1002644540048585007e0ddc1ab873d003618e42de881f0a7a009c351800d03d2082471e86b70fd224ac8e7828907aa0fbca34801d062a1d2c2a5803a803b006c00485850d4600fc1bb800d0412207c49582890a6a0f52006c02b0d46009c00e801b0c7200242c285bd238e00fc0ae86a1089e187c88a86ed006e010406d8e1f1c52003201dcd8d070e03dc17a871b137a2ae2006c03f058a004c88a80090b0a0ddc1ab83bf28d235b40a18185033205ec5a58301007600340218d8d01ee06d403d4043807e0ddc003400d807e0ddc00381851e9a00347fd8ead15e23ff2020d1c7015d00de00d86a1238e02bc015801d003618e40048585103e471c0ae91150e7a036c3bf8051119d00ae00d860a804f008c01f803706ee00c48a680ff1f91007600d86390a7a004c021401b8d4606ec01f83cf238e00242c2815d0d4244541bb80b7229a0b2c436822b01aa036a009c03f06ee36340048585238e4844300815d0026190479f801b128e14dc00a801d1199006e0048585007e18e430e83cb0a1a01c2009c03f242218041bb873d0026006c10b886b0285006e00d9211005600fc1bb8027008203642998085000e09841ae4041807e004c1bb81430082324c01380090b0a148400491c70b0a4844300815d002a1cf42c44041804e004c90891c7007e00242c2860102ba0ddc39e8639037a4a5c10b8015227a18740a18d6d00ca01ba013c0132422180400485850df2009c31c8511119a06f49cd91ae804f00fc0048585002648441bb85330259004e90880090b0a00fc1bb804f002623344148fc88027471c01f80090b0a4844300815d0056006c79d804f0376238c444873d11b216f41bb80150622001c1ae83870c3a004c01391dd1ada1ed405380f68037471c004858502ba484436c86010d46020c00485850d3a07f400d402b8c0200242c2803f06ee471c10482070d3a1a8c36c815b03fa4e5400dc1f5002b1ad422685870a35004e767826120c2137422a905c801f035c9c1400da0ba00fc0048585238e05747d88185222a0efc767804124de3ffc1e583cf0326062c82a8bff20923d7c7f382b7002640e2004d115018200341b1803f06ee002439e91c7001a1d64350869d002a))) (q (q (ReplayFast.packedGroup 6 0x3e69280f6800f129c010800f000e3e42012c0211b19008e010801d241d008602684a6801f004c007401d894e00ec908401ba22a005e10f8114802b005400d400f8972324c0078084802b0054780801721c5005600e80151e05006e8738f07003643b200fc3d9003e0404083401d88a20d7200dc45506b9005e22c835c802b117c1ae401182f62a8a007c0fd00a1001e002835d0efa1ddc01d81bb1c4a00a466692e1002e001c1598f76801b003c3bb8015052e0e9c0078777002a0a449b28e4b04e20efc25a8011092e018c14e932f003607741ea930b0f4e0b4c006401b8ee61dc41e591b100e100563bb800f1a261dc43ba801b1fba005401083cf22ce00aa00dc0b3074e1dc401140158ef21ddc3b887751fba4cf40cc400f801e1de43b98775074a0e9c477400f801e00aa008c4b901121dcc3ba800b0ace0f42007c7730ee2004400a80712342006c007835d003a134455388e0803b006c3bb801d18d5006e3bc83cf1271003e3b9877123621dcc3b88775001e24f47e593d4802b1de43b98775079623bc1e481dd005d004639787770ee21dd4061820103f6004400d807107960f2461581dd096a1e9c00a869f2745006e22787730ee21dd42488ae3096e143c38880e30d3e0f6c377925b1bf21a8c1bd8499092e0c8c4494011801614fc34b801101220dd43d2809e80230f2c1e481dd134a009425a400b8016180c00886db0036369438280491cba129c01380048057004c25c400b802236943018e5d00560064018869f0f4a034400540318022389406686031cba06ec1008d1f074e0a1c970934b037611fc2be8079005f12d40548025847a1e9a011c7730eea46c403883c9004a4e22008c011094e00662eb80048023004401d86ae80230044444835d08361abc002862b000d004647380228013173c00240078b9a174c2278007005e02ec46640078ed21db42e6844f005e366497388cd0a221a74347803107da004c25c801900660044004870711160e5c30e91151b1a03dc991823302be4db43eb8e29000d00463b6844f262e0c7400889d7076e199c88a403392821872017c013007d00b67e4844480330064500402b80320d6200fc0190efd003e253800f02761754002890f0c0a290c30b92a70a6e06fa007c01f094e1754002865d0e56003c40b401f894e17540028c9c801f003c29b9210803700644c0400f881e1814521801b0dba13141d3800f099e175407586a6801f006c36e84c501620e9c302840f1a96093c015802d003e003c2ea802e801f160c247800f234100be00c813505f202242ba87170f2212e2016c01b0dba103c302824f1b92453400c88510efd00ae00d87732335006e00d805f1ae1006e00d817d10d62fd200dc17d081e19742ac801b00960e9c8b38fe509d5006e32e85590baa103c521801a8053006418881bb0055008e00c860303760d6436e8023104202cc609820b25124cf41068fdc804f004c03a40238032015200fc019001214dc36e82250ec20be42e880f9031a210c20782230e62003c114824e80331e9439e8d3a802b0ad43ce401380824452007c03723890036014921680130d740048013001a0044044801f115e054c007808703a9003e5c7805700260224006801f02a622bc25c8743002a045c04987990032003c029813b0bb6037c017400f971e022400f84b9002600344578153002a045c011874300ae1e6400c82f9022602cc007802680471d0c02b87990032040c80780b902760a3405040198c6222946d540158026007c044800d115e054c31580190276026c0118b8f00ae004c044800d003e054c45784b905f2176c3b1802d005e00443a18b650a7e0db426c807f0a060052017c76305f21d0c067808c805b037c1b6853e8033008c0098089001a007c45780110032009c1b482e502222632013c0110032004c044800d003e054c45784b916ca263400889bf01c20424354836d021a249a00cc089003e12e4016802717b2022400f84b900221abc3ae8019011500b63a18089003e12e4009800d115e054c5c7866b0c61009e17c80268047004c044800d003e054c45784b90e86035c0718023001e18c49dd85430112007c25c82f903ea009e5f584b10d5d008e07180d700260224006801f115e151c07180d700260224006801f02a622bc25c87430c624eec2a18089003e12e47dc808f0d5d007e9ca8b8e8027009c00f800d0ec2004c0fb83410c861d0c19e802305f2262c2cf8bce804f007c3b08c9100260be40088743011200f425c8059023e4f5c2bc873b0b8e1c5a011c72f256a4084038401f8d520be4356866d06e60c82009c00905f200440098761209e0d3c033832104461d840448c9109720be43a1939d008a0be4872802680270be4009834f0eba1ab2009c089192212e400880670d5a02ac17c87430eba0d444598bf1118a46dc0108d930afe44ca006c01300460034648801f07c6338417c80110e8600b4019802f03fd00ce1f1801f19c20be4008939b01c61d7c9b58354805f038c3af8443268500b667082f9002202243b884b901da0d543af804e8027003400f83e319c20be40088743005a004c0aa812b27361be439d875f00e1004e648808902b2168445e8771002500b6006851116b9008e006801f07c60be400880330046193c0f084470ebe22741b986ac804700cc64883e319c2) (ReplayFast.packedGroup 3 0x52000c4a70006001c00e8009001614fc0068013001e106c6d186690d3a442400d8000801f0024005800307b2004c00680070a7e0f4c159801500464dac88a80010a7e005a006c00307f100261e983d905664784001801d000e002420d83d9151a519c0108013002a00b4253801d0836004c00a85910009002625380070006008400285e7094e1a7400383d900062a34a338021003a004c7e484470029000e253800d001e002400c83d307b20acca3382e90202000c0cc400d801e0034008801f0331004625380090032272a007c4a70012006400786130021003e1e9801302be0e5c0078024800f129c02380072421)) (q (ReplayFast.packedGroup 1 0x9da000c3d9000e000c00082ef001614fc00083d9000e0bbc00580130011002e010801d05c1002625383d9000e000400186f3000a00742ed830f0b22) (ReplayFast.packedGroup 0 0xb05094e00143b6801d000200840a14001800206ec8b480010376)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44191 : (runProg 6 (evenMask 217) (s44191,get4 s44191 0) p44191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h79 h84 h94 h111 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u47 := (R u111 Z2401 111)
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
  have good : Claims4 f s44191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7412,(R u1 Z3 1)⟩,⟨Z908,(R (R Z4779 u12 12) u76 76),Z908,Z908⟩,⟨Z1734,Z5419,Z1734,Z1734⟩,⟨(R u126 Z2388 126),Z6380,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R Z190 u84 84),Z3708,Z7589,(R Z190 u84 84)⟩,⟨Z1105,(R (R (R Z4858 u12 12) u76 76) u127 127),Z1105,Z1105⟩,⟨(R u116 Z1858 116),(R (R Z5585 u120 120) u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2642 116),Z6718,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4004 u12 12) u76 76),Z7778,(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),(R Z5060 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1996 7),Z5754,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6840,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R Z649 u79 79),(R Z4544 u120 120),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1461,Z5195,Z1461,Z1461⟩,⟨(R u74 Z2180 74),Z6002,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u64 Z3220 64),Z6997,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3527,Z7492,(R u65 Z22 65)⟩,⟨Z956,(R (R Z4800 u12 12) u76 76),Z956,Z956⟩,⟨Z1762,(R Z5442 u127 127),Z1762,Z1762⟩,⟨Z2472,Z6460,Z2472,Z2472⟩⟩,⟨⟨Z268,Z3775,Z7626,Z268⟩,⟨(R u7 Z1139 7),(R (R Z4879 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1897,(R Z5637 u127 127),Z1897,Z1897⟩,⟨(R u116 Z2700 116),Z6758,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4044 u12 12) u76 76),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1336 u94 94),(R (R Z5112 u84 84) u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2042,Z5794,Z2042,Z2042⟩,⟨(R u121 Z2951 121),Z6865,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4668,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1564,Z5242,Z1564,Z1564⟩,⟨Z2230,Z6068,Z2230,Z2230⟩,⟨Z3321,Z7193,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z7514,(R u1 Z39 1)⟩,⟨Z984,(R (R Z4821 u12 12) u76 76),Z984,Z984⟩,⟨Z1805,Z5509,Z1805,Z1805⟩,⟨(R u57 Z2518 57),Z6544,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3825,Z7689,(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R (R Z4899 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1931,(R Z5671 u127 127),Z1931,Z1931⟩,⟨Z2755,Z6795,Z2755,Z2755⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4190,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1375,(R Z5138 u84 84),Z1375,Z1375⟩,⟨Z2078,(R Z5840 u120 120),Z2078,Z2078⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6912,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z4734 u12 12) u76 76),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1611,(R Z5304 u120 120),Z1611,Z1611⟩,⟨(R Z2264 u12 12),Z6216,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3375,Z7227,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,Z7548,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,(R (R Z4839 u12 12) u76 76),Z1060,Z1060⟩,⟨Z1833,(R Z5539 u120 120),Z1833,Z1833⟩,⟨(R u116 Z2587 116),Z6616,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3875,Z7735,(R u71 Z329 71)⟩,⟨Z1210,Z4975,Z1210,Z1210⟩,⟨Z1965,(R Z5701 u127 127),Z1965,Z1965⟩,⟨Z2825,Z6814,Z2825,Z2825⟩⟩,⟨⟨Z602,Z4390,Z602,Z602⟩,⟨Z1403,(R (R Z5169 u84 84) u120 120),Z1403,Z1403⟩,⟨(R u121 Z2125 121),(R (R Z5870 u120 120) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),Z6959,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),Z5361,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2294 u76 76),Z6300,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3441,Z7307,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3503,Z7445,(R u1 Z7 1)⟩,⟨(R Z912 u84 84),(R (R (R Z4783 u12 12) u76 76) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1743,Z5426,Z1743,Z1743⟩,⟨(R u126 Z2394 126),Z6408,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z194,Z3715,Z7593,Z194⟩,⟨Z1115,(R (R Z4864 u12 12) u76 76),Z1115,Z1115⟩,⟨Z1862,Z5591,Z1862,Z1862⟩,⟨(R u116 Z2646 116),Z6723,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4014 u12 12) u76 76),Z7798,(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R Z5069 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2013 71),(R Z5773 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2877 u127 127),Z6844,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z4580 u120 120),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1484,(R Z5207 u127 127),Z1484,Z1484⟩,⟨Z2204,Z6012,Z2204,Z2204⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7009,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3546,Z7496,(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R (R Z4804 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1770,(R Z5463 u127 127),Z1770,Z1770⟩,⟨(R u111 Z2484 111),Z6476,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨Z287,Z3782,Z7643,Z287⟩,⟨(R u7 Z1146 7),(R (R Z4883 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1903,(R Z5646 u127 127),Z1903,Z1903⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6771,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4068,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R Z5119 u84 84),Z1349,Z1349⟩,⟨Z2053,(R Z5808 u120 120),Z2053,Z2053⟩,⟨(R u121 Z2955 121),Z6874,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z761,(R Z4699 u120 120),Z761,Z761⟩,⟨Z1574,(R Z5255 u120 120),Z1574,Z1574⟩,⟨Z2239,Z6088,Z2239,Z2239⟩,⟨Z3326,Z7204,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,Z7518,(R u65 Z62 65)⟩,⟨(R Z996 u52 52),(R (R Z4826 u12 12) u76 76),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1815,Z5516,Z1815,Z1815⟩,⟨(R u121 Z2542 121),Z6568,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z311 7),Z3833,Z7693,(R u7 Z311 7)⟩,⟨Z1193,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1193,Z1193⟩,⟨(R (R Z1950 u46 46) u54 54),Z5678,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2766,Z6799,Z2766,Z2766⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z4248,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨Z1384,(R Z5143 u84 84),Z1384,Z1384⟩,⟨(R Z2082 u120 120),(R (R Z5851 u120 120) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3021 57),Z6922,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z811,(R (R (R Z4748 u12 12) u76 76) u120 120),Z811,Z811⟩,⟨Z1637,(R (R Z5311 u120 120) u127 127),Z1637,Z1637⟩,⟨Z2271,Z6244,Z2271,Z2271⟩,⟨Z3382,Z7259,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3651,Z7560,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R (R Z4843 u12 12) u76 76),Z1072,Z1072⟩,⟨Z1846,(R Z5558 u127 127),Z1846,Z1846⟩,⟨(R u116 Z2598 116),Z6638,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3907,Z7744,(R u7 Z335 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4983,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1971,(R (R Z5706 u120 120) u127 127),Z1971,Z1971⟩,⟨Z2831,Z6821,Z2831,Z2831⟩⟩,⟨⟨Z609,Z4423,Z609,Z609⟩,⟨Z1412,(R (R Z5177 u84 84) u127 127),Z1412,Z1412⟩,⟨Z2136,Z5964,Z2136,Z2136⟩,⟨(R u116 Z3105 116),Z6972,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z864,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),Z864,Z864⟩,⟨(R u65 Z1695 65),(R Z5381 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6316,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3447,Z7320,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3512,Z7464,(R u1 Z14 1)⟩,⟨(R Z916 u84 84),(R (R Z4792 u12 12) u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1750,(R Z5430 u127 127),Z1750,Z1750⟩,⟨(R u111 Z2432 111),Z6420,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3727,Z7601,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z4868 u12 12) u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1871,(R Z5616 u127 127),Z1871,Z1871⟩,⟨Z2651,Z6727,Z2651,Z2651⟩⟩,⟨⟨Z386,(R (R Z4028 u12 12) u76 76),Z7808,Z386⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R Z5075 u84 84),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5780 u120 120),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u64 Z2898 64),Z6851,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u74 Z685 74),(R Z4612 u120 120),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R Z1495 u94 94),Z5223,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u111 Z2220 111),Z6036,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7018,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,Z7503,(R u65 Z30 65)⟩,⟨Z971,(R (R Z4809 u12 12) u76 76),Z971,Z971⟩,⟨Z1788,(R Z5487 u127 127),Z1788,Z1788⟩,⟨Z2491,Z6500,Z2491,Z2491⟩⟩,⟨⟨Z292,Z3787,Z7656,Z292⟩,⟨(R u71 Z1161 71),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1919,(R (R Z5651 u120 120) u127 127),Z1919,Z1919⟩,⟨Z2719,Z6782,Z2719,Z2719⟩⟩,⟨⟨(R u74 Z472 74),Z4108,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1363,(R Z5127 u84 84),Z1363,Z1363⟩,⟨Z2057,Z5828,Z2057,Z2057⟩,⟨(R u121 Z2959 121),Z6902,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z782,(R Z4712 u120 120),Z782,Z782⟩,⟨Z1584,(R Z5274 u120 120),Z1584,Z1584⟩,⟨Z2245,Z6180,Z2245,Z2245⟩,⟨Z3351,Z7211,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3610,Z7527,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1046,(R (R Z4831 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1819,(R Z5520 u127 127),Z1819,Z1819⟩,⟨(R u121 Z2550 121),Z6584,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3841,Z7705,(R u7 Z317 7)⟩,⟨Z1198,(R (R Z4920 u84 84) u127 127),Z1198,Z1198⟩,⟨Z1954,Z5689,Z1954,Z1954⟩,⟨Z2771,Z6805,Z2771,Z2771⟩⟩,⟨⟨(R Z518 u12 12),Z4313,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1391,(R Z5151 u84 84),Z1391,Z1391⟩,⟨(R u57 Z2093 57),(R (R Z5861 u120 120) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3031 57),Z6938,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5324 u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2279,Z6260,Z2279,Z2279⟩,⟨Z3388,Z7267,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z160,Z3665,Z7569,Z160⟩,⟨Z1076,(R (R Z4847 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u116 Z1850 116),(R Z5565 u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2613,Z6660,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z3980 u12 12) u76 76) u84 84),Z7753,(R u7 Z339 7)⟩,⟨Z1235,Z5008,Z1235,Z1235⟩,⟨Z1975,Z5730,Z1975,Z1975⟩,⟨Z2839,Z6829,Z2839,Z2839⟩⟩,⟨⟨Z621,Z4476,Z621,Z621⟩,⟨Z1421,(R Z5183 u84 84),Z1421,Z1421⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z5980,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6977,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z882,(R (R Z4769 u12 12) u76 76),Z882,Z882⟩,⟨(R u65 Z1703 65),(R Z5396 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2334 111),Z6348,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3470,Z7342,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,Z7482,(R u1 Z18 1)⟩,⟨Z940,(R (R (R Z4796 u12 12) u76 76) u120 120),Z940,Z940⟩,⟨Z1758,Z5438,Z1758,Z1758⟩,⟨(R (R u111 (R Z2451 u79 79) 111) u127 127),Z6436,(R (R u111 (R Z2451 u79 79) 111) u127 127),(R (R u111 (R Z2451 u79 79) 111) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3738,Z7608,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R Z4872 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1888,(R Z5631 u127 127),Z1888,Z1888⟩,⟨Z2659,Z6753,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4038 u12 12) u76 76) u120 120),Z7829,(R u1 Z402 1)⟩,⟨Z1316,(R Z5089 u84 84),Z1316,Z1316⟩,⟨Z2031,(R Z5786 u120 120),Z2031,Z2031⟩,⟨(R u57 Z2946 57),Z6858,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4640 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1554,(R Z5232 u120 120),Z1554,Z1554⟩,⟨Z2224,Z6052,Z2224,Z2224⟩,⟨Z3317,Z7175,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3569,Z7508,(R u65 Z34 65)⟩,⟨Z976,(R (R Z4813 u12 12) u76 76),Z976,Z976⟩,⟨Z1793,(R Z5502 u127 127),Z1793,Z1793⟩,⟨(R Z2506 u128 128),Z6516,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z296,Z3806,Z7663,Z296⟩,⟨(R u71 Z1169 71),(R (R Z4894 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1923,Z5661,Z1923,Z1923⟩,⟨(R (R Z2741 u54 54) u61 61),Z6788,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4124 u84 84),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1370,(R Z5132 u84 84),Z1370,Z1370⟩,⟨Z2069,(R Z5834 u127 127),Z2069,Z2069⟩,⟨(R u121 Z2963 121),Z6906,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z799,(R (R Z4725 u120 120) u127 127),Z799,Z799⟩,⟨(R (R Z1603 u79 79) u127 127),Z5290,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2253,Z6196,Z2253,Z2253⟩,⟨Z3357,Z7218,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3633,Z7539,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1053,(R (R (R Z4835 u12 12) u76 76) u120 120),Z1053,Z1053⟩,⟨Z1825,(R Z5529 u120 120),Z1825,Z1825⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6604,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3861,Z7714,(R u71 Z322 71)⟩,⟨Z1203,Z4955,Z1203,Z1203⟩,⟨Z1960,(R Z5695 u120 120),Z1960,Z1960⟩,⟨(R u126 Z2815 126),Z6810,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4360 u120 120),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1395,(R (R Z5162 u84 84) u120 120),Z1395,Z1395⟩,⟨(R u121 Z2117 121),(R Z5866 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z6952,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5349 u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2289,Z6276,Z2289,Z2289⟩,⟨Z3425,Z7278,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3690,Z7582,(R Z165 u12 12)⟩,⟨Z1088,(R (R Z4852 u12 12) u76 76),Z1088,Z1088⟩,⟨(R u116 Z1854 116),(R Z5580 u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2634 u52 52),Z6700,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z3992 u12 12) u76 76),Z7765,(R u7 Z343 7)⟩,⟨(R u121 Z1265 121),Z5052,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1984 7),(R Z5742 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2850,Z6834,Z2850,Z2850⟩⟩,⟨⟨Z632,Z4500,Z632,Z632⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5189 u84 84) u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u74 Z2171 74),Z5992,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u126 Z3198 126),Z6993,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z895,(R (R Z4774 u12 12) u76 76),Z895,Z895⟩,⟨Z1723,(R Z5412 u120 120),Z1723,Z1723⟩,⟨(R u126 Z2380 126),Z6364,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3488,Z7400,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,Z7413,(R u1 Z4 1)⟩,⟨Z909,(R (R Z4780 u12 12) u76 76),Z909,Z909⟩,⟨Z1735,Z5420,Z1735,Z1735⟩,⟨(R u126 Z2390 126),Z6384,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3710,Z7590,(R (R Z191 u76 76) u84 84)⟩,⟨Z1108,(R (R Z4859 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1859,(R Z5586 u127 127),Z1859,Z1859⟩,⟨(R u116 Z2643 116),Z6719,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4006 u12 12) u76 76),Z7783,(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R Z5061 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2007 71),Z5759,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2874 u120 120),Z6841,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z651 u79 79),Z4546,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5196,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2183,Z6004,Z2183,Z2183⟩,⟨(R (R Z3237 u47 47) u61 61),Z7000,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3530,Z7493,(R u65 Z23 65)⟩,⟨Z958,(R (R Z4801 u12 12) u76 76),Z958,Z958⟩,⟨Z1763,Z5443,Z1763,Z1763⟩,⟨(R u64 Z2474 64),Z6464,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z269,Z3776,Z7629,Z269⟩,⟨(R u7 Z1141 7),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1898,(R Z5640 u120 120),Z1898,Z1898⟩,⟨(R u116 Z2706 116),Z6759,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z4046 u12 12) u76 76) u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1341,(R (R Z5114 u84 84) u127 127),Z1341,Z1341⟩,⟨Z2044,(R Z5795 u127 127),Z2044,Z2044⟩,⟨(R u121 Z2952 121),Z6868,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4680,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1566,Z5245,Z1566,Z1566⟩,⟨(R u111 Z2232 111),Z6076,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3322,Z7195,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,Z7515,(R u1 Z41 1)⟩,⟨Z987,(R (R Z4822 u12 12) u76 76),Z987,Z987⟩,⟨Z1808,Z5510,Z1808,Z1808⟩,⟨(R u121 Z2535 121),Z6548,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3827,Z7690,(R u7 Z306 7)⟩,⟨Z1177,(R (R (R Z4900 u12 12) u76 76) u127 127),Z1177,Z1177⟩,⟨Z1937,Z5672,Z1937,Z1937⟩,⟨Z2757,Z6796,Z2757,Z2757⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),Z4208,(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨Z1378,(R Z5139 u84 84),Z1378,Z1378⟩,⟨(R Z2079 u120 120),Z5841,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6913,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4736 u12 12) u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1614,(R Z5306 u127 127),Z1614,Z1614⟩,⟨(R Z2267 u12 12),Z6232,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3376,Z7229,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,Z7551,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,(R (R Z4840 u12 12) u76 76),Z1064,Z1064⟩,⟨Z1836,Z5540,Z1836,Z1836⟩,⟨(R u116 Z2589 116),Z6628,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3880,Z7741,(R u71 Z332 71)⟩,⟨Z1222,(R Z4976 u120 120),Z1222,Z1222⟩,⟨Z1966,(R Z5702 u120 120),Z1966,Z1966⟩,⟨Z2826,Z6817,Z2826,Z2826⟩⟩,⟨⟨Z603,Z4392,Z603,Z603⟩,⟨Z1405,(R Z5170 u84 84),Z1405,Z1405⟩,⟨(R u121 Z2126 121),(R Z5871 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3060 121),Z6961,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R Z5362 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2295,Z6304,Z2295,Z2295⟩,⟨Z3443,Z7308,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3505,Z7446,(R u1 Z10 1)⟩,⟨(R Z913 u84 84),(R (R Z4786 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1744,Z5427,Z1744,Z1744⟩,⟨Z2396,Z6410,Z2396,Z2396⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3716,Z7596,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R (R (R Z4865 u12 12) u76 76) u120 120),Z1118,Z1118⟩,⟨(R u116 Z1863 116),(R Z5595 u120 120),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2647 116),Z6724,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4022 u12 12) u76 76),Z7799,(R u71 Z368 71)⟩,⟨Z1282,(R (R Z5070 u84 84) u120 120),Z1282,Z1282⟩,⟨(R u71 Z2016 71),(R Z5776 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 Z2886 64),Z6847,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u74 Z679 74),Z4582,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1485,Z5218,Z1485,Z1485⟩,⟨(R Z2210 u47 47),Z6014,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7011,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3547,Z7497,(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R (R Z4805 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1771,Z5479,Z1771,Z1771⟩,⟨(R u111 Z2485 111),Z6480,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨Z288,Z3783,Z7644,Z288⟩,⟨(R u7 Z1148 7),(R (R Z4885 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1905,(R Z5647 u120 120),Z1905,Z1905⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6774,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4069,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1352,(R Z5121 u84 84),Z1352,Z1352⟩,⟨Z2054,(R (R Z5815 u120 120) u127 127),Z2054,Z2054⟩,⟨(R u121 Z2956 121),Z6877,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z774,(R Z4700 u120 120),Z774,Z774⟩,⟨Z1578,(R Z5257 u127 127),Z1578,Z1578⟩,⟨Z2242,Z6100,Z2242,Z2242⟩,⟨Z3328,Z7205,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3591,Z7522,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1023,(R (R Z4828 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1816,Z5517,Z1816,Z1816⟩,⟨(R u121 Z2544 121),Z6572,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3835,Z7696,(R u7 Z314 7)⟩,⟨Z1194,(R Z4913 u84 84),Z1194,Z1194⟩,⟨Z1951,(R Z5679 u127 127),Z1951,Z1951⟩,⟨Z2767,Z6800,Z2767,Z2767⟩⟩,⟨⟨Z493,Z4300,Z493,Z493⟩,⟨Z1388,(R Z5144 u84 84),Z1388,Z1388⟩,⟨Z2083,(R Z5852 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z6923,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4749 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1638,(R Z5312 u127 127),Z1638,Z1638⟩,⟨Z2273,Z6248,Z2273,Z2273⟩,⟨Z3384,Z7264,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3653,Z7563,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1073,(R (R Z4844 u12 12) u76 76),Z1073,Z1073⟩,⟨(R u116 Z1847 116),Z5561,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2599 116),Z6640,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3976 u12 12) u76 76),Z7747,(R u7 Z336 7)⟩,⟨(R Z1232 u120 120),Z4987,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1972,(R Z5707 u127 127),Z1972,Z1972⟩,⟨Z2834,Z6824,Z2834,Z2834⟩⟩,⟨⟨Z615,Z4425,Z615,Z615⟩,⟨(R Z1415 u12 12),(R (R Z5180 u84 84) u120 120),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5968,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u116 Z3106 116),Z6973,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z875,(R (R (R Z4766 u12 12) u76 76) u84 84),Z875,Z875⟩,⟨(R u65 Z1698 65),Z5382,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2323 111),Z6324,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3449,Z7322,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3515,Z7469,(R u1 Z15 1)⟩,⟨Z917,(R (R Z4793 u12 12) u76 76),Z917,Z917⟩,⟨Z1752,Z5431,Z1752,Z1752⟩,⟨(R u111 Z2438 111),Z6424,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3729,Z7604,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z4869 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1876,(R Z5624 u127 127),Z1876,Z1876⟩,⟨Z2655,Z6750,Z2655,Z2655⟩⟩,⟨⟨Z387,(R (R Z4032 u12 12) u76 76),Z7822,Z387⟩,⟨(R (R Z1312 u10 10) u58 58),(R (R Z5085 u84 84) u120 120),(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨(R u71 Z2022 71),(R Z5782 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2901 u52 52) u54 54),Z6852,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u74 Z689 74),(R Z4620 u127 127),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R Z1496 u94 94),Z5224,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u111 Z2221 111),Z6040,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7027,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,Z7504,(R u65 Z31 65)⟩,⟨Z972,(R (R (R Z4810 u12 12) u76 76) u120 120),Z972,Z972⟩,⟨Z1789,(R Z5491 u120 120),Z1789,Z1789⟩,⟨Z2493,Z6504,Z2493,Z2493⟩⟩,⟨⟨Z293,Z3789,Z7659,Z293⟩,⟨(R u71 Z1163 71),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1920,(R Z5652 u127 127),Z1920,Z1920⟩,⟨Z2735,Z6783,Z2735,Z2735⟩⟩,⟨⟨(R u74 Z473 74),Z4116,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1365,(R Z5128 u84 84),Z1365,Z1365⟩,⟨Z2058,(R Z5829 u120 120),Z2058,Z2058⟩,⟨(R u121 Z2960 121),Z6903,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z783 u12 12),Z4716,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1590,(R Z5276 u127 127),Z1590,Z1590⟩,⟨Z2247,Z6184,Z2247,Z2247⟩,⟨Z3352,Z7215,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7530,(R u65 Z67 65)⟩,⟨Z1047,(R (R Z4832 u12 12) u76 76),Z1047,Z1047⟩,⟨Z1820,Z5524,Z1820,Z1820⟩,⟨(R u121 Z2551 121),Z6588,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3854,Z7707,(R u71 Z318 71)⟩,⟨Z1199,Z4923,Z1199,Z1199⟩,⟨Z1955,(R Z5690 u120 120),Z1955,Z1955⟩,⟨(R u126 Z2803 126),Z6806,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z519,Z4316,Z519,Z519⟩,⟨Z1392,(R Z5153 u84 84),Z1392,Z1392⟩,⟨(R u57 Z2095 57),(R Z5862 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z6946,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5337 u120 120),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2280,Z6264,Z2280,Z2280⟩,⟨Z3390,Z7268,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3675,Z7577,(R Z162 u12 12)⟩,⟨Z1077,(R (R (R Z4848 u12 12) u76 76) u127 127),Z1077,Z1077⟩,⟨Z1851,(R Z5576 u127 127),Z1851,Z1851⟩,⟨Z2629,Z6672,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z3982 u12 12) u76 76),Z7754,(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),Z5010,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1976,Z5736,Z1976,Z1976⟩,⟨Z2842,Z6831,Z2842,Z2842⟩⟩,⟨⟨Z623,Z4484,Z623,Z623⟩,⟨Z1424,(R (R Z5184 u84 84) u120 120),Z1424,Z1424⟩,⟨Z2164,Z5984,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6978,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z885,(R (R Z4771 u12 12) u76 76),Z885,Z885⟩,⟨(R u65 Z1704 65),(R Z5400 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u111 Z2336 111),Z6352,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3471,Z7378,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,Z7489,(R u65 Z19 65)⟩,⟨Z941,(R (R Z4797 u12 12) u76 76),Z941,Z941⟩,⟨Z1759,Z5439,Z1759,Z1759⟩,⟨(R (R u111 (R Z2452 u79 79) 111) u127 127),Z6448,(R (R u111 (R Z2452 u79 79) 111) u127 127),(R (R u111 (R Z2452 u79 79) 111) u127 127)⟩⟩,⟨⟨Z247,Z3739,Z7613,Z247⟩,⟨(R u7 Z1132 7),(R (R (R Z4873 u12 12) u76 76) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1893,Z5632,Z1893,Z1893⟩,⟨Z2665,Z6754,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4039 u12 12) u76 76) u120 120),Z7833,(R u1 Z404 1)⟩,⟨(R u74 Z1317 74),(R Z5102 u84 84),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2036,(R (R Z5787 u120 120) u127 127),Z2036,Z2036⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6859,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z707 7),Z4644,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1557,(R Z5234 u127 127),Z1557,Z1557⟩,⟨Z2225,Z6056,Z2225,Z2225⟩,⟨Z3318,Z7176,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3570,Z7511,Z35⟩,⟨Z978,(R (R Z4814 u12 12) u76 76),Z978,Z978⟩,⟨Z1796,(R Z5505 u127 127),Z1796,Z1796⟩,⟨Z2507,Z6520,Z2507,Z2507⟩⟩,⟨⟨Z297,Z3818,Z7668,Z297⟩,⟨(R u71 Z1171 71),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1924,(R Z5662 u127 127),Z1924,Z1924⟩,⟨(R (R Z2744 u54 54) u61 61),Z6789,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u74 Z485 74),(R Z4171 u84 84),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1372,(R (R Z5135 u84 84) u120 120),Z1372,Z1372⟩,⟨Z2071,(R Z5835 u120 120),Z2071,Z2071⟩,⟨(R u121 Z2964 121),Z6907,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z800,(R (R Z4728 u120 120) u127 127),Z800,Z800⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5291 u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2254,Z6200,Z2254,Z2254⟩,⟨Z3359,Z7221,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,Z7541,(R u65 Z71 65)⟩,⟨Z1054,(R (R Z4836 u12 12) u76 76),Z1054,Z1054⟩,⟨Z1827,(R Z5531 u127 127),Z1827,Z1827⟩,⟨(R (R Z2584 u52 52) u58 58),Z6608,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),Z3862,Z7723,(R u71 Z325 71)⟩,⟨Z1205,(R Z4965 u127 127),Z1205,Z1205⟩,⟨Z1961,(R Z5697 u127 127),Z1961,Z1961⟩,⟨(R u126 Z2816 126),Z6811,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z543 u76 76),Z4364,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1396,(R (R Z5164 u84 84) u127 127),Z1396,Z1396⟩,⟨(R u121 Z2119 121),(R (R Z5867 u120 120) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3047 121),Z6953,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,(R Z5351 u127 127),Z1659,Z1659⟩,⟨(R Z2290 u76 76),Z6280,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3427,Z7283,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3691,Z7584,(R Z166 u12 12)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4854 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1855,(R Z5581 u120 120),Z1855,Z1855⟩,⟨(R Z2635 u52 52),Z6714,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z3996 u12 12) u76 76),Z7769,(R u7 Z344 7)⟩,⟨(R u121 Z1268 121),(R Z5054 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1987 7),(R Z5750 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,Z6835,Z2863,Z2863⟩⟩,⟨⟨Z635,(R Z4504 u120 120),Z635,Z635⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5190 u84 84) u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2173,Z5996,Z2173,Z2173⟩,⟨(R u126 Z3204 126),Z6994,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z897,(R (R Z4775 u12 12) u76 76),Z897,Z897⟩,⟨Z1724,(R Z5415 u120 120),Z1724,Z1724⟩,⟨(R u126 Z2382 126),Z6368,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,Z7403,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7418,(R u1 Z5 1)⟩,⟨Z910,(R (R (R Z4781 u12 12) u76 76) u120 120),Z910,Z910⟩,⟨Z1737,Z5422,Z1737,Z1737⟩,⟨(R u126 Z2391 126),Z6400,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3712,Z7591,(R (R Z192 u76 76) u84 84)⟩,⟨Z1109,(R (R Z4861 u12 12) u76 76),Z1109,Z1109⟩,⟨(R u116 Z1860 116),Z5587,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2644 116),Z6720,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4008 u12 12) u76 76),Z7793,(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),(R Z5065 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2010 71),(R Z5771 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6842,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z652,Z4548,Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),Z5200,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7001,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3534,Z7494,(R u65 Z24 65)⟩,⟨Z961,(R (R Z4802 u12 12) u76 76),Z961,Z961⟩,⟨Z1764,Z5452,Z1764,Z1764⟩,⟨(R u111 Z2481 111),Z6468,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨Z270,Z3778,Z7633,Z270⟩,⟨(R u7 Z1143 7),(R (R Z4881 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1900,Z5643,Z1900,Z1900⟩,⟨(R (R u116 Z2713 116) u120 120),Z6760,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R (R Z4047 u12 12) u76 76) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1346,(R Z5115 u84 84),Z1346,Z1346⟩,⟨Z2047,Z5800,Z2047,Z2047⟩,⟨(R u121 Z2953 121),Z6869,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4684 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1568,(R Z5246 u127 127),Z1568,Z1568⟩,⟨(R u111 Z2233 111),Z6080,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3323,Z7202,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3581,Z7516,(R u1 Z42 1)⟩,⟨(R Z992 u52 52),(R (R (R Z4823 u12 12) u76 76) u120 120),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1813,Z5512,Z1813,Z1813⟩,⟨(R u121 Z2538 121),Z6552,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3829,Z7691,(R u7 Z309 7)⟩,⟨Z1182,(R (R (R Z4901 u12 12) u76 76) u120 120),Z1182,Z1182⟩,⟨(R (R Z1945 u46 46) u54 54),Z5673,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2758,Z6797,Z2758,Z2758⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z4218,(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨Z1379,(R Z5141 u84 84),Z1379,Z1379⟩,⟨(R Z2080 u120 120),(R Z5842 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3018,Z6918,Z3018,Z3018⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z4739 u12 12) u76 76),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u64 Z1615 64),(R Z5307 u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2269,Z6236,Z2269,Z2269⟩,⟨Z3378,Z7251,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3647,Z7553,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,(R (R Z4841 u12 12) u76 76),Z1067,Z1067⟩,⟨(R Z1839 u52 52),(R Z5541 u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2590 116),Z6632,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3881,Z7742,(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1229 u84 84),(R Z4978 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1968,(R Z5704 u127 127),Z1968,Z1968⟩,⟨Z2827,Z6818,Z2827,Z2827⟩⟩,⟨⟨Z605,Z4408,Z605,Z605⟩,⟨Z1407,(R (R Z5171 u84 84) u127 127),Z1407,Z1407⟩,⟨(R u121 Z2128 121),(R (R Z5872 u120 120) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z6963,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R Z5370 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6308,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3445,Z7309,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,Z7461,(R u1 Z12 1)⟩,⟨(R Z914 u84 84),(R (R Z4787 u12 12) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1746,(R Z5428 u120 120),Z1746,Z1746⟩,⟨(R u111 Z2428 111),Z6412,(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3722,Z7598,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R (R Z4866 u12 12) u76 76),Z1121,Z1121⟩,⟨(R u116 Z1864 116),(R Z5597 u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2648 116),Z6725,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4024 u12 12) u76 76),Z7802,(R u71 Z369 71)⟩,⟨Z1288,(R Z5071 u84 84),Z1288,Z1288⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5778 u127 127),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u64 Z2887 64),Z6848,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z680,Z4584,Z680,Z680⟩,⟨Z1487,(R Z5221 u127 127),Z1487,Z1487⟩,⟨(R u111 Z2216 111),Z6016,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7012,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3548,Z7500,(R u65 Z28 65)⟩,⟨(R Z968 u84 84),(R (R Z4806 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1773,(R Z5480 u127 127),Z1773,Z1773⟩,⟨(R u111 Z2487 111),Z6492,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨Z289,Z3784,Z7647,Z289⟩,⟨(R u7 Z1149 7),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1914,(R Z5649 u127 127),Z1914,Z1914⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6779,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4076,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5125 u84 84),Z1358,Z1358⟩,⟨Z2055,(R Z5825 u120 120),Z2055,Z2055⟩,⟨(R u121 Z2957 121),Z6880,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z779 u12 12),Z4704,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1580,Z5264,Z1580,Z1580⟩,⟨Z2243,Z6172,Z2243,Z2243⟩,⟨Z3335,Z7206,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,Z7525,(R u65 Z64 65)⟩,⟨Z1032,(R (R Z4829 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1817,(R Z5518 u120 120),Z1817,Z1817⟩,⟨(R u121 Z2547 121),Z6576,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3837,Z7701,(R u7 Z315 7)⟩,⟨Z1195,(R Z4917 u84 84),Z1195,Z1195⟩,⟨Z1952,Z5683,Z1952,Z1952⟩,⟨Z2769,Z6801,Z2769,Z2769⟩⟩,⟨⟨(R Z514 u12 12),(R Z4304 u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1389,(R (R Z5145 u84 84) u120 120),Z1389,Z1389⟩,⟨(R u57 Z2086 57),(R Z5857 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),Z6932,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1640,Z5315,Z1640,Z1640⟩,⟨Z2274,Z6252,Z2274,Z2274⟩,⟨Z3385,Z7265,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,Z7567,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1074,(R (R Z4845 u12 12) u76 76),Z1074,Z1074⟩,⟨Z1848,Z5562,Z1848,Z1848⟩,⟨(R u116 Z2602 116),Z6652,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7749,(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4990 u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1973,(R Z5714 u120 120),Z1973,Z1973⟩,⟨Z2836,Z6825,Z2836,Z2836⟩⟩,⟨⟨Z618,Z4472,Z618,Z618⟩,⟨Z1416,(R Z5181 u84 84),Z1416,Z1416⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z5972,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨(R u116 Z3117 116),Z6974,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z877,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z877,Z877⟩,⟨(R u65 Z1700 65),(R Z5387 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2325 111),Z6328,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3456,Z7325,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3517,Z7470,(R u1 Z16 1)⟩,⟨Z926,(R (R Z4794 u12 12) u76 76),Z926,Z926⟩,⟨Z1755,Z5434,Z1755,Z1755⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6428,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3733,Z7605,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z4870 u12 12) u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1879,Z5628,Z1879,Z1879⟩,⟨Z2656,Z6751,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4035 u12 12) u76 76),Z7823,(R u1 Z398 1)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R Z5087 u84 84) u127 127),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5783 u120 120),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u57 Z2939 57),Z6856,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z691 74),Z4632,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R Z1498 u94 94),Z5227,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u111 Z2222 111),Z6044,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7030,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,Z7506,(R u65 Z32 65)⟩,⟨Z973,(R (R Z4811 u12 12) u76 76),Z973,Z973⟩,⟨Z1790,(R Z5493 u127 127),Z1790,Z1790⟩,⟨Z2495,Z6508,Z2495,Z2495⟩⟩,⟨⟨Z294,Z3792,Z7660,Z294⟩,⟨(R u71 Z1165 71),(R (R Z4892 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1921,Z5658,Z1921,Z1921⟩,⟨Z2738,Z6785,Z2738,Z2738⟩⟩,⟨⟨(R u74 Z476 74),(R Z4122 u84 84),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1368,(R Z5130 u84 84),Z1368,Z1368⟩,⟨Z2061,(R Z5831 u127 127),Z2061,Z2061⟩,⟨(R u121 Z2961 121),Z6904,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z784 u12 12),(R Z4720 u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1600 u79 79),Z5287,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2248,Z6188,Z2248,Z2248⟩,⟨Z3353,Z7216,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z7535,(R u65 Z68 65)⟩,⟨Z1048,(R (R Z4833 u12 12) u76 76),Z1048,Z1048⟩,⟨Z1822,Z5527,Z1822,Z1822⟩,⟨Z2560,Z6600,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z319 71),Z3858,Z7708,(R u71 Z319 71)⟩,⟨Z1200,Z4925,Z1200,Z1200⟩,⟨Z1956,Z5691,Z1956,Z1956⟩,⟨(R u126 Z2806 126),Z6807,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z535,Z4330,Z535,Z535⟩,⟨Z1393,(R (R Z5154 u84 84) u120 120),Z1393,Z1393⟩,⟨(R u121 Z2112 121),(R Z5863 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),Z6950,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5340,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2282,Z6268,Z2282,Z2282⟩,⟨Z3422,Z7273,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3677,Z7578,(R Z163 u12 12)⟩,⟨Z1079,(R (R Z4849 u12 12) u76 76),Z1079,Z1079⟩,⟨(R u116 Z1852 116),Z5577,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2632,Z6674,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z3984 u12 12) u76 76),Z7759,(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),Z5032,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1977,(R Z5737 u127 127),Z1977,Z1977⟩,⟨Z2848,Z6832,Z2848,Z2848⟩⟩,⟨⟨Z625,Z4492,Z625,Z625⟩,⟨Z1427,(R (R Z5186 u84 84) u127 127),Z1427,Z1427⟩,⟨(R u74 Z2166 74),Z5986,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6983,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z887,(R (R Z4772 u12 12) u76 76),Z887,Z887⟩,⟨Z1706,(R Z5402 u127 127),Z1706,Z1706⟩,⟨Z2346,Z6356,Z2346,Z2346⟩,⟨Z3472,Z7391,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,Z7490,(R u65 Z20 65)⟩,⟨Z942,(R (R (R Z4798 u12 12) u76 76) u127 127),Z942,Z942⟩,⟨Z1760,(R Z5440 u120 120),Z1760,Z1760⟩,⟨(R (R u111 (R Z2453 u79 79) 111) u127 127),Z6452,(R (R u111 (R Z2453 u79 79) 111) u127 127),(R (R u111 (R Z2453 u79 79) 111) u127 127)⟩⟩,⟨⟨Z259,Z3756,Z7614,Z259⟩,⟨(R u7 Z1135 7),(R (R Z4874 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1894,(R Z5635 u120 120),Z1894,Z1894⟩,⟨(R u116 Z2694 116),Z6756,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4040 u12 12) u76 76) u120 120),Z7839,(R u1 Z405 1)⟩,⟨(R u74 Z1322 74),(R Z5107 u84 84),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2038,(R Z5788 u127 127),Z2038,Z2038⟩,⟨(R u121 Z2949 121),Z6862,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4648 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1558,Z5235,Z1558,Z1558⟩,⟨(R u111 Z2226 111),Z6060,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3319,Z7179,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,Z7512,(R u1 Z36 1)⟩,⟨Z981,(R (R Z4815 u12 12) u76 76),Z981,Z981⟩,⟨Z1799,(R (R Z5507 u120 120) u127 127),Z1799,Z1799⟩,⟨(R u57 Z2509 57),Z6532,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z298,Z3823,Z7678,Z298⟩,⟨(R u71 Z1172 71),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1925,Z5665,Z1925,Z1925⟩,⟨Z2748,Z6793,Z2748,Z2748⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4180 u84 84) u120 120),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1373,(R Z5136 u84 84),Z1373,Z1373⟩,⟨Z2074,(R (R Z5836 u120 120) u127 127),Z2074,Z2074⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6909,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z804,(R Z4732 u127 127),Z804,Z804⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5297 u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2256,Z6208,Z2256,Z2256⟩,⟨Z3372,Z7223,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z7542,Z88⟩,⟨Z1056,(R (R (R Z4837 u12 12) u76 76) u127 127),Z1056,Z1056⟩,⟨Z1829,Z5537,Z1829,Z1829⟩,⟨(R (R Z2585 u54 54) u58 58),Z6612,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z326 71),Z3866,Z7726,(R u71 Z326 71)⟩,⟨Z1206,Z4967,Z1206,Z1206⟩,⟨Z1962,Z5698,Z1962,Z1962⟩,⟨(R u126 Z2818 126),Z6812,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4369,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1398,(R Z5167 u84 84),Z1398,Z1398⟩,⟨(R u121 Z2121 121),(R Z5868 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3048 121),Z6954,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z5355,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2292 u76 76),Z6292,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3428,Z7294,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3696,Z7587,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z4856 u12 12) u76 76) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u116 Z1856 116),(R Z5583 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2637 u52 52),Z6716,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z3997 u12 12) u76 76),Z7772,(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),(R Z5056 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1990 7),(R (R Z5751 u120 120) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2864,Z6838,Z2864,Z2864⟩⟩,⟨⟨(R Z646 u79 79),Z4506,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5191 u84 84) u120 120) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u74 Z2175 74),Z5998,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u126 Z3207 126),Z6995,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z899,(R (R Z4777 u12 12) u76 76),Z899,Z899⟩,⟨Z1726,(R (R Z5416 u120 120) u127 127),Z1726,Z1726⟩,⟨(R u126 Z2384 126),Z6372,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3493,Z7405,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,Z7426,(R u1 Z6 1)⟩,⟨(R Z911 u84 84),(R (R Z4782 u12 12) u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1740,Z5423,Z1740,Z1740⟩,⟨(R u126 Z2393 126),Z6404,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3713,Z7592,(R (R Z193 u76 76) u84 84)⟩,⟨Z1114,(R (R Z4862 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u116 Z1861 116),Z5590,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2645 116),Z6721,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4012 u12 12) u76 76),Z7797,(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z5068 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5772,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6843,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z654,(R Z4550 u127 127),Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5205 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2198,Z6010,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7008,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3545,Z7495,(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R (R Z4803 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1765,(R Z5453 u127 127),Z1765,Z1765⟩,⟨(R u111 Z2482 111),Z6472,(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨Z271,Z3780,Z7639,Z271⟩,⟨(R u7 Z1145 7),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1902,(R Z5644 u120 120),Z1902,Z1902⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6763,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4048 u12 12) u76 76) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,(R Z5118 u84 84),Z1347,Z1347⟩,⟨Z2052,(R Z5806 u127 127),Z2052,Z2052⟩,⟨(R u121 Z2954 121),Z6870,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z758,Z4688,Z758,Z758⟩,⟨Z1569,Z5250,Z1569,Z1569⟩,⟨(R u111 Z2234 111),Z6084,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3324,Z7203,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,Z7517,(R u1 Z45 1)⟩,⟨(R Z994 u52 52),(R (R (R Z4825 u12 12) u76 76) u127 127),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1814,Z5513,Z1814,Z1814⟩,⟨(R u121 Z2541 121),Z6556,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3830,Z7692,(R u7 Z310 7)⟩,⟨Z1191,(R (R (R (R Z4902 u12 12) u76 76) u120 120) u127 127),Z1191,Z1191⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5677 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2761,Z6798,Z2761,Z2761⟩⟩,⟨⟨(R u74 Z491 74),Z4240,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1381,(R Z5142 u84 84),Z1381,Z1381⟩,⟨(R Z2081 u120 120),(R Z5850 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3019 57),Z6920,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4744 u12 12) u76 76),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1623,(R Z5310 u120 120),Z1623,Z1623⟩,⟨Z2270,Z6240,Z2270,Z2270⟩,⟨Z3380,Z7256,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3649,Z7557,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R (R Z4842 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1845,(R Z5556 u120 120),Z1845,Z1845⟩,⟨Z2596,Z6636,Z2596,Z2596⟩⟩,⟨⟨Z334,(R (R Z3895 u12 12) u76 76),Z7743,Z334⟩,⟨(R (R Z1230 u84 84) u120 120),Z4979,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z1969,(R Z5705 u120 120),Z1969,Z1969⟩,⟨Z2830,Z6819,Z2830,Z2830⟩⟩,⟨⟨Z606,(R Z4409 u120 120),Z606,Z606⟩,⟨Z1409,(R (R Z5175 u84 84) u120 120),Z1409,Z1409⟩,⟨Z2131,Z5956,Z2131,Z2131⟩,⟨(R (R Z3095 u52 52) u58 58),Z6966,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z859,(R (R (R Z4764 u12 12) u76 76) u84 84),Z859,Z859⟩,⟨(R u65 Z1694 65),(R Z5379 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6312,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3446,Z7316,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3509,Z7463,(R u1 Z13 1)⟩,⟨Z915,(R (R Z4790 u12 12) u76 76),Z915,Z915⟩,⟨Z1749,Z5429,Z1749,Z1749⟩,⟨(R u111 Z2429 111),Z6416,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3725,Z7599,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z4867 u12 12) u76 76) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1866,(R Z5614 u120 120),Z1866,Z1866⟩,⟨(R u116 Z2649 116),Z6726,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4026 u12 12) u76 76),Z7804,(R u71 Z370 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5072 u84 84) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u71 Z2019 71),Z5779,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,Z6849,Z2888,Z2888⟩⟩,⟨⟨(R u74 Z683 74),Z4608,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1490,Z5222,Z1490,Z1490⟩,⟨Z2219,Z6028,Z2219,Z2219⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7017,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,Z7502,(R u65 Z29 65)⟩,⟨Z969,(R (R Z4808 u12 12) u76 76),Z969,Z969⟩,⟨Z1787,Z5484,Z1787,Z1787⟩,⟨(R u111 Z2489 111),Z6496,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨Z291,Z3786,Z7648,Z291⟩,⟨(R u71 Z1158 71),(R (R Z4887 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1918,(R Z5650 u120 120),Z1918,Z1918⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6780,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4092,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1359,(R (R Z5126 u84 84) u127 127),Z1359,Z1359⟩,⟨Z2056,(R Z5827 u127 127),Z2056,Z2056⟩,⟨(R u121 Z2958 121),Z6901,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4707 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1581,Z5266,Z1581,Z1581⟩,⟨Z2244,Z6176,Z2244,Z2244⟩,⟨Z3339,Z7207,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,Z7526,(R u65 Z65 65)⟩,⟨Z1044,(R (R Z4830 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1818,Z5519,Z1818,Z1818⟩,⟨(R u121 Z2548 121),Z6580,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3840,Z7704,(R u7 Z316 7)⟩,⟨Z1197,(R (R Z4918 u84 84) u120 120),Z1197,Z1197⟩,⟨Z1953,(R Z5686 u127 127),Z1953,Z1953⟩,⟨Z2770,Z6802,Z2770,Z2770⟩⟩,⟨⟨(R Z515 u12 12),Z4308,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1390,(R (R Z5147 u84 84) u127 127),Z1390,Z1390⟩,⟨(R u57 Z2089 57),(R Z5860 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),Z6933,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1649,Z5319,Z1649,Z1649⟩,⟨Z2276,Z6256,Z2276,Z2276⟩,⟨Z3386,Z7266,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z141,Z3663,Z7568,Z141⟩,⟨Z1075,(R (R (R Z4846 u12 12) u76 76) u120 120),Z1075,Z1075⟩,⟨Z1849,(R Z5563 u120 120),Z1849,Z1849⟩,⟨Z2611,Z6656,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7750,(R u7 Z338 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z4994,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z1974,(R Z5716 u127 127),Z1974,Z1974⟩,⟨Z2837,Z6828,Z2837,Z2837⟩⟩,⟨⟨Z620,Z4474,Z620,Z620⟩,⟨(R Z1420 u12 12),(R (R Z5182 u84 84) u127 127),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z5976,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z6976,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z879,(R (R Z4768 u12 12) u76 76),Z879,Z879⟩,⟨(R u65 Z1701 65),(R Z5394 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u111 Z2332 111),Z6332,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3469,Z7333,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3519,Z7479,(R u1 Z17 1)⟩,⟨Z938,(R (R Z4795 u12 12) u76 76),Z938,Z938⟩,⟨Z1757,Z5435,Z1757,Z1757⟩,⟨(R (R u111 (R Z2450 u79 79) 111) u127 127),Z6432,(R (R u111 (R Z2450 u79 79) 111) u127 127),(R (R u111 (R Z2450 u79 79) 111) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3737,Z7607,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z4871 u12 12) u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1885,(R Z5629 u120 120),Z1885,Z1885⟩,⟨Z2658,Z6752,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4036 u12 12) u76 76),Z7826,(R u1 Z401 1)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R Z5088 u84 84),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨Z2030,(R Z5785 u127 127),Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z6857,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u74 Z696 74),Z4636,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1553,Z5231,Z1553,Z1553⟩,⟨Z2223,Z6048,Z2223,Z2223⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7173,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,Z7507,(R u65 Z33 65)⟩,⟨Z975,(R (R (R Z4812 u12 12) u76 76) u127 127),Z975,Z975⟩,⟨Z1791,(R Z5498 u127 127),Z1791,Z1791⟩,⟨Z2498,Z6512,Z2498,Z2498⟩⟩,⟨⟨Z295,Z3801,Z7662,Z295⟩,⟨(R u71 Z1167 71),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1922,(R Z5660 u120 120),Z1922,Z1922⟩,⟨(R (R Z2740 u54 54) u61 61),Z6786,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u74 Z483 74),(R Z4123 u84 84),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1369,(R Z5131 u84 84),Z1369,Z1369⟩,⟨Z2067,(R Z5832 u120 120),Z2067,Z2067⟩,⟨(R u121 Z2962 121),Z6905,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z798,(R Z4724 u120 120),Z798,Z798⟩,⟨(R (R Z1602 u79 79) u127 127),Z5288,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2250,Z6192,Z2250,Z2250⟩,⟨Z3355,Z7217,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3632,Z7538,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1049,(R (R Z4834 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1823,Z5528,Z1823,Z1823⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6602,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3859,Z7713,(R u71 Z321 71)⟩,⟨Z1201,(R Z4949 u120 120),Z1201,Z1201⟩,⟨Z1957,(R Z5692 u127 127),Z1957,Z1957⟩,⟨(R u126 Z2807 126),Z6808,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4356,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1394,(R (R Z5156 u84 84) u127 127),Z1394,Z1394⟩,⟨(R u121 Z2115 121),Z5864,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),Z6951,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1657 u128 128),Z5344,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2285,Z6272,Z2285,Z2285⟩,⟨Z3424,Z7274,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z164,Z3689,Z7581,Z164⟩,⟨Z1082,(R (R Z4850 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1853,(R Z5578 u120 120),Z1853,Z1853⟩,⟨Z2633,Z6688,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z3988 u12 12) u76 76),Z7762,(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),Z5047,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1981 7),(R Z5740 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2849,Z6833,Z2849,Z2849⟩⟩,⟨⟨Z631,Z4498,Z631,Z631⟩,⟨Z1433,(R (R Z5187 u84 84) u120 120),Z1433,Z1433⟩,⟨(R u74 Z2169 74),Z5988,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u126 Z3197 126),Z6988,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z888,(R (R Z4773 u12 12) u76 76),Z888,Z888⟩,⟨Z1712,(R Z5405 u120 120),Z1712,Z1712⟩,⟨(R u126 Z2377 126),Z6360,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3475,Z7398,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,Z7491,(R u65 Z21 65)⟩,⟨Z943,(R (R Z4799 u12 12) u76 76),Z943,Z943⟩,⟨Z1761,Z5441,Z1761,Z1761⟩,⟨Z2454,Z6456,Z2454,Z2454⟩⟩,⟨⟨Z267,Z3763,Z7623,Z267⟩,⟨(R u7 Z1137 7),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1895,Z5636,Z1895,Z1895⟩,⟨(R u116 Z2695 116),Z6757,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4042 u12 12) u76 76),Z7845,(R u74 (R u65 Z415 65) 74)⟩,⟨(R u74 Z1328 74),(R Z5110 u84 84),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2041,(R Z5793 u120 120),Z2041,Z2041⟩,⟨(R u121 Z2950 121),Z6864,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4664 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1560,Z5239,Z1560,Z1560⟩,⟨(R u111 Z2228 111),Z6064,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3320,Z7189,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,Z7513,(R u1 Z38 1)⟩,⟨Z982,(R (R Z4818 u12 12) u76 76),Z982,Z982⟩,⟨Z1802,(R Z5508 u127 127),Z1802,Z1802⟩,⟨(R u57 Z2512 57),Z6536,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3824,Z7681,(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z4898 u12 12) u76 76) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1928,(R Z5669 u120 120),Z1928,Z1928⟩,⟨Z2749,Z6794,Z2749,Z2749⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R Z4184 u84 84),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨Z1374,(R (R Z5137 u84 84) u127 127),Z1374,Z1374⟩,⟨(R Z2077 u120 120),(R Z5837 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6911,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1606,Z5303,Z1606,Z1606⟩,⟨Z2259,Z6212,Z2259,Z2259⟩,⟨Z3373,Z7226,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3642,Z7547,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,(R (R Z4838 u12 12) u76 76),Z1058,Z1058⟩,⟨Z1831,Z5538,Z1831,Z1831⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6614,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z3868,Z7729,(R u71 Z328 71)⟩,⟨Z1207,Z4968,Z1207,Z1207⟩,⟨Z1963,(R Z5699 u120 120),Z1963,Z1963⟩,⟨(R Z2821 u120 120),Z6813,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z599,Z4376,Z599,Z599⟩,⟨Z1399,(R Z5168 u84 84),Z1399,Z1399⟩,⟨(R u121 Z2123 121),(R Z5869 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),Z6955,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),(R Z5360 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2293 u76 76),Z6296,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3430,Z7298,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3707,Z7588,(R Z189 u76 76)⟩,⟨Z1103,(R (R Z4857 u12 12) u76 76),Z1103,Z1103⟩,⟨Z1857,(R Z5584 u120 120),Z1857,Z1857⟩,⟨(R u116 Z2640 116),Z6717,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4000 u12 12) u76 76),Z7777,(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),(R Z5058 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1993 7),(R Z5752 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6839,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R Z647 u79 79),(R Z4510 u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1447,(R (R Z5192 u84 84) u127 127),Z1447,Z1447⟩,⟨(R u74 Z2177 74),Z6000,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6996,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z907,(R (R Z4778 u12 12) u76 76),Z907,Z907⟩,⟨Z1729,(R Z5417 u127 127),Z1729,Z1729⟩,⟨(R u126 Z2386 126),Z6376,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3495,Z7407,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44191 ok44191)

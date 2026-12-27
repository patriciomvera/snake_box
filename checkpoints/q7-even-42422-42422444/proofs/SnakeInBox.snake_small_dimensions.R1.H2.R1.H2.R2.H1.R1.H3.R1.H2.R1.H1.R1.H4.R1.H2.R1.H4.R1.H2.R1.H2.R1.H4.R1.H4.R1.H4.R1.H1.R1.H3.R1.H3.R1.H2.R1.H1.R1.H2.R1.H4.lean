import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s17300 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963886876946251860) (lf 90117) (lf 90117)) (node (lf 16040468655) (lf 882790193923620890) (lf 16040468655) (lf 16040468655)) (lf 69825498701915) (lf 3342703)) (node (node (lf 81000833945388945089052676) (lf 131949852033136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15235375299) (lf 8781532981377116962864) (lf 15235375299) (lf 15235375299)) (lf 7047274597) (lf 9329115242)) (node (node (lf 1237129) (lf 909801898499457032) (lf 1237129) (lf 1237129)) (lf 50033081294923) (lf 7986798647) (lf 918828890439909420)) (node (node (lf 125355869642914) (lf 76972793921548) (lf 125355869642914) (lf 125355869642914)) (lf 1761367) (lf 3244337) (lf 123153758814262))) (node (node (node (lf 1335431) (lf 1080980466855444564) (lf 1335431) (lf 1335431)) (node (lf 132503030833297) (lf 107757508788256) (lf 132503030833297) (lf 132503030833297)) (lf 6510338129) (lf 3416479)) (node (node (lf 1433739) (lf 666607517010395144) (lf 1433739) (lf 1433739)) (node (lf 7822338331541218279556) (lf 107759119499332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1630363545428901930) (lf 1026906483658752028)) (node (node (lf 8043492070650799079562) (lf 7305577262904345001996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1495239061920104460) (lf 925793) (lf 1080958476622889004)) (node (node (lf 3288653833) (lf 855765297221861396) (lf 3288653833) (lf 3288653833)) (lf 9076798002144061571222) (lf 3162439) (lf 954865383637680186))) (node (node (node (lf 13221568645) (lf 1026940569861783642) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503578662) (lf 765702103586127908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1876069) (lf 9329115190)) (node (node (lf 5436219409) (lf 6493992579054663139336) (lf 5436219409) (lf 5436219409)) (node (lf 8486466157489704943750) (lf 999917871512141912) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407076245678) (lf 954848891365916700)) (node (node (lf 6375612447) (lf 7969687071156861091852) (lf 6375612447) (lf 6375612447)) (lf 13893198023) (lf 3260687) (lf 116556688949300)) (node (node (lf 837765199746654346) (lf 738671709728833556) (lf 837765199746654346) (lf 837765199746654346)) (lf 119311441764553) (lf 3244369) (lf 963880279473832008))) (node (node (node (lf 1122313) (lf 1080987064327864416) (lf 1122313) (lf 1122313)) (node (lf 12819325103) (lf 7453277330577507614758) (lf 12819325103) (lf 12819325103)) (lf 57731273252903) (lf 1026943869403299936)) (node (node (lf 46731190509573) (lf 7305676339897124077576) (lf 46731190509573) (lf 46731190509573)) (lf 48933166948361) (lf 2023651) (lf 1080949680529866780)) (node (node (lf 11208532131) (lf 738667311682322444) (lf 11208532131) (lf 11208532131)) (lf 6107603027) (lf 3211553) (lf 8456699956)) (node (node (lf 96768634470540) (lf 693636808134836246) (lf 96768634470540) (lf 96768634470540)) (lf 14698504347) (lf 3514795) (lf 963882478497087564)))) (node (node (node (node (lf 155659) (lf 1008922872817385556) (lf 155659) (lf 155659)) (node (lf 12819226791) (lf 6125057707475405668378) (lf 12819226791) (lf 12819226791)) (lf 105785658228184424664121374) (lf 3424627)) (node (node (lf 7527046280383705464964) (lf 6124949611188743929864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 55530505183301) (lf 8781623053369664536624) (lf 55530505183301) (lf 55530505183301)) (lf 8121032807) (lf 131949851967499)) (node (node (lf 1777813) (lf 972852293282758664) (lf 1777813) (lf 1777813)) (lf 99740291233317385788735498) (lf 8121032793) (lf 963864886311043116)) (node (node (lf 1368103) (lf 675621314945531924) (lf 1368103) (lf 1368103)) (lf 52232641372183) (lf 3424565) (lf 1080990361923141686))) (node (node (node (lf 1335443) (lf 981902374967394390) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 6979977248) (lf 3691421747) (lf 3691421747)) (lf 53332287299617) (lf 85771235524636)) (node (node (lf 1695879) (lf 675614716265152520) (lf 1695879) (lf 1695879)) (node (lf 47833655337027) (lf 972886377069412422) (lf 47833655337027) (lf 47833655337027)) (lf 62129856929895) (lf 85769020948508)) (node (node (lf 1286173) (lf 8191020978444014092300) (lf 1286173) (lf 1286173)) (lf 13758931085) (lf 3318163) (lf 8456159284)) (node (node (lf 7046832165) (lf 81370840039444) (lf 7046832165) (lf 7046832165)) (lf 1777753) (lf 3342663) (lf 102262635315258))) (node (node (node (lf 11074183301) (lf 1080983765792981082) (lf 11074183301) (lf 11074183301)) (node (lf 1414164371814629418) (lf 8781442902787499622436) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 13134550210374361710628) (lf 109960223457352)) (node (node (lf 1204243) (lf 738665112659066888) (lf 1204243) (lf 1204243)) (lf 57729259987013) (lf 62129454063665) (lf 8412724189696705167388)) (node (node (lf 4228112407) (lf 855760899175350284) (lf 4228112407) (lf 4228112407)) (lf 16040714439) (lf 3211543) (lf 1026943867054456884)) (node (node (lf 26941055131685) (lf 7231889370199221420052) (lf 26941055131685) (lf 26941055131685)) (lf 14564384969) (lf 3424597) (lf 1008916276150272072))) (node (node (node (lf 900799099506311300) (lf 125352379498596) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1556656) (lf 891803991053746214) (lf 1556656) (lf 1556656)) (lf 127008828350631) (lf 123154631426144)) (node (node (lf 10537312389) (lf 8781442887394336833544) (lf 10537312389) (lf 10537312389)) (lf 57729796874249) (lf 1859763) (lf 94566053478444)) (node (node (lf 11476983971) (lf 7969741114352389636108) (lf 11476983971) (lf 11476983971)) (lf 14430134419) (lf 3227943) (lf 1008918473160097846)) (node (node (lf 3288719399) (lf 6272631657866327261206) (lf 3288719399) (lf 3288719399)) (lf 1794261) (lf 3457381) (lf 1008918474770874444)))) (node (node (node (node (lf 548883) (lf 1026937271729553492) (lf 548883) (lf 548883)) (node (lf 3288702993) (lf 7305793443383040573466) (lf 3288702993) (lf 3288702993)) (lf 1008928926708973774) (lf 3408249)) (node (node (lf 647215) (lf 630578719991365640) (lf 647215) (lf 647215)) (node (lf 125907571876035) (lf 972881980096708670) (lf 125907571876035) (lf 125907571876035)) (lf 8121032805) (lf 9329164408)) (node (node (lf 50029725442067) (lf 5682263784414951669772) (lf 50029725442067) (lf 50029725442067)) (lf 981896882577490058) (lf 8523604031) (lf 1008900881645305900)) (node (node (lf 88859811120685952352403462) (lf 6272586620770541846548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 122610110881991) (lf 3359031) (lf 8456585270))) (node (node (node (lf 872488965) (lf 1026938370838528086) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 6494001601647080685604) (lf 3959873587) (lf 3959873587)) (lf 15101313240) (lf 85771236130844)) (node (node (lf 7600842271574581133446) (lf 693629116385280008) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 98531217785703672605851654) (lf 999907975907491910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 110620845065368920025317422) (lf 837755301054070812)) (node (node (lf 18143888187405) (lf 693631310576697356) (lf 18143888187405) (lf 18143888187405)) (lf 5436465223) (lf 3227913) (lf 109959216431156)) (node (node (lf 1333122666856742920) (lf 6493992585651732906004) (lf 1333122666856742920) (lf 1333122666856742920)) (lf 53332287348809) (lf 3375437) (lf 8855355999663247949896))) (node (node (node (lf 73735) (lf 1026943868396666976) (lf 73735) (lf 73735)) (node (lf 104466155454634) (lf 882795693897973796) (lf 104466155454634) (lf 104466155454634)) (lf 15369781444) (lf 116556286296075)) (node (node (lf 10134659219) (lf 7305658325498614562824) (lf 10134659219) (lf 10134659219)) (lf 44535120453641) (lf 16175186096) (lf 8855464061865049227292)) (node (node (lf 14966579355) (lf 972854491231813644) (lf 14966579355) (lf 14966579355)) (lf 53331750395977) (lf 3326231) (lf 125352379449396)) (node (node (lf 1351106279510458404) (lf 8781442893991406600212) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1008925627905638600) (lf 3424599) (lf 1035937873914544200))) (node (node (node (lf 614411) (lf 125352782266468) (lf 614411) (lf 614411)) (node (lf 5033746499) (lf 91266445082662) (lf 5033746499) (lf 5033746499)) (lf 1108016365720846534) (lf 125352379449351)) (node (node (lf 10256777031044682629126) (lf 7969876220142187741192) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 110514274869385) (lf 8523817079) (lf 837764096744439852)) (node (node (lf 1351717) (lf 7969759128750899150860) (lf 1351717) (lf 1351717)) (lf 1531272257522516036) (lf 3457321) (lf 116556688949302)) (node (node (lf 4228243499) (lf 891795196571336726) (lf 4228243499) (lf 4228243499)) (lf 1843405) (lf 3359083) (lf 1035940072535146572)))) (node (node (node (node (lf 1204357) (lf 1035944470984310868) (lf 1204357) (lf 1204357)) (node (lf 132503030849709) (lf 882795691481792544) (lf 132503030849709) (lf 132503030849709)) (lf 1008928926440472734) (lf 3506553)) (node (node (lf 1302673) (lf 6051198663690790535176) (lf 1302673) (lf 1302673)) (node (lf 125908377215173) (lf 891820485338775620) (lf 125908377215173) (lf 125908377215173)) (lf 8121032777) (lf 8412490002516081475612)) (node (node (lf 102814874558611) (lf 6272559594774731063308) (lf 102814874558611) (lf 102814874558611)) (lf 44535388921869) (lf 1040497) (lf 1026915281496997932)) (node (node (lf 126455515504774) (lf 7969687075554907602964) (lf 126455515504774) (lf 126455515504774)) (lf 122609976533143) (lf 3244351) (lf 900822188109135930))) (node (node (node (lf 4630683653) (lf 117656200872022) (lf 4630683653) (lf 4630683653)) (node (lf 169328347856916) (lf 747687705076613156) (lf 169328347856916) (lf 169328347856916)) (lf 7181492323) (lf 116557561364534)) (node (node (lf 2214731785) (lf 891787497707929608) (lf 2214731785) (lf 2214731785)) (node (lf 127008023060679) (lf 999910174930747466) (lf 127008023060679) (lf 127008023060679)) (lf 131957436235950) (lf 918820093944234012)) (node (node (lf 1302559) (lf 7010456379322219577356) (lf 1302559) (lf 1302559)) (lf 6375989323) (lf 3244301) (lf 112158239719476)) (node (node (lf 90067113590792198824411146) (lf 7453223277486374420500) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 66526963769429) (lf 3490125) (lf 8265096218100487585864))) (node (node (node (lf 1122439) (lf 1035951068054077536) (lf 1122439) (lf 1122439)) (node (lf 1564735) (lf 909817291662245924) (lf 1564735) (lf 1564735)) (lf 15369535652) (lf 119856096428122)) (node (node (lf 12013756563) (lf 8781397851398063046664) (lf 12013756563) (lf 12013756563)) (lf 48933703852101) (lf 811091) (lf 1035913684256079900)) (node (node (lf 1297054836638056464) (lf 7453223273088327909388) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 101553901283135817486237712) (lf 3277083) (lf 8053932084)) (node (node (lf 97318390292621) (lf 8781559987581718446100) (lf 97318390292621) (lf 97318390292621)) (lf 1558297154224275482) (lf 3440987) (lf 109959619477576))) (node (node (node (lf 1663115) (lf 126452293894246) (lf 1663115) (lf 1663115)) (node (lf 15235326147) (lf 7453367404769078444074) (lf 15235326147) (lf 15235326147)) (lf 1108016365720617126) (lf 125353654730852)) (node (node (lf 14429642899) (lf 7969885227341442498568) (lf 14429642899) (lf 14429642899)) (lf 972888033719779464) (lf 8523800679) (lf 900814491527741484)) (node (node (lf 55528894341157) (lf 891789699013197836) (lf 55528894341157) (lf 55528894341157)) (lf 14564368581) (lf 3440941) (lf 1026943867054456886)) (node (node (lf 7449600047) (lf 738675003700281370) (lf 7449600047) (lf 7449600047)) (lf 1679517) (lf 3506539) (lf 1080976069211586636))))) (node (node (node (node (node (lf 155653) (lf 981901275053113428) (lf 155653) (lf 155653)) (node (lf 11745452199) (lf 891797393312579610) (lf 11745452199) (lf 11745452199)) (lf 69825498701911) (lf 3482023)) (node (node (lf 81000834017446539126980612) (lf 5460866824533992112136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1613893) (lf 891809488611885104) (lf 1613893) (lf 1613893)) (lf 66528037642343) (lf 9329164394)) (node (node (lf 14563860617) (lf 972852292208951304) (lf 14563860617) (lf 14563860617)) (lf 58829979623499) (lf 7986667575) (lf 8265096202707324796972)) (node (node (lf 125355399856260) (lf 972854492306014220) (lf 125355399856260) (lf 125355399856260)) (lf 52232775721031) (lf 3326257) (lf 1080989262411497526))) (node (node (node (lf 1597575) (lf 1080980467258097748) (lf 1597575) (lf 1597575)) (node (lf 16174686353) (lf 107759119400992) (lf 16174686353) (lf 16174686353)) (lf 53332689952801) (lf 3383707)) (node (node (lf 1695883) (lf 666607518621007880) (lf 1695883) (lf 1695883)) (node (lf 8412634141899923931268) (lf 972885278631592004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1630361895557480490) (lf 85769960456220)) (node (node (lf 8043618172539944263818) (lf 7453151215494289850380) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1495237412451287052) (lf 3162371) (lf 1080958477025542188)) (node (node (lf 7046832167) (lf 882786895388737556) (lf 7046832167) (lf 7046832167)) (lf 9076770979996205891734) (lf 3211591) (lf 1008908579166224442))) (node (node (node (lf 10000375941) (lf 1026940570264436826) (lf 10000375941) (lf 10000375941)) (node (lf 11437512784544503578646) (lf 7231916400593078714404) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 57731139018789) (lf 9329164342)) (node (node (lf 9731940489) (lf 7231862342004387381256) (lf 9731940489) (lf 9731940489)) (node (lf 1646665) (lf 1071975465952804952) (lf 1646665) (lf 1646665)) (lf 1974385) (lf 963856090218020892)) (node (node (lf 2080595991) (lf 738667307118886924) (lf 2080595991) (lf 2080595991)) (lf 14966972619) (lf 3326223) (lf 117655797940276)) (node (node (lf 837764100167843978) (lf 6494001592850987663380) (lf 837764100167843978) (lf 837764100167843978)) (lf 14564384981) (lf 3342673) (lf 981894677983346760))) (node (node (node (lf 9740205138888510980100) (lf 123153759010912) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819325087) (lf 792724800862027814) (lf 12819325087) (lf 12819325087)) (lf 61029808136231) (lf 123154631311456)) (node (node (lf 46732801187861) (lf 7305703361494888349704) (lf 46732801187861) (lf 46732801187861)) (lf 57729259970569) (lf 2023635) (lf 1080949680932519964)) (node (node (lf 11476967587) (lf 8781388846397831544844) (lf 11476967587) (lf 11476967587)) (lf 6107619411) (lf 3244321) (lf 102262634922038)) (node (node (lf 95119165653132) (lf 6051225692985136201750) (lf 95119165653132) (lf 95119165653132)) (lf 122610245001371) (lf 3375461) (lf 981896877006602316)))) (node (node (node (node (lf 286731) (lf 1008922873220038740) (lf 286731) (lf 286731)) (node (lf 16040452263) (lf 6272631660065350516762) (lf 16040452263) (lf 16040452263)) (lf 123710025195727) (lf 3539315)) (node (node (lf 7527046286980976582794) (lf 6272523563778688778248) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 55531042054213) (lf 1071953475720249392) (lf 55531042054213) (lf 55531042054213)) (lf 7047274569) (lf 131950724497520)) (node (node (lf 1777801) (lf 999873891047030792) (lf 1777801) (lf 1777801)) (lf 8043708269824413548682) (lf 1693419988264484952) (lf 963864886713696300)) (node (node (lf 3691372583) (lf 8781325800401094754324) (lf 3691372583) (lf 3691372583)) (lf 65427317907479) (lf 3473717) (lf 126451891093558))) (node (node (node (lf 1597587) (lf 1008923972329013334) (lf 1597587) (lf 1597587)) (node (lf 3959857203) (lf 118754235842592) (lf 3959857203) (lf 3959857203)) (lf 6510288929) (lf 85771235541020)) (node (node (lf 1433759) (lf 675614717875765256) (lf 1433759) (lf 1433759)) (node (lf 47834058006599) (lf 108858631127110) (lf 47834058006599) (lf 47834058006599)) (lf 69826572574827) (lf 85769960472604)) (node (node (lf 18143888236565) (lf 666609717644263436) (lf 18143888236565) (lf 18143888236565)) (lf 112713499443340) (lf 3326211) (lf 102262634922036)) (node (node (lf 7046733833) (lf 1071938082556870676) (lf 7046733833) (lf 7046733833)) (lf 53332287348821) (lf 3490121) (lf 1080966173204283450))) (node (node (node (lf 13221666949) (lf 119855224127578) (lf 13221666949) (lf 13221666949)) (node (lf 1414164371814629402) (lf 7453367401470543560740) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1603336999258325028) (lf 109960223506504)) (node (node (lf 1543675923) (lf 8781388844198808289288) (lf 1543675923) (lf 1543675923)) (lf 40136939708425) (lf 1974510) (lf 1008892085552283676)) (node (node (lf 6375596055) (lf 882782497342226444) (lf 6375596055) (lf 6375596055)) (lf 16040845519) (lf 3227927) (lf 123152416636980)) (node (node (lf 26941055131661) (lf 7969759133148945661972) (lf 26941055131661) (lf 26941055131661)) (lf 15101272277) (lf 3473749) (lf 8855464086054305038408))) (node (node (node (lf 106507) (lf 125352782151780) (lf 106507) (lf 106507)) (node (lf 1597507) (lf 891803992664358950) (lf 1597507) (lf 1597507)) (lf 135805726941383) (lf 123154363039840)) (node (node (lf 14295408773) (lf 7305766411889671651336) (lf 14295408773) (lf 14295408773)) (lf 57730333745161) (lf 1728691) (lf 94566456131628)) (node (node (lf 12013854883) (lf 747674510937079820) (lf 12013854883) (lf 12013854883)) (lf 8043744303020015894674) (lf 3260711) (lf 112158239719478)) (node (node (lf 4228259887) (lf 747680008495218710) (lf 4228259887) (lf 4228259887)) (lf 1794253) (lf 3506533) (lf 1008918475173527628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035944469642133588) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7583703085) (lf 882790194729222170) (lf 7583703085) (lf 7583703085)) (lf 8265145767599913156766) (lf 3424633)) (node (node (lf 81605370723245044590002182) (lf 630578721601978376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 125907840311491) (lf 891820483728162884) (lf 125907840311491) (lf 125907840311491)) (lf 7047258185) (lf 774704901304713244)) (node (node (lf 50031738724379) (lf 666609712812425228) (lf 50031738724379) (lf 50031738724379)) (lf 981897982089117834) (lf 69826438225983) (lf 1008900882584829996)) (node (node (lf 95668720124038) (lf 7010456383720266088468) (lf 95668720124038) (lf 95668720124038)) (lf 122610110881943) (lf 3359035) (lf 131949449314358))) (node (node (node (lf 1409359877) (lf 1026938371241181270) (lf 1409359877) (lf 1409359877)) (node (lf 12550824099) (lf 7231871364596804927524) (lf 12550824099) (lf 12550824099)) (lf 1859683) (lf 94567329103916)) (node (node (lf 1187857) (lf 747672307484590088) (lf 1187857) (lf 1187857)) (node (lf 98531217821735768226848774) (lf 1071965570348154950) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 110621361578709332299202606) (lf 900805695434719260)) (node (node (lf 1279038238836817932) (lf 6051225687487578062860) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 6376005711) (lf 3260681) (lf 109959619084340)) (node (node (lf 1333122667527831560) (lf 7010501419716539875348) (lf 1333122667527831560) (lf 1333122667527831560)) (lf 66526963769431) (lf 3391821) (lf 918844283200045128))) (node (node (node (lf 188423) (lf 1026943868799320160) (lf 188423) (lf 188423)) (node (lf 104466155454618) (lf 891802891542118436) (lf 104466155454618) (lf 104466155454618)) (lf 15369781412) (lf 116557561659476)) (node (node (lf 10403111059) (lf 7453232278088559411208) (lf 10403111059) (lf 10403111059)) (lf 57730333745223) (lf 1974448) (lf 1026906485001322524)) (node (node (lf 12819095703) (lf 6125057699778824273932) (lf 12819095703) (lf 12819095703)) (lf 62127843418185) (lf 3162395) (lf 125352782102580)) (node (node (lf 1351104630041640972) (lf 891794095449096212) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1794139) (lf 3277145) (lf 109959216709704))) (node (node (node (lf 1155211) (lf 126451891126374) (lf 1155211) (lf 1155211)) (node (lf 13356277955) (lf 1071947978161913894) (lf 13356277955) (lf 13356277955)) (lf 1108016365720846502) (lf 125352379449355)) (node (node (lf 10256777044238822162438) (lf 882780300735184904) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 119310502125705) (lf 8121147495) (lf 837764097147093036)) (node (node (lf 3557138469) (lf 8191120057635816423436) (lf 3557138469) (lf 3557138469)) (lf 1531272257522515988) (lf 3195179) (lf 117655797940278)) (node (node (lf 7449468971) (lf 82470352060438) (lf 7449468971) (lf 7449468971)) (lf 1843357) (lf 3391851) (lf 112158239965260)))) (node (node (node (node (lf 1335429) (lf 1080980466318524500) (lf 1335429) (lf 1335429)) (node (lf 16174686383) (lf 792724797103849504) (lf 16174686383) (lf 16174686383)) (lf 1004422578034032798) (lf 3539321)) (node (node (lf 1433745) (lf 6124985639985762959368) (lf 1433745) (lf 1433745)) (node (lf 125907571875973) (lf 909834882237677636) (lf 125907571875973) (lf 125907571875973)) (lf 61030076604459) (lf 774704905868115996)) (node (node (lf 120409073885339) (lf 6493920523659648335884) (lf 120409073885339) (lf 120409073885339)) (lf 42336231399437) (lf 1040481) (lf 1035922480349102124)) (node (node (lf 3288653861) (lf 738671705165398036) (lf 3288653861) (lf 3288653861)) (lf 135804653068439) (lf 3350935) (lf 900822188511789114))) (node (node (node (lf 4630814725) (lf 1008926171352268890) (lf 4630814725) (lf 4630814725)) (node (lf 1387137825643986964) (lf 8781397866791225835556) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15504023779) (lf 119856096297014)) (node (node (lf 5435957257) (lf 74772159660040) (lf 5435957257) (lf 5435957257)) (node (lf 7896134315035445444742) (lf 1071967769371410506) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1080995317645164718) (lf 918820094346887196)) (node (node (lf 2214846491) (lf 7231817308207136849932) (lf 2214846491) (lf 2214846491)) (lf 7449731147) (lf 3162383) (lf 112158642372660)) (node (node (lf 102816082665643) (lf 738671708118220820) (lf 102816082665643) (lf 102816082665643)) (lf 66526426865737) (lf 3539277) (lf 954873080219074632))) (node (node (node (lf 1237127) (lf 123153356243040) (lf 1237127) (lf 1237127)) (node (lf 34638576148527) (lf 90166933454884) (lf 34638576148527) (lf 34638576148527)) (lf 1892455) (lf 119854821228555)) (node (node (lf 14161240211) (lf 6494019600652427411464) (lf 14161240211) (lf 14161240211)) (lf 57729796874309) (lf 811059) (lf 1035913684658733084)) (node (node (lf 10625756950164884652048) (lf 738667310071709708) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 101553901350691461298454544) (lf 3473693) (lf 8456585268)) (node (node (lf 95119232770189) (lf 81370840432660) (lf 95119232770189) (lf 95119232770189)) (lf 1558297154224209946) (lf 3473755) (lf 8265096220299510841420))) (node (node (node (lf 1155085) (lf 131949449314410) (lf 1155085) (lf 1155085)) (node (lf 13624729795) (lf 972870984980430890) (lf 13624729795) (lf 13624729795)) (lf 9076870067985174806694) (lf 126451891093515)) (node (node (lf 14429708439) (lf 8191246156226359771144) (lf 14429708439) (lf 14429708439)) (lf 118760746303624) (lf 8523800663) (lf 900814491930394668)) (node (node (lf 125905692565667) (lf 8781541968785162420236) (lf 125905692565667) (lf 125905692565667)) (lf 14564368533) (lf 3457325) (lf 1035951066443415606)) (node (node (lf 11879702699) (lf 747682203089240090) (lf 11879702699) (lf 11879702699)) (lf 1008926177527169180) (lf 3539307) (lf 112158642733132))))) (node (node (node (node (node (lf 286725) (lf 8412724220483030745172) (lf 286725) (lf 286725)) (node (lf 12819226795) (lf 84667764310042) (lf 12819226795) (lf 12819226795)) (lf 69825364451415) (lf 3359091)) (node (node (lf 6346382602072256233604) (lf 5682227753418909384712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 55531042021443) (lf 891809490222497840) (lf 55531042021443) (lf 55531042021443)) (lf 7584161895) (lf 131949449314315)) (node (node (lf 1777815) (lf 999873890375827464) (lf 1777815) (lf 1777815)) (lf 99739700883462732043010058) (lf 16577781975) (lf 954857687056285740)) (node (node (lf 1026915284114751620) (lf 1071933684510949388) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 52232775720983) (lf 3375413) (lf 125352379449398))) (node (node (node (lf 1204363) (lf 116556689244244) (lf 1204363) (lf 1204363)) (node (lf 1080961229026328720) (lf 108857020432416) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6510338081) (lf 3408255)) (node (node (lf 1302663) (lf 6272568599774962565128) (lf 1302663) (lf 1302663)) (node (lf 8412670172895966150788) (lf 909835983359918150) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13355938164155175485482) (lf 85770363109404)) (node (node (lf 8043618171440365453450) (lf 666609716033650700) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1495239061920055308) (lf 3227907) (lf 94566456688684)) (node (node (lf 7046750217) (lf 81369229426708) (lf 7046750217) (lf 7046750217)) (lf 9076798002144061472918) (lf 3227975) (lf 1008908579568877626))) (node (node (node (lf 11074117765) (lf 1035947769116541018) (lf 11074117765) (lf 11074117765)) (node (lf 1531963) (lf 7453277329477995986980) (lf 1531963) (lf 1531963)) (lf 1603338648727339076) (lf 102263910498362)) (node (node (lf 11879456909) (lf 7305649318299359805448) (lf 11879456909) (lf 11879456909)) (lf 44535120453701) (lf 62129856913489) (lf 963856090620674076)) (node (node (lf 4228112411) (lf 747674506507845644) (lf 4228112411) (lf 4228112411)) (lf 16040714443) (lf 3178773) (lf 117656200593460)) (node (node (lf 837765199679471754) (lf 747678908983590932) (lf 837765199679471754) (lf 837765199679471754)) (lf 123709622509769) (lf 3375445) (lf 981894678385999944))) (node (node (node (lf 13490004101) (lf 8855473108646722584676) (lf 13490004101) (lf 13490004101)) (node (lf 105015844126878) (lf 8781532975879558823974) (lf 105015844126878) (lf 105015844126878)) (lf 108203214782563847118798886) (lf 123154362990688)) (node (node (lf 10182981046450943836164) (lf 7453277314084833198088) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 57730333810761) (lf 2023603) (lf 85770363666460)) (node (node (lf 12013838499) (lf 6494001588452941152268) (lf 12013838499) (lf 12013838499)) (lf 14430150867) (lf 3277089) (lf 109959216431158)) (node (node (lf 96768634421388) (lf 7010456384819777716246) (lf 96768634421388) (lf 96768634421388)) (lf 999919527894007962) (lf 3391845) (lf 8412724216084984234060)))) (node (node (node (node (lf 548875) (lf 8855464092651374805076) (lf 548875) (lf 548875)) (node (lf 16040583343) (lf 6272640667264605274138) (lf 16040583343) (lf 16040583343)) (lf 123710025162959) (lf 3252619)) (node (node (lf 7527046286980775231620) (lf 6493884492663606050824) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 55531042086981) (lf 891817185193279550) (lf 55531042086981) (lf 55531042086981)) (lf 7584161893) (lf 9060728952)) (node (node (lf 118757323341960) (lf 1071931485487693832) (lf 118757323341960) (lf 118757323341960)) (lf 927853687049044106) (lf 8523800671) (lf 981879284820557868)) (node (node (lf 6912663591) (lf 6051225691885624573972) (lf 6912663591) (lf 6912663591)) (lf 103367511432038939215151174) (lf 3506485) (lf 126452293746742))) (node (node (node (lf 1597603) (lf 1008923972731666518) (lf 1597603) (lf 1597603)) (node (lf 3557187619) (lf 130849266532384) (lf 3557187619) (lf 3557187619)) (lf 6510223393) (lf 85771235967004)) (node (node (lf 1695903) (lf 693629111553441800) (lf 1695903) (lf 1695903)) (node (lf 56630687899719) (lf 1071965570347958342) (lf 56630687899719) (lf 56630687899719)) (lf 69826572574823) (lf 85770363125788)) (node (node (lf 18143888236557) (lf 8781316788803793485836) (lf 18143888236557) (lf 18143888236557)) (lf 1695823) (lf 3383707) (lf 918844280247222324)) (node (node (lf 7046832137) (lf 6125057704176870785044) (lf 7046832137) (lf 7046832137)) (lf 48934106603593) (lf 3195211) (lf 102263038083130))) (node (node (node (lf 13221798021) (lf 8486529217773582450784) (lf 13221798021) (lf 13221798021)) (node (lf 1414162721943142426) (lf 882795692287361060) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1603338648727093284) (lf 112158239719431)) (node (node (lf 1812111379) (lf 6272640657369000624136) (lf 1812111379) (lf 1812111379)) (lf 48933703852103) (lf 16175186096) (lf 1008892086491807772)) (node (node (lf 10671579287) (lf 891789696731185164) (lf 10671579287) (lf 10671579287)) (lf 44535523156041) (lf 3277079) (lf 123153356161076)) (node (node (lf 24741897609229) (lf 7231916391796985692180) (lf 24741897609229) (lf 24741897609229)) (lf 14564368585) (lf 3490133) (lf 1026930674257133640))) (node (node (node (lf 221195) (lf 1080989262948466788) (lf 221195) (lf 221195)) (node (lf 4765294659) (lf 909818391173873702) (lf 4765294659) (lf 4765294659)) (lf 131407143297191) (lf 123153758814219)) (node (node (lf 954848892909928580) (lf 7305793433487435923464) (lf 954848892909928580) (lf 954848892909928580)) (lf 99135754527523827993837576) (lf 135255098540210) (lf 94566053494828)) (node (node (lf 15235080355) (lf 8781397853597086302220) (lf 15235080355) (lf 15235080355)) (lf 1744981) (lf 3309863) (lf 112158642372662)) (node (node (lf 7449485359) (lf 882787997316579350) (lf 7449485359) (lf 7449485359)) (lf 1794205) (lf 3539301) (lf 1026932873280389196)))) (node (node (node (node (lf 1106053) (lf 8855473099850629562452) (lf 1106053) (lf 1106053)) (node (lf 11216124826914795126800) (lf 972862188887408666) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1008928926708973726) (lf 3449251)) (node (node (lf 1187979) (lf 5682263782215928414216) (lf 1187979) (lf 1187979)) (node (lf 125908377182403) (lf 7969885260326791331908) (lf 125908377182403) (lf 125908377182403)) (lf 8121098345) (lf 774704901438930972)) (node (node (lf 85232590831888008332066826) (lf 6051198665889813790732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1679437) (lf 14093884494345342271550) (lf 1008900882987483180)) (node (node (lf 1035923583015338118) (lf 7231817312605183361044) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 135804250415303) (lf 3440955) (lf 131949851967542))) (node (node (node (lf 4630585349) (lf 1080981566367072342) (lf 4630585349) (lf 4630585349)) (node (lf 12550824083) (lf 7305658340891777351716) (lf 12550824083) (lf 12550824083)) (lf 6913040483) (lf 94567329153068)) (node (node (lf 2214731789) (lf 765686706262507528) (lf 2214731789) (lf 2214731789)) (node (lf 118211393167559) (lf 111057654382666) (lf 118211393167559) (lf 118211393167559)) (lf 132507192058063) (lf 900805695837372444)) (node (node (lf 1279039888305586188) (lf 6125012663782550487052) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 7449747535) (lf 3178765) (lf 954875276826345524)) (node (node (lf 1400875) (lf 7231862348601457147924) (lf 1400875) (lf 1400875)) (lf 66526426882121) (lf 3440973) (lf 918844283602698312))) (node (node (node (lf 319495) (lf 8855473106447699329120) (lf 319495) (lf 319495)) (node (lf 104466155389082) (lf 891802893152731172) (lf 104466155389082) (lf 104466155389082)) (lf 125909249589412) (lf 116557561708628)) (node (node (lf 12013723795) (lf 747672310303211528) (lf 12013723795) (lf 12013723795)) (lf 48933166964745) (lf 974931) (lf 1026906485403975708)) (node (node (lf 14966579351) (lf 6272631652368769122316) (lf 14966579351) (lf 14966579351)) (lf 53331750363153) (lf 3195163) (lf 126451891093556)) (node (node (lf 1351106279510409228) (lf 891794097059708948) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 52232909840411) (lf 3342681) (lf 1080973869785677896))) (node (node (node (lf 1269899) (lf 1080990362460094566) (lf 1269899) (lf 1269899)) (node (lf 13624713411) (lf 8781623047872106397734) (lf 13624713411) (lf 13624713411)) (lf 1071983720075411622) (lf 125353654681700)) (node (node (lf 10256777044239291965446) (lf 7453376393276635529224) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 119310502109321) (lf 8121147479) (lf 7822320301741961707564)) (node (node (lf 6778363941) (lf 792710507210866700) (lf 6778363941) (lf 6778363941)) (lf 1531270608053633044) (lf 3260715) (lf 117656200593462)) (node (node (lf 4228243495) (lf 972859989864153110) (lf 4228243495) (lf 4228243495)) (lf 1745101) (lf 3441003) (lf 112158642618444)))) (node (node (node (node (lf 1597573) (lf 116556286476372) (lf 1597573) (lf 1597573)) (node (lf 11879686289) (lf 91266444738592) (lf 11879686289) (lf 11879686289)) (lf 1843297) (lf 3187075)) (node (node (lf 1695889) (lf 6493920521460625080328) (lf 1695889) (lf 1695889)) (node (lf 125908377182341) (lf 972885277557784644) (lf 125908377182341) (lf 125908377182341)) (lf 1630363545429098570) (lf 774704906270769180)) (node (node (lf 120409073868947) (lf 7010429357724455305228) (lf 120409073868947) (lf 120409073868947)) (lf 44535388872717) (lf 991345) (lf 94566053920812)) (node (node (lf 2617548809) (lf 747678904554356756) (lf 2617548809) (lf 2617548809)) (lf 9076798002144061571270) (lf 3547567) (lf 918836586618650682))) (node (node (node (lf 9463472261) (lf 1008926171754922074) (lf 9463472261) (lf 9463472261)) (node (lf 169328347742228) (lf 6494019616045590200356) (lf 169328347742228) (lf 169328347742228)) (lf 15369789635) (lf 123154631229494)) (node (node (lf 3288604689) (lf 74773770272776) (lf 3288604689) (lf 3288604689)) (node (lf 8486430125394151096454) (lf 118754235842640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131957436039342) (lf 8265096193911231774748)) (node (node (lf 2214846487) (lf 7305604284502109274124) (lf 2214846487) (lf 2214846487)) (lf 6375989319) (lf 3211535) (lf 1008922871206674484)) (node (node (lf 6862972516324592599178) (lf 7969732111551181389844) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 66526963769417) (lf 3178833) (lf 954873080621727816))) (node (node (node (lf 1368199) (lf 123153758896224) (lf 1368199) (lf 1368199)) (node (lf 69823216705591) (lf 1071946878650482724) (lf 69823216705591) (lf 69823216705591)) (lf 61029942616135) (lf 119856096542810)) (node (node (lf 7748434236364146507923) (lf 7010528434717234380808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 44535120437257) (lf 679987) (lf 85769960898588)) (node (node (lf 1297089471455674384) (lf 7969732107153134878732) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 101553901350691461164236816) (lf 3490077) (lf 131949449314356)) (node (node (lf 97318390243469) (lf 1071938082557263892) (lf 97318390243469) (lf 97318390243469)) (lf 1558295504352788506) (lf 3490139) (lf 954875279242330188))) (node (node (node (lf 24740957888517) (lf 131949851967594) (lf 24740957888517) (lf 24740957888517)) (node (lf 14161600707) (lf 999892582744703018) (lf 14161600707) (lf 14161600707)) (lf 62129454243941) (lf 126452293746699)) (node (node (lf 963857191810515078) (lf 891787499989942280) (lf 963857191810515078) (lf 963857191810515078)) (lf 118760746287240) (lf 8523800631) (lf 8265060173910305767468)) (node (node (lf 125905692565637) (lf 8191264172823892541452) (lf 125905692565637) (lf 125905692565637)) (lf 14295802005) (lf 3522861) (lf 123152416636982)) (node (node (lf 11879702695) (lf 765696601867157530) (lf 11879702695) (lf 11879702695)) (lf 1826911) (lf 3162479) (lf 8265105231896812109908))))) (node (node (node (node (node (lf 548869) (lf 1008922871877861460) (lf 548869) (lf 548869)) (node (lf 16040452267) (lf 972862187813208090) (lf 16040452267) (lf 16040452267)) (lf 69825364418639) (lf 3391859)) (node (node (lf 7526974222789667537028) (lf 630578716770140168) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 46734412161093) (lf 972874283515314224) (lf 46734412161093) (lf 46734412161093)) (lf 66527500755017) (lf 131950724448368)) (node (node (lf 1220745) (lf 74773770665992) (lf 1220745) (lf 1220745)) (lf 99740291179273090748661770) (lf 8121147481) (lf 954857687458938924)) (node (node (lf 125355869642884) (lf 5682272796012252938260) (lf 125355869642884) (lf 125355869642884)) (lf 48934106488855) (lf 3391797) (lf 125352782102582))) (node (node (node (lf 1335435) (lf 981902374564741206) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 108858631045152) (lf 1466419) (lf 1466419)) (lf 6510288977) (lf 112159246352395)) (node (node (lf 1433735) (lf 7305586267904576503816) (lf 1433735) (lf 1433735)) (node (lf 8412670172896167501956) (lf 8781560015069509140550) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1957999) (lf 1035913683047727132)) (node (node (lf 8043618172539877081226) (lf 7969660049559096819724) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 13758980293) (lf 3285391) (lf 8053506100)) (node (node (lf 3288637449) (lf 972858889278324756) (lf 3288637449) (lf 3288637449)) (lf 9076798001593970114710) (lf 3260743) (lf 1026922977675739194))) (node (node (node (lf 13221601413) (lf 1080983765390327898) (lf 13221601413) (lf 13221601413)) (node (lf 34638576050203) (lf 792723701350400036) (lf 34638576050203) (lf 34638576050203)) (lf 1603338648727339044) (lf 102263910547514)) (node (node (lf 11879456905) (lf 7453223270889304653832) (lf 11879456905) (lf 11879456905)) (lf 48933166964805) (lf 62129856716849) (lf 981870488727535644)) (node (node (lf 6375596059) (lf 765688905285763084) (lf 6375596059) (lf 6375596059)) (lf 14966972615) (lf 3162391) (lf 119854821228596)) (node (node (lf 1417261) (lf 6494019607249497178132) (lf 1417261) (lf 1417261)) (lf 15101272279) (lf 3391829) (lf 1008916275747618888))) (node (node (node (lf 13490069641) (lf 1035953266674679908) (lf 13490069641) (lf 13490069641)) (node (lf 1564849) (lf 7453376409769309945894) (lf 1564849) (lf 1564849)) (lf 131407143526599) (lf 123153356161035)) (node (node (lf 14295408787) (lf 792708308187611144) (lf 14295408787) (lf 14295408787)) (lf 48933703852041) (lf 1859795) (lf 1008900880973856812)) (node (node (lf 15235063971) (lf 7453232280287582666764) (lf 15235063971) (lf 15235063971)) (lf 14698602707) (lf 3326241) (lf 109959619084342)) (node (node (lf 1433647) (lf 855766396733489174) (lf 1433647) (lf 1433647)) (lf 1843419) (lf 3424613) (lf 1008918473831350348)))) (node (node (node (node (lf 286739) (lf 1026937271326900308) (lf 286739) (lf 286739)) (node (lf 1450033) (lf 765696606027989018) (lf 1450033) (lf 1450033)) (lf 123710025162911) (lf 3375481)) (node (node (lf 385035) (lf 7305541231908302716936) (lf 385035) (lf 385035)) (node (lf 97926681079912863791333380) (lf 891817186803892286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66527500738633) (lf 8456699915)) (node (node (lf 1269787) (lf 5534689831825006821388) (lf 1269787) (lf 1269787)) (lf 981897982156300426) (lf 8523735135) (lf 8412724198492798189612)) (node (node (lf 30239724199971) (lf 6125012668180596998164) (lf 30239724199971) (lf 30239724199971)) (lf 119311441748167) (lf 3522869) (lf 8053932086))) (node (node (node (lf 7158066364012550996100) (lf 8855464093750886432854) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557187603) (lf 6272640672762163413028) (lf 3557187603) (lf 3557187603)) (lf 15101321433) (lf 85771236081692)) (node (node (lf 1695919) (lf 7305604282303086018568) (lf 1695919) (lf 1695919)) (node (lf 98530627489893313900199942) (lf 972886378143219782) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 69826438324327) (lf 837755300651417628)) (node (node (lf 15944730714125) (lf 5682272791614206427148) (lf 15944730714125) (lf 15944730714125)) (lf 5436465227) (lf 3178761) (lf 954873077803057204)) (node (node (lf 1333122667527847972) (lf 6272631656766815633428) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 66526426882133) (lf 3342667) (lf 8412634141893413404744))) (node (node (node (lf 1105927) (lf 1026943867457142880) (lf 1105927) (lf 1105927)) (node (lf 105015911211163) (lf 7969876235535350530084) (lf 105015911211163) (lf 105015911211163)) (lf 125909316706469) (lf 112159515148364)) (node (node (lf 1812127763) (lf 6494001586253917896712) (lf 1812127763) (lf 1812127763)) (lf 57729796874311) (lf 16175186096) (lf 1008892086894460956)) (node (node (lf 12819095707) (lf 76971182915596) (lf 12819095707) (lf 12819095707)) (lf 53331750412361) (lf 3293463) (lf 123153758814260)) (node (node (lf 26941055082509) (lf 792714905257377812) (lf 26941055082509) (lf 26941055082509)) (lf 15101272265) (lf 3539285) (lf 1026930674659786824))) (node (node (node (lf 352267) (lf 1080989263351119972) (lf 352267) (lf 352267)) (node (lf 5033730115) (lf 8781559997477323096102) (lf 5033730115) (lf 5033730115)) (lf 135805189808295) (lf 123154631475296)) (node (node (lf 10256632915856606773254) (lf 882780299124572168) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 119310502125765) (lf 2023543) (lf 94566456148012)) (node (node (lf 15235113123) (lf 7453250294686092181516) (lf 15235113123) (lf 15235113123)) (lf 48933972254741) (lf 3408169) (lf 116556286296118)) (node (node (lf 3154468903) (lf 891795194960723990) (lf 3154468903) (lf 3154468903)) (lf 1843413) (lf 3457383) (lf 1026932873683042380)))) (node (node (node (node (lf 1138821) (lf 1035944470581657684) (lf 1138821) (lf 1138821)) (node (lf 11879702701) (lf 765702099425329184) (lf 11879702701) (lf 11879702701)) (lf 1008928926708908190) (lf 3473785)) (node (node (lf 1187975) (lf 666607513789169672) (lf 1187975) (lf 1187975)) (node (lf 125907840344261) (lf 8191246189211708604484) (lf 125907840344261) (lf 125907840344261)) (lf 7584161865) (lf 8264916049926136627228)) (node (node (lf 85232590957989897410068490) (lf 6124985642184786214924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 44535388921925) (lf 1040505) (lf 1026915281094344748)) (node (node (lf 126455045701766) (lf 693635711844433940) (lf 126455045701766) (lf 126455045701766)) (lf 122609976631447) (lf 3506491) (lf 8456699958))) (node (node (node (lf 1409392645) (lf 1080981566769725526) (lf 1409392645) (lf 1409392645)) (node (lf 169328347856932) (lf 7453232293481722200100) (lf 169328347856932) (lf 169328347856932)) (lf 7181475939) (lf 9329115188)) (node (node (lf 5435957261) (lf 792708304429383688) (lf 5435957261) (lf 5435957261)) (node (lf 127007486189767) (lf 972888577166475338) (lf 127007486189767) (lf 127007486189767)) (lf 131957436235982) (lf 8265060165114212745244)) (node (node (lf 86321998758028) (lf 6272586616372495335436) (lf 86321998758028) (lf 86321998758028)) (lf 5302214727) (lf 3195149) (lf 1008918473160097844)) (node (node (lf 58827831877675) (lf 7305649324896429572116) (lf 58827831877675) (lf 58827831877675)) (lf 53332287332425) (lf 3457357) (lf 7896161336625625464904))) (node (node (node (lf 581639) (lf 1035951067651424352) (lf 581639) (lf 581639)) (node (lf 102816283967642) (lf 8191264186018032074788) (lf 102816283967642) (lf 102816283967642)) (lf 125909249589412) (lf 1008923973335646294)) (node (node (lf 14161207443) (lf 747672311913824264) (lf 14161207443) (lf 14161207443)) (lf 57729259986953) (lf 974899) (lf 8855473069064303984668)) (node (node (lf 14966841503) (lf 7231862344203410636812) (lf 14966841503) (lf 14966841503)) (lf 101553310987325458780586000) (lf 3244315) (lf 126452293746740)) (node (node (lf 97318390292645) (lf 909808493958610964) (lf 97318390292645) (lf 97318390292645)) (lf 1558297154224275530) (lf 3359067) (lf 1080973870188331080))) (node (node (node (lf 1400971) (lf 1080990362862747750) (lf 1400971) (lf 1400971)) (node (lf 14161584323) (lf 1071947978162110502) (lf 14161584323) (lf 14161584323)) (lf 1108012517094375590) (lf 125352782102539)) (node (node (lf 84023517546408279781031942) (lf 891787498379329544) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 118760746303684) (lf 8121147447) (lf 8265042159511796252716)) (node (node (lf 6778429477) (lf 891789697402585100) (lf 6778429477) (lf 6778429477)) (lf 1531272257522401300) (lf 3391789) (lf 119854821228598)) (node (node (lf 7449468967) (lf 1071939182069088278) (lf 7449468967) (lf 7449468967)) (lf 1745053) (lf 3457387) (lf 1080976068808933452)))) (node (node (node (node (lf 1204359) (lf 116556689129556) (lf 1204359) (lf 1204359)) (node (lf 16174686381) (lf 96764002959392) (lf 16174686381) (lf 16174686381)) (lf 53332690018337) (lf 3219847)) (node (node (lf 1302667) (lf 7305577260705321746440) (lf 1302667) (lf 1302667)) (node (lf 8412670172896167502018) (lf 999906875724660804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1630363545429098538) (lf 1008892084880834588)) (node (node (lf 6862900449933387776138) (lf 7231790286609372577804) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1495239061920104516) (lf 991329) (lf 94566456573996)) (node (node (lf 7046750245) (lf 765693303332274196) (lf 7046750245) (lf 7046750245)) (lf 8191327264458147414166) (lf 3227973) (lf 918836587021303866))) (node (node (node (lf 11074084997) (lf 8855464095949909688410) (lf 11074084997) (lf 11074084997)) (node (lf 34638307581975) (lf 7010528450110397169700) (lf 34638307581975) (lf 34638307581975)) (lf 15369789603) (lf 9329000502)) (node (node (lf 5436088337) (lf 6125057697579801018376) (lf 5436088337) (lf 5436088337)) (node (lf 8486466154191170060422) (lf 130849266532432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1080995317645164718) (lf 954848890963263516)) (node (node (lf 4228128799) (lf 693631313797922828) (lf 4228128799) (lf 4228128799)) (lf 7449731143) (lf 3244303) (lf 116556286296116)) (node (node (lf 783720904639398026) (lf 8191093040436098662420) (lf 783720904639398026) (lf 783720904639398026)) (lf 12691900407449987498056) (lf 3211601) (lf 8265105225299742343240))) (node (node (node (lf 1630343) (lf 1080987063925211232) (lf 1630343) (lf 1630343)) (node (lf 11732412989545260630046) (lf 765703203097755686) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 61029942616103) (lf 119856096591962)) (node (node (lf 1220629) (lf 7231889363602151653384) (lf 1220629) (lf 1220629)) (lf 57730333745221) (lf 1666396739890462770) (lf 85770363551772)) (node (node (lf 2886000675) (lf 8191093036038052151308) (lf 2886000675) (lf 2886000675)) (lf 5839167571) (lf 3178785) (lf 131949851967540)) (node (node (lf 96768634470564) (lf 1071938082557460500) (lf 96768634470564) (lf 96768634470564)) (lf 14967070875) (lf 3277151) (lf 954875279644983372))) (node (node (node (lf 42334217805837) (lf 8456700010) (lf 42334217805837) (lf 42334217805837)) (node (lf 15235342531) (lf 882802290967740464) (lf 15235342531) (lf 15235342531)) (lf 66527500755045) (lf 8053932043)) (node (node (lf 1237141) (lf 909801896888844296) (lf 1237141) (lf 1237141)) (lf 1663051) (lf 7986798679) (lf 918828890037256236)) (node (node (lf 94569074278532) (lf 909804097522712588) (lf 94569074278532) (lf 94569074278532)) (lf 972894631594852500) (lf 3178801) (lf 123153356161078)) (node (node (lf 12819243183) (lf 855768595756744730) (lf 12819243183) (lf 12819243183)) (lf 53332690034775) (lf 3285391) (lf 963886876543598676))))))
set_option maxRecDepth 524288 in
private def p17300 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x32c0678910961f014c5874b8f867e11741584b8d815e02740ca801b00d12e2e0a680d301f92e2621a84468cfb0d7c1d583728cf719f433d42a7887e05ec229429f853e00741534b878b1e08da5c2c5b706452e0e14c8b8186ca0dfa13bc4e708a61144026827705412dfe57e8b26894312ac2504b7d85321142110c43f087a00ba10cc21904412dee071813296f3087c1344b778b6e176a5bac21f099d2dce115824c96e301c40378b6c96df184c2fa467d8a2e19f25b6c43709452dae1b083dc8ab70c842db855a96d300640bf4b67808e021a2d1c5370b45097e0f5825e8b4316840314b6587ce0fc40908019010d2d8e01e808696c30534069811e96bf0f3c218446788ce11ac276427d84fe09f4276427984f20a825aec5c306b52d2613180b095a7055c5694b43809a0a825a0c5b7063d188e1a5862295a708345694b3d863a02022b5c0f10ad60642596cb2d01e12ce61c480f6966f14ec5a04ae195d205fa311c20d097d18860788b37022918761c0845b0581185629585848c1b1184305c26d056114b6296858484f309e413b84ec8c0b16442c241b980de06e2301c33316710c2603883088c0301c45a440ef827a03ba2ffc13d167917f61988b42810701ac04145e785ce2b82031c05100c504560368114822f01b408b42b180ae0ac2183c071060d0abe02b82ae8567015c159419180aa064207bc05301ed03c602980f081e7014c07940f580a603d2182c0710609020603580808baf18542eb45d18c2a17422f0c6150bcd16ce31085b28aef18842bb45258c1a149229dc61d0a75148e30e85228b3b18742fe458f8b3a163a2bec59d0af917762f085dc8b9b17842e645b98bc216e22d5c5e10b5515762f0855c8bef180c2fb45ef8c0617ba2dbc6030b6d17a630185e88a57188c29545f18c4617c22cdc59b0c0117562cd85d48b87166c2e145df8bfe177a2e9c5ff0ba515962ff856489bf182c26f452b8c0a137a009c52b0025149629280128a47148c009419380ba064a578c07715e10c2e03c830a811b01cc046408980e60222186c07906190c4603c8310832f01740cb419580ba06520ccc05d0331071603b81c4837b01dc0de41bf80ee06fa0e0c0770381070e03b81c2857b017c15e40fd80b603f2043c073010d02160398084811701cc045406980b201a2090c0750241047e03a811e824b01d409242bf80be0afa15dc05f05752b6613d8ad8959f00fc5674b5b83a62d662c5857b8c0615ea160c05f058116662a585988b5f166c2d745538a6a18742a940ef819603ba5abc76b0a2e1db25aac2b907452d4e02c803f00d11506161835a812715040494b518a3a21225a7c4c706b12d360378b188b4316842974b4b965a05725a4c2710611187e211815c8b5b187c2d64b4780ee07ec058430f80f20c3a110c2210161001e0288006961f024c58780f0800f018c00382ae862701e41894b4580ba07f405840838062020a5a1c05105a20ac25a0c5bd06b1150e2a18092967f10740ae4b3d80a203c2184c49b06112cee2118aca8a6314c42e0453b8a76024a303c6210c0e137a59cc42306b52b5e0498ad702b92cde2a58556966b0804260459f8c1a167a2d4c59b0b51161e2c38b209667058c0bf453d8a7a024a565c09306b62b2c29d4b318402132a0dcc24703712cbe28f87c8960f0174583415980de06e205cc051017204f40ac80ef165b152c2b14b1580e603140ee8b1496571d6428b875a832707f40c945718c0615c258fcb1f10fd2c1e0fe8b06962f08ac0b98b169653083c134474b8a361d2a309c6150c25171e31085c6964f08ac11c4b258456092a591c51d10f92c861158236963f147c42e4b1d846209741254b1381862c4a58dc22b162d15a630685688a6318342984b1980a6024c58780f6962f08dc57e824a8b27188c2c945378c3e14da2f9c4df0be6178a58ac045010915ce30f8572962701cc01e80848a7f14fc04945a58c1a1692293c0530a4d2c4602980ee8a4f149c049454b8c1a152a587c54b0c1a14fa293c5270a81151e30e85469617024c585852e961b08242acc05d032515362ff85588a4f149c2a680ee8aab187c2aa45a18c3a168256bcb0b0abd048e03a81228ad715342ff856a8be7188c302456d80f22b5a294c5290ad9061e31085f28303060400d81869617187429d4b0980ba0824583c16103252c1600e8b03805a05fa580c7250a321c82093c075024d2bf657e859295ff05ac0b684ec8b0f184427fc6210b0d0e3627f82ad07191646311859095fb188c2c24afb86c20dca304c229031a09022ebc60909bd172630a85c88a5b14b42eb83d68b2f17742f0859695f3171457bc6230bad2bd626f85d90c2a18222c4c6150b112bce111821b01612bc610181be95df0eb4576c35f06e12bae00c802b05412ba60b2816304ad2b9e129825700ee058c10281be874b09ec1d24ae580f20d0413d831295c72b8c48182cf11f12b8e570890705a623da570c2e5059a23f256fc05f057a141415d4add8bfe153256dc0a3015200ba0b3c16502ce13b256cc05f06820aea56bc34306252b5626584d304022b4e1a580b095a3138427383a0959f01640638068959b1684565c61d0b79105610084be874b01e41a0830a873f0e94271839e88231054056841095930c0c25045e58c421792563c30307b92b161ff836307ad) (q (ReplayFast.packedGroup 6 0x2b8c484447585a20b5c55e4355858611d41aa89d31406282c16882cb05aa276c54e4a0f82f208f4323844c941711d41aa89d314060b0c02f8a0b05c20b9c4ed8a929417017c1618aa905ba276c54a4a0393a60d5423a82c300be016450188f911ee0b644ed88ec940701641618a0312060b144ed88f09407016416182cd058e23bc4edc023002a0df44eac3f10541274e084847486ab0d544a6c6650a2e19aa44fc23f1519189e31382e705d22aba313caa905d62aaa23ac05f00b211d444f89d305d2275223ac62705a211d2450c56502b9189e02c8a1f11410d5602c841d00420d5431388a091d7169c2d28add0a7e00240784627883a189c475493d859223ba475c355004201640848902916f10ec229489789ce13841d14619916e235a2d5c5ab0c31189e1de84798a361a321aac355004211e4313810905d6017c554462780be2aaa23cc2d506aa042416b802115790d56010835508eb0b5c4ed43558042017c4e9430588f2138423a41dd87020f42010c02105860c14313889711b60f4416e805f03ba0de454b41dd80420b0c44b88db07a202a405283e90825020e0418a03025e2532041c131025624f2010c627060a0d441aa889707020ba402f805d00b600540108a6b13e227540658a270bfe152429b819d03422954542817f038e07740418978912f189c17482e7060a017c0848aae8c4f0c1402f80590c4e10a445c462786a20c1402c805f11f6189c1a783550152029447c8109113e22e444b83810831225e02c805f00b6229c09e80cb00ba234458781f503d223ac13388e28c4f016402f807100da189c47a88af07c6225a182c34f06a202a40528a0b141e0e0420b82cf05a2016416689090212228c4558a0b143604f41e980cb0c4203c4458854907c616b44808271060922b60a18b9e912f029400f889587f20482442c885112e220c0968894910b2214443812f11592216098812b110928be0bc844c943f017c02c88a3059e227a455c05f00b6016445582cf114d286e02f8059117a0b3c45c4a178b1208da507c0a9014a1062506c41911f5168e2d180809417017c02c8a0b15620ba447d4a0b85a20b3c48548e78c2a08da45bc19b11cd22ce45981a3116d28260d281ad143527f64e7889d034a270a4f4c641164d154e21d8476800f14cc2d382d1000d097e09f825e819b02dc0a3812f07aa2cf42a980cc93c709b416382ae93970d2415e49a1943e068450e499f841209924c8c09d0136130208ac27506150336066812f022925c657f855892b30f5408b495583de0642310c143019e04ac3104947818601a246ec5f70bb5236e02d80590219233621b844489ab135426b8936916b10ec22848a5863e222e2dc85ea8d07011c0464663886e1966223863b970e17b231ac175089918a6596815c87270e4c314863b0a2e18d232ac4470c8f17a42c5463f845208e2314c3930c52191a318c50516a918b603f830312b118ae4cd812d122918a61c980ff132218b401381c7002e05fc31480a1004e156403b8a2f0c5628f40d18a408c5701d403b8a0b0142009c2ac82670d0518a605080270ab201dc0b986310c5218ac46681ab14bd18ae0398077033a236c452888b04ce237445a823f025a18aa314c1070caa18a2318c07700ea28340cf8a0e8c5b03fc1c989910142009c2ac81b7128e099c31f862d0cb218c44b883ef0cc518c603980750c6226824a3c0a1013e251a32cc65907ce198a46dc19d0336236a341c68312aa18aa4c9c437088d251e13282688cab01dc32a8947025a04bc4cf49478caa01cc03b89190256251a4aac07300ee25540968a168cb31964316499187e6261e28f85170cdd2526181849c8d0728fc4f4823f145d191618183d6872703fc322839312921a0c3174971804a005c076494987e6197a49bc3730c8708e4320c58f0b9d0e4e3208393162e18da320c3930c8202840138075126e156432181730c6d24de0e3868b802e0f96013817e87271904319839307c9190e504823f13c518c6318823f130e2784098892e87cb01cc03b8637163605c40f140ff8142027c5d680ff07ca09943214683822619741f3865f8cd2146c3484643929218ba318c07300ea27ec4c7813112690f964c980ff0c820e4e12e869081ff18ec4c98bad0c62272c07f83930c86097431a8655036e0f921c9c09f004a03f403c807502260e4a32ac07300ee01d449b89fd0262264231dcbab0c73147428b868a87cb18fc12e8682872718ec31c897106ce0e4c1f2463b8cbe097431d463987ce0fa431c825d0cde0ee432a49cb975e18aa318cbad139618c25d5c07300ee087c0f049cb813e028413289488cb3044c32c494981fe2682331c51f0cc524e64a4893892e301cc03b824712e204bc4e549a180e62ec44a4cbab134204bc4a44bb180e601d449c46318a2e18c249cc93913fd2ebe12e86308c7b10041ec46398c720ee431e46438a2e190a5d6c07300ea03fc09b493f826204ac49f49938c8a191e28b86469273264c0988938975704ac096891c92a304bc4a84ba9840605a40ca4ba783fa2e8a5d2c04701112e8e0b081949743118c1594b9f819e2c3a19cc071067214ea482c41f085224125cec5170a3a21da3ebc51d0a2e1f5a5cbc05b172d2e6e21b844a97330c6418b891e8b4316841574b9780be0e7a5cac46d03292e4e1978b0e9723) (ReplayFast.packedGroup 6 0x13741ba4981894e132a445c11f11160c8a2ddc5bb12ef146c28f882492b3146c42d495586ee109c18f4951888a14241bb49478dca146c36649418ec2146c3a6493d86a20c7a484c50508e123fe13d8341061923ee12c8b78919b17d42f088cc849b165c126485f90be146428b882090bf208c28e88248a43231c1f880a98152148428c851710bd148605488610a3a218a054c51b0a42147c4404023804602a418944a5887213e425248f58b9a17aa472c8dd07b9238e1a28b7491c30a0413a845082df05bc0b1845291b7139c270839c91af0a5c45a48d58c2213fc2e3823909ba0dca40dc1710506115a409c81b095a204a3dbc4ab095e2052066c3b3077a1eda065c0cb0199234e1b088d316d5195e32b837491a72be41b848d181822cda463c21f09a5231628d851f0f5922ee5b98afd1641129645484a4917312a440c44a5887212bc25248af8dc2038c41048ab9156146428b887a91572c8c43f48a98bae17d244fc5170a3a1d7a448c4cf111f1804443c5190a3a1d823e0c8530a2e2142350c7a50a2e1e8a34cc65706ed1a4e3a085170e7d189e10384cc8c431b84301c5170dc518063af85170eb90eae1db83b907561f022f3c6c10a2e1afa2ddc8090a2e202a2d5c6cd0a93145c36745478a2e1d3a003c0bb000d151650489a08a730b5c49e4537828e256229ac33f174106e60f881b88a4702fc301430986760c22268c3370c010ca60a883288977054c4cf447d88fa2e2225cc20b172912de01e8946892f0d3c23a808886ab0d540df4475803600741c5c1bf015e0c321aac20703f613421a7c09b013a06fc016830c85db0bb446381a114890bb60cd819d11c90aae51b8a61034e234a154c1d3064615f42dd428f82c215620eec3c9073d076e0b0819683b30d1410384ba831f057c4aa4159809203b208fc28d173503be0ed8951140d039616880968197032c57140cd8196241c2f38908819711d431340b5892e12543e640a5902e0a343f8408181862d8a02ec16915e100ee01d82db08860a3a02dc05b0d2605dc34c405b82e605d4350404f896e02bc25c403983d603042648aca802b016c00a8059007222ac45440398072005402d82d105ae27ca010c36106e100560ec83550072029417682a9002a0084167805d00b2013c50d88d712020c64040402185860bb406681d9014a0bb416180590042047c443402186aa00e40ec80a505da0aa400a80211299005606582c300ba01640278023002a0aac035803711fe235445d833704e204f409880b501020c54150836d079603940ee85450a8e148c0c780ee810300dc03580cb027a02d40ac808085570b0c02c811f11210aa60548023061a0c9c17641598a7214dc2a582ab01e20244154815886530f8c090430b82fe115a155c549055614f20eec0cb161e14ec1c0854503b90aae15580f085db02944e941dd81ca0db41e840a586aa00e40ec80a505ae0b44514803905ae0b440ec835501960b0c1768379023e0c2c0ee85fe8617008c00a82a1062a00cc2a4853701022602176c03905ae0b44171c2cb1541029616882cb058602a40528023003e0f9c1f880cd07e610bc090830b14422a7c5098a9b07120f5431041db826204ac4a041d986aa037c46d4159806e01ac065813d010202d429c85350a96149429d818f1621047e01180150652076205cc38901e1025e04b82dd05c62aaa04bca9305d22a6201cc039012e017c512805f05d2289a04bc0970072017c02e81590072017c02e82e90172068453540b980be2a1204bc267012d008620e8020812f00e40ed82e9023e0d5417680cb012e02e2176c05f00b627c205cc05f017208fc54741db812e00e41aa805f00ba016c53489ef0196099c44f80b8823f017c02e8a6a812f00e41aa805f00ba04a4098809714d225dc0ed8b15023d076e02f805d02b329a40d08a82812f0d54094803905ba0ba40ac813100be025c4bc41d986f20a8204bc097002a021c052801f02b70fac0904159825604a402f8097002a020c5088329010d047e0ce8a528073017c02c8355007222e408f88f7083a016402f805b114e04f406580f10a96158c0528097017e056c09481310256223c5b288ae823f016402f805b114e0d5401c88b9027a032c078854b0ac623dc05f802102b604a4098811f111d00862118020823f016402f8097002a02140e3811f03b2238208fc0bf00b2017c02d88a7027a032c078854b0ac615242b9805d11a2029400f806f03de057c5878159069e09140ad811f025622ba0ecc097002a021402e805f00b223440ed81d9118a066c4714081826202020edc097002a076c0424081816a020201cc05900be0b0c17688f7007223e416c88ed019b008c00a83ef13a900e602c805f11ee0bb41aa82c30152029404b8023003e00541e5842f07ce0fc41f988fb02420a841858087115e23b447a888f00720332176c05900be23dc02d88a713b622e42d5842307161994176828313a50bb624c82ec8b57017c02c83810152029450642ed8a1616ac17649db87620ed433249d380be01644e988ed11ee0b6c47e49d3927a23cc1628906927b0b3c49e49058a0a0e9a1aac9d306a9195e2e7858f04790d561aa83fd00be10c432b805f00b211d457189db059a241a23ac2d508e9195e31383fd172e017c02d8059117223e448288a7070a195a4edc05f00b2))) (q (q (ReplayFast.packedGroup 6 0x156a066c89507f20fdc11c877f02de20ec42d8229019916c629585d70b0a16c42fa82370646073425140cd8fd20c0c3e3828710c613f42e280cd00b622d445b8505009a09dc3b4817e80b7215c402805a8b8b0c0c1b888d30b96043c2fb805b116a22dc0268ae08473145c11c883c8757008446985cf021e163c1d5823702e2114a11cc3610a2e1c7c3c087c90f7208a427b83bb004217142e7852b0b1e10e411b823910b122561fb85ba91170d8418183b7050e0d441b8831f109f16dc2e5481b8866206a415c7e902de20ec563885a8c7b18f45b587fb060621fa3fec01b005a0a8231ec3610c791ee63f582870f91106640583bd0f790ec611484f704810eae274843f040905be41d8361101104661a18418819b04641d580cd0761029e0b780a6875b213412841198f7220ac1d640a7814e04623dcc7fd10120ed43dc482b875e0eec3df43ad8f8e0eb441543b18ffe0ec43dd478d89e213dc279878c814f029c0df4119909a00bc08c8204909b08cc11a802e844b02bc04e8224900f07ec0df4805887222a23f2c27506191da6119843f09d919663fd87d9060624f22e8c173046d11d6228847508b111ce23b847306920aea287c5d10bb113363238b88861707f4266402380460fbc39b87e50cb20c3c1a28b7500460fdc185447b9076146c425430b8fca1964188801d061600b40c2830f013a02241a2847b0e96156c21283e100fe05e44af89630a1e256a32cc3f5004510062028401105511ee23d802308ff0fbc39b420584ae094c10281be88f71f9401183ef07ee0fd43f3830f068a2dd4188802d015e06fc140802b015a2b940908257044e139423d85170a3e1da442c8715086e11fc0bc865885a70b9416f82d315251f961f480228fb70f343ec47118a2e1a9235bc50509d915263308b9a8a43195411e405b90c61adc42b40238a421c4402d802315ca01e43f284cb0a920d14189802d05021f6a3f2c4cb068a1304189802b0fc91f9e1878311068a2dd418547e581560984103889504a91f6e269822303261f6c27284768fb702c43c8c1bf0efb098c128477986be209a23dc55908f51da6438875b8a3e214a2f0c5e10d491d263ec873d8a361f1a287c4210a1e218a39bc54712811c7e58f851712b1148602d852111c60c3a388c05b0d7a0c3a387c1b516d9190e32183768dcf038c4cf8b9a8dbf006c0c946cb8e76145c39c4697845208da330c6470479016e1f5805a8a932cc42694497966a134a23ac4e915cd10961548946869f083c25384ce85ff0114046405b80b60f9c2dd405b87da016c24b88c70d96231c1f6805b069e0bfc3308475084a10dc0bc811f0a92178a212c3e7084911d61f384748cc31a7428d83e70d2d18ee31d811e8bc3145c351405b918e1b2c463805b0e6e038c17f86df0dce01fc2f0851b0e1e05e4146832307ce16d43be85890cc11c3e1f3884e8bc3038c2f046e78e3e146c1f387108dbf0f9c3c845e190d60a343a4405b918e1b2c02d43e18e4a146c389423982e222da02dc5e101c6016c47f88c705fe1b7c373870f0a360f9c1f0825504ae096411384e509d21d6c03f873d0ef213f411c858b0b0a17dc2c886b7048221340c484768eb7146c3f4470f8dce0bfc463805b0bc21b7c07183e707c2095c11387fb00fe1cf442982390b1616342db855d064210b409a46e785fe231c02d85e101c61b9c1f383e104ae089c3ad851b0e1e08e42c585e90fc91d6e38c8715051a08e42c5858d0b6e17344aa46fd827a2c3a373c7010a360f9c37e46df81c6147c28b86df0dce01fc4ea873d82f20a3444546e78fde10dc0bc875b0b1617a424884468dbf145c07187190e0210dc14686ef0c7e162c2c685e90b9a25422f0c8c70bc21b2e18586c9861a1af61a284ca861700b400e830a8d6f10e4257849c8bc317841f389408bf701fc19145478a3e151a2f0c8c705fe0e2c21b85170dd61cec03f828d064616c42a4c5f1130212721c5c5170ea5016e02d838b07da1b0428d83e70d790e2e02d88c70716274c2a485e1103e0f9c28d88068bc306d417f85e116da17ec2be83e70d6e05e40e9807f0fbe146c3ed46b78e0e146c381469f82f201fc0e945e19022146c1f388048a93016c3a0851b07ce1cf2094c5170e81016e463838b13a606d417f812907da016c24bc6df07ce146c365405b87da0f9c2128b6d0bea178423a805b023d11d635d851b0d6d109636a851b0d910d3e35283e70a361a7a154c51f0a9104a6463838b13a611d424b834f036a0bfc09480ed0dce038c3b483e7084a1e4414687490a361c440bc807f05511d2638f874900fe2e142c547918fce146c3fa47498e3e1d243c848518b1e08ea3b4c0e3036a0bfc1f3842516da17d42c485e10ed21f960bb811e8ed31d6c28d87690e921bf23adc7010eda1d260bc8661845208ea2adc7e90a361fea212c07905fe1d24212851b0cc21c3c03f89290a22143c48e892d04c2098c1a280b0884b275438c807f12521094210855b02691d2e438851b10a11d263f2851b0fdd1b9e37387378eb60f9c3a546e785fe0f9c3a48b6d0bf216e439b828d064601fc375851b0dcd1cde39d851b0e6d1d263a9851b0e9127561f38852871700a4015838a93a711d44e9802d06170a0413a830a93a70c340b78ada9343011404346058482181431f499f8bd617b42c785cd0476) (ReplayFast.packedGroup 6 0x70e0a881c28c33286c30c88c89437286c0d0819d148d286e51c81a714c5229e028805300ae229a044c3e707e6048201ec03d0111092612e8231049128061b18644926b04c40958934934f04fc05f85429347081c0e2499d836a043c12382550f41111614484449297252c5368aa508c62aea4a5c94b14ce1174537494b88c2117c553493b927604bc095894a927724ec0988a00931f263c48b4999924e266409689a6932b265409689a2931f263c096899c90cb219450d4a1f82e605d43a848658912124424a88649437286c436848510cd286e240848d10e9285e249886c942706844b54a118a2e14743714a0d819e03c208ac343022927961e9812083d707ac56b4295827e2792125c23104950616026802f052a0612505c13d16962c42504c51d0a321b920c1c03f08a2060a0b4c16904061562503c34104f60b02501c275061927ce105819893b7038c31f4359865e0d620c2c04d030925c637f85170e010e8e1b483a28b2f165c1ec494181822d3a19bc33704e20aba194c0d3065123ae0a58b388cfb18fc320867c911714cc031447988f2253241dc22b0a5517fe14c88b4800f0cc400345a180a623aa01ac2dd006a018a001c00705a22b742ff801100061682413c3c905f5085e10e821701611fa602582a0892f125c26544e383ca078c10b81c483af075c13382548187138c27280dc8113030c04447b9887a0a54228461b93b611622d8c36106e90f46200882710750e9e21f845283a306dc0e84277809205fa12bc58f0c36142a10dc07500ee095a0e1c15704a505be0db824882cb013458182a081d30fcc1fb80e8826f058c0e1412789d205942d840e9918e1fa41fc83ed0436049c074817f166600b418882a1116a05bc445851f0f4a202c38a894110ba1ee40db8a78824f0fb41fc87e9043625c409b8937024e02640568b53029a0544055810d07a209dc26584c1116a141402682a104e60e9a49bc02916d11fa6463805a8f47013422844a5862210f413a845682df146c28b885b0f461c4c3a6816f0fd2215c41d81b70456129210dc97113e6132c45b83f907da114c22c84d3087a2bac10d82a1098202b4025893693e725c44f7805a93e303c4004853a93df087c0f2488b904a218c43f87d90ff6222c42544a5860612924b8c3f712e20fe422c804713b70a8421e845293ab1d643744971808a25c41fc82a1005a274e463817e92e322d41fc88c7008a022406289548c7b026431e4963841a13024afc347057925664ac8724915b0e24456477982361de440147d189121f4245dc1731175256e0b98b208eb31cac0db875892b321fc0db87ac8deb1bdc1dc86f492ab264426746278df21c4c1db87048383189c0e04951841606524a3ca7b1522091c50a48278806209a4a0c85d127b1fac181883c8833250449e841892831f6441283b710c524f61dd83b90f9119962788664926f049c09b4909831a215a473c2611691238e38d81790ea9192600a864891bb0d84424484f878a2332415c3f300b518ee146863a8fff190401047c18fb214643ea4669879e0bf2332c4fb09fa1dca31ec09d083518ee14587b28c6b0a24249863482370d841b187fe80b7046c02d863d0f81141e26e85d08237046c38f4227909e08da08dc3f70e6e046c31e8507044e145c2dd871507f205e431d87ea87b7127446e83da8a0f0fdc38f811b105618f421b866907da145c2dd86650a0e1c541b0817911521e02334c11b0c7a0fb428b83f90cd1234e1d7882c905720ac28b863d0e9d20ae3a6863d8a3e0fdc08dc05b0e96046c389874d02f2216c21b886307da05bc3bf822909fa239a08dc11b07c110b611484fd0bad046e2dd811b044e1cdc38f817907f218ec2ad411b8e6e146c0bc8797023611ec39b85bb045210b408782370b0a0fe457b863c885b046c23d871f0b76016c5738205003600b41fc855b06220a94415411b8b76016c08d8ae7040a006c01683f90ab60a941468a4d085a2862466c2b905ed1f1e46687c6915308a44734895894e127a30ac64106e9109e21385848be7185411d411f8be6047a334c66910b9213e3238b9a863f2ddc18f482b851a0c0c5254669907a1fac334880a900b05dc37547c7886e127a396cb5904791c3e0c684648d1b237424e466f82f21a5a335c28b0e5919a6181828d0042234c2e5810f0bee1c3c12b4665907a145c23d45db84520d8449b45d9959e114a2e2c20b12e116c6228804d02fd143e2878ac488eb0d0c187442795ee0f621d5c2290ba1016e1f6805a861b0d0c18640cd850e2bba02dc05b0e6d029e21d85f480b7016c23d85170a3e20f202dc3f9019a0eac1fb85bb0e3e156c1b0830300b6146c34686910f2e08a423a828305360a44053884d04ae043c31e88d30bb6109c5a04475916a11d4280887880b71c7c2ad830307ee16ec1b086690cca218c3bf822909fa016c23a88b705360a440b880a7109a095c087882b142e17621d5c51f0a2e0fdc1fc80cd0b761c7c335866f0e2a1fac1b083030f0208a427b847505060a6c14883ab0b62213405383af086610e4128882d08a6216458485050b8911d623a8451021e10cc57a8ac68ed30ae417d4659887611522fac2b91211171615c8476819b033439b423983f609a2066c3f9112a033428f847b04720d8428d851f0e3e1f641db82870cb2213c1b842398a3e)) (q (ReplayFast.packedGroup 6 0xcbc085892505b60664489892708520d5c2e0859f00762454567891b0992134c3d840b9868e244c4af82bb07020e441cc8927121e02e448b846d125a24ac03c8139124a053619a814c8273003c0f381ed0271053609e8053033210a426282e513920d6a09cc9c5123502e6495808f833e068c48a8acf1235003e0f88883001e0b0c49280990216249c34882d9123d00b6174892a801f00b448b8103124a003c1978923066624a405c8921011e249c1798a1a811f00b448b8925001e0ccc4948157123a0554487823f122605445c881990852282a007c9250272244c007891d02a6053c0ab890f172224a4211808f124e0e1407885510b861754291851d077d023e0f889f0801f24940cc816d03e2220c0478913005a245c02a813903ea024c2b2800f121e055430f8928801f00b448b8055124a0664047813903ea14fc2b4823f0322003c293408f924a066405c8921005a245c056807100da023c491891104f605340a78151121e2474494800b07020e1415d82f3124d07c60168998833302fc489416d88b600b448b80ad015624ac22f84c1125902e601689170172040e4ba8882817302e4487816d0206249405c890f122605544948423124e10c4166838301f61efa0b6c925066202e4487814d122201b409c802d122e015448980bf02a624740fa853f0b4a055449480ad01560b0c4e684c302da249c1c182b30a6a116c25f892c81732494198802d122e04e448980bf01720e24494815702a224744888b9103ea08fc4fe416d85860bd4495860d123d02e64928913066202fc0018883017203d608589268173244c4928139017e10a45a5802d122e03d405c823f123902e609c8153029e055c4878b91017224a20b5c333124900b6016890f020228c2016c169123201bc055855902d605b4016801b0332014c04c8a3100d2244c16181f108da0e3c478892b125a249c492891d03e60cd426280bf08522d744d341f18156156400d8099146201a4161891302d22464037819908b604e4490810b124e0e1c49280bf06620acc00885a703e22b7448e80f1029e2e42518c92b110602ac0d58a13851e24524fec06d0a4d23c60b0892b04ce23c24f8c10b1105166e0a980fc8ad704f44894513868624a2259c4c5125512c622d80c1924a080c48c806f03fa246c105892d00a6079c05780ab01820cd426385430a7a166c2aa84b10966126c28989231252106c1e983e312222e44123811680170524029823f001214fc58c8569001e0642004c009001615aa468c4c711a1275e2648924939b0ccc59d49c98b8216f42a589f0938b016406380b086530fcc19444018a2e10024ccc91712eb06944954965859e24aa4a4c103124d250615884611255240e19a892c91e32454467c1a912351b7e063891b035224aa1c7c2f3071e0aec04e80688b3b0304264835a8b071b7c034458184e209bc490891f05e21a4202ec05d124915fe198892488070304492430d866a249210ac13b12250176495803983da131c060833100ae0b3c0d181a9122e24545848913123a04fc02e8b8f04d600341388039166e248c21183150619017620181a9122a244c0d189171612247409f84c7018207b410a81c70662015c2d2853f00de017448c440388ba0b3c0f684c701820cc42c0857f0b0616942ce85c3171e0acc259894106b609ac1388403062a248c186c30d12510b4616888830206249c166892485a30b4449248c184ce247245ecb7f16490b2e16588f105a22a72165c2c50596240a459c5bb0e6e038c2124395936a27240e489cc871f0e541c784ec87c30f84449c5170a3e1c5218ec31d13ae0c6c492431d863a0c5c49140f5827a0e1c07a488d866210a4166835a8b7f007415e45ad862e0d6424d83078b7e16b41834359862e0d62298c0bb05ce0d6c298806280232c3c2d08011055d222644988b3111a068c44448b3834a06b44b2489392ea284c44943df82a20f7c09145458a8a22cc45e48bf824e0602451c19f034a232a0e6c9fd039a228c0d089c4839b07340d1889a8c3318644678a31117e18644678a311181233e30c81a90356067c46748bf834622fa479c2d1058a23ca348c04100d118e616d8aa880f318e45d580790726005c0138691043522a621c894883af0d9435b407980f212440eb467989ee22a20ebc67900f101d603a81d7072518e631c80788d1b01fc07181348143028c05084c08d0f0d7c1d7837281df03bc4cc41e380e601dc0f146798a2e19e232fc3030d1a0f5a03cc0790cbd07360d281ad1385072e0e681cb136101e61f8864f0d0e18cc34083f30c5e01fc1f3865d06060fbc31b862f00f201cc01280170ca603b407189228d0f2eac343432589ca13a423842d780fe0c9204bc2d7012d18ae315898c93f3250c4fc812f133528c60d281ad035628c20e8c95b16b207424a2c12f12891a460bf84e908a51a1e34385190d212906039807703c1110e48a8443123d28fe2d282b0947b078c06280869473145c399473f94721cfa3afc5170ebd28e61468738946f1f7428b87de8e871d1428b87429453136c11b4a258efe145c3c045a38a2e1ef219bc0e30e7102de05b83370632168a404c0bb00691b3636680e31011239610d80fe87b70f6c1818ac909b223921edc30307b51c3e280870e912b10cc44a4a2182ee08a43314a1b87222b62464c0430119) (ReplayFast.packedGroup 6 0xe2404880c90402094c587803b800a2444015802900de01c448c803b1245018e049890f02960004490838901220324201891300ba24b4587802900de246403189a280bb000402e892080c7001448880011242024c48780c9048a093c48e823f11d6166412f403b868a071408e8312800b00044908093121e024403680d71236100c0028929067a22b2002c001124215fc002891d004a035c48d80c3003e003c20180630162024c487814300da043c0298091019200ac00c853d0aaa0994122884d022e03741e980b2800b035c48d8005122e024c487823f0075035e00289170126243c0a1806d0002248404880c904a6249419881f30a4d018e031892d0126243c0a1806d000224840298091065a0d141a58543124624a449285a904e20e244b282ae8077100c01d800102d5030e2018063125a001448b8093121e0004490820d123a08fc2bf803a80c7094c000892100c6030602e891a80c7024c4878005122e07cc0008063124100160028029032d02ce1b4863c80c70cfc01dc093121e01b40a1802d819202442934005812600040878005041606fa002c0c3064a11c427380dc8003024c4878005005a245c11f891d037200040d08882805b000444180290326040a000c00108b60014049890f0052244c09e803b123a08fc48b802d0ab20ae4060403b805a000400f8025001e0adc033892b016207fc104891b006b068c48b402d812600ac00c803b00d2027415d8adf06d2042c1d04001924a024c487856b005a220c0cc800101ee2662016c02b005a0b0401a89290722249c15e82c30702024c487809101920bc4489892b123e04f4214814d01e224b42a8814f0b86246c0b68152806b0664015802d057a0b0c16083810126243c029809101920ff40a583330002220c17989131256249c2188b0f1392148c20f867b0906199a000c02b005a0af416182c10702024c4878091019203c45878add0002222a016c093121e0244064832d068e0d044948923124a052c0388199161e24940cc8093121e014c19683471252052c0488341124601c429d852f00560e041c282bf124e0bbc179891f006a220a002c005068e24a4049890f065a052c4928199019202441a0892300e2149a002c925005602cc15e845b057602440cc80d912520e44493803b110609bc06b82e71236153c56e802d0a5214cc48b8063000a064206cc199005602cc15e845b05760da41c08093121e0244064814b06662c6403680091222245c06c81ee816702cc44180f3122e00b4081c26f123503de0148335097224b2016c029005a07f407b40f3820602ce05985510b860b0c17882f31226249448f89270852054c0ec891b005a053c48140b38126243c2b580b281af024c48780c9070203ca059c093121e0324588402d8126243c0298091019200ac01681fd03fe07ec48b891d1232052403780d704a614fa016c093121e0244064801f004a003c05889c5016624944418913027a2c442938add000214cc01640f7861a2e5449640d78a9615a407b861d031d024e04980d7123607f448b81010205035e08082e881ab068c4954093804a024c0df8307122d024e06a891d037e245c02a80d3122201b4048832d04a6035c49081e9125a0d2c1a289251252248c0a383d512ca0ce404985bd0bbe10841ad8519081107a602e81b881af06fc48b825301ae2464196809d01aa247402a80d3122201b4048834706820d244948923125a051c1ea85430b5e0c242c08883034206e6133891a81af034c4888215065a06fc48b805501a624440368091012614fc2a685a501ae24b40dc83411242249423181e904da247c064802b00520714122811707a60c9c18841e9865a0ac42fe82cd1292220a0dcc0d3122201b4048832d037e245c02a80930a9a035c496853f0b4a03240148923038a091429b8929068e2484231827105a20ac206bc0c900520d2c1a28929124607a429b40d581a6244406a80c9005209640dc80d70a9a0c741a5834503ee24a218ec1bf122e0094183c92b048f003c0d181a51236271444141f7924614dc12381f682d715fc49040d78372094c0698911028a06fc48b805500da035c06a8091012605ac494892506620cbc49089230732119c50341b98372094e0cc892483ef07dc48c41b9925a034c488814504b206fc48b805501aa00a40fb891902be091c12981b9038e0404441819d126e2452129c06d012203242ba85730a9a14f408b833f06760f4c4908ae5124507de12981c483df11a423784ec83d309140e240918122079c0dfc0290ab102460f3801f004a00a4007891703ee07a40f7892d1236246404881bf043212f2048c91703de24640f38029038a07dc496834512460d244908271069624a449281ef123207d448e80910192091412789110a6e155c2d2896512810ba6441826f835a24aa0fcc33512460c740a9849b04de0c1a0f9c23f118100b6016806283e30cd40fc853e83d724840f5845d125507ae490826d06620b0c15885a50b8212cc29141d98b52247c1618429033205b449080570662223413689e30986131c1588383125a116c49481d90c46246448e806f027e07aa0cfc59d125505b61618429033224ac264835d062a23fa0a9c19912460c741978356829f0d240078201138a01e449540b98b420aba01dc92b017209ec4918273123e09ac492832b063a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a62043c3eb06260caa031c043010d00b6031802d078620e2016c06307ea1fec03187db0126018c1f483ef005a02ca05cc27d057d02ce1d48863109621e418183ff06c6143c1c6402d8126018c1bc83e907de218c1a8884b07fe00b414488b510e1024e43f806387de1c7c1f483f507de018c28f893c80c7024c1f780630a3e0f343e440af82ee1244290409189221f3a031c3f507de018c03dc51f0fd5018e1bc83a90a3e0fbc03d835310c2018c4298437091e0a2422285e30bd617c42dc849d0646129c03f84cf043e1c52031c3ef00f60d4c43088b510b213cc243843900c61c545ba84a7093a2dbc285406387de1d3c27981730a16185c031878080f70fbc054809110a622d442c807b09e6121c38a807f064216d4309850a80f70fbc0488853043e22d442c84f3090e10e403d86110a1501ee2d981870642128c03d81b503c1024e1f784248123123c1448437114a1112047c3d110c5015e0bb8057047901a6140831080c717bc2b8818d0e1e0d3c0d7405d80ba29dc52e819d1219017645188d9035628ea02bc647089100ee0bb866280730ae42a9403585960b7447c402d86060c7c500401f81c627a41bb401185320dfc2738450801f06dc12440038a2e0fb4001400d8922142a004c1c30231000e282882d0f0213bc41e83630012183c3a782290a56000c45a800d10a5000e41e8505105a0d8c27780090c1e1e043a782290a56000c30885c70506008440580a9001a214c14c80e8801b10dc42e40098e9e1414416800309de142c3c082290a0a20b4001849110a622dc45a83f702e20a0c2dd87ff046d0016248885280070ebc1fb880a8003000c00082e88007246c4958001110606940d58917160e2452000c00908b60044000800d1235000649280110012116c0018921000224b4495807900b2003c19882cf003e082c0588345000a248c2e08271147d0046495809b018e246c00889170352284a008c92b013a026c03c8246801324ac03c8009122e004404d809d048d004600189211256002448b8461000224b403c891300b2003c008801f1236080401689250162248c19882cf069609c449482b1159a148a00fc0d5122d004600189211256002448b8461001a275c48d400d80062484000892d125601e44898059001e080401689250162248c0cc8331059e0d2c13889290562050421188a10b4d002600089f31259000e00180090dbe2452004c00912560004496814f1236000c04d8ba3006900264958001125a053c48d846d0069000e000892d029e246c1a4892b00f2016400780b1041600d2000c92b00f20164000800308b6117c22e891712422ea448c892503320cd4262800d122a00fc0b08ba3005e026c135827304f6002448f8923058616b2006c6df1256000c22d845d1242249422f89171752246403c8913001e002416182f105e6247c493842903f20d045a288ce801301a45c685be8007249407a80090cf6000c490892b059e13140cc833f00ae01e4489888d0b82170c2d282b1056609c41c08383070e248c494890f003e0d0c09c85428013000c490892b0072246c06382cf098a066419f84a700f2244c0078305168a0034004891f05ea249c44685c10b4a0ac415982710706144c4914009800624842538305001a24ac03c800f0072246c0638b45059e13140cc8913001207ac2d289290b820d0c1ac8922801b24ac01c891b018e160a001c92b001a02741a089251246000c48d8011056e2b3c348891f06562e6432c844305b61eba008c00d125624942628913068e24a4211898110aa10c4179808f171a245a001c00d041e0274057892b034606a448b891500060adc5a9400d925601e402c8001001a246c0d181a9122e245401f8161005e09cc13f8182801b24ac03c81391226016400780c7168e27145a2891903fe245c037815f0202247402a890f027e08fc4928191033215a40f8400b866204f4166838700160034008400b859a002a016c3450402271200fc913001e050409d892912220d0c19483e30825002e09e83870171002619882c50c1500164898331069624a44b28423033d000e48d819502c206a448a4001800224842bf89130016000c496803b04a60014049890f0122032437e4003801224a40058253000a00044908093121e02440648025001e017448d8925122604f40018883138a0d0c4918071161d002e0028063122e00044908093121e0244129801f125a118c005891d03fe030200fc00500c6245c049890f012203241068207123a24640a4823f169900161298093121e15ac049890f00c6245c002891d000224841c38927037206844f840058126243c1c08063122e08fc0168093121e02440648527001224a40028911003e0094007807112460d0c1f1863d016100b60048929000a244400780af005a01c449183e3083500b6049802d121d018e48981bf001224a41018919041624b4037809103fa246c2018093121e014c104891d0292150c2d780630a76157c05780c9001e2c3c0a48381167e104a031c0051222000449083d307c6134449140098052002448b8b0d123a002448b8093121e052c00083fd000a244406d8029032e156448284b08013024c4878009047e018c48e400980022484059892d08c6024c487814b07120244064825300122c62031c063037102ce031891b0126243c0a580011242) (ReplayFast.packedGroup 6 0xc12053c0390402029a001c27f07e6000a08ec3c10239007e09f80388007007c001889e803f09fc1f7851d003e09fc00182e9057a09f407189db0b1a173400185170a122bec1f38848803f1474284829b0006007c28b885f0dc608a4131828311690a6e001815a803f14742848003053609fc00f84910452203436880e313b6190c2c682830b9a213c343882e857b122436b429b89221e0a13fc003015109f62448788849f0a6422c4237857e0ee446941e183c2057a001c8c70005049e4c78935128a27ea002c3610c89000e00f8003000a046608c8b5e810b011404240058592000e00283f30006007c2ff827e800700141f9801f04fe22dc00288b50522049c49b83ed053605fc127803906d610ec28f800309d9024e26c844a80bf145c3944005803e00142ff88d7116a22dc141829b02e205fc0b0803900be024c11b85170dd508de11b85170e0d08de11b82290579024e28b86ee80bf09f428b850900be1a9439d87410e8a134c03f8aed041e04e42e5405f8756162c2c6857b0b9a017c3608aed0d89017e04987df00be134a13ec5170a121dc435680930e5100e62828038800b001428b827c800b0604002851709221d4c24885090a2e007c0b9812f079e0a04159895c800b145c28f83f100090af62848262856f03e40df426381c6190a00fc2b7003e0fbc24c82b082b7145c3ca4097812e14e447682db11ed02461438092803f007c24c87d6803f126446385a3012222dc45a804d01d210ec0ad8499012222dc21d8b05057a007c1dc83f10a2e1f2200fc091087622dc58282bd116a0a0c07483f1003d056e49b8b33024e2c145738251057a098c0ad41af845606ba00fc5170a3e1cdc154801f0f490bbe28b851f0f010a4e1498450832b2ea40ca42e989122052171c21704d109ce21d855304e611ca0cac19503fa077a16ec1f908a90b461e287688597088422842c98a2e147c2448858858b06544a8830a80f30a641e6807885830bc40fc8552857f202c1d98800810b021458a8954857b11445a1845283c326840f040798f7201e422884e7087e005215dc4e90575021e04386bd06550aee093845285732b3c26941bf887a06fa15bc51709321f42159c683007a0bf214ac4b509950a0636a871900fe1fba048c517012109fe28b851f000909f6248871881231264048424b85022c9a0d7c35f01c606bc1b9423184fa09fa006c00d0fb21d94125873d0f321f643e683ef0d661eec11883e70f8508c611884fd02260d8458e85950bae10dc3e9424b801a1f641f9873c801b145c14a82af05661e6c00683ef165d003659787bd0d6a1f3c00683f10f6a0a34125825916f21ccc37d80e30a12283a125c2b7049616542c482b8801b1ad43de84f7001a13fc15cc9db0e650036308800c856f044c1f387c485670fcc158c517165d0abe3eb87c0852b145c3b3428f8a2e1f3a126c1b706060d8c089824d07b90a06089842683ff06dc5b640c5818a022a00ac01503fd063e00a818e844300541104185802a061213fc0150759085e00a821684fb00544734219802a086213dc01515a509c600a8af284df005456a40b1802a02c2017c015005d09b604580c5099d09ae3dd863b0f9909964e1889d033a26c202fc20f00b301fc0ea401580b2147c4a6805f00b2145c00a864a80b3016432483cf08f1016602c864884bf1514098888880bf0f3c02cc05f00b20bea016c51700590396072890705c62aaa0b5c4e909ca13ac23b85c5064902d646380b481cb03940b588fc84a70f34008424f887e05842294247845613fc590860702e210cc229412f8a2e1d6a096c2470c5504ae095812f025a2692095c0010256253a123c9f9026204ac499423f87ce0fbc1b540b5847e124405a84990f9508fe11f8a170fa908fe24680b4846f145c34e4215886202a2106c7130417145c38a4209859218e2103caa3155e0b1455e42038216038c0d741a589ea0692035c06f00d601c44b74201841615620ffc18f06fd02de28b851d0ff100de01b8131016d07ee41b8517106907e65838b0904d105261a5841a828b28b451384631439050e0a28143027a05244ff414583f204ec0a289e683f30a544f041f78b0e142a0dfc1bf15a101561dd83b90ded014e029805513d507ce4c4836f13d905d60ba880483e31d141d7874083df1b9428c86e083970cd446841038396000207bc10301ed07ae3208afa83d31b3c1dc86c083b31b041dd86b4803b00ac00e80ec837f257c44b41b982260d842cb824a835f190411d41a589ee13c43ba419f8a3e145c41641998cca140c3cb419187a2212a0c7c0e701d600ba07ac4f901e900b61fb802c801702fc005416d817e22320b5c2cf11e5057e10f81de82a70f045c1414f828628320a6c3e30ad900d601a82cb05aa0b3416388ee806b00d40a682e105b223da0a6ca9305ce23b201ac035152902e627084e90171052e47a8aec80c301840864147832a2e9c1d341418446134a09fc8b704160a3a09cc57b03a9047615c850506ca0e7208cc4cb021f0d2c24b4035806a2aa2085c0e306ed040e0818875095e21ea081c4ab095a21ca07bc879110212a443f40f5887212bc23240f3926e0562078c43b0d6d036e330847c81b305dc24084cd0479035e12e86f081ab05e42f284ff1452111a061c34b12c5030614b845881670a34397409381c6)) (q (ReplayFast.packedGroup 6 0x9b602780f71515098e1818a5684af1b74071881c839f205c07186d883231c14071869a8207000408181cf138d02b60c88878815702ac05684c0830f000c0c383f3026107164b5846312f104c600181c50262095c51082ee84af04c42a341c58e3e04c61f88441026202bc05b88c7030104c60e280af026206020e2c51704ae07141778a210e3d07161f780af02e2071212bc0af030208de463888e843f0ff45af40438086138a100c28d06e907861e983a483330e040cc41d9812a0b8a0d2c21f03c1057e21d82b681670eec13140af80be02cc05781318a2e0692057c0af0a2e057c02f812f0a3e04c2057c3f307de076428b815f04021aec3ef87f501c610dc057420182ee07160e2881f14421dc20e2c28d089a17b42c78697038a08f20ecc0b30a2e017c28e88c710dd069646384910349057e39b851700be1d4c24880b300be1d4c4478b2b0e76057c0da83ef0e822dd414684a70f8d02ce00180b2834b125443740b380be02cc09781878a2e147c3a781318f02288442e411589ee1e0206ac647145d02ce1f783f30a2e02cc02f820101aa0454146876d0e7628843fa41158ee21d04510881e81ab017c100823702ea11342f6858f01aa1db41d5873a81ab0f3c5af83e70566294452d811512c20c6452c40b38a2e017c100823702ea02cc3088187026203541d483c7034a142a0c3c76d0e761f7c3da83bb04ad04c614682890f79035602f829f046e05d45278a1903b203544ab81870262283a06ac0c501020234189801b032502ce2f280d50166113211bc69d0dde1c04375870701c60a3405784d9066908063a987870e320a040b983ab0b1615ec28e81d510de07a610784d2816702cc3358734816718d405941878d4a01fc39d40638776217a021c04300c500561b283c30029056e28b823682831474100412987e602a208cc5170a3a223c42f82630dc5033646380a880bf046405488c70232017c1f687e7019a000c38f851f0416145c0b9893d14b104661f9805e819b017c1f9854680bf0aac02f80cd0a2e1dc2066c15b019a017c155811902b622dc1d381970a2e09b43ef86c10e0e0b9c40c41198556017c094410b831a206202fc15b00be03364f7814116ce116202fc10b07720eec1d4805f055603340ad80030a2e1d9c08c82b3067607a2085c05f019a056c45b80030216057c0da82630d521a9c21c84f30a1618440c3827f0d59098e07182628217017c06688b70006042c19cc28308b1098e26a88d50a15042e08586110a16135c27982630d4d042e27f85c702160dc4283869480bf017c066c3390a8e0ce4388800302b60ce41d3833d09ee142c3088119030e2cac45b8197019a087c0af81b508a6225426740cd89ee142c30885c704da145c39d86eb0e661d5c066807f031a1d141e38968867b0eec08c8a3886730ce427b815b00060cf4285861109fe276c154433d8772000c0a0845916ce27bc154833b8a2e1c543f5807f02e6258219cc15b116e0aac00183390a2e13dc285861109fe276c30785910db6063412b83b111f61a7219cc3390232145c0ec4119916e046219cc3af075208a427b89db0b0a145c45b8453099610cc2958361092e0d241a583e711b620a20adc51d02b60aac42f851d0ebe147428b887d0a3a02a4301851709ee276c2c7822906720f9c43b884908720d8426f43398cb20a0c19a83e711b90cd6071861513b50b9e0c6817300fe254a155c24f05ce0fbc28f851707d20cc445b89ef02be087c25b8169094a0bbc38f8859127a0634155433380fe04e609c858a84af13dc12b83aa85cf0fbc28f85170e2a0fbc15883ef0a2e147c3f583350666000c1f785170a3e0bbc0b983ab0b1615c42db8425116e0b9c0d8818d10b10b9e17082e705ad0cd61f78893116e0fbc00183330a3e0cd4285861109fe0eac177433589e613dc3bd433387de151a198c3ef01510c2e0b9862c838b038c35640638616018c04d81c4865f0b44054426d81162644136432b900e099c12843298fba01fc3824327906221044348a010fd90c961e18b8086471fb4420830310d10c863be8120863f044c1ed431d8e1201fc3f04313948628cc0d088c2861306340db8a5e84d70c2413542d98e0a1f7403f86be85a724ec4ca8000859f040c4d742cd81561e42163c361103903ae40e80eb0f41082610487b71025082641188b9103d081e10382d3058e2a841668a98840f081c1048a9d059e2a52163c2d9058e2aaa185ca3d03bd0c26184830b101d0c36358879f00fe1bca185c28705161fb2184c28905161f7203dc55b0a2e01ea0c8c51b10ad023e1e8808f03220ffc41c43078a36147c3fd4305836e1aba17ec03316010bce265822485d3103c2068270833b067444242dd87aa240212fc6b50a2e1aca0e6c25f0399066e44c819b11350b6e3cb851b0efd0a3e14787cc833b04b40ce81268327064c586826881cb0ac43a440338a3a145c3914031806600c40004097812e0392164c5190ff50afe4188841080a21c2075c1b70e09039e07380eb04410af626c8374854b1c1c1d7870a853720441d78832852705dc34b41d78876075a13fc4af093d06fe21d81be833313d40cc427d825e1d2a0f6c43d0525072e0f681ca83fb09644ce414783fa051a02ac6270dea01541de87028097012c15242018a2e217c1d78836827f10ec18782dd068a) (ReplayFast.packedGroup 6 0x42e42581871086147c41e801716a101c639c86a300fe1ba2036c10b00e201b2085c10f002e01b428b810a821f01b428b851d0d11042e28f866c80e3061c28b867680df05cc5ad406d821601b408581250ce6005c342867f00e201bc2fc810e824b19fc0858b710bf201b603683ef0ca101b6085806d00e217745b583e70cb5043e250868e82171a3c28d8666820b0fbc06640e78cca066441c40d581aa19ba06ec17701af0a341a340c984260162063c58515ee0c9a061c0c707de030a063c0c7030e145c14d40c78186005c0a040c382b6061c097898701ce067c1da80968177005c45540b984ca066c0d381a1135902ce1148604815710d41498177063d015e0bb823d00ae0af42c640a191ae2b9409f409f8132076204bc7d7002e0ac204ac01701c901de00b874880e724243bf406b816616ea034c51710b101362a3874c808f06bc3744045863a1b0a013c1691612077a012c32900fe0cda00bc3e707e2009400b83cb004e114403087fd0089009e0128017087e009c022c3cb07e2274c30d4027804e005c274843f0032011c22c817d009210ec1628045009a01cc1f8806906aa01ac01283c7017201d404b8497020a0cb4453814304be0b4c0958885024e24e440480bb03ea2c2a03ac26709a501ce0908124809b00940744047804a03a400b843b07e2013402f8047087a00941e587e900320f1c05c843f09d2009c4f7835500e60c84092407393de0b1415640618f46114a00bc0170861009e01283f1004e114c22c84e909c201041f78278804f0ae4012cb5f002f005c0138025002e05245ba402782ae2de200bc4cb004a18f4013801713020fc41fe814904f6054405583f3116e22d4166828304aa0fbc0308b53058213bc3bc828100e61abc3d083350ec501ce1158075048e189428a825d01ae1dcc3c7876b0eee09343554061804a052405583f107de22dc45a842f117e24dc582823f08ce0a82013c4d3041e132c1a583f100be0b341f982ff085e0fbc0b88003004a005c111827104f605440aa82550a2e01cc49b815900c2009a039c983128e0c32013c003054a07c40d9856f0aee13fc0ea895b0619009600b82e9004a009c13480c3099d009e45a88b7081e0fc413784d3018e0b441f78164804b1034207821909a5005e1f88475013e0094074809500ee069400b40258996009416880a0802f01cc00b802702fe017c32e864f0d0218dc317830b0c65027e051809f083501d642586e50e4a256408988ba80bb0d04393405384a2095411a8088807f10f422b403782ea1c640b98752805f0964594402b8056009445b8497056a209a015c02b004a0cba015c0c100be03dc012802b0c3227cc017402b805600941128415028e0172017c02f006e24340d38a5c806f06b40d488ca805f2a2c47481ab149100ae0608025054e114c21d819500be03dc027805c804b009422c82f508a60bc40808896804b07e401c802f014200bc015802503f200e401f822108a20bc417a8101021e0e7a017c4cb005700fc03a802f05220a5c01281f900720b9c06482c30792019c178802b173a00dc080839e806f07e4501894b000605345d28381020e00da015cba503f2041c07b80a5070200ac4a58a03042900ae015805302160c644bd846112d903260fc8039009d00be017803f00eb0f9403a8a40805f00fc1658025805e032401240378056071418c80b6805705140a68ab313be00dc4c24025820e0bc417a80f9074613940ee836900ce00ac012803f01ba24dc054815107e610341ef80b1037608c20a6ca71157e118c555410b94e6118455640c9918e24da029c4850fed00be1e480f9062a0ad40fc8039092e0da41a183a1062a0ad4064802b004a00a40fc8039007e0e04161804f126e060c00a8067020e0b3c01780b1029a085c0f3826d0006014c0e581f30412145c53b810b0ee107ce1dc834503e60c5c53f836f139d0d16511836f13510c5e05e813d0c51072e56189f5156e2a8c5158a87157a04f40388317039509b602780a501ee09b41a4834514ea068c544434993a2262c4ee89ab06922762136c0f7009e09b455d89f7145a2afc1a4c0bd00e204f45c94345868a0dbc53281a315010d162428820868713842284315805203e444b8182805f027c0a882cf005d0bee1f980808543013417d82a083d3176426941cf87d2104209cc8af0eb902961a188c7014902b610983ab02e604e2052c0ad068a1e2c3aa822903d2219c47183ef014a0fc43f840a5862a205c0e780a5068f08ec4cf858d08960af62e682bc83d30f9c42283f10fe221e438d83450db201fc3aa878b07de205c0e783470af2146443a817303d207521a3c361045216242e4842d0476206c2d8434587e602b21a1c8750a3221e21a0c6ab01c61dba167c4e709d20372081c103059d0cfe1e9841083230644374433b82ee0cea19ec33b143e05dc374433b943e1c5a18fc58b0bd21204223431382e60742173c17d02f600ba171c8e10d91035e06b86ec855b0674355869b0d461b0c35986d902e60ab40c68a3485830b0445a42cd82c60d52164c9cb099508161cb839b02cd0486166812104090ade1fa805e83df28440f7412b82562814095893f132d0aae49b822085031d1c35186e90e721cac5958759063d094e16487f681cf2df40738252835f1c14384869b035e1bc213fc4c30151))) (q (q (ReplayFast.packedGroup 6 0x67e01c84190405066e048811f04ba01b20ccc2890019065617b8207001901d6115822900e906464cf85b10896173c26d8850831b0c0c075418b86a200320c3c0c300d604fc04841838a36060a067c30707ea25da047c3e9011d000e00180ce8307000c36640c78006031a0a4c00302910506001814080e3000c038417d80060b6202ec00300b9039e00180e680e7000c039404580060112023c003008d0096001802482f7000c0c84139800604e2052c003014905de001825282eb000c1944169800622ba0b2c0030e7d0586001826a811f000c04740f7800603da0adc00303f9046e001811a829f000c31b41458006194a09ec003077d04de00187f68263000c326412580061ae2090c0030e55047e001876e8233000c382411780061c8208ac0030e49043e00188808187000c3fd40bb80061eb205bc0031071029e00188628143000c3cb409180062092043c0030f5501d6001876280db000c3d0406b80061d82034c0030f25017e00186ae8073000c372403380061ba2008c011118e22aa008c71f002200b61f380768023000c595871d0022031c0bc802d0f522c842c28af700661c7c36e887f02262c6c28883d907de0b1a019c3f30e3d004600180110176216a016c0030022216c05d80031056031c595801110b60fc43f983ef0006207412b813e8023000c28d887e800700cc066800307ee021c001806d07ea017c01c839300d200b400840698532114402482aa8073021c001806d07ea017c14c84510576018a00fc0a702c200e2001c517006602a40438069087600cc03588b50506000c00f85f48007000c06180910c22147c2dd85c715da20b2034c0690066021c06680a907f2043a034c0750066021c02f81db0152231c09b851f0d4201a4001820b05de0c2438f40758066033401980a90066016c043810f00be0b3403a812480c724dc21f83e9024100ce1f883e7010e017c0b8801700ee00cc0bd83ef0142227c1f98517010e005c001851d1156217c031879506c2003433c80a708722e72050c3ef0006030c1f98017023100ce1f9851700ee021c02f82ff002e00cc28e80b711561b8c3ca830300fe02845ce81db031a259c58283108143021c00b805f00660bfc03b8517010e005c001851d016e22ac3718795060601fc08a85b50bf60a0c050800d00da018a050c0a112fd04562c483ab0c01021e08b8517022a061c0438787023e204443583e707e201dc3f783030ea60d840c386d513b6087c296411f87de045208bc3f3022b061c13e410f810a01aa085c0f3000103ae1f4807681cb0a1c00640cf832203ac4ea80e3060a095a065c0cb08a5031e13e83f30ea2031c3d388710da6042c40780e3022a01dc089836101ca144412540c7822a01dc06786d3018e09f2067c3f304f9031e3a883ef07e2203c1b0880f018e1e1443886750a32043c43680cf066a09a413582e916bd031e08780c710561b4a063c10b0ea2045415f880f01c609f41f88785018e18fa08ac3e704f9043e13e83f30da6042c407887104fa14641f8886d16f21e141f382590ea2276c27e80770646038c2c2836101662bdc19a818d07ae0a0c13580a5109e0afa085c3ef04f9033e3c2822910e213f412c82450ce21c5c28d827d07e20cec3f683ab0b1616142c6857b15ee16442ae82430482062c1f986d300b2084443480cf07de203a067c07f0d1a2dec09e80cf02ba158c2b0855f0a9615540a2814f022e101c50040e581c622f2065c2cf044102d60bc823c815f230c0e488de806b00d417c800c80db01ac198406380c60462035c087001a005c03680e900061cdc03582a8812f0fac03b40918a2e142c28f811480db021c46382bb00da10ec45b88b50d1624dc0c2816103d2075c13984cb08d600341bc80ca80db021c46382b7059a000c0b8878d002e0034269820f04ce049403683bd0d42013428b871506262172043c18704fa0fcc0438187001a145c1f880af02e20fbc36a88110fde0eec0484087830e0e2a03bc077010e0fcc23d409585160032043c10f010e02544238131107d02560438097016a01dc420847b0eee08a404a40c18926003204ac6c71006038c463870d02f208ec2c5858d0bd2173404a8093851a024c10040b580ee0fbc23d408780ee021c423409780ee1d1a04ac3f10fc5021e00b847a810b030446b829703da021404340778a2e042a01dc8b5116e231c0b24037806e0cf2007c95b0b0a164c007400d80760a3c0c3800c8077025c006c2af0e62039404a828f02ee1d94114800d0fb213f401d87c307de1eec1b087d3086e14ac2f180b51325003604a828f0df21d943ec84fd00761f0c398822902f21f4c00687b300ee1eec1f780e480ef10dc1b0811e801b025414786f90fa610dc39881790eca08a43ec84fd001a00ec3e183f510561eec359836101c617ca006c077001900ee39883ed012a1acc46386f9051e05e43ec8765045213f41f587b30d2e162c2c2857b0b220164107826904b209040d1803b0fa5056600b818082af2adc56083d51429053617782da8293013442d871303a21a820a3c43f04ed01b62a381f700d900de28b803680db147c350401380da004a0a2c06d0a75050e036852482831fcc37f81b70f3904fe146817701ba136c26e844b11ea0802097c0e303d608ea093c93701f9049645f8250819305cc064410f8a32) (ReplayFast.packedGroup 6 0x8f4128858504b2164404f4007802a045401c80070186061c03f80c7079200ac159810a807700542dd805b00660054005814d04520f84212807b01c605cc1d581d701ba162c34c819f018e16dc2f781af00760b5c0528073038e03d4008405b80660054005814d0452025c01f801f009a25dc02ac1af0bb5013600a8085018e00dc2dd8425006a064409780a505060ea4466401f8452029c2d585bb09fa0d8431f85db066a162c2c285710a56007c04280c7008310dc008403f8306001a00fc283012a01540d781bb0392031c0b981b1116a01ca005c00b00d202a408784fd002a217c0168361006608a43108169002218fc19a8585050614ac21c8437014a031c1f8817701ca007c32c400b8066146408a84c30a3202840f780a9098602b41f8800a800f001c0484033802a00cc2f08693111e1cdc00183f1005a1b2c0b285b10b9616dc01f85fa802b0054063805b01820cc400a88c700820fbc063805b009a0fd403d404d831628940cc818b009a0354106404187ea0102024c8c707c10106075801500b601240f083c315562af40ca81cb04ea0a8c020890680932ad401f83ef00f500fe1818010802b0cc400a832507860a74024850500b60fbc3dc80eb007e0d940b389d28093005402d83ef0f720a74075803f089e07a4086805b07de1ee414e80eb07ea00fc07c80fb0092125c07580e913ca1ee416480a5089e07a40b8829d06da028c56d82e709a62ba410781c502920b8c00880cf02ae076c0c681cb154901261028adb035100fe45b8453059210fc0af81bf11b62b6c07d81a8802b0df402e804908ae00fc274843f002a03fc0c7401584360052024c05d01a20df4024845109d22394110405d80b60dec0df837d08a100a6014823315d2058c3be89e480b7041402d815316fa051c127405b86620f041b2805b0c6204740aa83ef01d60a540d4405b814a031c23f83ef006b00d428d80ab1449014e21c80a4809f0a34063404386060502012c02500b500d605580a0804f20ac012c3f301990066079801900010086029803507de008401683f107e6000c02781770022069c07b830313b2010c00d802901d9008601a805307e20fcc0168011034e013c07b8021043a02740f28027010205dc18182ed14dd0086006803503c6014c012802108a613a40e18b5e806b08dc0b883f1000600b411e80f7002202942c585f70069014e0108b5f014a004421c83ef07e20ff42068077023603dc32f8176806b22a40bb4021814a07141f883f3000603dc02783ef005a277c008801d034a2aec1818176801b031c00680a50006036411b400d8006031c052843510ca00dc0068887086a036c006c117001a180200cc00b03dd00360bc86550169002e17e807f02ed001e03580e30071000e1f983ef01be003402e8003028a00d41e78007021a019c005802101220fc42f38a37004a0d2c02f8269041e0064463805280bf099c26780538a3204e2010c00b001a037c1e78007021a0fc41f9808107de000c2f3869300da00b41ef8113033624e458d826702e207940ee400b96be0032003c00d16be0fbc001802107e6003401a80530202037c1f780030bce07740058007024e04b2029c0d3011100d61f7800d000602641f985e701be0fc401a81dd01c2022c096815910bd00d600183ef0043231c42f40198d2604640ee83330755000e1f9800d015e0fbc00185e102f60fc4092805d075600b42c28af716be0ff40024003801a0fcc00180af01c6053c010805302aa006401a80670049014e1f9800d015e000c0718021029e002c1e780df021a019c0328035004a054457080cb006e04b2012c025016100d61a582f311210096130823900a5006600680af0016037c0aa800701fa2e2c014893703260672003c155079e037c20e8381073203e404480ef110a04ac041813d0ba6001a005c3f1079e0fcc06f800a80070fcc00683f1079e02bc06f800300172c4c062808d0d0604345af8269003200d41cc859a80070fcc00680af07de05ec00180e3079e0fc402e81230242009406f805f00160432091c0e1024600b2070c15116bd002e1e780df01de0dbc16982f1005a020c5af812b02260ff449789310372096c005405f8006037c1f783f316c2040402e80e3024201ac12e893904ce12ec0e6400387e602bc1f7805d007205ec2f0805f12b616142c98003049102be0578236800b001400840af81c6231c1f783f3141205a2006c3ef015e0384071800d10bd0386006888e815f0fcc0f7800d87de0fcc20e84c3002e231c063803702f60604060814b07e20a7c0b08a4f089a17ac2f685b90afa163c02e86970bc21a4c03886cb01c20b5c0ea895703a6003429884b7036a02ba0a5c3c70752005c46383f307de05ec01b80c707e2058402e80d5089a1a4c0a5874283bb1a4c0b9811883b7242c16e88b083b3100405383ff016d075e07285ba82cb005c06383ef02c9008611b80330bc20fc4365888f002e031c218802d07de0ea434981650042172c2db85fb06062caa0e8c2c306b904f6161813c801b0d3400641cb85aa00320e4c2e10019071e172800c838b122c00641bb85be00320d9c2eb001906be1db800c83570f4c1fd41a987a6105a0d3c3d3061d06961e9831082470f4c0914077881601da0d1c36700ed027e2808608813b027404f4025838e00920d0c63f0d95)) (q (ReplayFast.packedGroup 5 0x1ec00e81731286257409f842b018e0e9c45b819700e6254a00dc0130e6d000600988b30002001e04b800500261cdc2dd88c7029a08a400f80550a3619f402680b68003001c0158005118e004c39b801d000200f406282ff04d20964073814d0166062405c40078026009c00288c7000e004c00288c707c216ec03d801d00021a0c062808d01160bfc00d809b037a0e5419c804e8057004c013c737002600fa00ec3e1084a01fc03d4013800a005c016802700720fc4009802b003a012c334402b800a231c00b80370302000c4cd89bb017e004c44c803100560042018c005002e231c0c08003002600b41f88027018a023413480b900362c32015c005002e031c21b8051118e06040168027007200dc00189bb07e2061c003841d006200040be8071008a04fc11e854906be13ec0e88585050a14ac2e0822f0055004e0028003002e031c01683f1030e009c01c88c7000e060401b841d05f6041c4cd89bb000202fc0be8071008a04fc11e835f09f604c44b8812503a21614008807d0b8610dc373852b050a08bc1168012805b0fcc002801700720fc4016801d0096041c334402d800a231c00b8037030200e41f88003083a26ec01d89bd16be266c01683df017e263409d815d0ace170c0e8854102da0c044db81e1137100ee0028017118e060401b8003018e0fc40c3803b04ce26cc288842f137d00ee0028003118e005c01b818100720fc41d483c5008e00ec44c8005002e231c0c08003006e26c40d689c080770bec0e0810280730fc40028017118e060401b80c70006058414f89b51192041c08489571186293c0be80710366015a002c0a907e200e4054800310be18040028021003300b41b088b7116a05c41418656800b001426d84d9022e180401c80a90006217c2e8858d0b9a0dd414183f300321964029801080330bfc00c4005822e18040b98601000a08a40344005826e217c30080a90006043c11d858515ee00ec0fd8007005a021c1b0883b0a1a001201dc35f09f614aa01cc0a9018e000c09b885f027e1802019c06f12b500ae11681428017231c01080a8800f009c00383f10016001c00b80c700660054001802d00562d5c51b80c3034208a41b084fd0b0a0104295402b8006005c0638015005604fc08c402b8006031c00a8179005608a408f828d032100ae06381790006107400a838101ae08ec2f38091023e05d42c585850b1a13f42bd85910aba1a7c02c8135026604ec05e815b022218a4121400780b60054019803b000e060c019805b002a06ac01d85bb0056031c01b823d0b1616342f485cd012601ea015c1a30066002c0a682bb005603c40b882cd014a) (ReplayFast.packedGroup 4 0x41f780a900020fd400088c70006005400280370302001c008808f00f600240e7826301d5002647f802302d60022003c8c7000a00dc063804900f61cdc0088007118a256c11581b70b16089c01985f7063607fa002c0030002231c45b85ff002a0b3407488b50d0610ec030817f0996005c25a87e501d6076419f80048007002c0014005803a00444b9804312f9000e001868b0019000e00180050576114c21f835509a60cac007400d800a000c000800d00260a64074829d126e06145998017001f0014001800d001d005e01480ea801f00041fa87b9002e03ac0088001002a003a009c00107ea0aec3dc8017002a116422880eb059a0fdc0318011001f06940ec833f1572010c53e400d814a000403c81c4800b0cc40004003800600340544003818e001400088c7006e02940638435088e17b42c7847f047a000c01a400589020292000c005110e0002002c00504fe0002002c0010a3200141f880c2800b0004261800f05fa00140f7800302e61cb4064400f8002146400184c300420fc40c3885f0032031a002c001098604a2000c01b002600040128075000a231c1f085d10b0a164c008802500ea001c28d80bb062600bc0b74007814e289400786a08003004c00288c70002037c08480f300360f842dd80071192)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17300 : (runProg 6 (evenMask 217) (s17300,get4 s17300 0) p17300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h92 h96 h104 h110 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s17300 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5760 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1165 71),(R Z7299 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2404,Z3825⟩,⟨⟨Z269,(R (R Z5872 u124 124) u127 127),Z269,Z269⟩,⟨(R u65 Z1704 65),Z7711,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u20 Z2670 20),(R (R Z4716 u117 117) u124 124)⟩,⟨⟨(R u92 (R u76 Z580 76) 92),(R Z6872 u116 116),(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,Z1873,(R u57 Z3033 57),(R Z5267 u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z7029 u104 104) u116 116),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2189,Z3547,(R (R Z5493 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5786 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1224,(R (R Z7463 u80 80) u104 104),Z1224,Z1224⟩,(R u64 Z2462 64),Z3875⟩,⟨⟨(R u71 Z325 71),(R Z6743 u104 104),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1760,(R (R Z7810 u104 104) u116 116),Z1760,Z1760⟩,(R (R Z2743 u54 54) u61 61),(R Z4946 u90 90)⟩,⟨⟨Z647,Z6894,Z647,Z647⟩,(R (R Z1948 u46 46) u54 54),(R u64 (R u62 Z3278 62) 64),(R Z5310 u124 124)⟩,⟨⟨(R u20 Z976 20),(R Z7073 u80 80),(R u20 Z976 20),(R u20 Z976 20)⟩,Z2238,Z3642,(R Z5549 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5826 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1363 u28 28),(R Z7510 u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2560,(R (R Z4364 u91 91) u124 124)⟩,⟨⟨(R u7 Z344 7),Z6795,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1817,(R Z7849 u116 116),Z1817,Z1817⟩,(R (R Z2877 u117 117) u127 127),(R Z5020 u127 127)⟩,⟨⟨(R u7 Z714 7),Z6928,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2016 71),Z3386,(R (R Z5381 u90 90) u127 127)⟩,⟨⟨(R Z1073 u117 117),(R Z7093 u116 116),(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2270,Z3691,(R Z5678 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5851 u127 127),Z141,Z141⟩,⟨(R u96 Z1581 96),Z7582,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2623,Z4650⟩,⟨⟨Z458,Z6822,Z458,Z458⟩,Z1833,(R u121 Z2955 121),(R Z5054 u124 124)⟩,⟨⟨(R u65 Z840 65),(R Z6957 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2089 57),Z3470,(R (R (R Z5417 u90 90) u124 124) u127 127)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z7173 u80 80),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u110 Z2330 110),Z3763,(R Z5723 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5772 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1172 71),Z7307,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2425,Z3837⟩,⟨⟨Z296,Z6718,Z296,Z296⟩,⟨Z1724,Z7729,Z1724,Z1724⟩,(R u20 Z2675 20),(R Z4727 u127 127)⟩,⟨⟨(R u92 (R u76 Z588 76) 92),(R Z6879 u116 116),(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,Z1897,(R u64 Z3088 64),(R Z5283 u124 124)⟩,⟨⟨Z917,(R Z7051 u116 116),Z917,Z917⟩,Z2207,Z3566,(R Z5500 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5795 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z7481 u80 80) u104 104) u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2472,(R Z4060 u90 90)⟩,⟨⟨(R u71 Z329 71),(R Z6759 u104 104),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1767,(R Z7823 u104 104),Z1767,Z1767⟩,Z2826,(R (R Z4962 u91 91) u117 117)⟩,⟨⟨Z652,Z6898,Z652,Z652⟩,(R u110 Z1968 110),Z3326,(R (R (R Z5326 u90 90) u91 91) u127 127)⟩,⟨⟨(R u20 Z983 20),(R (R Z7080 u80 80) u116 116),(R u20 Z983 20),(R u20 Z983 20)⟩,Z2242,Z3651,(R (R Z5582 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5836 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7521,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2584 u58 58),(R Z4506 u124 124)⟩,⟨⟨Z387,(R Z6804 u116 116),Z387,Z387⟩,Z1821,Z2897,Z5036⟩,⟨⟨(R u7 Z722 7),(R Z6937 u80 80),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2022 71),Z3424,(R Z5397 u90 90)⟩,⟨⟨Z1077,Z7110,Z1077,Z1077⟩,(R u76 Z2277 76),Z3710,(R Z5692 u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5858 u117 117) u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z7613 u104 104),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,Z2655,(R Z4668 u124 124)⟩,⟨⟨(R u76 Z477 76),Z6838,(R u76 Z477 76),(R u76 Z477 76)⟩,Z1837,(R u121 Z2962 121),(R (R Z5206 u90 90) u124 124)⟩,⟨⟨(R u65 Z849 65),Z6967,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2125 121),Z3501,(R Z5457 u91 91)⟩,⟨⟨(R u7 Z1135 7),Z7203,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 (R u110 Z2380 110) 126),Z3780,(R Z5736 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5778 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z1194 20),Z7370,(R u20 Z1194 20),(R u20 Z1194 20)⟩,(R Z2448 u127 127),Z3859⟩,⟨⟨(R u7 Z316 7),(R Z6726 u104 104),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1741,(R Z7792 u116 116),Z1741,Z1741⟩,(R u20 Z2681 20),(R (R Z4732 u124 124) u127 127)⟩,⟨⟨Z606,Z6885,Z606,Z606⟩,(R Z1922 u117 117),(R u64 Z3221 64),(R Z5294 u117 117)⟩,⟨⟨Z943,Z7056,Z943,Z943⟩,Z2220,Z3572,(R (R (R Z5505 u91 91) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5805 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1248 57),Z7490,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z4120 u127 127)⟩,⟨⟨(R u71 Z333 71),(R Z6777 u116 116),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1788,(R Z7830 u116 116),Z1788,Z1788⟩,Z2848,(R Z4978 u127 127)⟩,⟨⟨Z663,(R Z6917 u80 80),Z663,Z663⟩,(R u7 Z1984 7),Z3353,(R (R Z5361 u90 90) u124 124)⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z7084,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,Z2247,Z3671,Z5660⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5841 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7544 u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4583 u124 124)⟩,⟨⟨(R u65 Z415 65),Z6811,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1825,(R (R (R Z2929 u104 104) u116 116) u128 128),Z5044⟩,⟨⟨(R u71 Z746 71),(R Z6942 u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2041,Z3430,(R (R Z5406 u90 90) u124 124)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z7127,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R Z2289 u124 124),Z3719,(R Z5701 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5862 u124 124) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z1672 1),(R (R Z7625 u104 104) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2660 u116 116),(R Z4685 u124 124)⟩,⟨⟨(R Z515 u12 12),Z6859,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1848,(R u57 Z3019 57),(R Z5233 u124 124)⟩,⟨⟨Z864,Z6978,Z864,Z864⟩,(R (R Z2157 u46 46) u58 58),Z3512,(R (R Z5472 u91 91) u127 127)⟩,⟨⟨(R u7 Z1143 7),(R Z7276 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 (R u110 Z2388 110) 126),Z3801,(R Z5745 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5782 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1212,(R Z7403 u80 80),Z1212,Z1212⟩,(R Z2452 u127 127),Z3863⟩,⟨⟨(R u71 Z320 71),Z6734,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1752,(R Z7801 u116 116),Z1752,Z1752⟩,(R u20 Z2686 20),Z4931⟩,⟨⟨Z631,Z6889,Z631,Z631⟩,Z1928,(R u64 (R u62 Z3266 62) 64),(R Z5302 u127 127)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z7064,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,Z2233,Z3609,(R Z5530 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5816 u124 124) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z7499 u116 116),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u57 Z2518 57),(R Z4332 u91 91)⟩,⟨⟨(R u7 Z339 7),(R Z6786 u80 80),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1799,(R Z7840 u116 116),Z1799,Z1799⟩,(R (R Z2873 u117 117) u127 127),(R Z5010 u124 124)⟩,⟨⟨Z705,Z6923,Z705,Z705⟩,(R u7 Z1992 7),Z3375,(R (R Z5371 u90 90) u124 124)⟩,⟨⟨Z1044,Z7089,Z1044,Z1044⟩,Z2254,Z3677,Z5665⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5846 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1553,(R Z7555 u116 116),Z1553,Z1553⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4636 u117 117)⟩,⟨⟨(R u65 Z430 65),Z6817,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1829,(R u57 Z2945 57),(R Z5049 u124 124)⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z6953,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z2053,Z3446,(R (R (R Z5413 u90 90) u117 117) u124 124)⟩,⟨⟨Z1105,Z7162,Z1105,Z1105⟩,(R (R Z2318 u46 46) u61 61),Z3737,(R (R Z5707 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5868 u124 124) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1695 65),Z7661,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2664 u116 116),(R Z4692 u127 127)⟩,⟨⟨(R u76 Z523 76),Z6865,(R u76 Z523 76),(R u76 Z523 76)⟩,(R Z1866 u104 104),(R u57 Z3029 57),(R Z5256 u124 124)⟩,⟨⟨Z882,(R Z7020 u116 116),Z882,Z882⟩,(R u110 Z2173 110),Z3530,(R Z5488 u91 91)⟩,⟨⟨(R u7 Z1149 7),(R Z7293 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 (R u110 Z2394 110) 126),Z3808,(R Z5751 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5766 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1167 71),(R Z7300 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2407,Z3830⟩,⟨⟨Z270,Z6713,Z270,Z270⟩,⟨Z1712,(R Z7713 u104 104),Z1712,Z1712⟩,Z2671,(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R u76 Z581 76),(R Z6874 u104 104),(R u76 Z581 76),(R u76 Z581 76)⟩,Z1879,(R u57 Z3034 57),Z5270⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7032 u116 116),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2194,Z3551,(R Z5496 u91 91)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5787 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1228 96),(R (R Z7466 u80 80) u116 116),(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2463,Z3881⟩,⟨⟨(R u71 Z326 71),(R Z6746 u116 116),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1761,(R Z7813 u116 116),Z1761,Z1761⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4950 u90 90) u124 124)⟩,⟨⟨Z649,Z6895,Z649,Z649⟩,(R (R Z1949 u46 46) u54 54),Z3317,(R Z5311 u127 127)⟩,⟨⟨(R u20 Z977 20),(R Z7074 u80 80),(R u20 Z977 20),(R u20 Z977 20)⟩,Z2239,Z3644,(R Z5570 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5827 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1364 u28 28),Z7514,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2576,(R (R Z4368 u91 91) u127 127)⟩,⟨⟨(R u71 Z361 71),Z6798,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1818,(R Z7851 u116 116),Z1818,Z1818⟩,Z2878,(R Z5027 u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z6932 u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2018 71),Z3390,(R (R Z5388 u90 90) u124 124)⟩,⟨⟨(R Z1074 u117 117),Z7096,(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u76 Z2272 76),Z3696,(R Z5685 u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5852 u124 124) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u96 Z1582 96),(R Z7586 u116 116),(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2632,(R Z4660 u117 117)⟩,⟨⟨Z459,Z6832,Z459,Z459⟩,Z1834,(R u121 Z2956 121),(R Z5055 u127 127)⟩,⟨⟨(R u65 Z843 65),Z6958,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2095 57),Z3471,(R (R Z5429 u91 91) u124 124)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z7174,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2336,Z3775,(R Z5730 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5773 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1174 71),Z7308,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2429,Z3841⟩,⟨⟨Z297,Z6719,Z297,Z297⟩,⟨Z1726,(R Z7732 u116 116),Z1726,Z1726⟩,(R u20 Z2676 20),(R Z4728 u127 127)⟩,⟨⟨(R u92 (R u76 Z592 76) 92),(R Z6881 u116 116),(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,Z1919,(R (R Z3095 u28 28) u58 58),(R Z5284 u127 127)⟩,⟨⟨(R u20 Z922 20),Z7052,(R u20 Z922 20),(R u20 Z922 20)⟩,Z2208,Z3568,(R (R Z5501 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5800 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1242 57),(R (R Z7484 u80 80) u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u64 Z2473 64),(R Z4064 u91 91)⟩,⟨⟨(R u71 Z330 71),(R Z6762 u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1770,(R (R Z7825 u104 104) u116 116),Z1770,Z1770⟩,Z2827,(R (R Z4964 u91 91) u124 124)⟩,⟨⟨Z653,(R Z6899 u116 116),Z653,Z653⟩,(R (R Z1973 u104 104) u118 118),Z3327,(R (R Z5338 u90 90) u124 124)⟩,⟨⟨(R u20 Z986 20),(R Z7081 u80 80),(R u20 Z986 20),(R u20 Z986 20)⟩,Z2243,Z3658,(R Z5584 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5837 u124 124) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7540,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2585 u54 54) u58 58),(R Z4510 u127 127)⟩,⟨⟨(R u1 Z389 1),Z6805,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1822,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z5038 u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z6938 u80 80),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2023 71),Z3425,(R (R Z5399 u90 90) u117 117)⟩,⟨⟨Z1079,Z7114,Z1079,Z1079⟩,(R u76 Z2281 76),Z3712,Z5695⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5859 u117 117) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1659,(R Z7616 u116 116),Z1659,Z1659⟩,Z2656,(R Z4670 u127 127)⟩,⟨⟨(R u76 Z481 76),Z6849,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1838,(R u121 Z2963 121),(R (R Z5207 u90 90) u127 127)⟩,⟨⟨(R u65 Z851 65),(R Z6969 u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2131,Z3503,(R (R Z5462 u91 91) u124 124)⟩,⟨⟨(R u7 Z1137 7),(R Z7225 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 (R u110 Z2382 110) 126),Z3782,(R Z5737 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5779 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1195 20),(R Z7372 u104 104),(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2449,Z3860⟩,⟨⟨(R u7 Z317 7),(R Z6729 u116 116),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1744,(R Z7798 u104 104),Z1744,Z1744⟩,(R u20 Z2682 20),(R Z4921 u90 90)⟩,⟨⟨Z609,(R Z6886 u80 80),Z609,Z609⟩,(R Z1923 u117 117),Z3231,(R Z5296 u124 124)⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z7059,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,Z2222,Z3589,(R (R Z5506 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5806 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1279 121),Z7493,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2507,(R Z4248 u124 124)⟩,⟨⟨Z334,(R Z6780 u80 80),Z334,Z334⟩,⟨Z1790,(R Z7832 u116 116),Z1790,Z1790⟩,Z2850,(R Z5000 u124 124)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6918,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u7 Z1986 7),Z3355,(R (R Z5362 u90 90) u127 127)⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z7086,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,Z2248,Z3672,(R Z5661 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5842 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7547 u104 104),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4584 u124 124)⟩,⟨⟨(R u65 Z424 65),Z6812,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1826,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z5045 u124 124)⟩,⟨⟨(R u71 Z748 71),Z6946,(R u71 Z748 71),(R u71 Z748 71)⟩,Z2042,Z3441,(R (R Z5407 u90 90) u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z7153 u104 104),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2295,Z3729,(R (R Z5703 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5864 u117 117) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1689 65),(R Z7626 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2661 u116 116),(R Z4687 u124 124)⟩,⟨⟨(R Z517 u12 12),(R Z6861 u116 116),(R Z517 u12 12),(R Z517 u12 12)⟩,Z1853,(R u57 Z3020 57),(R Z5234 u127 127)⟩,⟨⟨(R u20 Z875 20),Z6979,(R u20 Z875 20),(R u20 Z875 20)⟩,(R (R Z2159 u46 46) u58 58),Z3519,(R (R Z5479 u91 91) u124 124)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7285 u104 104) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 (R u110 Z2390 110) 126),Z3803,(R (R Z5748 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5783 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1217 96),(R Z7412 u80 80),(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R Z2453 u127 127),Z3864⟩,⟨⟨(R u71 Z321 71),Z6735,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1754,(R Z7803 u104 104),Z1754,Z1754⟩,Z2735,(R Z4935 u124 124)⟩,⟨⟨Z635,Z6890,Z635,Z635⟩,Z1931,(R u64 (R u62 Z3267 62) 64),(R Z5305 u124 124)⟩,⟨⟨(R u20 Z971 20),(R Z7068 u80 80),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2234,Z3613,(R Z5531 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5821 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7500,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u121 Z2535 121),(R Z4340 u91 91)⟩,⟨⟨(R u7 Z341 7),(R (R Z6788 u80 80) u104 104),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1813,(R Z7842 u116 116),Z1813,Z1813⟩,(R Z2874 u117 117),(R Z5011 u127 127)⟩,⟨⟨(R u7 Z707 7),Z6924,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1993 7),Z3382,(R (R Z5372 u90 90) u127 127)⟩,⟨⟨Z1051,(R Z7090 u104 104),Z1051,Z1051⟩,Z2256,Z3679,(R Z5670 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5848 u117 117) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1564,(R (R Z7559 u104 104) u116 116),Z1564,Z1564⟩,Z2613,(R Z4643 u124 124)⟩,⟨⟨(R u65 Z431 65),Z6818,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1830,(R u57 Z2946 57),(R Z5050 u127 127)⟩,⟨⟨(R Z780 u12 12),(R Z6954 u104 104),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2055,Z3455,(R (R (R Z5414 u90 90) u117 117) u127 127)⟩,⟨⟨Z1108,(R (R Z7165 u104 104) u116 116),Z1108,Z1108⟩,(R (R Z2319 u46 46) u61 61),Z3738,Z5710⟩⟩,⟨⟨⟨Z247,(R (R Z5869 u117 117) u124 124),Z247,Z247⟩,⟨(R u65 Z1698 65),(R Z7683 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2665,(R Z4703 u124 124)⟩,⟨⟨(R u76 Z526 76),Z6866,(R u76 Z526 76),(R u76 Z526 76)⟩,(R (R Z1869 u104 104) u116 116),(R u57 Z3030 57),(R Z5257 u127 127)⟩,⟨⟨Z897,Z7021,Z897,Z897⟩,(R u110 Z2175 110),Z3531,(R Z5489 u91 91)⟩,⟨⟨(R u71 Z1158 71),(R Z7294 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u110 Z2396 110),Z3809,(R (R Z5752 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5768,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1169 71),(R (R Z7302 u80 80) u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2413,Z3833⟩,⟨⟨Z294,Z6715,Z294,Z294⟩,⟨Z1720,(R Z7716 u116 116),Z1720,Z1720⟩,(R u20 Z2673 20),(R Z4723 u124 124)⟩,⟨⟨(R u92 (R u76 Z582 76) 92),(R Z6875 u104 104),(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,Z1893,(R u121 Z3058 121),(R Z5275 u124 124)⟩,⟨⟨(R Z915 u90 90),(R Z7036 u116 116),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2196,Z3563,(R (R Z5497 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5788 u124 124) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1231 u84 84),(R (R Z7469 u80 80) u104 104),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u64 Z2464 64),Z3882⟩,⟨⟨(R u71 Z327 71),Z6752,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1763,(R Z7821 u116 116),Z1763,Z1763⟩,(R Z2745 u61 61),(R (R Z4951 u90 90) u127 127)⟩,⟨⟨Z650,(R Z6896 u104 104),Z650,Z650⟩,(R (R Z1950 u46 46) u54 54),Z3321,(R (R Z5312 u124 124) u127 127)⟩,⟨⟨(R u20 Z980 20),(R (R Z7077 u80 80) u104 104),(R u20 Z980 20),(R u20 Z980 20)⟩,Z2240,Z3645,(R Z5571 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5830 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1447,Z7516,Z1447,Z1447⟩,(R (R Z2581 u54 54) u58 58),(R Z4416 u124 124)⟩,⟨⟨(R u71 Z363 71),Z6799,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1819,Z2884,(R Z5028 u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z6933 u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2019 71),Z3412,(R (R Z5389 u90 90) u127 127)⟩,⟨⟨(R Z1075 u117 117),(R Z7105 u116 116),(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2273,Z3707,(R Z5686 u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5854,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1605 u91 91) u127 127),Z7611,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,Z2635,(R Z4666 u124 124)⟩,⟨⟨(R Z462 u12 12),Z6833,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1835,(R u121 Z2957 121),(R (R Z5056 u124 124) u127 127)⟩,⟨⟨(R u65 Z845 65),Z6960,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2112 121),Z3472,(R (R Z5452 u91 91) u124 124)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z7179,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R Z2347 u125 125),Z3776,Z5732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1175 71),Z7320,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2432,Z3854⟩,⟨⟨Z298,Z6720,Z298,Z298⟩,⟨Z1729,(R Z7777 u104 104),Z1729,Z1729⟩,(R u20 Z2679 20),(R (R Z4730 u124 124) u127 127)⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z6883 u116 116),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,(R Z1920 u117 117),(R u64 Z3217 64),(R Z5290 u124 124)⟩,⟨⟨(R u20 Z926 20),Z7054,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2210,Z3569,(R (R Z5502 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5801 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1244 57),(R (R Z7488 u80 80) u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u64 Z2474 64),(R Z4108 u117 117)⟩,⟨⟨(R u71 Z331 71),(R Z6764 u80 80),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1773,(R Z7826 u104 104),Z1773,Z1773⟩,Z2830,(R (R Z4965 u91 91) u127 127)⟩,⟨⟨Z654,Z6900,Z654,Z654⟩,Z1977,Z3341,(R Z5352 u90 90)⟩,⟨⟨(R u20 Z989 20),Z7082,(R u20 Z989 20),(R u20 Z989 20)⟩,Z2244,Z3663,(R (R Z5586 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5838,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7541 u104 104),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2586 u54 54) u58 58),(R Z4545 u124 124)⟩,⟨⟨(R u1 Z392 1),Z6806,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1823,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z5040 u124 124)⟩,⟨⟨(R u71 Z742 71),(R Z6939 u80 80),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2031,Z3427,(R (R Z5401 u90 90) u124 124)⟩,⟨⟨Z1082,Z7120,Z1082,Z1082⟩,(R u76 Z2283 76),Z3713,(R Z5696 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5860 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z1663 1),(R Z7621 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2658,(R Z4671 u127 127)⟩,⟨⟨(R Z491 u90 90),Z6856,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1842,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5220 u91 91) u124 124)⟩,⟨⟨(R u65 Z853 65),Z6970,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2136,Z3505,(R (R Z5463 u91 91) u127 127)⟩,⟨⟨(R u7 Z1139 7),(R Z7270 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 (R u110 Z2384 110) 126),Z3783,(R Z5741 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1206 u32 32),(R Z7393 u116 116),(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R Z2450 u127 127),Z3861⟩,⟨⟨(R u71 Z318 71),Z6732,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1746,Z7799,Z1746,Z1746⟩,(R u20 Z2684 20),(R Z4922 u91 91)⟩,⟨⟨Z621,Z6887,Z621,Z621⟩,Z1924,(R Z3237 u61 61),(R Z5297 u127 127)⟩,⟨⟨(R Z966 u84 84),Z7060,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2223,Z3593,(R (R Z5507 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5814 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1280 121),Z7494,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2509 57),(R Z4252 u127 127)⟩,⟨⟨(R u7 Z336 7),(R Z6781 u80 80),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1796,(R (R Z7835 u104 104) u116 116),Z1796,Z1796⟩,Z2857,(R Z5001 u127 127)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6919,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u7 Z1987 7),Z3372,(R Z5363 u90 90)⟩,⟨⟨Z1023,Z7087,Z1023,Z1023⟩,Z2250,Z3674,(R Z5662 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5844,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7550 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2610 u116 116) u122 122),(R Z4588 u127 127)⟩,⟨⟨(R u65 Z427 65),(R Z6813 u104 104),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1827,(R u57 Z2940 57),(R Z5046 u127 127)⟩,⟨⟨(R u71 Z749 71),Z6947,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2048,Z3443,(R (R Z5410 u90 90) u124 124)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z7156 u116 116),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2310,Z3732,(R Z5705 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5866 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1692 65),Z7629,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2662 u116 116),(R Z4688 u124 124)⟩,⟨⟨(R Z518 u12 12),Z6863,(R Z518 u12 12),(R Z518 u12 12)⟩,Z1859,(R u57 Z3021 57),Z5248⟩,⟨⟨(R u20 Z877 20),(R Z6990 u116 116),(R u20 Z877 20),(R u20 Z877 20)⟩,(R (R Z2161 u46 46) u58 58),Z3522,(R (R Z5480 u91 91) u127 127)⟩,⟨⟨(R u7 Z1146 7),(R Z7288 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 (R u110 Z2391 110) 126),Z3805,(R (R Z5749 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5784 u117 117) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1222 96),(R (R Z7421 u80 80) u116 116),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2454,Z3866⟩,⟨⟨(R u71 Z322 71),Z6737,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1758,(R Z7808 u104 104),Z1758,Z1758⟩,(R (R Z2740 u54 54) u61 61),(R Z4936 u127 127)⟩,⟨⟨Z644,Z6892,Z644,Z644⟩,Z1937,(R u64 (R u62 Z3275 62) 64),(R (R Z5308 u117 117) u124 124)⟩,⟨⟨(R u20 Z973 20),(R Z7069 u80 80),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2236,Z3620,(R Z5540 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5822 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7501,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u121 Z2541 121),(R Z4344 u91 91)⟩,⟨⟨(R u7 Z342 7),(R (R Z6791 u80 80) u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1814,(R (R Z7844 u104 104) u116 116),Z1814,Z1814⟩,(R (R Z2875 u117 117) u127 127),Z5014⟩,⟨⟨(R u7 Z710 7),Z6925,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1995 7),Z3384,(R Z5375 u90 90)⟩,⟨⟨Z1070,Z7091,Z1070,Z1070⟩,Z2259,Z3689,(R Z5671 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5849 u117 117) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1566,(R Z7566 u116 116),Z1566,Z1566⟩,Z2619,(R Z4644 u124 124)⟩,⟨⟨Z436,Z6820,Z436,Z436⟩,Z1831,(R u57 Z2947 57),(R (R Z5052 u117 117) u124 124)⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z6955,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,Z2056,Z3456,(R (R Z5415 u90 90) u124 124)⟩,⟨⟨Z1114,(R Z7166 u104 104),Z1114,Z1114⟩,(R (R Z2320 u46 46) u61 61),Z3739,(R Z5715 u124 124)⟩⟩,⟨⟨⟨Z264,(R (R Z5870 u117 117) u127 127),Z264,Z264⟩,⟨(R u65 Z1700 65),(R Z7685 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2667,(R Z4707 u127 127)⟩,⟨⟨(R Z545 u91 91),(R Z6867 u116 116),(R Z545 u91 91),(R Z545 u91 91)⟩,(R (R Z1870 u104 104) u116 116),(R u57 Z3031 57),Z5261⟩,⟨⟨Z909,Z7024,Z909,Z909⟩,(R u110 Z2180 110),Z3534,(R (R Z5490 u91 91) u117 117)⟩,⟨⟨(R u71 Z1161 71),(R Z7295 u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2401,Z3818,Z5754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5770 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1171 71),(R Z7303 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2418,Z3835⟩,⟨⟨Z295,(R Z6716 u80 80),Z295,Z295⟩,⟨Z1723,(R Z7728 u116 116),Z1723,Z1723⟩,Z2674,(R Z4724 u124 124)⟩,⟨⟨(R u92 (R u76 Z586 76) 92),(R (R Z6876 u104 104) u116 116),(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,Z1894,(R u64 Z3077 64),(R Z5276 u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7037,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2198,Z3564,(R (R Z5498 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5794 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,(R (R Z7472 u80 80) u116 116),Z1235,Z1235⟩,(R u64 Z2471 64),Z3931⟩,⟨⟨(R u71 Z328 71),Z6757,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1764,Z7822,Z1764,Z1764⟩,Z2825,(R Z4961 u91 91)⟩,⟨⟨Z651,Z6897,Z651,Z651⟩,(R u110 Z1955 110),Z3324,(R (R (R Z5325 u90 90) u91 91) u124 124)⟩,⟨⟨(R u20 Z982 20),(R Z7078 u80 80),(R u20 Z982 20),(R u20 Z982 20)⟩,Z2241,Z3647,(R Z5575 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5835 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1461,(R Z7520 u116 116),Z1461,Z1461⟩,(R (R Z2582 u54 54) u58 58),(R Z4420 u127 127)⟩,⟨⟨(R u71 Z366 71),Z6800,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1820,Z2888,(R Z5034 u124 124)⟩,⟨⟨(R u7 Z720 7),(R Z6934 u80 80),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2021 71),Z3422,(R (R Z5395 u90 90) u124 124)⟩,⟨⟨Z1076,Z7107,Z1076,Z1076⟩,(R u76 Z2275 76),Z3708,(R Z5691 u124 124)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5855 u124 124),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z7612,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,Z2651,(R Z4667 u124 124)⟩,⟨⟨(R u76 Z470 76),(R Z6837 u116 116),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1836,(R u121 Z2961 121),(R Z5201 u90 90)⟩,⟨⟨(R u65 Z847 65),Z6965,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2121 121),Z3475,(R (R Z5453 u91 91) u127 127)⟩,⟨⟨Z1129,(R Z7193 u80 80),Z1129,Z1129⟩,(R u126 (R u110 Z2377 110) 126),Z3778,(R Z5734 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5777 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1182,(R Z7341 u116 116),Z1182,Z1182⟩,Z2434,Z3858⟩,⟨⟨(R u7 Z309 7),Z6724,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1735,(R Z7780 u116 116),Z1735,Z1735⟩,Z2680,(R (R Z4731 u124 124) u127 127)⟩,⟨⟨Z599,Z6884,Z599,Z599⟩,(R Z1921 u117 117),(R u64 Z3219 64),Z5292⟩,⟨⟨Z928,Z7055,Z928,Z928⟩,Z2217,Z3570,(R (R (R Z5504 u91 91) u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5804,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1245 57),Z7489,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u110 Z2481 110),(R Z4116 u124 124)⟩,⟨⟨(R u71 Z332 71),Z6772,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1787,(R Z7828 u116 116),Z1787,Z1787⟩,Z2836,(R Z4977 u124 124)⟩,⟨⟨Z657,Z6901,Z657,Z657⟩,(R u7 Z1981 7),Z3351,(R Z5353 u90 90)⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z7083,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,Z2245,Z3670,Z5657⟩⟩,⟨⟨⟨Z88,(R Z5839 u117 117),Z88,Z88⟩,⟨Z1487,Z7542,Z1487,Z1487⟩,Z2596,(R Z4548 u124 124)⟩,⟨⟨(R u1 Z398 1),Z6807,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1824,(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z5041 u127 127)⟩,⟨⟨(R u71 Z745 71),(R (R Z6941 u80 80) u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2035,Z3428,(R (R Z5402 u90 90) u127 127)⟩,⟨⟨Z1088,(R Z7126 u116 116),Z1088,Z1088⟩,(R u76 Z2286 76),Z3715,(R Z5697 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5861 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z1666 1),Z7622,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2659,(R Z4672 u127 127)⟩,⟨⟨(R Z514 u12 12),(R Z6858 u104 104),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1846,Z3018,(R (R Z5221 u91 91) u127 127)⟩,⟨⟨(R u65 Z856 65),Z6976,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2151,Z3509,(R (R Z5471 u91 91) u124 124)⟩,⟨⟨(R u7 Z1141 7),(R Z7273 u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 (R u110 Z2386 110) 126),Z3789,(R Z5742 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5781 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1210 96),(R Z7399 u80 80),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R Z2451 u127 127),Z3862⟩,⟨⟨(R u71 Z319 71),(R Z6733 u80 80),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1750,Z7800,Z1750,Z1750⟩,(R u20 Z2685 20),Z4930⟩,⟨⟨Z625,Z6888,Z625,Z625⟩,Z1925,(R u64 (R u62 Z3265 62) 64),(R Z5301 u124 124)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z7063 u104 104),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,Z2228,Z3595,(R (R (R Z5508 u91 91) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5815 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7495,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u57 Z2512 57),(R (R Z4308 u90 90) u124 124)⟩,⟨⟨(R u7 Z338 7),(R Z6782 u80 80),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1797,(R Z7838 u116 116),Z1797,Z1797⟩,(R (R Z2872 u117 117) u127 127),Z5005⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6920,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R u7 Z1990 7),Z3373,(R Z5366 u90 90)⟩,⟨⟨Z1032,Z7088,Z1032,Z1032⟩,Z2253,Z3675,Z5663⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5845 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7554,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2611 u118 118) u122 122),Z4594⟩,⟨⟨(R u65 Z428 65),(R Z6816 u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1828,(R u57 Z2941 57),Z5048⟩,⟨⟨(R u71 Z751 71),Z6951,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2052,Z3445,(R (R Z5411 u90 90) u127 127)⟩,⟨⟨Z1103,(R Z7158 u104 104),Z1103,Z1103⟩,(R (R Z2316 u46 46) u61 61),Z3733,(R Z5706 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5867 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z1694 65),(R Z7632 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2663 u116 116),(R Z4691 u127 127)⟩,⟨⟨Z519,(R Z6864 u104 104),Z519,Z519⟩,(R (R Z1865 u104 104) u116 116),(R u57 Z3022 57),Z5251⟩,⟨⟨(R u20 Z879 20),(R Z7017 u104 104),(R u20 Z879 20),(R u20 Z879 20)⟩,(R (R Z2162 u46 46) u58 58),Z3528,(R (R Z5486 u91 91) u124 124)⟩,⟨⟨(R u7 Z1148 7),(R Z7292 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 (R u110 Z2393 110) 126),Z3806,(R Z5750 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5785 u117 117) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1223 96),(R (R Z7442 u80 80) u116 116),(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2461,Z3868⟩,⟨⟨(R u71 Z324 71),Z6741,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1759,(R Z7809 u104 104),Z1759,Z1759⟩,(R (R Z2741 u54 54) u61 61),(R Z4945 u90 90)⟩,⟨⟨Z646,Z6893,Z646,Z646⟩,(R (R Z1945 u46 46) u54 54),(R u64 (R u62 Z3276 62) 64),(R (R Z5309 u117 117) u127 127)⟩,⟨⟨(R u20 Z974 20),(R Z7070 u80 80),(R u20 Z974 20),(R u20 Z974 20)⟩,Z2237,Z3635,(R Z5541 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1358,Z7503,Z1358,Z1358⟩,(R u121 Z2542 121),(R (R Z4356 u91 91) u117 117)⟩,⟨⟨(R u7 Z343 7),Z6793,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1815,(R (R Z7848 u104 104) u116 116),Z1815,Z1815⟩,(R Z2876 u127 127),(R Z5019 u124 124)⟩,⟨⟨(R u7 Z713 7),(R Z6927 u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1996 7),Z3385,(R (R Z5380 u90 90) u124 124)⟩,⟨⟨(R Z1072 u117 117),Z7092,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z2267 u12 12),Z3690,Z5673⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5850 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1574 u32 32),(R Z7576 u116 116),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2620,(R Z4648 u127 127)⟩,⟨⟨Z440,Z6821,Z440,Z440⟩,Z1832,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R u1 Z823 1),Z6956,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u57 Z2086 57),Z3469,(R (R Z5416 u90 90) u127 127)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z7172 u116 116),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u110 Z2325 110),Z3754,(R Z5716 u127 127)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5871 u117 117) u124 124) u127 127),Z267,Z267⟩,⟨(R u65 Z1701 65),(R Z7710 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2668,(R (R Z4715 u117 117) u124 124)⟩,⟨⟨(R u92 (R u76 Z575 76) 92),(R Z6869 u104 104),(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,Z1871,(R u57 Z3032 57),(R Z5266 u124 124)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7025 u116 116),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2186 u122 122),Z3545,(R (R Z5492 u91 91) u124 124)⟩,⟨⟨(R u71 Z1163 71),(R Z7298 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2402,Z3823,(R Z5759 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17300 ok17300)

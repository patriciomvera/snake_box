import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s22973 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7822194192156302082076) (lf 155653) (lf 155653)) (node (lf 12953526425) (lf 131957100331120) (lf 12953526425) (lf 12953526425)) (node (lf 15772475619) (lf 999873890375516168) (lf 15772475619) (lf 15772475619)) (lf 3244399)) (node (node (lf 12215058583) (lf 139652607737884) (lf 12215058583) (lf 12215058583)) (node (lf 1026937276964864197) (lf 128657491853388) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 132507192090855) (lf 12348637196) (lf 132507192090855) (lf 132507192090855)) (lf 15704883244)) (node (node (lf 53330676293649) (lf 128657491591212) (lf 53330676293649) (lf 53330676293649)) (node (lf 7449731147) (lf 1144040764222521440) (lf 7449731147) (lf 7449731147)) (node (lf 1941725) (lf 972865486348091418) (lf 1941725) (lf 1941725)) (lf 17047322700)) (node (node (lf 4228259887) (lf 1080983769416859700) (lf 4228259887) (lf 4228259887)) (node (lf 53332287234073) (lf 936823494652559368) (lf 53332287234073) (lf 53332287234073)) (lf 3211559) (lf 7084360455804573614104))) (node (node (node (lf 9740205138888510980100) (lf 8486313007608072929308) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953559197) (lf 1026940574693621824) (lf 12953559197) (lf 12953559197)) (node (lf 57731273252903) (lf 8781532959386884407304) (lf 57731273252903) (lf 57731273252903)) (lf 3187075)) (node (node (lf 101715631349911) (lf 1144046257217339420) (lf 101715631349911) (lf 101715631349911)) (node (lf 40136939708425) (lf 1144046260438564940) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507191877809) (lf 855765297221812244) (lf 132507191877809) (lf 132507191877809)) (lf 136351522422836)) (node (node (lf 29140078338083) (lf 1144046258291081260) (lf 29140078338083) (lf 29140078338083)) (node (lf 132505178579145) (lf 1144050660229972070) (lf 132505178579145) (lf 132505178579145)) (node (lf 17249018097) (lf 7969786163542802956324) (lf 17249018097) (lf 17249018097)) (lf 1917146)) (node (node (lf 132504104607917) (lf 9150666023434607001652) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307448473) (lf 5903633718300100444168) (lf 119311307448473) (lf 119311307448473)) (lf 3391797) (lf 119859250921496))) (node (node (node (lf 3288473613) (lf 139650460254236) (lf 3288473613) (lf 3288473613)) (node (lf 139650863194294) (lf 139653681774656) (lf 139650863194294) (lf 139650863194294)) (node (lf 57731273498697) (lf 81366679191564) (lf 57731273498697) (lf 57731273498697)) (lf 15704719384)) (node (node (lf 1270031589472165906) (lf 954865387127341100) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 57730333745161) (lf 8855473099850629562452) (lf 57730333745161) (lf 57730333745161)) (node (lf 1728691) (lf 8781370836397368541204) (lf 1728691) (lf 1728691)) (lf 15704997895)) (node (node (lf 12416508069) (lf 128655344173108) (lf 12416508069) (lf 12416508069)) (node (lf 186922681532436) (lf 11006148620) (lf 186922681532436) (lf 186922681532436)) (node (lf 3449251) (lf 891813893100847152) (lf 3449251) (lf 3449251)) (lf 131956831289446)) (node (node (lf 9002857885867424645268) (lf 8855464076158700388406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101305045) (lf 891787497707880456) (lf 15101305045) (lf 15101305045)) (lf 3211591) (lf 1144026465739309080))) (node (node (node (lf 46732801122309) (lf 1053954473460334620) (lf 46732801122309) (lf 46732801122309)) (node (lf 9445602263833815416992) (lf 8855464086054305038408) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16175177963) (lf 101165807435788) (lf 16175177963) (lf 16175177963)) (lf 126454307012636)) (node (node (lf 990895282853224596) (lf 981896880496148524) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 44535388921869) (lf 1080989269525135460) (lf 44535388921869) (lf 44535388921869)) (node (lf 2039929) (lf 882786897804951572) (lf 2039929) (lf 2039929)) (lf 14631370824)) (node (node (lf 1417261) (lf 8412634130898297126964) (lf 1417261) (lf 1417261)) (node (lf 16577716423) (lf 13154844740) (lf 16577716423) (lf 16577716423)) (node (lf 3211543) (lf 7969885260326791331908) (lf 3211543) (lf 3211543)) (lf 8412417942723020161048)) (node (node (lf 9076626847213796245654) (lf 1026937275756085332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457315872) (lf 8781388844198808289288) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3318163) (lf 1144037460855750680)))) (node (node (node (node (lf 548899) (lf 8486276978811053899804) (lf 548899) (lf 548899)) (node (lf 9150449853405433594008) (lf 139654621249656) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 195720049893444) (lf 7674638242969750470664) (lf 195720049893444) (lf 195720049893444)) (lf 3441009)) (node (node (lf 18143619768329) (lf 9150593952646429409308) (lf 18143619768329) (lf 18143619768329)) (node (lf 125358554316997) (lf 1053965471798001740) (lf 125358554316997) (lf 125358554316997)) (node (lf 1144046262788374758) (lf 675621309711040532) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 17047060524)) (node (node (lf 123705863938201) (lf 8486511174787770613804) (lf 123705863938201) (lf 123705863938201)) (node (lf 1712209) (lf 9150666047623862812768) (lf 1712209) (lf 1712209)) (node (lf 141304358887647) (lf 936849888300892192) (lf 141304358887647) (lf 141304358887647)) (lf 126458065109076)) (node (node (lf 7449468971) (lf 8486511179185817124916) (lf 7449468971) (lf 7449468971)) (node (lf 14564368585) (lf 5903624711100845686792) (lf 14564368585) (lf 14564368585)) (lf 3326247) (lf 8264952076524132401176))) (node (node (node (lf 13423018121) (lf 7084369465202851627036) (lf 13423018121) (lf 13423018121)) (node (lf 7084401006900703232156) (lf 8412724209487914467392) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407143526599) (lf 8191246156226359771144) (lf 131407143526599) (lf 131407143526599)) (lf 85772107743256)) (node (node (lf 101715094446217) (lf 7822230229749414133804) (lf 101715094446217) (lf 101715094446217)) (node (lf 57730333745223) (lf 1080983771564343380) (lf 57730333745223) (lf 57730333745223)) (node (lf 1153054011731837104) (lf 972858889278275604) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 126456051843126)) (node (node (lf 12148121765) (lf 981884786404933684) (lf 12148121765) (lf 12148121765)) (node (lf 123159329734856) (lf 1144050660901060720) (lf 123159329734856) (lf 123159329734856)) (node (lf 17248952513) (lf 972867686445547556) (lf 17248952513) (lf 17248952513)) (lf 125359358771296)) (node (node (lf 12550840499) (lf 7822284278442500816950) (lf 12550840499) (lf 12550840499)) (node (lf 136903761928345) (lf 7231799291609604079624) (lf 136903761928345) (lf 136903761928345)) (lf 3522869) (lf 7527136356769936703512))) (node (node (node (lf 3288604689) (lf 8412580074508629049372) (lf 3288604689) (lf 3288604689)) (node (lf 175926223028256) (lf 981896882375196744) (lf 175926223028256) (lf 175926223028256)) (node (lf 66528037642341) (lf 891794094777597964) (lf 66528037642341) (lf 66528037642341)) (lf 94568469331996)) (node (node (lf 18143888236565) (lf 1080966176693944364) (lf 18143888236565) (lf 18143888236565)) (node (lf 119311039013061) (lf 1117021364676395092) (lf 119311039013061) (lf 119311039013061)) (node (lf 2007253) (lf 738671709728833556) (lf 2007253) (lf 2007253)) (lf 17047175175)) (node (node (lf 12416508041) (lf 7822284277342989189172) (lf 12416508041) (lf 12416508041)) (node (lf 9003002018649834406084) (lf 87970862596116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178761) (lf 891820490707484740) (lf 3178761) (lf 3178761)) (lf 16644915320)) (node (node (lf 170428463505446) (lf 954868686601748544) (lf 170428463505446) (lf 170428463505446)) (node (lf 14832803997) (lf 7231844327605877866504) (lf 14832803997) (lf 14832803997)) (lf 3342663) (lf 1053958871238475800))) (node (node (node (lf 117110136348821) (lf 8265096193911231774748) (lf 117110136348821) (lf 117110136348821)) (node (lf 1613893) (lf 1080992566852059208) (lf 1613893) (lf 1613893)) (node (lf 16175177957) (lf 972865486348091404) (lf 16175177957) (lf 16175177957)) (lf 17046929436)) (node (node (lf 2080595991) (lf 1144026467081486380) (lf 2080595991) (lf 2080595991)) (node (lf 121510062301381) (lf 1080990369036763238) (lf 121510062301381) (lf 121510062301381)) (node (lf 206716307046488) (lf 999881586956779542) (lf 206716307046488) (lf 206716307046488)) (lf 15705112648)) (node (node (lf 26941055082509) (lf 981901279079596084) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568621060246) (lf 13959495760) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3408153) (lf 972885278631592004) (lf 3408153) (lf 3408153)) (lf 9150287705672744402968)) (node (node (lf 136901614297269) (lf 123159933567072) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025179345) (lf 7010510420318724866056) (lf 123710025179345) (lf 123710025179345)) (lf 3514795) (lf 9150611964845915668504)))) (node (node (node (node (lf 1409392645) (lf 6715425576528734748700) (lf 1409392645) (lf 1409392645)) (node (lf 12617998514) (lf 8265060184905422045248) (lf 12617998514) (lf 12617998514)) (node (lf 1099008066820260036) (lf 101164197412872) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3252619)) (node (node (lf 48929945329673) (lf 8855464061865049227292) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027736546106405347334) (lf 8855464088253328293964) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 139654017663206) (lf 7305586274501646270484) (lf 139654017663206) (lf 139654017663206)) (lf 112162266251316)) (node (node (lf 123156108116120) (lf 1144037462197927980) (lf 123156108116120) (lf 123156108116120)) (node (lf 62127843418185) (lf 9150621013826612281444) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153061708850118846) (lf 891800694129475616) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 139652204494855)) (node (node (lf 35737416622125) (lf 8486529193584326639668) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711950553) (lf 7010429355525432049672) (lf 16711950553) (lf 16711950553)) (lf 3260715) (lf 8855247886883911794712))) (node (node (node (lf 42334217805837) (lf 8486322014807327686684) (lf 42334217805837) (lf 42334217805837)) (node (lf 1432179870104141854) (lf 1144037463540105280) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 135805189808295) (lf 999873890375778312) (lf 135805189808295) (lf 135805189808295)) (lf 105563317338136)) (node (node (lf 119309428072601) (lf 8486313016404165951532) (lf 119309428072601) (lf 119309428072601)) (node (lf 57729796874309) (lf 1053965472334872660) (lf 57729796874309) (lf 57729796874309)) (node (lf 1153054011597390000) (lf 6493974571253223391252) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 139650190983175)) (node (node (lf 125356406571173) (lf 1144014372990271540) (lf 125356406571173) (lf 125356406571173)) (node (lf 1745107) (lf 2007144) (lf 1745107) (lf 1745107)) (node (lf 3195139) (lf 91266445033510) (lf 3195139) (lf 3195139)) (lf 17047486560)) (node (node (lf 20669964324) (lf 8486457137089800208438) (lf 20669964324) (lf 20669964324)) (node (lf 122060556427474) (lf 8191029983444245594120) (lf 122060556427474) (lf 122060556427474)) (lf 3309887) (lf 8486367048604578218008))) (node (node (node (lf 1812127763) (lf 1144019868937879580) (lf 1812127763) (lf 1812127763)) (node (lf 106115691389089) (lf 1053958874459701320) (lf 106115691389089) (lf 106115691389089)) (node (lf 13282196226605860044900) (lf 1071938082556772364) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 105563585773596)) (node (node (lf 1279039888305635340) (lf 981890283426283564) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 972888033719779464) (lf 1144050659022012500) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2040055) (lf 828759098391920660) (lf 2040055) (lf 2040055)) (lf 116561118134336)) (node (node (lf 12416589961) (lf 8855301945472603127860) (lf 12416589961) (lf 12416589961)) (node (lf 9003002018649834291348) (lf 12349341728) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260685) (lf 936857586492899398) (lf 3260685) (lf 3260685)) (lf 17047683192)) (node (node (lf 105015777091735) (lf 128655746875456) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321435) (lf 8191075019440519381000) (lf 15101321435) (lf 15101321435)) (lf 3293515) (lf 1026940572009267224))) (node (node (node (lf 116560313417877) (lf 8855392004271011168284) (lf 116560313417877) (lf 116560313417877)) (node (lf 55530505183301) (lf 981901280690208844) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676909) (lf 90166933094412) (lf 15906676909) (lf 15906676909)) (lf 112161729380396)) (node (node (lf 6375596055) (lf 8486457131592242069548) (lf 6375596055) (lf 6375596055)) (node (lf 129757137731789) (lf 1117024663613931632) (lf 129757137731789) (lf 129757137731789)) (node (lf 9445854497302812229816) (lf 828752501456273430) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 116561923440716)) (node (node (lf 103365905588388) (lf 1053958873117524020) (lf 103365905588388) (lf 103365905588388)) (node (lf 1777753) (lf 74768535617544) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 936857581124190278) (lf 3277083) (lf 3277083)) (lf 7527046284777389129752)) (node (node (lf 12416639129) (lf 136354073100408) (lf 12416639129) (lf 12416639129)) (node (lf 123709622460577) (lf 8191102041038283653128) (lf 123709622460577) (lf 123709622460577)) (lf 3506533) (lf 139653681446936)))) (node (node (node (node (lf 319495) (lf 7822230220953321111580) (lf 319495) (lf 319495)) (node (lf 12685107373) (lf 8412670166292385923136) (lf 12685107373) (lf 12685107373)) (node (lf 1099008066820014244) (lf 882780298721918984) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3449251)) (node (node (lf 84122774184073) (lf 1080992563899269148) (lf 84122774184073) (lf 84122774184073)) (node (lf 1646665) (lf 9150621000632472748108) (lf 1646665) (lf 1646665)) (node (lf 62129454063665) (lf 720657306387431444) (lf 62129454063665) (lf 62129454063665)) (lf 125356405981236)) (node (node (lf 2617548835) (lf 1144040760732860460) (lf 2617548835) (lf 2617548835)) (node (lf 62127843385361) (lf 1144046262049177700) (lf 62127843385361) (lf 62127843385361)) (node (lf 17249067257) (lf 972867685371428900) (lf 17249067257) (lf 17249067257)) (lf 125358956118023)) (node (node (lf 11215908654132681342992) (lf 8855473082258443518004) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711884953) (lf 7674512142180183867400) (lf 16711884953) (lf 16711884953)) (lf 3178801) (lf 8486322012608304431128))) (node (node (node (lf 647215) (lf 954865386053599260) (lf 647215) (lf 647215)) (node (lf 140200686117047) (lf 9150611986836148224064) (lf 140200686117047) (lf 140200686117047)) (node (lf 1108012517094375590) (lf 675621309442588684) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 14630977560)) (node (node (lf 7969822186296669536392) (lf 8412535047308448284716) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57729259970569) (lf 1053967671358160980) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023635) (lf 720657309206052884) (lf 2023635) (lf 2023635)) (lf 1786042)) (node (node (lf 10847144907794593103878) (lf 119859251150900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933972254741) (lf 12349145096) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 96764002959402) (lf 3293443) (lf 3293443)) (lf 136354743648356)) (node (node (lf 101716973625493) (lf 1080983769551077430) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305051) (lf 747672307484540936) (lf 15101305051) (lf 15101305051)) (lf 3506497) (lf 8412616101106624823320))) (node (node (node (lf 29139004497941) (lf 1053952274437046300) (lf 29139004497941) (lf 29139004497941)) (node (lf 9445602264933595545776) (lf 8412724213885960978504) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130857723322594) (lf 108856348983308) (lf 130857723322594) (lf 130857723322594)) (lf 14631010332)) (node (node (lf 120957017759892) (lf 7527172396562072010796) (lf 120957017759892) (lf 120957017759892)) (node (lf 181424653697099) (lf 1117015867520909408) (lf 181424653697099) (lf 181424653697099)) (node (lf 17114783927) (lf 101165002719252) (lf 17114783927) (lf 17114783927)) (lf 15705047104)) (node (node (lf 101166882275464) (lf 9150485879449511854132) (lf 101166882275464) (lf 101166882275464)) (node (lf 14967054487) (lf 12349390886) (lf 14967054487) (lf 14967054487)) (node (lf 3244303) (lf 118759604682840) (lf 3244303) (lf 3244303)) (lf 7084252369413516525592)) (node (node (lf 105015642742935) (lf 1117004870257147980) (lf 105015642742935) (lf 105015642742935)) (node (lf 139653010940122) (lf 6493992579054663139336) (lf 139653010940122) (lf 139653010940122)) (lf 3391829) (lf 139652607705112))) (node (node (node (lf 84022336846697872777953286) (lf 1035947771532460060) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 117111747322053) (lf 8855392030659290234956) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129856897071) (lf 972874282441244684) (lf 62129856897071) (lf 62129856897071)) (lf 123156845821996)) (node (node (lf 35736342732825) (lf 1144030865128063020) (lf 35736342732825) (lf 35736342732825)) (node (lf 6376005711) (lf 8855464099248444571744) (lf 6376005711) (lf 6376005711)) (node (lf 2105565) (lf 101165807435802) (lf 2105565) (lf 2105565)) (lf 126457528238156)) (node (node (lf 129754989961380) (lf 1008926175378800692) (lf 129754989961380) (lf 129754989961380)) (node (lf 66526426865737) (lf 74769609359368) (lf 66526426865737) (lf 66526426865737)) (lf 3440925) (lf 8486276976612030644248)) (node (node (lf 106115288703129) (lf 139653010636896) (lf 106115288703129) (lf 106115288703129)) (node (lf 9445746397716005126304) (lf 882780298319052808) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178857) (lf 6641602571436743295004))))) (node (node (node (node (node (lf 286725) (lf 981879287236100124) (lf 286725) (lf 286725)) (node (lf 16711688377) (lf 136355146842232) (lf 16711688377) (lf 16711688377)) (node (lf 128658297356515) (lf 1071931485487185928) (lf 128658297356515) (lf 128658297356515)) (lf 3285391)) (node (node (lf 1253401) (lf 8412724189696705167388) (lf 1253401) (lf 1253401)) (node (lf 116561924391109) (lf 1080983771027472460) (lf 116561924391109) (lf 116561924391109)) (node (lf 140203907735787) (lf 114361557975052) (lf 140203907735787) (lf 140203907735787)) (lf 131952938975276)) (node (node (lf 87045020344130017658339344) (lf 1080983768879988780) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6375989319) (lf 1080992568462671968) (lf 6375989319) (lf 6375989319)) (node (lf 1941693) (lf 999903577189629978) (lf 1941693) (lf 1941693)) (lf 14631469140)) (node (node (lf 7449485359) (lf 1117012566435889204) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769369) (lf 999873890375270408) (lf 66526963769369) (lf 66526963769369)) (lf 3227943) (lf 7379508360984463310872))) (node (node (node (lf 9740205143286557491204) (lf 1053941279320604700) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12685058221) (lf 128657491755072) (lf 12685058221) (lf 12685058221)) (node (lf 61029808136231) (lf 891787497976676360) (lf 61029808136231) (lf 61029808136231)) (lf 3219847)) (node (node (lf 119309428007063) (lf 1144050655263916060) (lf 119309428007063) (lf 119309428007063)) (node (lf 48933703852103) (lf 1144050658485141580) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507057660081) (lf 891794094777647124) (lf 132507057660081) (lf 132507057660081)) (lf 17047126068)) (node (node (lf 55528894275619) (lf 1144050656337657900) (lf 55528894275619) (lf 55528894275619)) (node (lf 132506252353741) (lf 1117024664687673456) (lf 132506252353741) (lf 132506252353741)) (node (lf 17249018081) (lf 792723701350400036) (lf 17249018081) (lf 17249018081)) (lf 16107913328)) (node (node (lf 16174817457) (lf 1144046258827952180) (lf 16174817457) (lf 16174817457)) (node (lf 136904298930377) (lf 6124994647185017716744) (lf 136904298930377) (lf 136904298930377)) (lf 3424565) (lf 1008908581313708056))) (node (node (node (lf 5435957261) (lf 7527136358968959959068) (lf 5435957261) (lf 5435957261)) (node (lf 139650796044470) (lf 9150666030031676768320) (lf 139650796044470) (lf 139650796044470)) (node (lf 66528037642343) (lf 101165002031116) (lf 66528037642343) (lf 66528037642343)) (lf 131951596797976)) (node (node (lf 155033153011739) (lf 119859251085356) (lf 155033153011739) (lf 155033153011739)) (node (lf 114912455614661) (lf 9150621005030519259220) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108019663920054450) (lf 828752501322055700) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1917114)) (node (node (lf 11208532105) (lf 1116994974249844788) (lf 11208532105) (lf 11208532105)) (node (lf 1531272257522401300) (lf 11140382732) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3482023) (lf 101166881767472) (lf 3482023) (lf 3482023)) (lf 136354877866086)) (node (node (lf 1499191) (lf 1144039661892304950) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 74771756957704) (lf 15101305037) (lf 15101305037)) (lf 3227975) (lf 981901277200547864))) (node (node (node (lf 99516339658901) (lf 8855355975473992138780) (lf 99516339658901) (lf 99516339658901)) (node (lf 4765294659) (lf 9150611991234194735176) (lf 4765294659) (lf 4765294659)) (node (lf 15906726117) (lf 855771894291628044) (lf 15906726117) (lf 15906726117)) (lf 15704752156)) (node (node (lf 2214846491) (lf 8265060173910305767468) (lf 2214846491) (lf 2214846491)) (node (lf 42336231399437) (lf 1117018066544164964) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307046488) (lf 972858890352525332) (lf 206716307046488) (lf 206716307046488)) (lf 123158724870216)) (node (node (lf 26941055131685) (lf 8855355988668131672116) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966907031) (lf 13960151120) (lf 14966907031) (lf 14966907031)) (node (lf 3227927) (lf 891820485338775620) (lf 3227927) (lf 3227927)) (lf 8486204919017992585240)) (node (node (lf 9076653869361651826838) (lf 128657089052756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457250336) (lf 747672307753074696) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408225) (lf 8486529178191163850776)))) (node (node (node (node (lf 9518817198302440767492) (lf 1053936881274028060) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 104466222637234) (lf 1053952276852965440) (lf 104466222637234) (lf 104466222637234)) (node (lf 195720049893412) (lf 882806691161735176) (lf 195720049893412) (lf 195720049893412)) (lf 3457393)) (node (node (lf 48930482233367) (lf 1144037461124186140) (lf 48930482233367) (lf 48930482233367)) (node (lf 1630279) (lf 1144037464345411660) (lf 1630279) (lf 1630279)) (node (lf 131957436268774) (lf 5903633724897170210836) (lf 131957436268774) (lf 131957436268774)) (lf 12483723316)) (node (node (lf 123708011454621) (lf 1053965469650518060) (lf 123708011454621) (lf 123708011454621)) (node (lf 62127843434569) (lf 1144046261780742240) (lf 62127843434569) (lf 62127843434569)) (node (lf 141304358887615) (lf 101165808025632) (lf 141304358887615) (lf 141304358887615)) (lf 15705210964)) (node (node (lf 4228243495) (lf 8855446060660679245876) (lf 4228243495) (lf 4228243495)) (node (lf 16711885013) (lf 6124985639985762959368) (lf 16711885013) (lf 16711885013)) (lf 3162411) (lf 8412526029114077249560))) (node (node (node (lf 24740957921293) (lf 7822239228152575868956) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564735) (lf 8486511185782886891584) (lf 1564735) (lf 1564735)) (node (lf 131407143526567) (lf 891787499989942280) (lf 131407143526567) (lf 131407143526567)) (lf 94568200896536)) (node (node (lf 119309428007061) (lf 981883686356418604) (lf 119309428007061) (lf 119309428007061)) (node (lf 48933166964745) (lf 1117012568583372884) (lf 48933166964745) (lf 48933166964745)) (node (lf 1085498367919390896) (lf 1071938082556821524) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 15704965174)) (node (node (lf 15369347237) (lf 8264961099116549947444) (lf 15369347237) (lf 15369347237)) (node (lf 131955422757064) (lf 16442884116) (lf 131955422757064) (lf 131955422757064)) (node (lf 17248821441) (lf 855785095410728998) (lf 17248821441) (lf 17248821441)) (lf 126458870415456)) (node (node (lf 12550856883) (lf 981890284097372214) (lf 12550856883) (lf 12550856883)) (node (lf 9150593986187708924056) (lf 7305586267904576503816) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3359031) (lf 7822284261949826400280))) (node (node (node (lf 5436088337) (lf 8486367050803601473564) (lf 5436088337) (lf 5436088337)) (node (lf 175926222913568) (lf 8265060189303468556360) (lf 175926222913568) (lf 175926222913568)) (node (lf 62129454227529) (lf 81368826675212) (lf 62129454227529) (lf 62129454227529)) (lf 98966515908636)) (node (node (lf 18143888236557) (lf 139650460385324) (lf 18143888236557) (lf 18143888236557)) (node (lf 119310502109321) (lf 139653681938516) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007221) (lf 6494001592850987663380) (lf 2007221) (lf 2007221)) (lf 2080954)) (node (node (lf 12416589989) (lf 981890283963154484) (lf 12416589989) (lf 12416589989)) (node (lf 9003002018649834406036) (lf 96766955749396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211529) (lf 107764488159300) (lf 3211529) (lf 3211529)) (lf 2081002)) (node (node (lf 170428463505430) (lf 119859653853248) (lf 170428463505430) (lf 170428463505430)) (node (lf 14832738461) (lf 7305631303900850290696) (lf 14832738461) (lf 14832738461)) (lf 3195211) (lf 8855392002071987912728))) (node (node (node (lf 98966516727957) (lf 8412670146501176623132) (lf 98966516727957) (lf 98966516727957)) (node (lf 46734412128323) (lf 1117021363871088712) (lf 46734412128323) (lf 46734412128323)) (node (lf 16175177933) (lf 101166075904012) (lf 16175177933) (lf 16175177933)) (lf 100067101294636)) (node (node (lf 4228112411) (lf 981901278542725164) (lf 4228112411) (lf 4228112411)) (node (lf 1062970472298815684) (lf 131957100593264) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 136905775325369) (lf 828750302432985110) (lf 136905775325369) (lf 136905775325369)) (lf 131954818023496)) (node (node (lf 1351106279510458380) (lf 8265096207105371308084) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1108004269683425430) (lf 14496366680) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3522841) (lf 108858631077958) (lf 3522841) (lf 3522841)) (lf 1144000077459849240)) (node (node (lf 12953526455) (lf 125358956822628) (lf 12953526455) (lf 12953526455)) (node (lf 141302345490641) (lf 7231871349203642138632) (lf 141302345490641) (lf 141302345490641)) (lf 3539297) (lf 1144039659879039000)))) (node (node (node (node (lf 2483134469) (lf 837768497206820892) (lf 2483134469) (lf 2483134469)) (node (lf 12752216242) (lf 1053954475876253760) (lf 12752216242) (lf 12752216242)) (node (lf 1099008066820260004) (lf 7305766411889671651336) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375481)) (node (node (lf 48930482233353) (lf 9150611967044938924060) (lf 48930482233353) (lf 48930482233353)) (node (lf 12027736546106338197510) (lf 9150611993433217990732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974385) (lf 675621312932266004) (lf 1974385) (lf 1974385)) (lf 116560312827956)) (node (node (lf 123158188531868) (lf 8855464070661142249516) (lf 123158188531868) (lf 123158188531868)) (node (lf 62128917192781) (lf 1144040764490956900) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153061708849987774) (lf 972865487422292000) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 17047388244)) (node (node (lf 62126769446959) (lf 8855464075059188760628) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101272217) (lf 7231790284410349322248) (lf 15101272217) (lf 15101272217)) (lf 3309867) (lf 9150395792063801491480))) (node (node (node (lf 9887652997286160605188) (lf 1144014371379658780) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1432179319744348190) (lf 8486529200181396406336) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1108016365720846534) (lf 7969930263337716285448) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 109961363914776)) (node (node (lf 119309428007049) (lf 1144013272941756460) (lf 119309428007049) (lf 119309428007049)) (node (lf 44535120437257) (lf 8855446078252865290324) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007251) (lf 828750302298767380) (lf 2007251) (lf 2007251)) (lf 13423296584)) (node (node (lf 1368103) (lf 864793395116638260) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 9126903816) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 1071947978161864742) (lf 3227907) (lf 3227907)) (lf 126459138850916)) (node (node (lf 20669964308) (lf 1144030865799151670) (lf 20669964308) (lf 20669964308)) (node (lf 14899970267) (lf 675614717875765256) (lf 14899970267) (lf 14899970267)) (lf 3350935) (lf 1053947876122034200))) (node (node (node (lf 1220629) (lf 7527172387765978988572) (lf 1220629) (lf 1220629)) (node (lf 106115691323553) (lf 1144030867007111240) (lf 106115691323553) (lf 106115691323553)) (node (lf 13282196226605860044872) (lf 2818785292) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 109961632350236)) (node (node (lf 1279039888305586188) (lf 8265006130714777223212) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 972891882211819656) (lf 1026943874973335648) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16712130743) (lf 882806691967041556) (lf 16712130743) (lf 16712130743)) (lf 14631305280)) (node (node (lf 101166882275492) (lf 1144019870548492340) (lf 101166882275492) (lf 101166882275492)) (node (lf 14967054547) (lf 114359947362336) (lf 14967054547) (lf 14967054547)) (node (lf 3293453) (lf 108864000032838) (lf 3293453) (lf 3293453)) (lf 6346382606463792283672)) (node (node (lf 101717107859607) (lf 954875283671515212) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862875) (lf 720650714149552136) (lf 140202833862875) (lf 140202833862875)) (lf 3342667) (lf 128657491427352))) (node (node (node (lf 954862087519273109) (lf 1144030864054321180) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 55531042054213) (lf 8265096220299510841420) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906480301) (lf 118753161723916) (lf 15906480301) (lf 15906480301)) (lf 954857684640038919)) (node (node (lf 6375858207) (lf 1053958872580653100) (lf 6375858207) (lf 6375858207)) (node (lf 129757137707204) (lf 139654621511800) (lf 129757137707204) (lf 129757137707204)) (node (lf 1121531563521802424) (lf 8191210135125922136086) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 14631403596)) (node (node (lf 1062952877965025444) (lf 8855392017465150701620) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 53332287332425) (lf 720650709317550088) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293467) (lf 972886378143219782) (lf 3293467) (lf 3293467)) (lf 7822194189957278826520)) (node (node (lf 16711622839) (lf 17047437498) (lf 16711622839) (lf 16711622839)) (node (lf 141302345375905) (lf 8781397851398063046664) (lf 141302345375905) (lf 141302345375905)) (lf 3539301) (lf 9150666008041444212760)))) (node (node (node (node (lf 581639) (lf 981883685282676764) (lf 581639) (lf 581639)) (node (lf 12685107357) (lf 1053958873922830400) (lf 12685107357) (lf 12685107357)) (node (lf 1892455) (lf 7674728314962298044424) (lf 1892455) (lf 1892455)) (lf 3473785)) (node (node (lf 101715094462613) (lf 1117021360918298652) (lf 101715094462613) (lf 101715094462613)) (node (lf 44535120453701) (lf 1117021364139524172) (lf 44535120453701) (lf 44535120453701)) (node (lf 1657386792662138960) (lf 747678904554307604) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 126455917625396)) (node (node (lf 2885984291) (lf 1117021361992040492) (lf 2885984291) (lf 2885984291)) (node (lf 62128917192721) (lf 1144050660095754340) (lf 62128917192721) (lf 62128917192721)) (node (lf 17249067249) (lf 90166933143588) (lf 17249067249) (lf 17249067249)) (lf 15302606948)) (node (node (lf 11216124826914795126800) (lf 9150620987438333214772) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709622493385) (lf 8191020976244990836744) (lf 123709622493385) (lf 123709622493385)) (lf 3244337) (lf 1144014371111223320))) (node (node (node (lf 9961593105864873607174) (lf 119859250954268) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 140200551866551) (lf 1144039662563393600) (lf 140200551866551) (lf 140200551866551)) (node (lf 1108016365720617126) (lf 81365605449740) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 123155503644696)) (node (node (lf 7969822190145161576584) (lf 1144014372453400620) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 57730333810761) (lf 8855464092651374805076) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023603) (lf 7674566191972782178324) (lf 2023603) (lf 2023603)) (lf 15033909344)) (node (node (lf 15503646887) (lf 1008908583192756276) (lf 15503646887) (lf 15503646887)) (node (lf 186922882998340) (lf 104462731952136) (lf 186922882998340) (lf 186922882998340)) (node (lf 3318163) (lf 108863999754282) (lf 3318163) (lf 3318163)) (lf 139653278367751)) (node (node (lf 9002857885867424759972) (lf 1117012566570106934) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853205) (lf 74769609474056) (lf 14832853205) (lf 14832853205)) (lf 3522881) (lf 1053952274168610840))) (node (node (node (lf 46731190542357) (lf 981896879422406684) (lf 46731190542357) (lf 46731190542357)) (node (lf 9445602264933595545760) (lf 1053965471529566280) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15973843179) (lf 4966268940) (lf 15973843179) (lf 15973843179)) (lf 123155772080156)) (node (node (lf 990895282853224596) (lf 8265042159511796252716) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 181424653688898) (lf 139653010899040) (lf 181424653688898) (lf 181424653688898)) (node (lf 2023655) (lf 1071957876316946452) (lf 2023655) (lf 2023655)) (lf 136352327729216)) (node (node (lf 101166882259080) (lf 7822338320538517733428) (lf 101166882259080) (lf 101166882259080)) (node (lf 16577667271) (lf 11140923430) (lf 16577667271) (lf 16577667271)) (node (lf 3260687) (lf 122058139566174) (lf 3260687) (lf 3260687)) (lf 7526974227183351070744)) (node (node (lf 7010591510958326464662) (lf 139651668459596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 7305649318299359805448) (lf 1843297) (lf 1843297)) (lf 3490133) (lf 8412724187497681911832))) (node (node (node (lf 10256524826167014998022) (lf 128657491460124) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125907840344261) (lf 1144030867275546700) (lf 125907840344261) (lf 125907840344261)) (node (lf 13503521126143398363182) (lf 96764002959372) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 125355869110316)) (node (node (lf 53328528777241) (lf 1008926174841929772) (lf 53328528777241) (lf 53328528777241)) (node (lf 7449747535) (lf 9150612004428334268512) (lf 7449747535) (lf 7449747535)) (node (lf 2105533) (lf 855771894291628058) (lf 2105533) (lf 2105533)) (lf 15705145420)) (node (node (lf 1062952877965025444) (lf 1026940573888315444) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 48933972287513) (lf 792708304429219848) (lf 48933972287513) (lf 48933972287513)) (lf 3490077) (lf 1053936881005592600)) (node (node (lf 12416622745) (lf 128658162794596) (lf 12416622745) (lf 12416622745)) (node (lf 9445746396616225063072) (lf 891787497708011528) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3228009) (lf 837764099160244252))))) (node (node (node (node (node (lf 548869) (lf 8264916049926136627228) (lf 548869) (lf 548869)) (node (lf 136902151184537) (lf 17047568570) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876069) (lf 7305703361494888349704) (lf 1876069) (lf 1876069)) (lf 3309935)) (node (node (lf 18143619768341) (lf 1053965468576776220) (lf 18143619768341) (lf 18143619768341)) (node (lf 125358017413317) (lf 139652608131148) (lf 125358017413317) (lf 125358017413317)) (node (lf 140203907735783) (lf 12348882956) (lf 140203907735783) (lf 140203907735783)) (lf 136350985551916)) (node (node (lf 87046200935750735069642768) (lf 1117012565899018284) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7449731143) (lf 1117021365481701472) (lf 7449731143) (lf 7449731143)) (node (lf 1810621) (lf 118754235842586) (lf 1810621) (lf 1810621)) (lf 123159530176596)) (node (node (lf 3154468903) (lf 139652607934516) (lf 3154468903) (lf 3154468903)) (node (lf 66526426767385) (lf 5534689829625983565832) (lf 66526426767385) (lf 66526426767385)) (lf 3260711) (lf 7822230218754297856024))) (node (node (node (lf 9740205143287027277830) (lf 8855247889082935050268) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12685058205) (lf 1080983770222166080) (lf 12685058205) (lf 12685058205)) (node (lf 1612349146718330918) (lf 7674737322161552801800) (lf 1612349146718330918) (lf 1612349146718330918)) (lf 3416479)) (node (node (lf 101715631349909) (lf 837768498280562732) (lf 101715631349909) (lf 101715631349909)) (node (lf 57729796874311) (lf 1026940576035799124) (lf 57729796874311) (lf 57729796874311)) (node (lf 141303419117745) (lf 81368826724372) (lf 141303419117745) (lf 141303419117745)) (lf 105565330604086)) (node (node (lf 55528894341157) (lf 7084369478396991160372) (lf 55528894341157) (lf 55528894341157)) (node (lf 132506252353737) (lf 139654084771952) (lf 132506252353737) (lf 132506252353737)) (node (lf 17249018049) (lf 891813892295540772) (lf 17249018049) (lf 17249018049)) (lf 16644784248)) (node (node (lf 131954281685164) (lf 1144050656874528820) (lf 131954281685164) (lf 131954281685164)) (node (lf 123709622395033) (lf 675614713715015688) (lf 123709622395033) (lf 123709622395033)) (lf 3473717) (lf 1035930179077980184))) (node (node (node (lf 2214731785) (lf 7822284264148849655836) (lf 2214731785) (lf 2214731785)) (node (lf 1581121) (lf 1144050657679835200) (lf 1581121) (lf 1581121)) (node (lf 62129454243913) (lf 855765297221763084) (lf 62129454243913) (lf 62129454243913)) (lf 136349643374616)) (node (node (lf 155033153003538) (lf 1008908582655885356) (lf 155033153003538) (lf 155033153003538)) (node (lf 110514274869385) (lf 1144040763417215060) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040053) (lf 738671707715567636) (lf 2040053) (lf 2040053)) (lf 16107651184)) (node (node (lf 12416589991) (lf 139650460450868) (lf 12416589991) (lf 12416589991)) (node (lf 117112149942421) (lf 1507340) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 972874283515314224) (lf 3514795) (lf 3514795)) (lf 17047535718)) (node (node (lf 34638307581975) (lf 900825491073204288) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101304989) (lf 999873890375385096) (lf 15101304989) (lf 15101304989)) (lf 3260743) (lf 8412670144302153367576))) (node (node (node (lf 117108525703317) (lf 1144026466007744540) (lf 117108525703317) (lf 117108525703317)) (node (lf 5033730115) (lf 8855473093253559795784) (lf 5033730115) (lf 5033730115)) (node (lf 15906726093) (lf 891800691847462924) (lf 15906726093) (lf 15906726093)) (lf 131951865233436)) (node (node (lf 4228128799) (lf 8486421102795223040044) (lf 4228128799) (lf 4228128799)) (node (lf 44535388872717) (lf 139653279334500) (lf 44535388872717) (lf 44535388872717)) (node (lf 25233924200) (lf 720658405899059222) (lf 25233924200) (lf 25233924200)) (lf 125357748158536)) (node (node (lf 26941055131661) (lf 9150503893848021368884) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108007568621060294) (lf 14497022040) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3277079) (lf 7969930296323065118788) (lf 3277079) (lf 3277079)) (lf 1053928084912439320)) (node (node (lf 9076653868811560468630) (lf 1117009268303659092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401054597152) (lf 6494001586253917896712) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440993) (lf 1053967667331629080)))) (node (node (node (node (lf 872488965) (lf 8855211860285916020764) (lf 872488965) (lf 872488965)) (node (lf 104466222637234) (lf 7822338327135587500096) (lf 104466222637234) (lf 104466222637234)) (node (lf 195719848296484) (lf 891813890416492552) (lf 195719848296484) (lf 195719848296484)) (lf 3482023)) (node (node (lf 48929945346057) (lf 8486529180390187106332) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027628456416746422278) (lf 8486529206778466173004) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 139654084813034) (lf 675621310784782356) (lf 139654084813034) (lf 139654084813034)) (lf 105565196386356)) (node (node (lf 123708011454617) (lf 8855446056262632734764) (lf 123708011454617) (lf 123708011454617)) (node (lf 62128917192783) (lf 1144050659827318880) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773386943) (lf 7305793446681575456800) (lf 140203773386943) (lf 140203773386943)) (lf 131955623329876)) (node (node (lf 7449600047) (lf 9150593965840568942644) (lf 7449600047) (lf 7449600047)) (node (lf 14564368537) (lf 6493920521460625080328) (lf 14564368537) (lf 14564368537)) (lf 3195179) (lf 8486313005409049673752))) (node (node (node (lf 42333143965709) (lf 981884784794320924) (lf 42333143965709) (lf 42333143965709)) (node (lf 35738356211759) (lf 1053965470992695360) (lf 35738356211759) (lf 35738356211759)) (node (lf 127008828350631) (lf 8781541966586139164680) (lf 127008828350631) (lf 127008828350631)) (lf 98966247473176)) (node (node (lf 101715631349897) (lf 8264952087519248678956) (lf 101715631349897) (lf 101715631349897)) (node (lf 57729259986953) (lf 139652608196692) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445818464107209818288) (lf 6125039689778361270292) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 131953610063926)) (node (node (lf 15369412773) (lf 8412535051706494795828) (lf 15369412773) (lf 15369412773)) (node (lf 131956429430988) (lf 2007224) (lf 131956429430988) (lf 131956429430988)) (node (lf 9482770504547611443392) (lf 7969849215037097885734) (lf 9482770504547611443392) (lf 9482770504547611443392)) (lf 15705309280)) (node (node (lf 102266796671155) (lf 8412580088802280210486) (lf 102266796671155) (lf 102266796671155)) (node (lf 122610379350227) (lf 675614715862499336) (lf 122610379350227) (lf 122610379350227)) (lf 3522871) (lf 981890282084106264))) (node (node (node (lf 5436219409) (lf 1053947876390469660) (lf 5436219409) (lf 5436219409)) (node (lf 106115691421873) (lf 1053954476413124680) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500738633) (lf 936830091722391564) (lf 66527500738633) (lf 66527500738633)) (lf 100066027552796)) (node (node (lf 15944730714125) (lf 7527136367765052981292) (lf 15944730714125) (lf 15944730714125)) (node (lf 119311039013001) (lf 9150666041026793046100) (lf 119311039013001) (lf 119311039013001)) (node (lf 17114800375) (lf 101165002211348) (lf 17114800375) (lf 17114800375)) (lf 109964048269376)) (node (node (lf 11879620745) (lf 8265006135112823734324) (lf 11879620745) (lf 11879620745)) (node (lf 9002984002601856041108) (lf 12349243412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 936856486981271620) (lf 3227913) (lf 3227913)) (lf 136355548954736)) (node (node (lf 170427993604118) (lf 1008911882130292800) (lf 170427993604118) (lf 170427993604118)) (node (lf 1826911) (lf 720650712136286216) (lf 1826911) (lf 1826911)) (lf 3244363) (lf 1144030863785885720))) (node (node (node (lf 116558702772373) (lf 8486457122796149047324) (lf 116558702772373) (lf 116558702772373)) (node (lf 55530505150531) (lf 9150666034429723279432) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175177901) (lf 855774093314916364) (lf 16175177901) (lf 16175177901)) (lf 12483657772)) (node (node (lf 6375596059) (lf 8265096202707324796972) (lf 6375596059) (lf 6375596059)) (node (lf 120960239378628) (lf 136355147104376) (lf 120960239378628) (lf 120960239378628)) (node (lf 1153058410315284696) (lf 7969714098252183502870) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 136352864600136)) (node (node (lf 1351104630041640972) (lf 8412670159695316156468) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1108007568620961942) (lf 666607512983797768) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3195163) (lf 1071965570347909190) (lf 3195163) (lf 3195163)) (lf 6641602569237720039448)) (node (node (lf 106115288719513) (lf 15705260218) (lf 106115288719513) (lf 106115288719513)) (node (lf 123710025113761) (lf 7305658325498614562824) (lf 123710025113761) (lf 123710025113761)) (lf 3391845) (lf 8855473066865280729112)))) (node (node (node (node (lf 73735) (lf 7084360458003596869660) (lf 73735) (lf 73735)) (node (lf 12953559227) (lf 1144026468423663680) (lf 12953559227) (lf 12953559227)) (node (lf 1099004218327990436) (lf 855758700957646856) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408249)) (node (node (lf 10330573015638421438472) (lf 1144039660147474460) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 15503794375) (lf 1144039663368699980) (lf 15503794375) (lf 15503794375)) (node (lf 62129856913457) (lf 7674521155976508391444) (lf 62129856913457) (lf 62129856913457)) (lf 14631206964)) (node (node (lf 123158188531864) (lf 1144039661221216300) (lf 123158188531864) (lf 123158188531864)) (node (lf 62127843418129) (lf 139653682069604) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153061708313116862) (lf 828753601907441700) (lf 1153061708313116862) (lf 1153061708313116862)) (lf 123159932829703)) (node (node (lf 35737416605713) (lf 9150611980239078457396) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711885001) (lf 7305577260705321746440) (lf 16711885001) (lf 16711885001)) (lf 3391789) (lf 1144013271599579160))) (node (node (node (lf 9887797112474236461060) (lf 864793393506025500) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 106115691405495) (lf 1053967670015983680) (lf 106115691405495) (lf 106115691405495)) (node (lf 1108016365720846502) (lf 936823496263729160) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 112160387203096)) (node (node (lf 6789122479188201341064) (lf 7822239236948668891180) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 57730333745221) (lf 1144037464882282580) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007219) (lf 7010483405318030360596) (lf 2007219) (lf 2007219)) (lf 14228602964)) (node (node (lf 56628540137507) (lf 918836590645182516) (lf 56628540137507) (lf 56628540137507)) (node (lf 1794259) (lf 82472499068936) (lf 1794259) (lf 1794259)) (node (lf 3252619) (lf 972868785957175334) (lf 3252619) (lf 3252619)) (lf 15705342052)) (node (node (lf 169328347742228) (lf 1008926175513018422) (lf 169328347742228) (lf 169328347742228)) (node (lf 14765744338) (lf 720650709317664776) (lf 14765744338) (lf 14765744338)) (lf 3408193) (lf 9150449835259330035736))) (node (node (node (lf 29139004465171) (lf 7822320292945868685340) (lf 29139004465171) (lf 29139004465171)) (node (lf 141300197744801) (lf 128657491820616) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407546245347) (lf 12348243980) (lf 131407546245347) (lf 131407546245347)) (lf 112160655638556)) (node (node (lf 121506840682645) (lf 1053947877464211500) (lf 121506840682645) (lf 121506840682645)) (node (lf 972891882211803272) (lf 128657894621280) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 17114783975) (lf 101165002473492) (lf 17114783975) (lf 17114783975)) (lf 125357211287616)) (node (node (lf 96768164659336) (lf 7822320306140008218676) (lf 96768164659336) (lf 96768164659336)) (node (lf 14564352199) (lf 10738270240) (lf 14564352199) (lf 14564352199)) (node (lf 3162383) (lf 114361557975114) (lf 3162383) (lf 3162383)) (lf 6641530511643681980440)) (node (node (lf 105015642841255) (lf 119860459159628) (lf 105015642841255) (lf 105015642841255)) (node (lf 17114603743) (lf 6125057697579801018376) (lf 17114603743) (lf 17114603743)) (lf 3391821) (lf 1080983767537811480))) (node (node (node (lf 1237015) (lf 1008926173768187932) (lf 1237015) (lf 1237015)) (node (lf 55531042086981) (lf 8412670172889455689804) (lf 55531042086981) (lf 55531042086981)) (node (lf 8855504637150434525356) (lf 6979665932) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 116559775957036)) (node (node (lf 1318945) (lf 8855392013067104190508) (lf 1318945) (lf 1318945)) (node (lf 1062970472298815684) (lf 8486529217773582450784) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1153058410180837560) (lf 972859989864153110) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 123158993305676)) (node (node (lf 129754184655012) (lf 9150539922645040398388) (lf 129754184655012) (lf 129754184655012)) (node (lf 66526963769429) (lf 738665108095467528) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326235) (lf 130849266532426) (lf 3326235) (lf 3326235)) (lf 981879286967664664)) (node (node (lf 136901614297241) (lf 128657894359136) (lf 136901614297241) (lf 136901614297241)) (node (lf 9445746397716005191888) (lf 792708304429465608) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359079) (lf 1144046256948903960)))) (node (node (node (node (lf 1122313) (lf 8264952078723155656732) (lf 1122313) (lf 1122313)) (node (lf 12953559221) (lf 8855392024062220468288) (lf 12953559221) (lf 12953559221)) (node (lf 61029942616135) (lf 7969876220142187741192) (lf 61029942616135) (lf 61029942616135)) (lf 3506553)) (node (node (lf 119307280507029) (lf 139653681479708) (lf 119307280507029) (lf 119307280507029)) (node (lf 48933166964805) (lf 139653681872972) (lf 48933166964805) (lf 48933166964805)) (node (lf 1657386792662138928) (lf 81366679240724) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 15704948788)) (node (node (lf 2886000675) (lf 139653681610796) (lf 2886000675) (lf 2886000675)) (node (lf 101553901283135817486237712) (lf 9150666050922397696102) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17249067233) (lf 828759099465662500) (lf 17249067233) (lf 17249067233)) (lf 15436824678)) (node (node (lf 12953460909) (lf 1144040761269731380) (lf 12953460909) (lf 12953460909)) (node (lf 123709622493337) (lf 666607518621007880) (lf 123709622493337) (lf 123709622493337)) (lf 3309873) (lf 864793393237590040))) (node (node (node (lf 1140957193) (lf 128655343976476) (lf 1140957193) (lf 1140957193)) (node (lf 105565935583414) (lf 8855473088855513284672) (lf 105565935583414) (lf 105565935583414)) (node (lf 62129454243941) (lf 720657306387382284) (lf 62129454243941) (lf 62129454243941)) (lf 125354526933016)) (node (node (lf 7969822190145161560200) (lf 864793394579767340) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 48933703852041) (lf 9150611997831264501844) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859795) (lf 7969714097152671875092) (lf 1859795) (lf 1859795)) (lf 15302344804)) (node (node (lf 15436529831) (lf 1026922981702271028) (lf 15436529831) (lf 15436529831)) (node (lf 186922882998292) (lf 9127657480) (lf 186922882998292) (lf 186922882998292)) (node (lf 3326211) (lf 12348882986) (lf 3326211) (lf 3326211)) (lf 17047519332)) (node (node (lf 9002857885867424759956) (lf 8412724203990356328502) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853197) (lf 792708304429334536) (lf 14832853197) (lf 14832853197)) (lf 3547567) (lf 1144024266716020760))) (node (node (node (lf 46732801155093) (lf 8265060165114212745244) (lf 46732801155093) (lf 46732801155093)) (node (lf 9445602264933595480224) (lf 1144037464076976200) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15839617250) (lf 118753161592844) (lf 15839617250) (lf 15839617250)) (lf 1026906483658555399)) (node (node (lf 120958896832669) (lf 1144024268058198060) (lf 120958896832669) (lf 120958896832669)) (node (lf 1679437) (lf 1035953273251348580) (lf 1679437) (lf 1679437)) (node (lf 16577781943) (lf 882786895791685652) (lf 16577781943) (lf 16577781943)) (lf 17047224384)) (node (node (lf 1342097980676988962) (lf 981896881033019444) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 14564253847) (lf 1507370) (lf 14564253847) (lf 14564253847)) (node (lf 3293455) (lf 972881980096708670) (lf 3293455) (lf 3293455)) (lf 7822122132363240767512)) (node (node (lf 9076653869361651925158) (lf 119860996030548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332689952801) (lf 738665110645800968) (lf 53332689952801) (lf 53332689952801)) (lf 3539285) (lf 1053965468308340760))) (node (node (node (lf 10256632915856606773254) (lf 1080983767806246940) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377215173) (lf 1008926176989413452) (lf 125908377215173) (lf 125908377215173)) (node (lf 13503521126143398363182) (lf 107764488110092) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 126455380754476)) (node (node (lf 53330676293661) (lf 1026940573351444524) (lf 53330676293661) (lf 53330676293661)) (node (lf 5302214727) (lf 1144039664710877280) (lf 5302214727) (lf 5302214727)) (node (lf 2007261) (lf 891800691847462938) (lf 2007261) (lf 2007261)) (lf 131955086458956)) (node (node (lf 3288719403) (lf 1035947773143072820) (lf 3288719403) (lf 3288719403)) (node (lf 66526426865689) (lf 891787497707765768) (lf 66526426865689) (lf 66526426865689)) (lf 3178785) (lf 9150359763266782461976)) (node (node (lf 16711622837) (lf 1117018064396681316) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 74771757088776) (lf 15504023779) (lf 15504023779)) (lf 3342697) (lf 7084324429206577840156))))) (node (node (node (node (node (lf 286739) (lf 8412490002516081475612) (lf 286739) (lf 286739)) (node (lf 16711622809) (lf 139654084378736) (lf 16711622809) (lf 16711622809)) (node (lf 57731139018789) (lf 792708306174345224) (lf 57731139018789) (lf 57731139018789)) (lf 3408241)) (node (node (lf 13745439023113) (lf 8855446047466539712540) (lf 13745439023113) (lf 13745439023113)) (node (lf 125358554284229) (lf 8412724216084984234060) (lf 125358554284229) (lf 125358554284229)) (node (lf 140203773485287) (lf 118754235842572) (lf 140203773485287) (lf 140203773485287)) (lf 139649519812615)) (node (node (lf 106113677893785) (lf 139652607868972) (lf 106113677893785) (lf 106113677893785)) (node (lf 7449862223) (lf 139653682036832) (lf 7449862223) (lf 7449862223)) (node (lf 1153055660864929980) (lf 882806692772347936) (lf 1153055660864929980) (lf 1153055660864929980)) (lf 125358553464916)) (node (node (lf 4228243499) (lf 8412724202890844700724) (lf 4228243499) (lf 4228243499)) (node (lf 15101272277) (lf 666607513386516488) (lf 15101272277) (lf 15101272277)) (lf 3309863) (lf 981883685014241304))) (node (node (node (lf 13490135177) (lf 1144013271868014620) (lf 13490135177) (lf 13490135177)) (node (lf 12684992669) (lf 1117012567241195584) (lf 12684992669) (lf 12684992669)) (node (lf 1612345848116068390) (lf 7969885227341442498568) (lf 1612345848116068390) (lf 1612345848116068390)) (lf 3383707)) (node (node (lf 119307817394325) (lf 7527082324569524437036) (lf 119307817394325) (lf 119307817394325)) (node (lf 44535120453641) (lf 128657491918932) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153054011731837136) (lf 936830091722440724) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 125356540198966)) (node (node (lf 55528894275589) (lf 7822239241346715402292) (lf 55528894275589) (lf 55528894275589)) (node (lf 1080987069898653896) (lf 139654621642872) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17248952545) (lf 101166076461092) (lf 17248952545) (lf 17248952545)) (lf 2080986)) (node (node (lf 12282405043) (lf 1026922981836488758) (lf 12282405043) (lf 12282405043)) (node (lf 136904298930329) (lf 6493929528659879837704) (lf 136904298930329) (lf 136904298930329)) (lf 3506485) (lf 1080966175351767064))) (node (node (node (lf 3288473609) (lf 981890282352541724) (lf 3288473609) (lf 3288473609)) (node (lf 175926223028272) (lf 7822338331533634011208) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500755017) (lf 882786895388639244) (lf 66527500755017) (lf 66527500755017)) (lf 17046896664)) (node (node (lf 1286173) (lf 128655344107564) (lf 1286173) (lf 1286173)) (node (lf 119311039013063) (lf 1080992567657365588) (lf 119311039013063) (lf 119311039013063)) (node (lf 2007269) (lf 7674584206371291693076) (lf 2007269) (lf 2007269)) (lf 16644522104)) (node (node (lf 11879637129) (lf 7527136372163099492404) (lf 11879637129) (lf 11879637129)) (node (lf 119311307415701) (lf 851980) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 891817192172601406) (lf 3547567) (lf 3547567)) (lf 16108044400)) (node (node (lf 1396149973036613654) (lf 918839889582719040) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 14832804045) (lf 6493974564656153624584) (lf 14832804045) (lf 14832804045)) (lf 3293511) (lf 8486457120597125791768))) (node (node (node (lf 117110136316053) (lf 981901277468983324) (lf 117110136316053) (lf 117110136316053)) (node (lf 5033746499) (lf 9150620998433449492552) (lf 5033746499) (lf 5033746499)) (node (lf 15906726061) (lf 87965896540172) (lf 15906726061) (lf 15906726061)) (lf 136349911810076)) (node (node (lf 6375612447) (lf 8855355984270085161004) (lf 6375612447) (lf 6375612447)) (node (lf 1495239061920055308) (lf 128658297274470) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 25233924184) (lf 855766396733440022) (lf 25233924184) (lf 25233924184)) (lf 126457259802696)) (node (node (lf 24741897609229) (lf 1144026467618357300) (lf 24741897609229) (lf 24741897609229)) (node (lf 999917878626533526) (lf 1507432) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3293463) (lf 936856481612562500) (lf 3293463) (lf 3293463)) (lf 8855139800492854706200)) (node (node (lf 106115288719541) (lf 139652205330516) (lf 106115288719541) (lf 106115288719541)) (node (lf 123710025212113) (lf 828753600028393480) (lf 123710025212113) (lf 123710025212113)) (lf 3490145) (lf 8855464059666025971736)))) (node (node (node (node (lf 2483101701) (lf 1144008873821437980) (lf 2483101701) (lf 2483101701)) (node (lf 12752224443) (lf 981896881838325824) (lf 12752224443) (lf 12752224443)) (node (lf 1603338648727093284) (lf 936849886690279432) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539313)) (node (node (lf 18143619751945) (lf 1053967667600064540) (lf 18143619751945) (lf 18143619751945)) (node (lf 98531217785703672605851654) (lf 1053967670821290060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139654084813030) (lf 828744804740546580) (lf 139654084813030) (lf 139654084813030)) (lf 109963242962996)) (node (node (lf 105563922071704) (lf 9150593961442522431532) (lf 105563922071704) (lf 105563922071704)) (node (lf 53331750395977) (lf 8855473108646722584676) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153061708850118878) (lf 882793494874718240) (lf 1153061708850118878) (lf 1153061708850118878)) (lf 136353669906516)) (node (node (lf 1450033) (lf 1144037462734798900) (lf 1450033) (lf 1450033)) (node (lf 15101272265) (lf 828743704423596040) (lf 15101272265) (lf 15101272265)) (lf 3244331) (lf 1053941279052169240))) (node (node (node (lf 42334217707533) (lf 8412535038512355262492) (lf 42334217707533) (lf 42334217707533)) (node (lf 35738356211743) (lf 9150593972437638709312) (lf 35738356211743) (lf 35738356211743)) (node (lf 131407143297191) (lf 936823494653067272) (lf 131407143297191) (lf 131407143297191)) (lf 12483493912)) (node (node (lf 119307817394313) (lf 8412526040109193527340) (lf 119307817394313) (lf 119307817394313)) (node (lf 48933703852101) (lf 8412724220483030745172) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153054011731607728) (lf 720657307058569236) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 136351656640566)) (node (node (lf 125906229502117) (lf 8855256909476329340980) (lf 125906229502117) (lf 125906229502117)) (node (lf 131956429430984) (lf 16443441240) (lf 131956429430984) (lf 131956429430984)) (node (lf 3187075) (lf 891803990651093030) (lf 3187075) (lf 3187075)) (lf 136354475212896)) (node (node (lf 1482805) (lf 8412670160794827784246) (lf 1482805) (lf 1482805)) (node (lf 122060556427474) (lf 7969669054559328321544) (lf 122060556427474) (lf 122060556427474)) (lf 3162431) (lf 8412580072309605793816))) (node (node (node (lf 1812111379) (lf 9150449837458353291292) (lf 1812111379) (lf 1812111379)) (node (lf 106115691421857) (lf 8412670170690432434248) (lf 106115691421857) (lf 106115691421857)) (node (lf 66528037642313) (lf 972858889278226444) (lf 66528037642313) (lf 66528037642313)) (lf 12483526684)) (node (node (lf 18143888187405) (lf 7822284272944942678060) (lf 18143888187405) (lf 18143888187405)) (node (lf 936859236700815496) (lf 1144046260975435860) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16712130791) (lf 936830091722571796) (lf 16712130791) (lf 16712130791)) (lf 112163071557696)) (node (node (lf 12416491657) (lf 8412580087702768582708) (lf 12416491657) (lf 12416491657)) (node (lf 9003002017000365523092) (lf 118757188632596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195149) (lf 107764488405060) (lf 3195149) (lf 3195149)) (lf 17047617648)) (node (node (lf 105015777091751) (lf 1035933479894564928) (lf 105015777091751) (lf 105015777091751)) (node (lf 192420910841886) (lf 7969714090555602108424) (lf 192420910841886) (lf 192420910841886)) (lf 3260747) (lf 1008926173499752472))) (node (node (node (lf 116560313385109) (lf 1053958871506911260) (lf 116560313385109) (lf 116560313385109)) (node (lf 46734412161093) (lf 1144050658216706120) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676941) (lf 972867685371379724) (lf 15906676941) (lf 15906676941)) (lf 105564659515436)) (node (node (lf 4228112407) (lf 8412670155297269645356) (lf 4228112407) (lf 4228112407)) (node (lf 129756332400836) (lf 17047568602) (lf 129756332400836) (lf 129756332400836)) (node (lf 1153058410315284664) (lf 720658410730946582) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 17047289928)) (node (node (lf 1351106279510409228) (lf 8486457135990288580660) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1108007568218308758) (lf 675614712372756488) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244315) (lf 7969930297422576746566) (lf 3244315) (lf 3244315)) (lf 7084324427007554584600)) (node (node (lf 136902151184567) (lf 131956026589296) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890896033) (lf 747672309900558344) (lf 123709890896033) (lf 123709890896033)) (lf 3457381) (lf 1144040759390683160)))) (node (node (node (node (lf 188423) (lf 7527082315773431414812) (lf 188423) (lf 188423)) (node (lf 12685107381) (lf 981901279884902464) (lf 12685107381) (lf 12685107381)) (node (lf 9003074083391570215076) (lf 7305793433487435923464) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424633)) (node (node (lf 88520954929301) (lf 8855473069064303984668) (lf 88520954929301) (lf 88520954929301)) (node (lf 15436677319) (lf 8855473095452583051340) (lf 15436677319) (lf 15436677319)) (node (lf 62129856716849) (lf 675621314945531924) (lf 62129856716849) (lf 62129856716849)) (lf 123157382692916)) (node (node (lf 1008911880453062808) (lf 8855473077860397006892) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 62128917192777) (lf 9150666049822886068324) (lf 62128917192777) (lf 62128917192777)) (node (lf 1148553160883421374) (lf 101166075953188) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 15034171488)) (node (node (lf 62126769446957) (lf 1144039661758087220) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564270233) (lf 666607516607741960) (lf 14564270233) (lf 14564270233)) (lf 3457325) (lf 7084369463003828371480))) (node (node (node (lf 385031) (lf 918836589034569756) (lf 385031) (lf 385031)) (node (lf 140200686117051) (lf 8855464081656258527296) (lf 140200686117051) (lf 140200686117051)) (node (lf 1071983720075411622) (lf 972852293282758664) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 116558433779736)) (node (node (lf 7969822190145161576596) (lf 8264961094718503436332) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 48933166948361) (lf 8486529211176512684116) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023651) (lf 7305631310497920057364) (lf 2023651) (lf 2023651)) (lf 14631256071)) (node (node (lf 10846928735012479320070) (lf 954865387664212020) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1744981) (lf 91268592222216) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 972874282441244714) (lf 3260675) (lf 3260675)) (lf 131956697071716)) (node (node (lf 169328347742228) (lf 1026940574022533174) (lf 169328347742228) (lf 169328347742228)) (node (lf 14899962066) (lf 738665108095582216) (lf 14899962066) (lf 14899962066)) (lf 3440961) (lf 1144019868669444120))) (node (node (node (lf 46732801122323) (lf 8412616103305648078876) (lf 46732801122323) (lf 46732801122323)) (node (lf 7121298999747529801888) (lf 1080983770759037000) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130857723322594) (lf 104457765601292) (lf 130857723322594) (lf 130857723322594)) (lf 116558702215196)) (node (node (lf 103364831715476) (lf 1144019870011621420) (lf 103364831715476) (lf 103364831715476)) (node (lf 1486230763086635074) (lf 1080987070501879904) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 2089207) (lf 936849887495585812) (lf 2089207) (lf 2089207)) (lf 126456722931776)) (node (node (lf 101166211170440) (lf 8265042163909842763828) (lf 101166211170440) (lf 101166211170440)) (node (lf 14967054535) (lf 11006705700) (lf 14967054535) (lf 14967054535)) (node (lf 3211535) (lf 114361558171728) (lf 3211535) (lf 3211535)) (lf 837755302798655512)) (node (node (lf 105015642841239) (lf 128656552181836) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114587355) (lf 738665108498317320) (lf 17114587355) (lf 17114587355)) (lf 3211601) (lf 1117012564556840984))) (node (node (node (lf 30238650343447) (lf 1026940572277702684) (lf 30238650343447) (lf 30238650343447)) (node (lf 55530505150469) (lf 1053958874728136780) (lf 55530505150469) (lf 55530505150469)) (node (lf 1957999) (lf 855780690384781324) (lf 1957999) (lf 1957999)) (lf 14631141420)) (node (node (lf 35736342749209) (lf 9150539918246993887276) (lf 35736342749209) (lf 35736342749209)) (node (lf 5436465227) (lf 1053967672163467360) (lf 5436465227) (lf 5436465227)) (node (lf 2105581) (lf 87963749056538) (lf 2105581) (lf 2105581)) (lf 125358016593996)) (node (node (lf 129754989985965) (lf 1144030865664933940) (lf 129754989985965) (lf 129754989985965)) (node (lf 53332287332377) (lf 747672307484426248) (lf 53332287332377) (lf 53332287332377)) (node (lf 3391773) (lf 972891875701358672) (lf 3391773) (lf 3391773)) (lf 8264916047727113371672)) (node (node (lf 12953526453) (lf 1080987068354396256) (lf 12953526453) (lf 12953526453)) (node (lf 9445746397716005191840) (lf 855758700152176648) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3457383) (lf 1144050654995480600)))) (node (node (node (node (lf 79791760533807327459983364) (lf 8412526031313100505116) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953559213) (lf 1008926176184107072) (lf 12953559213) (lf 12953559213)) (node (lf 61029942616103) (lf 882780300735184904) (lf 61029942616103) (lf 61029942616103)) (lf 3539321)) (node (node (lf 88520954929289) (lf 9150666010240467468316) (lf 88520954929289) (lf 88520954929289)) (node (lf 57729259987013) (lf 9150666036628746534988) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657386792259289136) (lf 101165002080276) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 131953475846196)) (node (node (lf 1351717) (lf 9150666019036560490540) (lf 1351717) (lf 1351717)) (node (lf 123709085556937) (lf 1144046262183395430) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249067201) (lf 7010555471708161441828) (lf 17249067201) (lf 17249067201)) (lf 15705260039)) (node (node (lf 16174686381) (lf 139653681676340) (lf 16174686381) (lf 16174686381)) (node (lf 136903762026697) (lf 675614712641273864) (lf 136903762026697) (lf 136903762026697)) (lf 3375413) (lf 954865385785163800))) (node (node (node (lf 2214731789) (lf 1116994972639232028) (lf 2214731789) (lf 2214731789)) (node (lf 139650863194298) (lf 1117021363334217792) (lf 139650863194298) (lf 139650863194298)) (node (lf 66527500755045) (lf 747678904554258444) (lf 66527500755045) (lf 66527500755045)) (lf 126454038577176)) (node (node (lf 1270031589472165906) (lf 918836590108311596) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 57729796874249) (lf 1144039663905570900) (lf 57729796874249) (lf 57729796874249)) (node (lf 1859763) (lf 720657311219318804) (lf 1859763) (lf 1859763)) (lf 15436562534)) (node (node (lf 11879637157) (lf 1035930180957028404) (lf 11879637157) (lf 11879637157)) (node (lf 1531272257522401300) (lf 9932275724) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3350935) (lf 118754235842602) (lf 3350935) (lf 3350935)) (lf 15705358438)) (node (node (lf 9002857884217955877012) (lf 1144037462869016630) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853149) (lf 882780298318921736) (lf 14832853149) (lf 14832853149)) (lf 3162439) (lf 981896879153971224))) (node (node (node (lf 46732801187861) (lf 8412634117704157593628) (lf 46732801187861) (lf 46732801187861)) (node (lf 9445602264933327044768) (lf 8486529204579442917448) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15973834978) (lf 87963749056524) (lf 15973834978) (lf 15973834978)) (lf 125354795368476)) (node (node (lf 120958896808084) (lf 7822338316140471222316) (lf 120958896808084) (lf 120958896808084)) (node (lf 44535388921925) (lf 128658163056740) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023607) (lf 7674728321559367811092) (lf 2023607) (lf 2023607)) (lf 112163608428616)) (node (node (lf 163830319898658) (lf 8265060178308352278580) (lf 163830319898658) (lf 163830319898658)) (node (lf 14967005335) (lf 11812012080) (lf 14967005335) (lf 14967005335)) (node (lf 3326223) (lf 7674737355146901635140) (lf 3326223) (lf 3326223)) (lf 981870490874511384)) (node (node (lf 9076653869361651925142) (lf 1008922877246570580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457315920) (lf 8191093033839028895752) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277151) (lf 9150593950447406153752))) (node (node (node (lf 12282175639) (lf 1117012564825276444) (lf 12282175639) (lf 12282175639)) (node (lf 125908377247941) (lf 1026940575498928204) (lf 125908377247941) (lf 125908377247941)) (node (lf 1648378493358686254) (lf 108863999754252) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 128654403534855)) (node (node (lf 53330676293657) (lf 1035947772606201900) (lf 53330676293657) (lf 53330676293657)) (node (lf 6375989323) (lf 8855473106447699329120) (lf 6375989323) (lf 6375989323)) (node (lf 2007229) (lf 87965896540186) (lf 2007229) (lf 2007229)) (lf 136353133035596)) (node (node (lf 3288719399) (lf 128657491656756) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769417) (lf 74771756843016) (lf 66526963769417) (lf 66526963769417)) (lf 3162407) (lf 1144008873553002520)) (node (node (lf 136901614280857) (lf 139653279072356) (lf 136901614280857) (lf 136901614280857)) (node (lf 15772459235) (lf 936823494652805128) (lf 15772459235) (lf 15772459235)) (lf 3211631) (lf 7527046286976412385308))))))
set_option maxRecDepth 524288 in
private def p22973 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc5bf4e2d866a0eba715c47305e538a6200848c9c4f0cd41dc83d1075d375e2318dd69ba3123c6e8848c9c4b100c2614e238792141a6edc0ed1bb538861ea83f48b0b17241464565830e161203cc1c500f2159409b4e1f80de0f2406e4e1d86620d2270dc4b709dd38660d381ba9c2f135c28e83d50a2506e60dc8e15813601aa709c46508b938461ff84109c1f1184706c48308b5382e11f8241094b086c70044a3894a128c2834e0987da044a703c3c70a0d381607580c09c070904700c1ab042137fe113846d02f137de247848d1bcf100422e45ad87120cc42d64ddb860618326ebc3ff08b9374620084389b970f1c1a5455382ca154a2dec1b10b4216d412341058b7a04126cccdd11b9115262a48ddb02bd365626b850e9b1f119c0b94175864a12c20b8c1750a0605c26bec3210961189e23285068c4b143412040338066000c0ae462388ce05da2a9c0330aa605722c5c1630236162a285c50b04810db628c836c8c4314746be458f8a3a135c1ea850e817f033405f45838b1e160c6e441e389be079205fc04f017d076e0ed84bb03c51846028807c80f703b403d458b82fa162a306c0191b9514be00d852e817f061c05f460585fe375a301c4c51b2917f615e8d988bf713146c74021802a0082011c0150045007e00a801e826f006409b428f80360a3a146c01b05190a4e00d82928523006c148407d802e01f22fbc4c51bed175631285d48b2b18942ca45778c4a15da299c6110a6517a630885fa8b7b18846f345bb8b7a16ea2d4c5bd0b5115ae2de856a8bcf17a42f345db8bd2176a2bdc5e90af517d630685f68bdf18342f745e18c4e17d22d9c5b30bf9177e2f086048a7b180c2ef45318c4614c2005c53d001514e629c800a8a6f14dc00545338a66002a298c5310015372600c8dc89bfb06e4052806a9b5b085c6d64a97898a2a5a1d5c4c5075513d626284f48827131c20941bf899606fa1a5c4c90695104626384108833131c20c4415898e105220bc4c7082d0d462648350869b13241a6434989920d221a7c4c9069d06f626581bc8383132c0e041bb899606ea277c4c509dd13ce26284f289e313142784dfb899e13b26cbc4cb1b2d37e628e85068b2f2e5c0668b7e812f025c04040d98c1a165a04fc09f0101035e06c850501ad37de1ca8d948ae315c406580c9189515c663380cd197102fe0758571017d162e2c5815e80f303ac00c81c500f115c62b8815e9beb0cd41db4df38432083a6f8c3d90b630cd41da45918906146c28a45718b2215c212fc5e10b61095e12f84fb04ad174e2d985d29bc30c841754587801637842c3455b852a0daa09cc019027100ee2ad803a8b7f16fc2a4460f8c1e16f42dd824a9bdf15b42e04dc9830a37226f6c5c10b97188c2e54deb819618a26f4c2bf0dbd157e2af803a8aab00ec2aa86210a9200826f3c5550075372e6e581388b3715342cd4025802a00922b1c5630add15f6005803b0afa14c22c9c5e10b2517262d985c88aaf155c01d4de59046092a03cc05100f1164630185908aa7164c2f085529047185c2db478f9bc61e3c4b8805b1045378e6f1805900ba21ba6f1c7c900be1d926f0c5e10a7115162a285da8c332a641f046178c32185a2aec55d0075176631285d89b430e4c1fb458b8b1636840cc4ddf887e360a6eec1d10101376e310858a8b0718442c1454d8c2215321f8c3f1022937660d88dd59b7613922a7c6230a9d37166e2819a8b1b188c2c6457f8032376229fc04102d2066a29dc5c9007614fc2af452f8afe161c297853b0a92171c6ea45598ab200ea6eacdd50041170e30885c29bb3047409c4dd784ce0a4a2b1c6110ac5167629d859c9bab0014147407b802e01ea6e9c6030ae137466e8857e9b8718842bf456d8c4615b22dfc6210b7d1616060803b0ada15f631185568a6b094c11f41058afa0412081c049020600ec6e1857c80f7014401d85590a6a158c03d45658aca180c2c24dd18c4215226e7c0491b8d373629d85869b97161c01d853b0ab9372608e81369b8f06646e2c03b0b32370e31085548c170d1c03745438a86182a6e0c51b090a14422d6c4c904f20f1c1a445478a8e16b22a2c5450c3936fe07d83e09b7b01fc0f04dbb8c2a168631285a08a83185c2a085b7048d36e60c782469b6f131429084ee89db131429084ec9b6b179c2a285b9049136ce07f82488b57189c2d54db181fa09226d7c4c906620e341e48065069536b626481a900ce06f26d5c4cd0a2136a626284ec8af315e42d1c6190b45369e11085069b4b0f1c237827f05d5368e23283bd05d52a6630b86190bc92a5e28c84ee9527025c0354a8d951a2a46548843d08922a62548ca9f087e2a5a546ca931522110c5464c339b4630cc1528c269b47366461a82a91849368631085989b3f086410845af8c4216ba6cec51f1b37087c2834d9985760a8c61545c58b8a180c2b24d97842e06a40dd4d9589a213b26c9c3c305e1364625b84bd06d113d629284f48757133c27940a7814e0eaa6c7c3a309e90fbe26284f486db131426684f086cf0db425c836687d70fcc1f7850687cf0fac1f385069b1b0da41b384db05870b0c14b4d8b87da0f626c4c38309cd361e1e582270a0d36161e585069b0713946c0c40b1aff18542f6c6250bd935f61e185069af7130425c81f1027607826bcc197093d) (q (ReplayFast.packedGroup 6 0xa9c6bb457f830a15fa7adc5c305253d6617182d69eaf11b42834f539ea6309a7aac23d182537566ea81b29ea7307414f8c369ea30ae46b94f4f8c36138a7a6c5a103653d2e7a582bd057e35ca7a5cd6f058235c27a4c54509c5306e14f8c1a9e8f0ff42094d41897a12dc1b5443b8a523cba21bc43b096e10da69dc3c71ca533f61508d4c98cb34ec0b28d4098b3316467e80cd18c9316606780c918b13d1679984e885eb11cc17a453b8a760a4a7a1c61909d13d06260836e976b18542d081b096e73d045b980cd17693d0606780c916e11726092840e8b7f002c2e482928013352460640038012000c2df4ef18a1a079264ac21b1929352615382b31a9107be26981ef1de13cfe23885069e7b134478c4e2980ba0d0a2cdce6d0815066e2cd819a99d710e4714843a991f33ac044808f191d33ae659808719d53cee0fe806e992b0efc06d45e58112023c64a45a38b46179254bc4cd152d3ce61fe84389c933c74724452f82fe183209cc52f02713616037806b0ae70f241a445518802117a019c4d90a2100060b28033018200040038552806715cc6e985930aa200ca308c21b1b09154e0be8552895f03a430844ab895613dc2574f3781fe3bb671b84e883af0f542c78e170a3a0e1c7658eb71dda0fd404b81d7066213241b28349058610a42614e83842a3a0a79acf351e6e1d8402e886a9e6f016402f87c49e6b1e2c40f805b12d93cce73286149e6313346d44f2f842a141a796c4851e5713542874f298662137c2614d9b8a56366a793c4d303e613c2792c273067f0cfc2ee8f238b5206d275ec4d904723af2790c271089a102278fc4491e3e17bc2054dbb9b7606d278fc5a503693c762258f1b84e6399278cc2031de13c5e303849e9e2b140c28080dc9e270ff42084f11844e11cc0bb4f0f873a39a2786c18f09393c2e08f840a9e13133c7784e6d9cda17ca097c471025e05e2783c12903813c163658e0f0d853c0e1e683e29e03009c0ad4eff9bae1b0a6a1cd3d190a05946a14efd896e133c2668ede9b8313546e04efb8456144277cc4d109dd3bde25e836e9deb0efc1d94ef3899e13ba778c52509dd3bbe1c883ee98bf0f0c62f4eed86620f5426b83689dd704341304ed99bae119476c4ee984ea1022773c5db06753b961e582f09dc709d419d4ee1834612c276fc45d08be11842474edd804e0e5c14a82d0993f12042544c439966327c0658c4298a70ee46294edb86fa017476a4c5f88d6317a76cc2f305e20c7c1434ed780be3b560d985a91da7187c2734ed187360d22767c4491b053b3609581709d93087c0d08c9c9d8f01640d941f7840607dc3634d8984423b1a68fc4db0ab507de10081f70c5e1a2c68f806b0c9e01640d985a70b52176c30f8d890d763b2435a8ecb87820e1c7294ec986fa0cf268fc68b0c5e088470f810b0d76362430a85a10366014c02e80df07921ad223ec30108fa177c2ae4c7782ce058c63b4c6d98da059468f4c5f86460bc2629c3d3076531066298c41019603346574c4198a631040648c5e9d8f0f1408580dc99170eec76046578cae322c316805f0c6d322e02d80590d25195e314864b00ba195a61ccc891872032c6454ec5867a3b0e0d985a90bb9387e70f80d69d830ccc1da4ebf80ea072a75ec51f0a253aee1cc8eb98a32081c1f74cf7843e315a64ec46d02ed314e6298cf7019e327267dc00d0b8b0bf42e24cb58a02141462b4c63866a0f5c1db4c57833a05da622cc57188a32d40668c6298af315c67d45478396139c2a3861e9c8b391419e4eb787aa0fda75ac32f05e13ace26584c900e13ac638183750e2d3abe1e2810901b93ab62a2833c9d570edc35c44ad890612b26c0cd8109c53aa626883990a4a13c262bcca1019e315a622c0c901963112634c0cd18d13a9e35c8335076e0f5c3654ea582fa15726f6c2fd04ce0a4c6f682da9d470ef47164ea1808201245b94e9f99ae0acc6694a65889a11245324a618886111c21f8a609aff35fc2724e999d2e082474c810f044a084411e4c4785c20b7c6234e9d893a3a6e2a1861a9d3306a411e4e97822a3a1e26883911d0d3a561ab850f08520a5a749c35708653a46074805101813a3e23284589d1b0efc06f4e8b8236059c0ae4e898a3a143a743c5231b5106f60d3822503793a16115820a8b6f168c2db4e83846a3a060d5820a9cff17b420544f5840613d273ec129037539ee1e085069cf30f041a44e7786660d2273ac4610a0d39ce29085069ce311a42584e6f9b5212dc2094e6d8b5206c2735c20709e139a61dd83330695399e0d482109ccb17b42044e6386660d3a730c4df03bd397e13e8e5d86620d3272dc27d06a1396629385069caf009c05e4e558a4e0c941fd4e5386620d2a728c27f082d393e1e683b088af0ffc22b4e4d8216096a725c3bd075d39262f183de9c8f2a642734e458bb618742734e438a52068c1304e418c2a139a71fc5d9067938f607f83e49c770ccc1d74e398432141a71bc823049138d618480f507f105ae0cb816a9c6702ac06d4e31833a0962068c0fd01a1340e26b851699e7088406e4ce9877a0ed2673cce701d233ca673cce919ce03c46814ce981de03ac0798ce899e703b40758cf28b8b099c15685bf851e16fc010407d802e18142e2807c9c5f100422b40e1878a0382633ce2f179a00f46334e2f808a) (ReplayFast.packedGroup 6 0xefc5738c69164d2b9e02b83bf18d2086c02b83bf20462c1c56583751c8a1c7e02980de80af015c4bf426b86120f341ef405780ae2bb2053c29505a501860f88dbc80af029c7208ad518ee0dd414c890115021c7c76a8ed309ce017402b80610b5218543e981b10bb2047c090833b04d209ac0138415083214c41fe84690a962b9c575802308862cf2824c3fd0829411e14a8f7ca08b0f34289504388d23d1a820c469083140fe10080bca07b03fc1254e419c822bb20f1c07f03c539060538c7715aa0dd47208ff78bb20cec540826f14a936361eb8ef4814f11bc053827b07960bca053c3cb014e086c2378f6f1d69362e0cb854098ef408c5534a5d86ea0de452e498d956a0dfc52942c1858213a2053c3cb2046086c7fb8211098206ac2d8827b0796086c4c680df01ba029c6c58097812e36324c6c3cb08de0bc24accc7712b226341b9897498ef40f463b837f12a940f64ab837912d53fde237821b1fed408e1e4821b204601a406f5023a0463b061e48ec0a0770dfc3c14e479c8e0f7a811d02312fd40e62468432a06f086c06f503587163cb2811d023035e086c6d7902f206708dc10750319b5e40be08a8e1ea05b045406e502b862e35e2814c197048d409e1eb8034a04b13dc2884f6f898e11a47b7502387923b045775021828213ba52bc313061e295a534c313061e29a280fc3c900ca0e841a84ff79fee104280ec4c708de184280dc22b0a2940660d5823b0415405e02f81b2841b065c18b844f041915e62bc80d2a02b017c07e9013832e3e8a5a0c0311681143e28c850e9f730cc47dc5011832e04942de500f81fa0f82806c12511fd3ee61c58fb89f4308ac1074d5f81fa3e8215dc2bb056a0aa46af500b897e082a30cc61909cd402602981b2a00f136c2614ee18a523b822a0c54109c93b9e0d582128bbf3b9c2f845c78bbe171a526c27504e62932802c05d0679400e1b982730675400613a8e649fff016c3ca4e039c06083a7fec3250955330666085f09ff703f447645e18bc2184a6efc1251bbd36e61158db89ff3068c12c45e98bd215627fbc4bf04213fd67b484ee83c313740f04ff38732180a7f8c4d109d93fbe0928bb5976a139a7f6c5211fc13fae19a8fe989be01fc1b44fe78bba15ac04a4fe589b60a541b24fe381fa03e43c44fe189a607cc277450f899a143a7efc1251cda10327eec125036106de13a8fab036d3f6e7cd8afc9fb312cc2834fd79e4617ca7eac3751c8933062ed83429957063c7d14c51995633040658c509fa709d47e74fd1887e13927e7c05f1f9b06cc7d5cfab0b4d3f2e11d84d90a253f2607e80f90fb53e7610f8f9c8f5f1ebc42447b98f7229641c287da8f730dfc1c187b89f8f03f43b24fc583d6076a7e1c0fd062e0f927b0c5191ec13f061ba84e89f7f131429185069bcb37942734fbd827610da7ddc51f0a1d3ee626883649f6f0d047dac5db0be1296e1ba837914b53ece30a84e49f630ff474f4faf80be3eb607e80d29f57176c1a04fa98c0e126a7c8c19d1f213a7e2678432971f3a7c5c74fa580be01743b54a6780be3e922feca670bf93e9e02f887a8eb3017c02e87589f4b03f47d1c1b30b6e092a7d0c24b1047208c2724e73898a39ca7cfc3e515332a642744f9d833a05ea7cdc3751dad3e6644f805f15993e5e2238af494c70dcc1ba8a629f2b0c5c1064f938c2a138a7c8c12b02f51ebe07d87ae867f017c19f475581fe1d527b0c4cd0a253cde02f8ec39d860d0a74acd9d140931de1b9837512b11e4e1ba83770f2531b621e859a80030604000456587063cda1adc35b1d29154e0758564831701042a940f198ee31b203ec0f100f901e60c5807898670c246194c1b855a306a15bcf61056d3e3e07680c49e530ef41794ed189923ca2532c43f14c93ade28e8eb682eb149c0ba4d7d88d635f20aec18702b9181600d86049c770f047684035877638ea008c01100690bd61e582f49db30f0c76c41d789ae075a750c0471d413cc621e840a8bf7148c2fd40338a3e00ca22bc46308ad3cb628c8f30825f088c0974eef8a463bba754c51b1e5908161028ea89b5714646d54f8d8982084270ec3891c3915e62bc81b29f170c4c1ef4f898c2e1392749ce931b513e1e22584089ebb0e6c7ae4f8584062a5a7aec3331cf13a6e11b8510806708e40194e2d897e10e2680c3ff08c6104a106c49f1d3613a209cc1a9042e0832001c003027131a61eb8e2c98bb31746348d009e970f041a54c37889611142278b1098670a9c7b24a6794ce30ca2feca67186a17f461b4a679eba3d2a530c43d089611245334a5f94c6298452f41378232062c09b4f8386ea36027c0c24304823dfe10a82109eaf0f1411385271ead3df626d843284b7041c110851f04b515f602880e90af93dee21f8f799e6613927bbcf710c393dd616084e68baf176419d45458a8a175a7b9c54109d13a960ae85931d490d4e1a984c298bb033c0648c5c9ee3179c1f24f6f8a36141a7b6c24b07ca179c2dc4f4f8bde3d3a7b5c19704953d967b282b3057235c27b4c14b082500d6067803f00693d9e25e834e98370a9460d4c1f8536307a7b2cd5f057e358a74cc2511d313d8e5c282ad192d3d460448cb68a8b172c16b42c18a8a0cea15bc2b71ac20b046b142b7856e3d427b0c2a1055a0aac6b44f5f830a3a2a7aec2ab055a))) (q (ReplayFast.packedGroup 6 0x2e1a720c4d31c813efe11384671f7d2c4657a8ab706ea2c42428d0cb14621edc07d8850a197432c44580f90fc1432e07f80fd0ed5171e20e82930b8e11ea855c30705f60f7a0e6c01700320732213c43f084d0ec61dc83d30761386e03f80ba8337011c0cd8020863b0bdc18e41bb83fa04b47f381bb0a0613ec70d84129fcf12ec25f84ef09ee104a0dfc217037d386602d8342921f009c85541bd80d206f247bc4bd07691df67f38342843b08743bb83750ee516fe47b890f06ee1df210ec38306fa23b201cc21d007115560ce8f288073079c70c4037807200dc2df4255802a1552127c255049e141a864c2cd07d20ca2863c483095143162418458a1870dc4796504584564112860c13102a942fe2008136a17b049479850bb8706296a85cc2a11acd42de1e48da68c330dd430c50b5810e02145e950b38906115a858c2190415161e805813788ce116208cc1190b0e04da7c8c21f1f2134662308d18838308940e050af877e0ed26f0c3c71bc139462378e509e5308646c74e9388ca3ca273bc3bb1ced0e9e269852303ea0e9a177c4cf1d250bb6177850105d942b66908056a1570a541cb82d287f314741dc83f89cfb088c73e4eb787263ada7c4cf890c1113c628e84cd074f0e9c27850a9832e17cc2e44e379c6e139252dc0591da90fe61e983f883af0f040eb40b9804e01fc1cb80b894a3296c528837f15613d4e13f82f2856f0adc7a94fe982a217f2730c07f1fd2130473050a789764172852c21b1c16083a851c04100014286141841899f700f467d46e38dc60dfc1c186328dc718ec1c286e283cb05140f25093897e12dc0ef4fdfa1263f7a84fc469098e141a84ece2715dd426e26e8438a13312442535097835636f269bc22501b9349e6938c8502ce34f2690c21b14b93466240845898f311a42094c7389f612a2637cc6f1a6e31e40b38d2098df31bc0b1816918e531be63781651a3142566f883b299db11a464f41a1834205ea5e7c3750f3d2ebe5e78baf011e33b25e7c085010e2f3a849c3ff08d21172848c30f05cd423e19484b0a11b0a9415f8c0c9cb303fc537c30f07c929761e28e58931b29bc52e898c9b7b137c6de508b80fe076a0e0c063038129be5378ad106e62c327dfc3c51f7d422608a80d6a10f0c3c8434a49862e295c524508784de0dcc6b25085825605e2841c3ff2103119c22e507f85120b4283ec3d515dd41e61018eeea03b015c4b8907900ae0f140eb901d06e2015c1e2821b1d6e042483b5079a0d62bba7c6c4db08693d3e040836a9da73d3c7904999887e11244cc4b1d88822c724b8cf8d12e206a483c8ed312fd41ee11d8e16a0f341ac02b507780de037a7c6c0571f1a41ac5765075846e385a710c51d1c4141ae1e88ef49f1b3a1c02b4f838722180a792c05d1e490b5601383a505a90e8e267834b8a460e8c6d4433787920d2a02bc057066e3e0c7608ade9f07015c19b87bb16290cde396897109820cdc83583c91f060dc41a580650e920e0c3204f8392e241ac7c18f8d20ea3b4e76985a9036204944805075879241327c6c33715da41ac1e48f8c9f0725c40d4899f12e206a47c1506b8f7641ac83a8375159541d683587bb20ea3fbc48e507592e206a43dd899e9bc311ac13c8de093133dec4c4507383d63fe2770c46b06423b827fcc5291ff141c61b88e52a0df0e24729506b8f760cdc59350678402390a030c4df00c13b8e19a8ce88f77015c3dd8d8d1dc62b526c5c4491b153b8e6c68ee312013e0e6c6897e9dc741ac83783751dc636347f7897e9dc741bc1ba84cb1b1a3e0c57584e720ce185454085d91dc53e0e10d84491f06047c1ba81a9037e014c756cead09d141be19b906d9b1a2bb2835cd8d154d41a61e684770a2d3a960be8ea4a0cf146c2358610949709d41398a4aa0cb37c477a4337866e31da2f9c5f30bda16ec303824720a61272831c05d0365417e0928c6c96c30dcc5b0504f8716394a784c2031e110cde19b8fdfa0b22bba724c1972079293610384f2866f086c8199061066e1464262861108d6015c7248a4d1fbe2bac56f8901024a295418b844b1af23fde73f86069fbf25c42608ce89f53065c307c60f093d15ae2b585ea9c93363482f897e96c30c5c7244ae7862e112c78e8fa88b6f36cc2db81b292e3086c1084337843640cc02b83370f77363456f440b8882102a19bc33720be41843dd897120ce09c48278fdf120125c64bf8ec112e129366c68a228f77363452a4337a0be418402b821b0f760cdc5738ade866f0cdc140821b20c641941b98ae7149a3fdc5b050679b1a2a02832c21b15ce2952831c21b14462b9e1df8ae68f77015c8278adf12fe1eec52a87d3120201740928f248f770dcc1bb87ba9f1b3e341da50618a3217da82fc1fd152d41761ec836895cf3cb45738a96a0b70174761405780ae413e10d904ea0b30efc2d84057a03a015c4bf495786f6255a749c3fd1d25415e23b83cd0a1d415626a8510a0a711dc1158daaa0a308ac09c50238a4217da80ec21b1ccd015e0d780571e7a41446c6901c9f1b086c7c6501d80ae41448118c770a3240747968371152e2a9c51185f71fef2a047fb8a550bc60c3c1f280ff040e1f4a828c21b15de413e1df8211209b13041da504b840e13ba720c1f309e538ce0cb849c98ef2c1c6c68ad495cf02c4719405780ae) (q (ReplayFast.packedGroup 6 0x3a9a15ac15b02f206920fbc4cf03e6046a071c0010ea101ee26e811a802703c4753400180f201ec00980e300021d220c5c21f1c61046e09d8439097e0772000ca97000203de0fb80f1842a083a000cf61152e3cb428c81af1b82106c10381f30102062c107821b0432043c03581a50262010c07b800101e2311432440019e5a3d8402180f7030e00045e18b9f01de046a000cf2d1ec2010c07b818701d6046c5bf8c070b2e000208dcf2d0086006c08d418b8d7a1b1422585f70d65046e17e82670a7503de00d8bbb17fa2fdc5fa82fd04ce03ac0c085590b860a3c14c82a517fe0fa419740e39b821d2428c8a9703fa1a6434f844b0bee1a3a009c07b002601f654b8748806f085c733401380f20404009823703ed004e0c5841b003601f400981f3047a00dc0a08145040e020407b850d1d3e12fc108821b021e046c5dd8bf51806038c0c182b48237046c5db8be117b2038c0c482b5892a11f207bc007056a046c5db80f717bd0ad65dd8c0101ef18146f78f8e80fb3cb401b8145040e010e0218b7b1d4201341f88b8080870104021803f18120fc45e3403789aa0ada009c18b04ce0bf400d80f717762de403e80370a1a10dc601814117ae081c0a2801301022fd45d281830af900de0c580f7177601f45bc826705fa135420d801b1d520ad40a08bd7040e004c040803717490ad615a843880fb106c0e181cf03a210dc5d2850d00a201f460040f78316099c17e8f2d06e201ec26a841b01ee0ade21b8439090a0ad625f81fd03e608f46cf81a5218103de00d81cf028208f41038145010205c407b8bbd16f62f645d38013006f014401b857c81ef03dc0b2816316e903de040862b0cde19ac33d8ea512e203dc03b810f1741062e796837100f62dfc5fe82b5056e073c0a08bdd1e12081c0a280130236059c11e8171180e18ac337867b031603e44b8810f17990ade5fe8bc308362fbc21b8185023a14346ed8c30856b2dfc0218c67185e094405883f0820301ec3a4408596f22f5c0b48bf480f7135420090d280f301e403d8c0d010a14046f38748810b3e0c042808b876a1c92042c4b9097a130404284390182143404540c184261b1a045c1cf1f01021621984010e9101ee267807b152e13bc27b84f90a46379c6f883b30e4101ee2678bfb1e12081c0fe81f3010a05140a0807b180a05c45ed81630c55021620d8bfb17da10e408e857f097e16042c6808517b604c40b08d9f02ba3d52042cbfb1ebe2df203dc1f3040e02045d581fd17f605140a08c0502e22f6c0b1867b080e305c743807b022a2f2a03cc0c11bea3bf415a82b70d4e1104101820703fa07cc040813d17562fb420f8c2d00f201ec5e5811518be35d4142407b810a022c5ca860b184d01e65fd811d030a02045d58bc1184618cc03c86311aea304c08a863b0c4a2f2c614810105fe01ea353cefd0406081c0f98081027a1a9c5d58bed038a304c1208c630e350ade77e82b70d5a1b94101820703e6020409e8e2b0d4d1ab677e843d0dd6080c10381f3010204f43568e2b97562fb40e2841f182630b428585f6856b2df46118c1705c643dc15a840717b607f40a581311a6238aa15ac2b5056e1b941ca82d0856f11042228736856b2df46118c1705c643dc1768bc108d60c8417983bd07961b8415a8441056e197c101820701960fc45e550f78dee110421e86df20461bf26fac739088210f4376874d1aea37d487ace0f0e9135d61928c5f05a635d41674df58e7237d46f883d9077a322c37f82890e1e09d460b4df59bea1c927c1c3b30e493bf654b8efd09de13dc27c85230a4237dc6f883b308b61c8277ecefd09a6124409e86a9985a107c5f640c18e860304796874481831ccc5e08bfb072a1b9c22587410a423fb409e86a917da15fc2c0856d181a081c31f80811756071402880e918263a647c18bcb0e5603ec0604f679bae1d247d8873e9ca311b4739427f878e09fc7b38e50a1e708640bc4d9587ae3652878c0550365395e1cb8e569c430e3c71044fd89fa37c2877c2371d4d43b64cc89910886264a207ce6d081d43ae092859aa1d304348334a63957a298c57d4a5986f243a2527ca5914c6293a874c37f155d439e22187e695872af4566843d15854396083903e817307c405c4ab78886112455b4ac1957610fc56050e386ea21c227fc4b509fe43861088ea69c4713241138e22a1bf065c68e4e2f890e38ba86ec51f043e08e471850db846e096277dc24708ee3bea86cc1251b05435e20090d5852a121c7be50d3890e10ca868c11f1b05433e24384631c5d143e095847108250bbe28c82ef0a1d43361e3827f069138560a98155004e08226bac28907360a1200ac015002e006c5d540e381d2038c5d04d6d889222326b5c33109be01fc1b54d318a0214140bb4d199c2a394a67cc4011a3103266988cf90191351e23784189a670f241a74d31819e0322695cd47084234aa697c16705c619c2010c03d004132f60f58ca98276054a64dc3c706a131861388408884731846988d6b084635d2630cc611a5e10746994c618842107c6b64c4998c2312262acc55187d313e6278ca9019632f2630ccb70196328a62acc9b019632b2064cc610192315267cc0cd19f13e267c4849ea1971ce434281250d4119d63498675024a1c1a00fc65f0cf6059c620400f801e007a644cc890112) (ReplayFast.packedGroup 6 0x27c122824107fa135421984851d9a142c312823d006e08ac0dd8a9703aa3aec6ee85031e820842042c085038a2dd40b18b7a838b05940b38bd883771a843a68685032e2fd45bd81670b79027e0008dd7013e1d22060c02b0001027e000809f04ce14642668f2d152e3d846d581c507fa10e40ea81410a0606ec10781ad018107162668a97092a375c09e8b35166e2cec0e286aa84cf000404f81d9005f1d14003c0011bae124409e86a9000e00ba0eccdd71f621234234852103a900be210802e83ab0ff4267843920423d1a060c4c702aa04f42158352813f00ac77f8213041e12ec25f850309f613bc0a78412809f081c0a780291cde0b2c20c402b9bae1d22000c0010056013c39c809f005203043a1813d087a07640ea80130d8e00dc6f9828e83ab3a9c3a6803703aa04c42368263843205da0eac0370d420a6432281531c2a094410a8e1f0cce01ac02c81d483b3013c39c80c10e8610f43a6813d013e0204357814d0346067c0a881d91a5608f401b90cb1a4a108468a41d98d8e00dc8658cf1038a3452060c09f009e0764131814703ee0302131c04f013e0764131874d04ce37cc36342678d8e1a1401b80f1041204c413341d983b23e0412181f7006e05240a3814302e21a148658d171a3a059463541d9810200a40ec828d028e07dc877823d1b3e0692146c029010207643a684d5051a10dc21c850d1ded0a3e0988e14851b05240a181710d0a3a9c01b823704cf432c86f86da83b3135428d8ea9090a10cc21b84bd028e35f425590c906d5027e027873903b21d0c01386ed08961d34131809f0a3613542428433086e12fc0a384a90a06438204fc2411f02090c10a84c10976419c04f80af06d5098e6e0875083ef12ec71641d98882009c376404f809e14840ec8ebb040e009c27784bb099e3e0410986bd0e8a110435941d9809e408c01441d59882315462484210afe114c2d98588809f013c2668f2d152e02cc0148f1902a2053c0fe834b073e0b341658171022a01bc17680d70cae007c071815d0dfa1b3c37a86550c6a1a4424c80fb1f45007e06b8cc519ba101c00f8c4a82bb311c071c2ed01c503b6268834b1b5213e484a404f89a23c64120841f009e3c640a8814f016607f40a48171005233ac6e8834b073e0b34165811500de035c32b874505da108c0768c4701c7331c6678c4d1a5e337a027cf19048213cc6d4849509f2148c6f88366805700ac0278fed09a63f8427b8df708b60274071873e81db1bdc21e86fc81c71d3c21e873c813b04ec675404f8ea200ae02080790d8d00060158001009e01e611d8ee6809f000401586c7008314647f0400180021d14015873d087a1d447f6874e8057000403c802b008200bc2108744805f00bc2488edf097e3e0410986ca805f04f45f782fd16ee2ee45f1801b17e610743a1873f08b6117c27b846708ca12fc6d4867d0df23e040278031005e154c5f44041827a010404e8be317de2fcc17e8267083a062423f87330e7e180470785c30e82112c147409d88421d0c28c8f2d08421ccc2fb838b0dce0a1c14f844b17f23064610818505fa099c2e340418082108439987430a323cb454b85f707160e64373828701020a7c2258bf91832306c5df8ba90e82061408e82fd094203a410180430c19013e5dc804f00a22e2c5d1809d0101010609e8bb901c62e8c0408041009e2e2c04d8be6808304f45dc815d0a1a2fc4076804082bb04f45dc8be901d60102071c13d177203a4028804081870e2c143404197de099c17e8bb9018a15bc2ba85c30ba60a3416b8299053e0b741428bea8057135c003c4b71dbe1d2a000c001000e00ac25d84dd1f0100ae07180c3005601d477b80e3018600ac03a8f410872001c000804081c7001c000815d01c60eda0aec001000e05746f884fd0a0214141d684db1bce075425f8f81042208fc0f7874883ab10e426181d504823c243a4415d87720ed4071c4b9097a130421c804182763e02015c41b00f200ac02080c319162eb413382fd16de0cd41498ce90b820a242e58f591751030e020800100f20f6407784db02ba030c1c783e9050e306c37640c38e72038c061415d86620e1c1b540418002136c1af8359008203bc39240e398be1d3422586ed063e0b4a061c70f0e7201e414486ff05a209d437682a91839010664585b11c4e33a427c82891b520b44387872f0dfe1bb419490868057001c000802b008209047c08081040a13041db8724808313740e881d9086e426c6e884bd076e36dc392402b80f22ec45d682670606106c16d83031eb61732003c00100f2006c07184cf03ee11f424a853b04c6339c0208b9f16de2e945d88bad0606099c16d81870ba2173c2e985931ba6157c7c780c30056001c0ae426381de322c1318df109f214141de85f7041e0ca41448c1b0d65098e64584cf0a460e8c1dc8da9050e0ed41f484c11836084c35940ef9d0e0f62020c47d0a7603bc20d801b008230c45c18bc518020bf40c382630b82170c2c6856d0ab23a2c748803f17be031c0668bd11bfa2e6a131cc3104ce0bf4149404181de106c181857d17fa061c02082930522098c14c8c191f720a1a020cbfd16fe0c0c00d85c10b8616342ac8e8b00822f740a58c068afb106c6f6453b883637b460a44959d4e020410780a309f636a223ec4cf083f13bc27d82b7841e)))) (q (q (ReplayFast.packedGroup 6 0x77c1ae83aa807f2e5c5c38b8916da2e145cd8b9105fe00fc065801700a2154a04ec113188232bc314865101fe196a049c3a91499024603880a501b9023614a8000809f00dc0278df31b3e1234115850d09820edc34a86d30e2e16dc31c401d9d0e0072045c2391c2d013e2338de6805711cc6c3401d9c4e1c9200ac1fd152e1b2a000c001000700dc75340018002000c02780150db63a0c36340158002000c0748245009e0004001801d0e9a00540d2808b0e8610f401587388117137409d8f392181005600080030e9a013c12280150e7210f43a184dd0202027200ac0151d9901f608f8170809f0244000800300fa1b6c045874d0d4202340278093032e1a146cf82191a6213040bb83b508ce2bb2027c22b041e084c2818505098212fc22e804e81271a842de811f02e200ac865408d8db6063c0d28df3043208ac2de811f011a05e2048c00100061b1a045c00100061b1c000800300fa024c2828091011503a687a87508117084c260808a815b00c417340938002000c03e820f012343d4120407d8002000c03e408d88ce1d22043c2151d4d01f600990ef0ea1010e10080131b1208840838e431e2a037427c8261033a43bc7538057007b37dc22d40039e7a000c0218093040e0244046803d00fa086c70f403d810201ac087803d0482133479680870c5203a4156863306960e7c31d865701fa3262043c01d010e03ba01ec06b010200f432b90350c8e021e043808f19c902360218093040e02040018f3d047a0234035810f007a195c81a86ca807b02b461d8ca51942328c64c803d001a061c07282ad05fa0952046c093040e0232048c0430126081c04080031e7a00740a1807d01ae024403741438c621a34035810f0ca20164077cc891931024e54b8f3d0125000e00180c19d763cf410380939d4e024c1208213041e12ec27d84ee8127021477340038006023603e80d700de322c81a808c812340d436e408d81de3ee203ecf3d1d2d01161568f6480073cf408780030cae0114040838b1c8101161c5801d008a02445d7400380d6000c79680450cd2313c0468093187232cc0f98080808b3cb4323400380d6000c0748571055a01141ca8632808b03041568045072a1b32022c0f9187a32cc01e800d03e6171420d8421027a32b2001c06b0c96193c001807d1fc1000e31480810c9a02b40d9859f0b56000c1158213041e130428283b50cb1000e00e81430292011404481c7192632447b1818505fa000a0a4ccb7187a33ec65c41438392072c2108f50818307bc1018081191d02b66208caf191a022431440a981f20164658408589a62a5c277823f00fb13ec700402f88de00ba000c0010182010e7f084fb0a323804365402f9d6a09ec179401580563f847f684f709f642140d240078356367a000c001002a001c1fe850f1d4e010c0d2802f208604fc0a4404387fa375c07882371f0212ec0d19038805f06946e081d90ea1001e00a8001027a010c017807d000e02140a586bf04ce02a405681670cd902b65ed842117a902a65fd842117c5001e00080150086375c24880071ecd01f6000802f002a01f40d28469015203041098521097612fc7fa40a98002131c017801500fa06942348dd7215a00dc021813d048202140a580a91d7601ac08780ad0dae198431f8b7301f22e22056c267028610845fd8bdb015a2e520a1cbe317aa2e2c056c16716e61922054c001005e005403e81a508d20904042814b082612f425f82110a0a0ed404fcdd715d902160008015008604f454b874317ce1084606407d8002005402180131d4e09348778085042100be0008471002a010c6eb8f910a1e04ac0cf84bf096e05e42458d9f09f608f4288802e8087010c238850f0256054425f84b702f2367c27d84ef0d8d010e0a68151008606942348413097a12fc25b807d1b6e1b1a03ecdd7042608441208505152e013e1da8aec8087004c12690ef1d4e08447f38750802b00046eb809f00fa3a9c00a8043046e3e0425d8f190e91010e7538043006e08ac12080a90a323cb454b8ebb009e053c01485030596084425f8414815304f435786a10d0a1d0c054811f029e06c42cf85ab039210846328c7e815338540a986ed005202cc05480ad18de035c154866701d33164624404388e2098a00ac001013e01f475381bb006e04f41158dd71d9a055408f80150d5e1a843428743036207dc2cf81950b563afc0be401580023b3404f807d1d4e050c11b81bb027a375c7968ebb0102010c0be867d051a00546028c0717ea2ef45f28ba705fa061408e80e90c19005600a80011bae10140c88165032e07145dd8bfd174a114407482fd0bd10a365bc8b7f16fa2dc45bd8b7716de047417e80e90a5d05f60fb817d04cf2df42108b7683ef30142108be482fb00540e2841d08422f8c5f78bb917462fcc0b2817d05fa03a424584931b8907165fd81650d0106ee03e813d013e08ac0008037028608dc352868d0dae3b340aa866f023e06c42cf85ab039210845fd8b7d02ca30120a1c07d013e09047c08085800e12ec78c874280fb027c0008dd700fa05247668ea7028602140ec8b26810b3a9c11b86db0cde2a5c0a0808482933ce40fb84d51f01050e1fe8dd70286052420990430a06084425d8fe7207208dc36d407d80020ff404f8dd7048a090426a84390376052403e41bb8002) (q (ReplayFast.packedGroup 6 0x104414a828281c70004221873e812302440008335076a14046f38110809f0014000869501ae038c62f80f71d62062438d804f0dc2111c38e80e9208506262358c5f0002113437083211dc20bc41e5811281ef00040548de10e36113437040e380da038c07b8daf0cb103de06380e3000a035c76581131e0a04a439340e38de6001434a80d700021c0c071865900be03dc33b8031167d03de32c805f01ea3b2423681130da639141bc86e1195605d2071c0050d2a035c036800102123ac40718dff01d3047c5da40e380023ac433b8fef0e361c9c6eb87bb1e09034e18983e4804700c402f80d2800b001401180d7821603b2011c0050002008c052c71b087e1c7467c87208047042c002c0a5000a375c011869c813b08dc07440239bae035c3318dd719161c2c0008f9b1c4e0572002c0d7191601b400080050cbe02742268653004e16c41cb8295077a41fa002cc8b014a0004002802300be1c1c21f80e2800b0294002802382861a72002c0a5000a322c00087350e0e383c67c8edf097a0ed41dc8f9b02b9001607b8c411916124c03680830002113421f80e3038a33e4374802703960624180847b0c0217fc2a685cb05b20b6c16e8275000a0a240118b928397072c62841c5800210fc39f8e0f0389072e67c8149890a1d2a071c70b19f21c22052c00101c60294088c74708921cd2071cdd70e8e375c00084430e7e00042278dd71916035c03683fd01c61a7438586e900be143c08886810db206940cb8b4a8223080472b40e9841e084c282904c81c7375c331406d800601b46eb80e90d3902a6237814880db01b4054803701c502a603680e900021a7c2248698814b02442a884870149024600080910e6e110c399409181520002036c0910002044406b806d03771c846eb8cf90e3610fc38e414383960002088c09101d2044464580030c96195c0a1868d03761a2a0e5cdd719f21a6421f869a837703a4078c0f1046e1a8a0a1c06d0c5a03e45a44111822203a434a4111806e3c12027c321009d03a60888c8b0c7203a402c8001022206bc063806b02863b520aec0010e5a375c67c8729087e1caa0a1cc8b000218e41c18ecb0e2d03de2b8815d19fe033c62d40e9822203a40d780910002050c0dd80f71c3d06ee035862907063b2c32d41a7879233ca0a1c111191602440a180d70cb105f61cd8e548287014c0a14111834e03a4000811102fa10fc0e58cf90375072e31f837d0e1107160008745087e1cf20d3c111034e00020ddc70b06fa1902088c001012204420aec571194903a6048800102ba03a4088c1af00de035c32b8ed481d302440008111089e110c0ae81bb191603a476a81c500b231741c48632838b194c330827d1e26140470e41bb82ba00040888449012218f476a805300b2035c32f415d80020444224815d02fa069e6eb86411bae0df4385417d8c7a0df4383415d8002044422481af191603a4035815d0c7a0e0c765872882bb0dc483883c11cbe1b8a0a4c3c71ea503a60d7809101d2387a088c0010222322c39141439daa0002094c23701e104463218edb0e1904061e28df881d3086c35c409181d2024408080ed800203b4391410b9bae1c82080cdd701221c82076c4490e3503a6074811502223c147648f7f01e2015c11b84bf19f23b7a074c0ed021e03a407bc21b1e0903a6074820f1e0903a6076810f078a03a483b81d71c1503be1138c9c81db03b407482451d92042c098806b03463a9c7bf80f1098209440ad8029064a03bc32b839b1e9503be66b8cc319a23334026858a81db131c23480ed1d4e149c078821504a60fac25840ed88d2131c0878d211e0903a604880370d71038e00086bd08921b12054c43f08921d02052c0010e9e112439e409d8002198421f865e812341647138110811b090c009408584a203da036cc8b00da01bc1df8d36803f067c098401584fa3872000c001002a007c3a4404f84f60bb200fc0011bae383c39c874d087a1d0c00ec4870aa100563a880018002005414b83951e5a17dc29280ed09f6380c35c4015803a133c7848015003e00fc277801d002a3c24267801f022a035c01f860307163cea01fc4f909f640b200fc3991b5e36a427984f909f607fc04880de802b133c00a8399149900567848001099e007400a8c8b07160cc47968da909e6417427c8d19014a020200acf09000200540f98e41027602141ae81da802b01b404680291e120004267841b098a007400f8015092614846fd84ef06aa0d5c0fe8ea9076e195c120809d007e0ca423584a9085e10a40aa84c3035a37cc33b8131080a11442fc8dc30afe332c0b28c3e807f39c425884ab08da10bc86040158102044c197803f006e005201fc06d0052195c01f804f189a329c65d85e51bd5013e15f86cd0d1e1bac3198653093202a201fcb8717122db45c68b9901961264332401f811a00a47848001099e00740748657003e090411e8a971e5a14641ad814506ae10d4754804f0349007e00e8f0900da133c046802901d2195c04e80810226000407785211bf637040cf84ef06aa0d5c0a583b7007e410c143801f0d72380c281850505e60ca40ae8de901c503be7848001034a37cc077814b0202180c1aa83571d55040627b84fb02f103be26784ef09f216c435c40e983fa13bc27b84fb0a420ad409481a4814b133c0d381e9010a) (ReplayFast.packedGroup 6 0x18361eb83688c1736d41f2460588924362301c05d1f9918061dc909e8bff3e2c1478547879a11dc7dd407780ee03cc2a345fd9cea015a02dc37d00b615d22fcc4c9078237e20b7c03102dd17a61dd8e628bcb047c68045e184363a022e9c4711c4505ee113847302f5174628e90548b9f08ac2c845cd86123e22285c449076d12d621e840882fb0f040be413788ce367c10784b5097e06ac283850b026d172e0d181f681ef03dc61a90b91ae107e60fc8dad1d4d03de61980f71855171e829824685df121c177436b89ae0a5c1b545c584760a2206ac29f01a9170e6b48d73053635da2e0c46d02e916fe1cd83c106a1036e08483c501b5028605083688b672c2c59489a31f362b3a2d8c2231e0d09ae6d1826b1c95167e2648e068b2f0cd41b4458b83ee35622c4c2630ece017c3c8458196422ca421e8b1a8aff2b441bb8b0c82cf147c11b81668afb146c863457584ea3304774457186120fe22b7c44118c1084e1d082128ac716841f0455f8ac6157c4ab896a8ac71e0c3c483730f09157e1c0837712a9156e029821c8aa70a5c21945518626127a2a6c027072e386a2a2c5130bce0f3480743e18bc616d407f83e11b6514f6445837510e514ee2268f4920050f8682283e08a5f113c7cf44a1926e02e42504525825613ce0cf8170831308fc7304111822206242798872821f0a5c6a040a187ee0284087450f928a210402f89e68a1b0864753425584aa1f0c02f878689fb0cc473c410f821e0fda279c05912ed13c665f90b519dd13be44e8b071f362b2a269ca8b10ca3e6c53d44bb930e207c07e894e8943128441c805d0ead128602f80590f3d125634e883d08ff017c4f142c9885628b444280f90fb90b0e16482c31a8111f6448899315763b5c58b447b957e3f6c44a445d89063652149c29316c5114e18b831114f90ad626d82b488a343bc00940f7854a03da052c4c9014910de002903081d703ac85142898a360a22010c1eb21b90036006802088670e346b5443188c243120d0c46d034110be2318e108343087c0d0442d827a0562004c0091aa110ae21580fb01fe2132215cfc70f6510a613a83751e89109e033821c88470e0c54c8dbe884317b4790441f8742396a0c9c19308f2127220ec0fd1ed90d7e1c5835e882311b47114407879238721fdc4cf1e8e050479c43f5844e39421f4c5211fe50f3e10384f0876f3a7427243ad82763f121b2c29509b60cc41b243ab821a36821d1c4731c710e7e2638f3e812f025c73c43679f6a1022146c4c90519030e0619098812f0fd404b83f686c33f5c798435f86620a141a4435388ca18421a5c3d71fd50c7628f821521b50c0e1eb8ea28603049473f42ff9c2612f467442fd83ea0e641f742cb85960a02173c05900ba211216ec33319d109ee13d8d468287050c16e805b00be1e3216ec7c700b225ba16dc52b1e5d0b66241803285af08f428942d3813602020a3c1471f890b461dd8aee856b0e5c2ad42a98906135c28d85108527292452b8a8283ef07dc61b8293089a111c5874293986e2c5c2028c37163907060fd81c08523119c879428f8626126a146c5271cf50a26241851081b7089c06d4279852a3ef2133c3c107f5098e131805b00ba2092131c87100b225ca12ac25510ce01644b4425580b6017440d416582ca31ec638816318e9094e29582211c99093619890cc843b0e34729421384f2326a0ffc47708ad05ce23390bf02e611dc78641fd88ca11cc02b416988e204ac7a34167844209720b2c1651a72059c691416582d2059468d41f794be29945308a6c837f06a40df403b807614f41e741ef885a10c426141e985f606342ac41df89420cba0a3c14704ad076e25785631d21076651483751431072e56a8375154d07167e885e1084d03260648c42837708742df418982221f320aec15d0312200402e87f88313016402d88a882bb1dcc3a9805f0ed9055e331870b00be1a720a8c2df0a8a0b7c18e401f803e05e20a1c76310da017441041119f4a3ffc41340ef833e03b608f8f2881d31484268838b1b51030e0618e0f0ddd038e02c8fa28187118429084b101d203b4061852101d2038c0778c1b01ee359c1508c3481ef0a9c60f40ef8a42118425880e901c605440778d570536353a077c29f054a3532076cfe907dd03a61ab83611b51038e00080e30bfa30ac7b280c39bae030a071c00108c2148425881511aa5035e7f9802881ab0ac46b740a58662401a048d043027a0552002c069000901b609d8158800b08941e480de8003000c002806d00e24164002806d00e2000406b810b009f04c400f80ee8003013c002806d00e23c5404881bb0001024600080ed0e463d1c221871c80db0004645809100da029204ec13b02ad01b6645810a809f0014027806d00e2024664580d680db01b4002805301220002027c00500da014c000804f0123042406a80650b623ac47228702809f001402980711d66322c07b8695009e3b2423681130a4e0f0471c8f04809f196437980f50cee00c42bc4005800a03d40278ee30122389c07190590226318c074809d0286267a04ec335076e0f34631800102ba04441ba809c82230f842f1809d0aee1c040118688813b322c782809d0e2503a6782809d0cd1038e7648113044e3a32048c0911bae1d1c77180911bae322c2d88c630a02123407183fd1efa))) (q (ReplayFast.packedGroup 6 0xbe401d41a993a2055e52e812f80c602ac4aa815700021a746ea80530dd502ae1a6812f0002139430a834d12aa06a454789d7153a2a0473f811f037e02ac6cb41a98002139430a834d12aa16c42f681a9084f278c77489fa815702ac04d833509ae18321a6c063069a055e00084e50c2a168434e815703650d361a6800109ca18542d086a50d390d363e1847100c61a74213800109ca187c2dd861b0a8618542d0834d0e96216426b86a7202e2ac45538db107ae08ac681851308ee146c1478ac68d4f221443783750d4d2166430901714ed0d363e18471084e000427286150b421a740d980531bb2047c031861d0bce25541a68c8b0c7e2b54540887b01fa0dfc537434d874209f420b84bd06991f0e031842712aa1c2e00084e50c2a168434e81b300a6187c2dd861b0a861c2c3a584d70f86405c5588aa71b620f5c1158d030a2611dc28d8ac7051e29da3e1c859110a0dd4437470b8002139430a85ed071a18f472e826908122b7a213c4271c4e288a213c427025e28b4031884d0d3a3e6c3858a1a884f284c4aa8a35084e29843e18a1b14d709d4532c0011ef12986031884d12aa1a7439ac0011baa014c02f8a231e1e286a213ca13146a25540008a2d0852286c38584270776288a385c95500021a746ea80530c7a288a06dc0531499018e4aa800109ca18542d0806301b6089c1e580de8df70dd41f240db92aa000427286150b42018c06d8c770df611c44aa8daf0e6a0dd409786a78002139430a85d90d4d1bee37d89551b5e000427286150bda1c2c57b8ee915611cd65538d8d15951c2e4aa80010e1610a439a470b9b5e1c2a353c69d1bb20cec08f82690831127e27286150bb2376419d811f04d24102031c05300c61a9a081c313051e034c7c5849f2156060c073810294bf149c52f401f88da007a52fc4d707aa00dc16b401f803e05da324c31f05d904b6096864894bb06a44aa4a579c9e403a526c2690bd1130e1d884c28b63019c0fd85b0949339a43e847858f0a0dd43c44a2980a6375250cc3cb0ddd1eae07d88d28eb329d41898aae85cf1d6417387aa92df25ac328895e92ab000c4aa49579fba27ea4aac4e104121f7242cc859111d162618b88e284c7162413187ca91ef09bc19d4225899608923aacfe30ea9104628d8410903b11dc1e9901a8f5f20747e487af1451225e1fe810e86a70f2c1a94345868a01ba133c52b04cd193e10c864e85ef140447b415185ee054208cc0190231051e0f58146903b21243b080ff11051d563aa881c9117258c7b588a690cf353c6a9829b1aad104e237841290b30004430865110dd214e0d48a04908b00047568aa6876313041d8484186f20e143e6482599162bba410c37f070a1f823fcc61f0b76186c2a181971df638ca3eec00116cd1f1e08b82c916a9059e07a81668f87019c76547bb963210fc58f470d87921c321b2c38906c90b5613482d48f671ecc2218d6c8f67225c21f88908f3f2bbc1dd80148f0f043481f4783843e067433e476da04e2baa3b3c0fb07c91d8e245858e8e8f1d1c34e46e78dce2b1a3abc3891cb9066e13e904082ff05fc0cd474f930e0dd44b6474b9596267c80b889c8e8f2ae457b8f9b111d1d063bc838312111cfe55f837d0fd51cde58083830fdd1cbe57e83830fd51cb65658375160d1cae562837516011c760138201034610b238bcdaf09b51c36034906e89b7136c14a838906623d3a383c05714091c061d08e768df30804780409787a2025a379c19f211d1bbe7b78fde8b3f11cc2cf4045808a306c60b82b118491bb68468c0f055a3542375c38d1a751ba67878ade8c43131c23786208dcf1a7476a805f11311b9610a90e88dc706ac4f646e1878a14ac6d346af882a106425e86ae844b089452e46dd88d2428236dc0fd14dd1b5e2268f968da740644f646cf833e3ca2366c3b90a0d08d610a823520e5099e1ce810d04cd1b2e26989668d8b140c63946bf870e13f614284fc8b83067c2e041e78302066a0dec1e70379096e0f6825a8d7b08ec2f04065804e01941d090e48d67065c6f245878432161a357c5010691155608f85548d5b09a40298d328d5301dc6e7467d840219f2353c1b30d39029620080a48d4b4024765469b870e13f204bc3c106623b2c1c3809684af043412b468f87a2165a345c3cb01b91a160338f0e8d03017c6ea467d8a563baa337c4c9216d17f620884c90792086c2fe456584561592335c2010315199e0c78f288a2f01ac73442e380520552170c4d5090e145a16fc2e30cce0b8416f8c7c8ccf352c1728c8085c7320c6aa82e31a9919961e980348cc7047c324466186e23ae22b8c0fd1ed506a60d481fb1cf90e8e7b58d7901ea15c21a9c3a306a6407232dc27510a510c632084308c0f09d473285e30c0e3e2c82b828e8cb30f5c75e43ad86fa19421b1c69d10b23b5c535411b89aa08e475e81eb02360d8c1d641c1823e070232ac50d08e605e2329c19f0af919468008f928c7f18fc3774137843204da312c4bf0356189422c464fa0164202326c05f1d5919260fd8d968c8f35fc774464380622d1a22ec51b08b919061dc83d3097a0eba31fcc630dc118f61c68e688c77121c85f463587a63a22313c3bd0c4d18ce71981251fed15f6230857c8c63121c79542578402095a12dc23904b518ae02e83770ac606ca308c4670a0d) (q (ReplayFast.packedGroup 6 0xc000869d1baa054c5b34415a0ea3a9a0a9c2011bc502b637680ad2086068c0cd813d05c608040a94293945239a2056cd01104a02b41b886af1a02075c8138ad506fe2952056cd0105262c9442082931a022a74001800109d2227430a8aef0baa16844cf891d160e06cc1898053149a02b2149c2931a021db2149c2931a02409c5404293a04e00042748d0110f618742f3861b0a8618542d088411a021bb40018001052609f420c84150a02140c25e84bf096e0d3c10885ff00a606cc49d4293864e1a7456a8a5b052608043e9484183ae1bb42958d01012e2bba3f9c7f30c7d20f6440898515b642ec3ec47718ee2016445347bf92ba296c3df47f386fe2b6a3dec84114a60df43de47df8a561b323e1ce2715c90b3e02282cf0c7d1eee1c68e5c8f6b0e0c5e747a386fa1e8a3b4c0fd062e0dfc1f2464981f61922284c3bd19d20ecc25e85091d1d173e80780fd079a173c124474b89ca18544f585ed13ba3ba44ea46af84fa1aba3a4c1130a991cd625e8285069d1c2e28d8e748ddb340401b4185830e061469646eb864a3882374c26f04e6217a201c4031da11b9e63186df80f21ae236ccc6313d91b064ed861913cd196e07f865a8d570c246d1445987720eca11ec401090e135422c823d20491a9e1348f788d4b383c01b468f8c82384a342c4830b1d198e243858e8cb703e4402464986263dda300c4810c0115d62ba864901fe22222a3c4e70c2a17b42a3863e853b0a7431f46498f6a15d4427464384d212d230cc2751f6e3ba2306c7c10f9a10a43f046018802411a2e1c4651bcd151e5428f2115c9122613889d4842f151c3b440898112085c5ce445590aa196c42b40f781ee116a15dc0370e9103de244845501ed0a9601b87248547293c52c8a62853b111c2268b1281ab035415d829d1ace0a8c6b140d58b8603546b282a51ac10a76157829d1ae116c624f89f28b032b04566457f889210a21fcc3f90b0115d607d80f9145d15ae21e87f28a8f1f7c07e87b489e300dc59344cb806e282224fc3bd2129109e567837516150fe61fc87ba883f1cc420f838306ea18da20fc57f0fed0fe6221844916250f4e6ab82af1a9d0e8e16f86de86c72abc1378a86869b09c41398a72854f119475a429b81020dba047c35700690226278808f0112325a111c4610961085e85a8bb28383070431f41fb8782366a07bc48f08b5011602280f6837f06fc0fd82bf0562302a0fdcc110566353a0e0c6ed03f5002600481c119fa303a0fdcc111aae0a9c6a941c19a920a6c60541bf9aae303c15c8d4c835315ac04a416395ce151c5b04157887a15d209cc4df072601fc347412f877e0e7a096c2691e6500de01b86aa820b0de476b40ab81ca0412031c227143100de09c800109ca187c2dd812f015600dc031895502ae058c0968a05164a065c8288246825b000427281630c3e16ec30d85430a3a04b450089ed1ed635e41dc83d31c69058e09688c682af02ac293812f006e055c5028aef042e18020abc0ab14be04ba09cc12f006e255409689d0825f1a7400081391bb2055c272861f0b76186c2a186150b42047c6ea812f015600dc0b1874b035206fc02f8aa707462b1a0dfc00110f60e8c44c41a9837e017c0d48aa6837f21ec0d4c64118f1058e34e80011baa014c76580aa82af1a7400080631baa014c09780ab1016017c0ab4139825e1a7405589550e6a2132097c0ab12aa0424031869d006e00040978dd909ca047c30d85430272231c4f68a050c820fe463c83091af2280209cc95501561a740008dd500a60f140848c951d6e2bba097c0ab078a25540848eb7148102ae36180ab006e04b44aa40ab8d86255403180370d3a00042728dd500a618542ea85a10362047c02b80ab025e04e43a581630352405c1818aa68353018c01b84e10d3a000427286150b4206c408f89551baa014c2ea80ab025e058c30d85430bb22214437837504f60cec1b18269208240ac37341638002139430a85a10d3a186c2a188590c861a74000888510de0dd424f86e7062635e209cc00109ca18542d0869d12aa018c01b8dd500a606c408f8057025e09fc09c887b0c862a0209cc69d00023754029863d12a904be485880b12023e6c31e88f281572354516884d1f36286c13f8a130062288c1dd85e9083e09a48488a0a806f02ac097803713f504be4aa80ab027206fc00084e50c2a17b479989ed04d21a1409789e304e6192431f413981561b6400084e50c3e16ec03189550352058c4478af701fa0924115813913f5058e0df800109ca187c2dd86151cfe231c41e89f501fa092c0fd816316b906fe00084e50c2a00043318e7e8353018c02b89fb12aa02ac00084e50c2a070473f412f884e275a055c00109ca18542d0806312aa1a746ea8053025e02ac0d4888f202e1ba455c41a98002375402984e50c2a168486c880b202e055e76588f2815702ac0008dd500a6042464a8adf00024364480412f92aa018c34e80ab0002375402984e50c2a1684097805702ae223c80b86eb1571055e00090d91216202c7cd86eb11e504be031869d0db2255405580570e1502ae00084e50c2a16844ab88c680c72554055812f00c611cc11184cb078637e44294063825e018c4aa81a902ae16c441e89f50002139430f85bb0c3a179c07e824b1c6e08bc11689e30d820dd41f28619009a) (ReplayFast.packedGroup 6 0x25e00180ad132e004c00184e1016e08040d18f0112b2000c04b84e282fb1b7449b40b7800202dc00181111ba902de0008003015a05f44cb40979e6625dc13a89668027004c04b8251021a07ac01c8265016e099c038425184a2004c01c82c307360f0442742c384a202b435f42518026022c00981eb0072090e03981111699025e00980390346090c04b90e90a0605d41a581eb00e202da04bc0130072210404b4243834632f204bc01300023b240f5803910a5004e000852b00263b2c02981d7012e3754001898480b71394799896704d209c44c2805b1ced021e0eb89a2802702b40098087082a2c52043c0ad010e090c3c1841504b9004e0568013010e09443c1824304ba2afc340889484bb436412bcdd511f2017c4074251a1de1b0a121c003048610544cb4243882a25dc3238966810f021c00182c2810f000c056808703f73cd46ea896d0f160df475640878026198c0fd8003010e04440ce8f290d8107ee00180130cc605f63ca8977075a259a043d0d905c5004e00987830006021c0fd8c8b0d3a139430a85a10fa63b1c43d408780261e0c00182c300261e0c0ce8003015a119c794808718a61d2a043c21f00e61d2c3ef81111655016e1cd863e80272d9c00981d700260f54056845920ea1d2a009c013091e163c043820100b60f04001806b20dd016e10080ad000614ac0be805b06e2090c04283f680b71f0c17183d100b60b12121c3b90f860b8c0d0d0d9130905f6039838f02222d3a043c58f040202b400187070e59004e0008ec9010e068c12e848500261b9412182568027021c12e8485034606840ba8501002605f41b88e5504a2350c344417d84ba021c24281a10026000c1f6839b02fa09446ac43ed80e604441c78ce2834302b400181a084bb068c00180ad1ffa097436290e903431afc29d408783421054043425d8a561b1425590ef0a2a0fb412e453b815a01cc08887c30502332467082e3024a0a0c4b3426583e2153212ac0031c29088e001813082a309940a8419b86ea14ea0b2c0c704a9021e0568547010e059438e87f302ca1c743de41658006066c0b2872e8337203c459891121761dfa0b2c19b1f65021e0d18165010e19f20b2c547034614a40568707064a088c0b2891c8a8f02b43b186ed0e3a151a376c4e30c2a168400187490dd91d8e00180ad0f8e080438e879f09c618542f687628f8f000c056879f09c618542d080030e931d240cdc19b168d1d263bf880f1d8e22ca396c74909c618542b7c5ed0ade0c04396456f92ce26742b7863e8f7b1384645898c8ec71d8c396479f8a5227fc0b4821509920eec73a8b148ec7138c30a800303363212396c9190e5a23723a4c4e30c2a1684376472d8ade23a2383c37109fa1ef20b4c169157d066e180819a8ddb1fac44a8ec7132d1bae2338cf68dbb24d4214895f04ea3cca2eac5d512c5196632c8af88d9b1d2c59886cc8c9b0de432646d3915a229c21488a88d87121c2e846678cce154232cc8911f362aea2fec27512ed07ee26481fa8b0f08ac23b85868bab262c214897283f7119c0fd4439a1b223a21d5d0d906990e8e13a893686c714a42fe434d922223a421488f885c71dfc47483ad11f10b1686c8976850709c431f41a58a5239d20cdc8270062259a02dc8810fb22b9402d8a8482d32254326899681670d341b14045808a02cc43341558a560eaa056c12f02d202b4097865902aa1754821813b03360694171400980120e8a0aac0ad025e137482183fd0cb20a0c824813b08720b140d28154850704bc141904884df0de413782c0833707c482181a5195104be0cd812f08e20b4611381788397015c361412f825e375c0e58825033504be0978d8d033504be27081cb0cb2066c7ef8d010a5a1c1c113812f15dd072e0e58d010ec60b440cd83c50dd6072a168c1cb03ae072c68086dd0ec5072e0cd906b1a022bba0cdc1cb05a2409c6eb8a81039602b416890271bae066c00a85050da5066e168819b039619640568dd703ae154c31f8117064e0b245a983110dd9066e05681cb05a2375c0eb86590002066c2a987c685a31cb46eb81cb015a1e7c1b880030aa60b44427472d83961cb46eb879e8e5b375c54e8749015a19646eb80010396154c274861d0bce18fc428872c8e93072c1e08015039602b4001834a8e5b29bc583434b8aa621020e5c1cb1a02000c00082c38d3a378c6ea41cb90ae1cb46808659000602b41cb834b05861d8c0e58844858701fc1cb84d908d231e4820851b097e364416183d51ce2129c3a481451de1215e3968d01000602b442f876314a2211642b884509f231a242fc0031a021cb4056851b00fe215c1b8889718f1215e42283d70d3a3f2c24a8ed4908b21144bf8fa7154d1cb668080030002215c396485983e2356242bcd0121391cb6396899f1596193444e4855820e098204ec0270139214e0398d2702ba3362133c32b04cd213e0358e52908301ac7654659815a340474189ed015a3404741865914091db671389ec816f04341c9807f016d19be6d7903b0f11106628f866e815b02b46808419006d1bb65348b02815b1db43768d01015a209602b89ec8edb02b468086ed00ae363450246ed815a34046c480368d5f000c4a2464986ea2a2a2eac27d209110ee1dd843a815b1bb4056841988e23e720a9c64909d102b60568d010dda))))) (q (q (q (ReplayFast.packedGroup 6 0x18fc224802d018a138406881191fa616cc2c0863b11e904663d988a10c762032068cfef07ee438a062c449110e0fdc486829113ed00b622480371332100486a89a280370f3411582e08017004c02d8087000600dc7bc8d8304d209dc13a827104da18fc00584e50c36184c2a185ab039a006c86c8dd50246014c08c8145005a054c2f48803052220ea016c4e50c3e16ec30e85e70c36150c30a85a10aee43c46af80fd1b6214e429b8533045e08b42ce8dd3018a0344016853f05ca1564147830707c5054e40088390cce21c20a2d0d909ca18542d082d9028a17a414888fa828b2acc43488ed21e23ca4299818f0a163e242a08315045e07a208cc119028a17a44e5829111a1051650e89c90cce233a08cc9cd0522234a00dc01309c2139430f85bb006e006c08c8293028a054c07e824b031e3ca40b9870113023dac45541738baa3dac369415390361c0440c414592d61c044bc4119822e08243aa8b50803725444a5894d1292205473b870106e2054c3c0400b810e004c02d8f7904e218fc6c1826d04ea09dc1348003006e05140e48dd500a605cc005801b00b2435c4d887bb0f31006e86b88308017014c09190d9002600dc7e8861b0c3e17d42dd81e7048e01546d88119038a109400d83050b0a002a123c82b0bd220b20f3c8b705220b620b9c17313650726001892f1256204449380fd05860dc473b8928828b249441489a91baa016402987bb0f2d021e000801300b6021c0018037028a4364272861f0b760724192857d031e067c12588e301fa1ffa0e4c013006e233436789c682ff18741bf8f70828b00dc4a3895f102e03f471b822b0552259a043c00100b6021c001801309c23de46ea826900a605145b387bb041105ce029883300b21eec3cd41459ef209c413a827721b2124c001803709c20a0c0b984e516ce184c30f82090b5616ec0138b3d048e05fc09981450392079c5af417f80062d9c1048027167a124c5ad825502fe067c1258ffb1001091e4e486cf119d05ce45a86531365021e0018013006e13847bc826904ea09c431f808716ce08243808e0f1309021e01b846104a225ac4a488190906146c07e8e37094e2d541158e090b21016e146805b010e05cc2248013006e198c5504173810e000c0b982e3048d0c96009803713b60a4421c42e3878237540298f7904d20b8a123c003010e091a0b9c39b010f016c00181730892004c01b8325010e075c2428291140d021e2248086864b112401b832506722b3c24384d50c6a2aa219ccfd30cc62282192c0370cc6268a0b9cf7904d21a6c7bc805b000609a413a8283002600dc272861b0a860c9435a863b043205cc567405b815a138402d8a8d00060ce41e08f7904d20ec46ea805305c70d442f48371073a0b8a1d8c9670cca257219cc0ad09c2016c5468003048f004c01b84e51ef209a4123863f073643646ea833914f6274c53883250762367a19ccedb00be0ce4432875b106e216c3ff851d074a0ee42338b2f1c710e6e0018690848f09cc378405b8002000c123853b0c7e016c6ea805307361a9c2df439b9ef209d4384405b8a7618fc009803709ca3de4134827500b60a4449f42478006004c01b84e51ef6187c134827504e218fc2dd83250736375402985bf0da21ad4794818f048e08ac327439b84d2000c218839b052239dc49c443180061a4a192cd83002602b402d8dd500a616fc33a405b8c36150c192843100b60e6c71d851d1cee12e44c0853d8ff222aa218c97712e622a44b4851d1b162074719432592963d744a4428d8002004c01b828d0d9e0c940098037000610c43428438890343644704431806e259c218895c864b004c01b8527064a10042408f8d0a7a05145b34325802600dc36780030a8e0c947bc8b4705ca2da22a3c013006e1a142b78fb2851b004c01b828d0d0a276a146c28d0b8214ec31f453d88c2327a29dc2711ef10a36009803708c2000c114828d0026000c1148527015a1b3228ac37f1da5004e2288012812f025c4c344d3843e40ca255c0030d2d0b664f485e913bd0a4e0be8701127108d60928e6d0b9102de11a82d91281025e3ed8ec71105004e056873d0002000c0098967016e10e2009c0b708b2004c1b8809709560fdc14989068957203c0928b56890b22841fb892088b3000c35143f7824a2d021f6d0d91221099e0c18dce802700041f6801313b60a4454e401387da004c133809707ee138c30a8f33084209a431f870113e610ee1488aee87ef000c2748ed51e66014c13485e910790fb61338d81024a203c52d877f071f08045b3434da1b21ffa171c7bf10b5099e04b80030026263c4b3882704ce268c16180fb0f2a261427186151e66108413487010c7d0b0e54c80d284cf000c264899f130a2514230843a812f004c056809708f6056a12ec19d1b1d056e0018996816f06740b840978026025c05b820104ce0974224844d0c7e009c0ad819d084e11247f7892084bb004c161825d04ce14f4171834b8c9229ea171c19d05c6017c30c425d84ba099a161c26700260b0c0ce82c309a61944171cacb1e52279a161cd81024a0d32133c0970006099c22489a284cf000c0098251931e05a64bb842912cd025e00980ad09c202dc10081a31e02025c1518001000605a204bc013016e08040d18f0109c226340098001012e36040928ec90699) (q (ReplayFast.packedGroup 6 0x376408f82910246095a02ac11f00a9051602d89451baa051428740ef81e200dc70781e3039226140fd80f1006e03bc6ec41fb93e607260e4849f00b5079e28d86311b82189405241e381e200dc707805b03c6079c09188b283cf0b740d041e381e200dc02d81e70642078c3538da283cf0724272861503ce244447c880f1f3622ca0f3c2c51e3618fa0f1c4e50c2a16840d088f9101e405c45941cd8b5a18fa078c0010006016c0e6847301e213241e38d9d03c61a7444e81e705b62c1c6ea90bb00a608743f841e789923a520f1c1cd03c615546c141e3839a03c4264805b08e60f1c6ce814585ba27ca078c1cd01e2078c0f3814509de08dc28f8dd50cd6378a0f3c1cd01e2078c24a8dd4828b05146ea41e383c6134c0f381e300b607ec41d89dd1f3627a20fdc51f043e07a61de862709660ed20f3c05b03c61a3c1e184731b363754596883b040205920f1c1e30aaa37620f1c05b0b623b6402d41cd83c607340f390d91baa014c7bc8a4d1201079e09190d900b6147c2648465078e3cbc0f341cd80b6078c1e384c90d3a11940f4851f1e5e07320f4c05b1ef209a4749898483c703c486c82570252078c07841e78606230a0f1d0d91baa1fec02f88c081e31a7407881cd80b63de41348e931271072662f805a838b436445d417da1b2230a0b9c125118505760ce86f8828b1e0c6f14119823e036e0008d8280b70004016d0d1001702b400580130ded003e28d800e8027000c00580ad002600b4000805b1baa014c06d805915be18f43f240db801602b4447405b8d3a00b6009805b01b604640164133a08e18fa08cc291001602b464589ea805b00b400580ad023204cc0ae81450cf50576099800b015a03f43944145806215e402980590002208c1248f6b04560aa43f3863d15c104ce056800b0cbd046644a891500622bf407e90bb0fd60e342bc80531cd22b9206dc00b015a1a6202dc013001602b40eb87c28027016c009800b015a1d1a02dc013001602b47138ade8027000402d8119015a004c005802d01b604cc6ea865900be1d647c4818f032e278479488ee8267261c25d874f0586264a02dc119015a002c02d888310d60dd42738615112a175c43b86e908aa0cd422e83d7072e3f943d98b6a823302b40058001023204cc62984e50c2a16844bd9017154904ce55f8681132d046644a8c5310ed036e06d8681155e03f471b822b05522afa06dc9870e9e13a430e861f132e179c2dd85ce80b70004056800b03f500b6056801300161b52007c4610959002e001805b001e00b400580011ef2375413480530bd22a02005c00b0002003c01690d901b606ac02d8291028a3754091877104760462016c0db0026003c016800b0002251c40b895f01fa259c26c823b10461a74148828911150466052843303c6239414581330389036e007805b000224d44ea8f7901b63752016c05b001e002c08c8a9d09b200b4540411980b6003c000815d052204620aec00f00b6002c0ae84d9005a27520aec00f13b504661d881d70871016e001800f0232016c34e886114ee3e6c544405b8232003c005800100261b2c26c805b035608ec8588289028a05cc4a3895b12be229c4b1837501fa1aca02dc119001e000441b805b12b6257c0be8fc082330464007800b00021a740ae81c91baa017c83d8a7a839341ec432415d801e046434e800110c211fc6ea4119801e002c0008119052205140ae8173a1b2375402f88de82bb41ec4b34145869a205a093c4d90b8904660008837126a016e6ea805f13a501568588db91e51003e0018055001600047bc82710c7e09a402d800f047606ac70e85050415021e1898f8880b7016c005800121b2003c02a823b03563de414190b1000204646ea405b801e002c02a800100263de413a89490d3a206411d84d900020a244b9805b010e41ec4b5405b831e065c79488a880ab003c000801300aa016c0008dd51ef2014c13485e90876048e7bc82691baa014c2f490d9120d016e41389531ef209a4138863f130a13941dd83331cee187471d83710bce295c4c740558016000402d80011baa3de4029815c805b132419986410985003e0168145001600047bc827504e209b431f817300023de41348dd500a616fc2f48d830246049c0e4805900aa1e844f486b71abe07c401385311672152c023800e8393375402985e9107505ce31f800b0002375402984a082bb0a0c0a9c0b9022105160168001028a00044098f7904d209c431f84e5127218741dd83331cee179c71d837114ae24ea0a2c3a31ef1046602980b902b9034600080c5a1b2232a043c0fd0626183a02dc5fd1ef100b6009800b126620d40008f791baa09c40298059138a02e43ce400b802600dc2708087001600b4224844d152218fc20090d5154100b6005805b010e000c016801321b200dc0628dd500a63de413480d102323e6c6af818f028a17a42408f2913a9051646f8f2913a5046643188370ffe3ca40c7850b0b0e1502068c05310ba29f402f85e914e50316009884314223e6c7bc8dd5141a09a402985e9141d00b60098037128e257c4b1881701fa139449a861f0b76092c7b5818f1e52229a005c01300b6021c00180370016112421f844d0c7e00b406280d102320a4464589ee8233245c86b892081a31124056816107ee121486b87b2818b004c01b80ad089a) (ReplayFast.packedGroup 6 0x99e00c805680c71434031402f844e00bc345406388e24212017c02f044e11c426383eb08e23b92017c063079600ba121c0b1022d04de1df81368377282402489fe834336ec2724183830617741a04183823e3c8a0a3cf6b115d03260c18994813b0e0c1614077870a073403b4047813a051c0018e831b12375c03580c9037604c40238fed034106ee10f8622808f3a0c0a38d891bae000c04e806b0192000411c81eb026200f42808465001606ec22f82f7008e17ec86582670e71011e22f806b1bae00a4142832b0e6a195c02341bb997a123a064c23903d614d40648668813b051c11c81eb00063a0c1d38783021a36246eb81310376068c04e845b08ca002c3a8409d9bae123c6fb809d08ca0a14195800b05be1bfa0ddcdd7026236240dd845b1bee068662f800b0d8d051e0a381eb04a6022c0d080030485051e0f5807f021a0e4c0a380ba84f70d5c1fd40e381f2038a13bc3fd082602b20f2c4b7097e079484940c388d214840614149800233e413684dd19f209b409d8277029210d213bc00319f20f2420284bd076a013c6ff86a706920dc44b886b884db005c01b42679b062bca123c247053e0ae45e542619b3e12fc84040d3843611948578ef509660f9c0694257824a103212ac11f04a306c42d4861f049b000427242479a1a0ab45e4423189f613e406f422d845a0c3c188890c845b1624473412f84f604ba10ec27f025d011e5c7804684270dd4161402b898a1464015420b870e09320fdc94f01fe1e2a0f1c895132e017c55f41e186e2295a0c4c3a707320bf41b684f909f637c47008188839340042f18e58838f0bcc19341c584e605720ddc4f70a0609820d0c0031b1221020ccc37b1c51060e4d0843d1335059e0d590b081e303c4204415d8bbe10320a8c63f028b400c225836681e303c42f8412d954609d45684123835608ec858410382760782078c5db2005039e09d84df072601fc84590971af60da41ea823e81a711946c940498002012200cc01900fb11941e5821b0a123f64857404981de005c01b846507963de413482f2802f000c0008016808f334c6688cd719aa336c023849702a1011e0268047181d005e22880ef002e01240ce8f1080ef1e141be838312d5012609680ef002e0064483812d002e03bc0d080198796419200bc145002e006403b80ef0a3e06740248d8900fa1064233812913ea0e0c1bf863f1f6603bc2f687a703c612d4134840680fb03bc28f819d0092362409487b50f46277a03bc40500ee03bc00c83711b12436403e83c91b5e0cc41a482691ef60a1438b874080fb36242708043037501de272861501de006400b83711b1205142f68077079236bc0e28383066219bc3c881c90c860d2203bc0ef1b1204a407840498442080442a40198032067403e8d80803313a430a801900920c043384049828a005c00c8077025213a430a83010c3a179c30d8543119201244624077828a005c00c81d709d2185480083010c3a179c30d8543048a03bc06388f5116a19cc069807711d9034e800830120ea2302032c4070c7d006634880170252005c0a284e90032186c2a1861d0bce1a7c49d804989ae17fa00cc01703ae051400b84e90c3a179c30d85430c2a03bc00c85d512de1a44800855101a624dc0c781668033005c00c90751269006600b84e90c2a400483a8936802f04b40918017009200641a5404981de012403284db080e09a47bd8736809318fc6d78820803313844c684e50c2a05743068383075a2ad200bc12309d218542f6801713b6040c54e4017828a04b4274861d0bce184c2d5861b0a86048c0b0824503f6082c1098f8b01a61544147830701ce060c02481991b8e166400b80190d6216bc11881c6842713a430a85ed02062c1a105c145024607ec274861d0bce186c2a18161048a082c7c580d30aa20a3c18380e7030601243648dc6841704b44fc41fb89d218542f68a07164a040e785829080ef3e2c0698551051e040c183807704cd078e38b87a4838b03bc0f1808300ca19ba0aec15d023e39fa091c0ef024636bc0918145025a03bc12281c509ca186c30e85430bce07ec760820b21b21a1c49088e90efe0a3c18985510706060c85583df0d520f92105c1a1116507ee1f6898e83c70dc407783c90f120cc41c283490c7e136c13489888393136c3c641a59e362b2a0a2c45101de05140968363099208841e481a5140907160e28930828b10140778221003e048e091812d9b1203ba091c3ab04a103c649d8375126d03be001800100b603c401b80ef024607240a281e309ca376408f829103f604b4272861d0bce375402c805f00a643647bc826911a223ac3ba8c9b04260dc41ce863f1f8623ea0fdc0f1006e05140e48dd9023e0a4486c80ef0d05078e27290d91bb2185408f85ed0522203440184651d2638bc13484b5101105160f181c90246016c0a2830303f63754272861d0bce016402f80531ef21e8413489dd0426326c31f8371073a3f0c4f441fb81e2272a0a2c0ef028a27ba0f1c12300b60c0c41d41c981e203bc091805b006e072432583031302139430f85bb1b06047c148894b1156362c7b5822b01fa385c4bc412d825a3a4a0e4c0f1024600dc02d88131272139430e85e70d1e3de4134893b12660b746d180fd126e0c2437d414582460c0c02d412381e200dc0a286a321b2))) (q (ReplayFast.packedGroup 6 0x1ee0e980ef0f5d01ae1309035009d0186286859f002a0e7c1af404fa04e0024286804f006e147c2cf8061001604ac004804f04da2b7a030c009009e00dc28f850d0ba6167c00a81a704da075c6d787b9000213a430e85e70c7e03d43948a6f0ded013e6458aec802b002400684db002a0184004806b002e322c3924015802a013c03d827d18c62b7a03dc04f04fa2c52035c06b03ae0184004801509e101ae027827d0006143400f800d00121434035807b01de0f24816407b80c2000c006838900f61fdc04e87d680f7000c006838900f626944c1809d9b1a145a03dc00d0012082400183890a1a0cc403d805300b20cdc0c2407b85262d32035c061001a013c13e8003071216b4004833100d6265451c87e915f627f403d85b7011f08ac6f9407b80a6016419b889280d701ac03d87db15f22bd42218dd500a6016419b888280f708245b2838301d637540298a4880d718b434b869f019207ec04e896080c3000c00683890a1a13d474385f709f20a4c837404f80061d5c198800d0712361201cc01713d50036286800d1c3a14040bb8015001a387427c870100123fcc0ce82a4801b003400ac2611d4d0036006850d056d003613e8331071216b4004850d0992003400184d703ae3cb400f832d121e38940d6823705750036004800d06ca322c1ec8783048100360048027048208040ce842c8013002400681c100c6005401c84df0a1a0cc42648e25052a018438683c9009e09e4246807b03ae40b2030c015099200340e080630072002426f8331071238942d6850d00c2000c0eb806b003e41bc1968d31029a029a030c4c9001a070403180390012137c1988e2519160d941ec829f1d9500260ed850d0012167c23983c7099200e4178817709463ad476583f30006387c14f4009866200e4031812f0a1a1afc1428009069e014c194829f000a04fc816400980720f2414f850d002a140462b8063050a3974004814b02ed00260e08063050a1afc09d803909be143408181dd06ba0d64700823f1d5200a419380088073070401c855308660cc426481ef00c100e603f80630382003426f83310992085a00ac0630382003426f83310992005403f808f0072085e15a8e24811f00541c6850d0662085c1a440398caa018c142401580c6070400684df06621324712808f052a00e4386801500c6137c286801f205e075c13c813b1ba100e6047829f059d005600681c1002a018c2014015811e0b3c04783650072018c006850d1916007c0bc806b1b12005478a42cf8a1a41bc10bc50102f1023e190847308da018c35f8327050a023c01482ce83b7003403181c10805023e198800d0382018c19084731da21404142834909ee0d6c0478aee825f0e2c27a812f03b607cc827838b0a1a000c27a8eef052507060d5800d03820eec6348a0483830034371413f9d9206740f5817105be047c37e86ff0dee3c7c348401587120cc41ec80330472122c68f801515250036233850d02f2003425f80031bae0b6a006c325001a0e2419c82171d963b4405280030a1a0ffc14b8623003e00a4197814b0381003610b8ecb1da20ffc00184670a1a0cc46e581790002188c00f814b027e0cb40a6800c8673085c768807f071a02e4087432588ce0c862868178852740bc035421780063b4410b84670a1a1bac0cf80f702f217e40a5813f086e36f403542178a1a188a0edc38b09f23c9a0e9c575042d07460008d430cd901ee11c81eb00f5073e1c083170ecd06e60928360830f110431f41859cd221fa08ec581156e2b0a075c2930fda1f8c2248742819b178c71e40cb81961d4c3b780fd0eed032e32d87ab0ff902fe67a8d590136338a028cd591a0a34fc643805119ea074c0e88d351aba047406580bf19c5032e6ac805119ea34fc0e981d1030a35746438d050386032c0dc80c701d6052c6a240cb9a6a34a42c18e8a80a3321c69f8d051ab2070c25780510ac216342b680cd19c6076c0e78d5d1c0a061c74580c7019634a46fe8d1283b7341425785671b9a34fc6e48d34819b070c6828c87019a076a18ac3171e3a3c5a104c00304110a8630b824c84ef0e041bd870484cf0de47a24257867e18b2123cfd704ad07d612382a0810b148c04241898032099a087c401021d04be0fa818881a709dc097401981a6006206ac37911ed011602280d481ef100407b41ed83da356210ec11f00a609dc10e43078c9a1c12182c4070e0907fe221811989ca186c2a181ff1c65004e08c801285fb0af435d42f7a0c6094e2d385db2009062e138844d1ef1021628c89f8802b021412982f709aa147c28885ad010a094c1e482f70832147c6e08487002a062c23a42f7879237c2042c085034d0bce223863e8543344468782a117a5087e10f861085cb0e4479642bd9d06005a13fce2704fd04f67f0813c84ff3a1c6eb8aed1bae09fc29382bd05ca00dc7e589ec85cb105415ecdd715dd09fe6eb907c801b070c6ab8c111ab2321469e8b59057a0032017c02f04fd099e23784c7005e099c37084a5006d011e023869c85c7097c11942e181fa3bb4274822b0a8a187216ecedb157d0b6e8408130819343b406442d9823e31b2162c4431bb10b0e22b8036855b0f0c1e2800a8553147c74d400d9b32003214fc00300d50a4e14990e70fd10a4e21f856a851b000486c428b800625b213fc12b0159) (q (ReplayFast.packedGroup 6 0x3aba087c11f0521033e09580cf01c327ac56f82910c76047c1628adc819f18fc00a81230d7100b6224802c804327ac0108016813f1c9c0878724810f1c9c087812f010e027c06740698b4201a2067c10f120a289c09f812b15c63f74808905f0b4208ac3a185b51ed6038426a85110ba213dc56c8e2f01fa033a070c48715d9033e02b887e810f1c9c097813f025619dc302863f010e11dc0678a21032e00041db40cf80f2375c01b408780f2012e3028037058628844db80110886435c56e4011832e181438c8dd90a82375427283b71f1204840c6822f00a6185430f82fb0b2a16ec7b580f5009615742ab85930a9e057c0b580cf002221dc043821b01c22b4a09fc10f13e204ac09f88c30c0a27aa097c7270256043c31f8727025204ba09fcdd713d904be4f8812f04aa034a097c727025e1c9c09bc12913d504be09489f1089205f2095c0030d29043e830863e81ef00040d040ed83e22d9a055c197205635e47b581931ee6012c18580aa818f01747a640a38146377204dc2b90c7d01ee1bd863e80d317940d84035880a138400b804900ca018401a8005002a01a40c588da80d301a401ac00500ca012403d809b079a00d4470409b81de0014024826d00f6005446c88e300ca22fc10d837f07921324723822d0e1623a203dc0650092005c20284e100c1019602480650e0a0054525863f089a099a032c0150c7e066c00a804904da00140348a47089a01ec04d811f1bb2019204dc8df0d9e274a03dc069002a0124523844d14f20c9c03bc31716d101a6034844d0a2901a600a863e80cb000c4ad401584da0054032806900f601dc300826d018e000c04d40c7800a031c38288f9159e11240438dd9031e03b44f340c784ea3de422484271ee9026e34b89a30afe25da03dc01704da03bc0028f7b04ea23e44f38137155901de0348065002a01dc13a8ac480ef2b143958f7480d300540778005007e101c38b82691ef62462032c017002a09b402480ef000a23a44ed813715090056024826d21ae019403480151c1a01dc382807b04ea1bd203dcf7b15fe11247bc407784da0194034801521ae01dc1368e0d01de01ec214843f08923634574407b84da3834077840509c204746c1811f05a101de02480ef000601dc6c6895c80ef1384202826d21ae012403280691c1a2a3407782271bb2047c0bc406980d2001402480ef1b1a2382034c01704da435c034800501de01dc03d88f108521124707891680f713846d783890ef208241c18b6480ef03bc21f8f7b085209a42038d8d11d501a602480ef000a238c4848f7b04d209d41824065800a09b423380ef1b1a435c02488e111fe3dec1348275080e23aa002c0c7000a026c024800100ca01dc0de90d905fa01a4532407780ca031c6d780050002026c86c8065018e000c34b862d12a601dc07f84e90c3e16ec7b589a3029226747bd806984d201a2032c001013601ec86c8003104d001602d809b000a1d140638149049a000c04d86150b4201942248fdd1345019630d85430006019404d90d912ce268c2a88945032e0af44a94065800a031c04d8b0102922c2c22490d90955001606380051bbe031c04d89671ef609c41348064818f000404d807b21b2000c34b8169104e267c4c280191289026e1468001013502de24d906907bd026e04d80c701ee02dc0018f7904d21a7408789391296086c095895d0d7a0122095c4e90c3e16ec30a80030ca210844b4863f09920f2480f870b0c5a392434f410f800602dc346809b018e13a430d854300061a74181810f1c1e1a7a087cd7906261a4207bc00300f6206c7bc80db04d2047c34e80eb9d26002a063c09b000601ec0b0840506ea0dfc31f80c7103216b4111800a818f000c04d83830c5a0dd46d78d8d12d102de04d800300f6005c00090d9016e13a41c1862d04b6192a05bc003002e00cc23b809b0002436405b869f0c36150c34e82bd09360c241478f7904d224e46d18934816f005c00090d9000602da04dc003051a1a5a03dc0c701de000486c80db023e002c03d80030d2e000441183030d3a24e40938e830d3e15c44a5407b80061a5c06380ef00023de4134800b00d225dc1ba82731d5a18fc029815280d326141998e7706e213a430e869d0bce09aa033c27306ce3862030c015050a018401f869b0225018603080a70012019c104809b071a01a473b8af3002a002401b810f210101a600a828480cf0054142806900c200fc05380090d3601ec1c68e7715e60e3473b80670d3600fc00a80090a1a03bc53f82df003e0c9a034c01500d218fc68482851a0e0ac46854069802a1afc1944061807e00247658061071a045c104807b16a1018600a82851cb900fe28683c901be0024053806100d2005401f83310ae6282401781bb050901a619880610a1a36bc1e480a7001242941da80811b12429c108406180d214341e480610dde007a030c347070e0f240538015011a018423980ea811b119c07b908080c300fc03080a7164d018600a8387064e01841a380691b5e0f2400484c9006e005c286820f1c3e093c74c847105be1bda030c0610012029c04640eb838e0bd2030c38706e2143400a83c9007e029c00484c90996184429686ef0c7e28244ff81bb089a138c30a85ed18c2276a01fcdaf07920e2c27a80610a4600fa053c06b1d4d027610481171a16) (ReplayFast.packedGroup 6 0x23f206bc00f1c4e139428e86050ff22882051c51d1c4e000c0514097801e389c010808b013e02fc03784e50a3a025a061cdd700e901be010808b013e02fc0018e2700ea021c03789ee817f389c016829900ea003c22782f3089a2b84574823d00df131c231806e813f41ec77f809e814714f44a5409f8006022671380010111022e045868500e9022e71386de8043027c000808b0006003c0108e2720f608a43108089811224e40b989ea813f022c76c8074812f135c36887f911d5022e001800f0042389c048808b00ea025c13f869f013e252c08c88aa813f000c13f869f1c4e0266227802c812f03bc001897a811741ec001808a8123095400540639bae04c2010c0631db2000c01081230117389c000800b023e02266ec893880c71db483d802180ea383c713806309c201d431d8089004207da044c0ef0006389c4bd80ef1c4e027a03bc94b12fa07fc4554075801e00da037c21b020101460168905144e21fc18b8039832e1072019c44100cd003e0198dd7001d00ce09486d8801f318c0078017026d003e126861b0a8600cc23b800f047200041108c630a3e07ac7fc8259031e1274391400f98c6003c010c2990059003e00784d318c60084007c00f20ea318c0288038801f0224007806f09c2172a037c08900a2005c03a800318c618fc007807709ce18742f3818f01160e3c7ca806e8117068c0074077802e2b4a03ac63f09c2000c1b887b905460dfc19886d70262002c69d829706d6014c03a82d3013202fa007c00f18c6014400b89eb04020c72007c00100a2005c001851f0f72138c30a85a1012e135c00783091c8e0f348778512801f000c02880170f72000427186150b42025c30e85e718c618fc007807700dd003e0078ade80df005c037889114b61f9a028c08b00663af411c8001011218fc001807902a604c41bf800b00a20d6404881df05da0a1c0f283c71c260bc4235848a812307ac0e8408998c6046c00b8089046e27aa044c51f09aa046c00b8c630a22121c56f406f8d3e207c31681cf0d2d00a600185210bee028c75d827f1f0a03a4796809106b20f5c000802900de045404486388147030c06b85210bee3b8c05140d7812214842348dfb04f63bca061c09104fe0f62051c091018609fc1944091812214842348fed01460e541cc84d11df2052c7b49043097a0a5c14d40a39cde052c1f740918a4211a42588ff101220b3406b409181223fc4234852109620b1c05182971e2633b4754835505d20ebc57740a388d2148425882c704fe423a048c5210bee11a429081d5012211a421785211fda075409e82071fe213ac13f84a90962080c1f8852509220b5c02b863f059207d2048cdd71fe211a409e84eb040e080c290826906e23fb400184a904fe0244248811f1ec203a4051836f068a0594844862904ae18da09ec521027a05620bec3dd1ab505e61bf8373155505de02682f90ab905ae811852108da1bca0b2c00320460004014808100de045404440e9a04e42cc0b286e7006e03a43924165a04e42cc09489ec82c70dfc38240e783e2039a0afc23302ab097c2ae41538cf2001439440bf9aa6304415580be8197032c00287ae829b065c7d085bc828b0ee41e8815481c340344be40cf899a14640678da907160e4407040fb828a03ec07c8a1e828b1eb407e87ce81c33aec39384cd0056146470780e081e31c9c1728727000605a43ea89810a32133456b80cf144a3cb4315838b1551033e7c28726805700ac3938003130203c456b802d019e2aa41398145079e1f520a2c37b20b503c6067802b15521c9c001898102a61464266862b20961f52033c27301e100ae0678703005a112c0338315005609cc39385190c063fcc0b5406782a600ac0168273019e053400180670c061f4c0a2815f0f9e05947df875e82bf00b41398fcc828b09cc0a2406782a6063c067814d0e4e0f3c01687270cc209cc14c81c502a22b5408f8f290d7500ae0a980cf0e4e14647f9802d0896000c316837b0056019c40d402b805a0dec0a6844b0e4e000c015895d03921a5c7df897e829b00b42258727000605340af88ab032e1c9c016844b04e617cc204415f805a1c9c225814d04e6057c0b185f10bb605a40cc877482d33aec3934163805a09cc7c3415f805a09cc22590a90e4d05360018969029a23aa0a9c0cf02be05a4016844b0006054c50b894b11a209cc11a41538e4e05dc0168727099a000c0b1820502fa054c27a8371005a05e4792417d805a1c9c266816302d505e60168727099a058c0928e8711f5057e0af8169944a0814001898109ea0dc401680cf155209cc82d87d482bf033c0af8169005a285c139844b0e4e05e410387ad06f63cdc423802b141e181c50f8fbf144505e654b872682d3033c393816902ef04a44ee416b9d0e1f3a0b4c727005a13340b1827309ea0dc4067840505323cdc74388750056080c2298327050235320afc02d0e4e133400189691296058c0a9ce870d2d05360cb83010c6616d42e340cf87163cb4393402d8e4e00b406740e18006038434e413f80623eba070cad514462a9c31587d2819f1c8c7078720813f2a943408876810f260448190d915c100b604380630e4e021c04f812b0c7e033c39380e1005a3b3c08f82ad063e3882016c727014e1c9c00180e1005a048609083c5025f089c83b4121844e)))) (q (q (ReplayFast.packedGroup 6 0x21d443e805110fe00dc00d82a10c12420c401802d089e40aa028c87b00f2211c43e88750e4e00b4015831710ee3aec17790830ebe21e440180ff088a3ea2020c727010e01040788af08083021c028804115b101460438097005a0c5c11d81ab00f2032407e804115da059c4828051032e05e430780a5017d0326020887e812f01e40208a26810f1c9c01080090e4e00b411d8021049a18742f380790002000c04b8a2515ae21f4043837f01fa1b6c1f28a830612369204bc02d049a18742f38079012e234447d87691005025e01684d9049a18742f3861b0a8600040618a1f06fe025a061c02d049a187c2dd861b0a8600040e18d791c663dac814902b05f60c640c680e504661c540aa409d915600144bd406180c21c9203cc0611e7a1c9c09489f0809700b40bc804a80cb02dc3408aa880c3003c39340318e4e009603c86a48037070c01b80251c1e070c077801b147500960e180ef003600c40058025146e047c0e18037035e37642218a33147618ec0984031838603bc00d8ee314410096001894e8037070c077803709c2006c0128003004200c41e3806109ca187c2dd80a703ae383c0618dd50ab60272030c021088e0732018c0250042029c005811f09c2070c01280210006006c20d80ef00c2019406c8443088e0324546891303622ed401885a706e215ec0168e271cd22be40298fac81b3002c08f8003038603bc2728dd90c2a22bc4b0869f0b2a065c0b74061804a070c35240258036070c07784e1112a040454a800b023e018448a80310006265c6ec81b1088e169406c816f02da2d140c88195041205040a7808316862ccc09a85490049018608f841b038600dc27084670232000c4cb8dd9053a067c0ba8afd1f36018455f411989c20fe46ec815a82033b8c393401b8002070c077801b0e66070c01b8dd9023e170c005401b8386000c0778997103e264401b84870802040434b801b06fe04ca080c663006d036e001892c817f11142278742812b02540638568816f376410e8dd48157075c010409f8156027c3e28021157a14642fb863f016e21ac6c68aa4816f09dc3828021157a1464001896d09ae3b1c2d08f8507c21b42055c0211d0e2af204fc021157a146426b8e6b00420e6455e407d9d8e168c0e740758252280a019c0030d3a00cc36880211592146438284d700ea1e3c3e481b30b420f842fb807784ee18fa03ac0211d762b22019c03300061a74010889b1f9e09d4031ca9b1dc62bb2019c4d700661464001869d110a2134315904b0ec900ce796837100061a7402f80330c7e012e1398f3680672a5c796824300060ea416480731691008603a807d0042000c031804b0002093409381230c2a02ac00280330d3e22c445490011e3a3dec453811b005900ce0198021015600140258063024e048c000802f00fa027c7cd88f511e23dec06d807704d2047c0754033804202ac002804b049a18742f3861b0a8618542f68063024e048c11d8001005e01f426b880110122014406842906ea12d401987ff016e09a4355802c8157012c126861f0b76186c2a180630246049c00081c3001e00bc6eb807d0042000c06180bf111a220c424865d1122201c0558e3320523dac18d830d08f203940af40c381861a7a05fc09f1f361b4455d857111dd027e3408704809700bc6eb802101de1ca46eb800f004200bc077807d00c6000c707804b02320dd40ec8abb10d625b46af8dd9032e047c14888ee809700bc0778e0f0006003c6eb802100fa018c27084e70c2a168402582910432047c107822b0362032425d8e37129d019607787b31bb2207a025cdd7001e008401780ef000601f4273861f0b76186c2a186150bb2138404f8e0f08fa018c0328101017e21ac3d98849100e38cc23b833b0096046e1348e92820303bc061c4bb028e253a05fc0bf1f361b447b588ee817f3e6c07e86d0815721246bc880680cb375c0078021005e03bc001807d09ce187c2dd861d0bce186c2a184e108fa18fc0fb8317013a0f9404184bb00ca2234424865d0156201a04fc003001e375c017807d0042383c07784e1013e25b4064869f12c212ec109409f8016047c2708dd90f663e6c08e4063805e375c001809f0016047c031407780ee00b204fce13097a33a435c407d803a01d200dc0fd1dda006c7a140758dce01d2032c00f0042000c01780a309c2135c1838f9b0da203f417083e50a36019203bc00f00421b44382824d0c3a179c30d85430c2a0004051802f062e027c1f2823b01fa20e2032c31708f9018e06d80be805f00bc373807500c601f4016829900c61b9c01080c307960a9c03a40638dce00bc03b80750006018c0568d8d0dce00840618101005a01942278ae082031b9c0108065005a2a941378a7e80ef098403a402f805e3bd41eb802f80ee00bc080411989c22c4408e844306ea2be203bc0210dce01944f580211d62000403b80210d7501de06184e90c36150c00780770da22aa4016902b11d501de06186e700ea118c1ff8077082e09a41604077801e000c03a811f1bb2433c03b869e82031b9c010806513d5030e3738e0f00e902fe0008dd91279028e1bc8162813f135c78d8705012f0c5c05b406f918e00144fd402180de0084001812081170f14757907680df022c0108e27001e135c04f802d017e01bc2728615012e028c06180d71e36) (q (ReplayFast.packedGroup 6 0x16ec30e85e70002070c20280050072015c065880b0ef6235433f890b0492092c1c184231c7a0604079809680730134077800101d900c61df8010802b005400f8327006207c431f8001001a342c6ab8039071a0b2c0228d4f06ae05f4059403983e218fc0008859055e0a146a74031801a000c018807f03e202ec05a838d00e100c600a801f064e18fc6d7828103e206fa00fc00d04c90056000800d09c20e4c13284fd072607c407382650b1618fc195828107a500360188015001a04e439340158062003403f8001002a00e400f81f11af6040c09d82b50356422c31f8535014601b405781ed0225007e033850d001a000c01c8001002a007c03880b9065e0a1c31f82970089019e0188003002a04c4005849f002100ee23d8996807300c4006807f09be0e341988c8b20b900c600a800f0042075c089400d801a02ac006810d002a03bc018400d802a00e400c800d0b5a002c01d81af026100ee07780db01de006c00781f9132d00e600a80ef0042000c4cb8015004203bc23d40158072006408480151b5e00844ff8107009900e60838daf004200ec01c837513ce01366d78021214900ee6d781070042429408486ba807303d40848daf020e0264126861f0b7618742f3800100420f947a182f900721cec51d824b049201340c080f3007500e600080f51e860f3403f84df0072165c1cb80670c7d00e66d7803881331b4438280011e86093430e85e707ca187c2dd81c300420924125818101e61c4404bc2e302ed02461b883a10db618fa028c46b0a520142047cc950021021e181801080fb07a400840799b1a0042035c125048d01a627f821e80cb13fc370406189fe0d4a02dc4ff1b39014627f8506805f1a74591891b202628fa012c3bd0021006600c8037006900660178019004a01444d6402580321cf40eb805b0e7a00bc00c863f137a029c45c8061138200944d3406186fe083202dc019005e014600d8ec1002100de71380108063006c4e14019805e18fc0018019003620bc4968105135d006601b804b0062139c30a85d900422afc06a8a9500322b92025c02113fd00c60108379157d00be01780310096005c00782dd0fd5012e00b800f19162b92018c031191600c431f804b028a028a025c02f0006005c021800f03c63b52018c017001e2b92017c003001e005c4cb402d89fe3d5a015c3810c7d004608580110e4e033c38d401180561c940088727005e03a40168e0f15bd00b60018695006200b4392844700560044393802f0822436433b4031805600443938725005e1044001802d00a200c401580110e4e1c9401780e9136e2b746e0823b13d500c6018804b005600443938725005e1044001802d00a311340a480e11bb225f2025c4ff00561c9c0088725005e0f2403081c3006e1c2c10d802d006201242448f7a806313fc015872700221c9401783c900c2070c01b870b043603a44f5401180221c94015804b0e4d004601880110e4a018401b824d0c3e16ec0158a23120227b4814821b03563a12018caeb00231c8c00880310e4a375c00180610e4e00b4028894b00b622ac04e81970a3a3e2427283110ff2257426c804880b700ac025872480a31c94008803121b200ac3938677009700fc01740118062375c4f58727000625ec0308a210e4a098447e8011136e136406b80c280630264392402b805600c4392404184e618fa015c0390082016c01583c100820004126861502560c040258d83023e19dc0b88473031e1734178404b8056317c391404180061a5438d8091041600aa018ce870057000c01580310052012c020897a80970144025802b006214840148727019e1334016887715a61f441c085631d8d014601583e90061012e03c8031005600a45108041819e1c9a018c03115b201e40158727004a1aea01cc0210e4d00c6015803900a200c4576403980622bb40188ae313e200e4020890500d61c9a020c03113e200e40018983024a00ac230807915e600b40d881e70b4a1d0c2f7840a8073000c4c1887f00962aaa018c079005601040328031007220ec4f58f9b000a277400488c280cb0194028802a80cb27b403c802b004a2bba020c00312fe000c49c802b008200e4028d0b30e4d010601581270e4d00e603c801b01de26da015c03913de00e403c89cb000600ac01c89388057010401c883b01fa00ac393802d062e025c4f890c307ca178c2d08ebb0362047c7638086805700ac07e802d062e27c40bf824c80831aec01cc079000601440208039143e1a5c56b87271d7603ec3e78ec701c616840cb85b511f6023c124403980a2010400180650d3a000c4c0807912961c9c016802b062e25ec796908306e200e4455406580a2010403c8727005a00ac078807d00d203f403285a10362047c75d80878fa234043e9406982d21eb2032c5b50bc609241158727005a03c47b083171e050106032807900820a92032c07900060144020806913722bc434f801b00020192034c079000601a44a58a271356287c7cd801b0da2000405b4069805a01a44da80871375025e18b837f0a5d01a6016872700f2025c034801b15c62b6422580fd062e183c0c78197120a18ec79482d90e85025e00189830d2e021e22784e501fa0c5c0bf4069805a1c9c04b808700d216d204bc021089e02da043cad901fa420c7b5890480a3010403c8847105a) (ReplayFast.packedGroup 6 0x62006c071004601b40038ec90021001e00b8019002e001a005c00b001a003a00cc0110045001e0038022802f021c000c00b0022003c84180050002006c00b801d0031005e001803b1fa601e400b40018002000c0278005021e166a00ac467196a016a009c007043209740074007800e0904327800e8023004400680b300ad004600e80430026004400a832308d601c40d7801f008e3f341348062802b004c008827f000a01c4021801d004900460388043003a00540088005004b015400f8071007201c40d78047036d00560098015042a0094028401580e2010c0d7801d008e010c038801d0066007c00a8089012d0056038801500e200b40d985a70af601c40128055027e0082009c04b0086007402c8013006a00fc03580490366169c2bd8037005e04fc0138087008901ae0258129004d018e01282ea809701c401980710086012c00e8063006e0082031c015005a405400f404b80c6010c02580670252003c24981af003a007c055800500cb10bc68082690305012e00780750095018e021801d035e04a4023c0a9003d00e60928032803b0cc404680968023375c007400d801a118c008400d815a02cc02b800d003a00e4852400d816602b402b80b700060014032807900ce009c82f800c807302cc05780050072011c134840705060152023c03907920014032821b00d6010e001804e8073000c02180b3015a015c002821b0172018c00880b5008e1a7c01c85010e3e055c03380750019018e031800500ca086c008850100d7037c029806a817302b40598057016f11840084063800a01e403140b58d2e1e4c01c40b3843608441e284c1012d02be0fe801080cb02b403c8032802301e401890a5002201946f840ad84c2003a008c031002102ae055800c80d341e4295800f011601a2055c0330372009a054c00d00be0052053c2b30c7d029615f863e81470ac431f409f862e18fa04ec3730c7d0266225863e80230ecc0084097876a0042048c3d1002102361dd801081170ee40084089866a004203fc09f157d01d624384d5055101c6631801080df0c3c31f4005800a1ce2036c0050e99019e002874280c700140964059800a3e6202ac0050dfd013e00286a0809b0014387404b800a1d42024c0051485011e0028964808b001454f403f800a227a01dc005128500e60028974806b001448f4033800a248a017c005161100b60028a44804f00145944023800a2822010c0051619007e0028ad0803700144ec4019800a279200bc005107d005600288a280270014566400f800a2c9c002800f00ea28fa007c005001e2c147138aec801f0014007889b00061a740098ac9202e169c2bd80fd002a246c0118062802b0014001869d001e226c009824507b600cc39c8ac914ce063c7664013800a075c582804f000a000c34e800f1136246c00a801307762bb200ac0051236003c44d80fd00061a7412280e915da2c8c0178f6b00a601642dc80a91cd219142f380911535004e0028739024a3f7457685a50b4e0ccc2f785e7081a09a40f08e76801f0014836400d800a2692005c6c7000b00446458004801342540084005801600140048021001a004c0008011001e034c056863f0312193444e40139bae0012007c11f04a20022006c021000a375c502400b80421c4a002c021000a2afc001800d0016003c10d808a801f008400289fe801b003401080051faa2bf2006c00900ba0084007800500a6002c0068013192a012a009c00500422b92007c0050fd5002e0108003000a00ec007800b1c89003e004805f0016003c02980130726000442c4013800a20bc00c801b004e0e943c3400b801e0024002837106f20dd431f80270016014c02f801501721e1c00d882e80170024009800b023e03da009c0050042000c009803a802b009c1b88005001a02e405e89bd0402006a009c3790c7e003c004831f05aa3f32007c00500421cfc00280031e6a3912004c02108b100160078005007e03bc004800f801e03bc002826d006a00b4010808c801f00040098647003e008400b824d0c3e16ec000800f13b600540d5800500aa360a00fc0210026003c5358a9c802f004c12686150002008400782bd2002276a00ac021002e004c000800f080a28541d680150f6d004e010800f14f6004c252802113cd004e0078012802f00048688016801f00e4010801f001e18fc12686150002069200fc00121a2007c01cc04900130024002401f802e001423980210079005e2798004801f01240078405003d003e2d6800f035e001400b83cb025d005e00b824d0c2a3d3400740178b5a008400781af0221003e001869d05fe0042002c039057a00e400788cb0072000c00b824d000218541808047000900e60338005008a00e402686050156281a026c067000a02ac0264067800600e4000824d0c2a17b42d08071004222946c18011023e0ccc181800b08121ab40d9404580ce00e4077824d0c3e16ec02283db000a1fec45e8db1045601b426c828900dd01c601c88ca80cf019c01b806f80721014037406780ce0014707868880cf118411280010072383c062806680db013401c80d080cf00e44a2404d80721aba022c045080a000c01c8088808b1aec01cc045006e00d41268001000a00e47998d8304d2047c02686bd0bc21dfc488856511ad01360758010808b00dc01a824d0c3e))) (q (ReplayFast.packedGroup 6 0x2540208019003a000404a801702863f32007c03700e20044005807906e233e401280170082003c7e7801d110a00646f180070ec9003e00b8fcf003a005c4428019011a378c0398cbe80170074013801f009a000400b8021001600cc027805f00c6003c015400b802e006c00e805b00d20dc400c800b0055008600d8021003e0184014800d19f2006c0388021003e0184502402b803a0034026806b1d8500a6000802a804f124c0064021801a01f401b800d0002008402a8cf9007d008600e801f009a0104010801d0036013400b808b0c06011a010c01d003e0134020809d004233e400b802703963f4c0ae81250095009e00e804d0082005c7e7801d009a01040108cf9012200ea010c01d0036013400080170116180c01c401f801a000401a8cf900a1006e02c800c801f0dc403a4001801e002400b8001003a061c875800d00e2004404888f88003003c0048187002e010411a800d00e2006400d80370efe1cc40cf809d081e3cdc08f876b02f6000200dc00f0012025c00b400f801a0164013801d0036003c01b8076803701c400a80190fd5003e00e801500fe005c038801500ba00bc01b87311d86031c2f1800e802f0074004801b001a01640148071003218b401b86970abe005c00f815b00820084030896700de38f42eb85e2804301c44a2401f803a01c44bb4017803a006c00c862d006e1a5c07f80090abe005c0248073004232fc003809b0146007a003c0ff06861df42ec80068043007400c8656802700c410d8091002625c200dc07100850056014800d80320032008c01d0021003601b8015001a01c43fa400d80e20054001800d0036008484187f0804318b400e877f032e1f843e68a670c5e1dac10d80571a02047c0a6401b80e20054022400d80e20054022802d004200341e58227007a006c06e402d805a00840388015000618b4317877f0fd6049410d814c807b00340108071002a019c3f580610c5d003601b8003002a18b403880210fd61f04006801d0f9a09d47e680530462009a016c071002a1fd2010c015000600b4038801d0c5a01cc010805f006e01240438b48805b0054038876a802b000c00e8015005a01740388712805b01c44d1801d007a00dc34b8071005a01941bb894501060054088806d013e0f942f585bb045625140218f6b1be622ca036c053004e13e481b403d803a01c404180150222251402980f5011d00b6016800980e200dc01384f9001100b601b869700e200f400e807700e2268c0388697013e182c021401580060054038802d133d019600e8976807b03fc021402d805a119c038803c805b00b4001801d002a01c44bb803700e2005434b83771166010c0cb903d1c7e16d2016c00300e2268c00ac01d005a01c401b8015136601b44df402d803a01940268071006e00b4036c3771d89019603881b300da026403d837706e216942f780371616009c04181c301120214583806501022bf468f8b01217a0984488409980da01c400e837100c600dc034870509f616dc115820f13cd01b600e8071013206cc2d085b50b4e179c56780370e0a40f471e809f093201b45b5409984a606ca007c0ff001e38f2010c01d004101ae00e807d00820132012c02500d61f7401280b1003500963ee802500b601a4033801a802b00543ee4011802221ca048c0310121003639887f5003a00343e640978082180a04ac01110d900060b58000805300a40004085810a0002005c00b05cd024e00587ae81230fd4000408d801610aa045cff30001021e005885080fb408c00040799bf6000203ac4ed000101b61ca800080d70e4400040699b520002033c5230001018e268800080b7133c00040598a42000202ac00b145501460058a34809f002c425404d80161b42025c00b0ff901260058116808f002c3d4404580161eda021c00b12a500fe0058a2c8077002c426403980161ec201ac00b146500ce0058a3c805f002c51d402d801628c2015c00b139d009e2fb8000804b081c0004023802221aa010c0110eb9007e0d483e48037002c08a401780222062009c00108c239ca008c013002e004403f800b00021b4401b870500321f34796906106e2027c20e81970ee6420c3e4401981820002008c013002e00dc00580010e0a1b4407c808300060044796906106e2027c20e860b1c7a065c11585e30b423b1c4548df3126d005e00580010da2005c00c8ec700fe168401484d1159e14641728f2d0e0a0dc41f040198002006401483e90f89006600080c10f95005e000828b0052000c4b9401380261c14000800b1dde0e4426885230116022404880a0802b07cc00040138016000436880fd07b6004c06080118016000c08b80108027002c00080130da203f428c85f7001600541ed811701322d5200ac001099a124c1ed82070126027c1978b628027000c005800109a21b440098acf12e614647f985f704c61f2c0d9802b0ac5004e000800b09a21b4407e83db00e214846db84ed1fe6090c008c07302222d22007c0a700090036020815080173cf40004007814a0332002c05d0129000600e8043002e008c00382150022003c002803300360002002c04d001e006400581af001a001c00a8021008e004c08f81b50b4a169c7d585ef0bb609a419e809d083e420c76e80051e62019a00dc51f00f900460b080108033001c0348011802e) (q (ReplayFast.packedGroup 2 0x3467c800a8003003c0388001000d003e0388019002e000458980970fdd002e00e8aca800f007456240058032007400d800f006e220c0068001111a009400580170046004479a876100e6024c0028cbf0136001a00dc01d001e008c00b805f00020034762801180e20dc403c8b12801f003400e8001001e) (ReplayFast.packedGroup 1 0x48003002a005c0008007001a01c403c8371000a006417b87ea800b0004006807906e233e4002807100262812003c0710002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22973 : (runProg 6 (evenMask 217) (s22973,get4 s22973 0) p22973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h69 h84 h107 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s22973 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4927,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1437 84),(R (R Z5581 u29 29) u53 53),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2544 121),(R Z6826 u85 85),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3821⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R (R Z5035 u45 45) u63 63),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨(R Z1759 u97 97),(R (R Z5728 u45 45) u53 53),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2852,(R (R (R Z6995 u28 28) u70 70) u101 101),Z2852,Z2852⟩,(R u69 (R Z4240 u53 53) 69)⟩,⟨⟨Z778,(R (R Z5288 u45 45) u53 53),Z778,Z778⟩,⟨(R u7 Z1993 7),(R Z5846 u63 63),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3207 126),(R Z7303 u77 77),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R u69 (R Z4552 u63 63) 69)⟩,⟨⟨(R u7 Z1137 7),(R Z5394 u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2260,(R Z6726 u70 70),Z2260,Z2260⟩,Z3500,Z4786⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4947,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u126 Z1542 126),(R Z5626 u45 45),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2623,Z6862,Z2623,Z2623⟩,Z3866⟩,⟨⟨Z578,(R Z5055 u63 63),Z578,Z578⟩,⟨Z1822,(R Z5751 u63 63),Z1822,Z1822⟩,⟨Z2914,(R Z7059 u77 77),Z2914,Z2914⟩,(R u69 Z4308 69)⟩,⟨⟨Z869,(R Z5311 u63 63),Z869,Z869⟩,⟨Z2068,(R Z5868 u63 63),Z2068,Z2068⟩,⟨(R u126 Z3301 126),Z7518,(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R u69 (R (R Z4636 u45 45) u53 53) 69)⟩,⟨⟨Z1223,Z5415,Z1223,Z1223⟩,⟨Z2283,Z6749,Z2283,Z2283⟩,Z3564,(R (R Z4818 u29 29) u45 45)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z4978 u29 29) u63 63),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1604 u79 79) u87 87),(R (R Z5649 u53 53) u63 63),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨Z2669,(R (R Z6889 u70 70) u85 85),Z2669,Z2669⟩,(R u69 (R Z4036 u53 53) 69)⟩,⟨⟨(R (R Z621 u5 5) u45 45),(R Z5225 u29 29),(R (R Z621 u5 5) u45 45),(R (R Z621 u5 5) u45 45)⟩,⟨Z1838,Z5780,Z1838,Z1838⟩,⟨(R u121 Z2963 121),Z7081,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4405 u29 29) u53 53)⟩,⟨⟨(R u84 Z998 84),(R (R Z5336 u29 29) u53 53),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R u61 Z6047 61) u70 70),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3333,(R Z7690 u28 28),Z3333,Z3333⟩,(R u69 Z4700 69)⟩,⟨⟨Z1340,Z5496,Z1340,Z1340⟩,⟨(R u126 Z2386 126),(R Z6772 u77 77),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3644,(R Z4858 u63 63)⟩⟩,⟨⟨⟨Z460,(R Z5008 u53 53),Z460,Z460⟩,⟨Z1658,Z5695,Z1658,Z1658⟩,⟨(R u126 Z2800 126),(R (R Z6936 u28 28) u70 70),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R u69 Z4104 69)⟩,⟨⟨(R Z704 u70 70),(R Z5260 u45 45),(R Z704 u70 70),(R Z704 u70 70)⟩,⟨Z1928,(R Z5825 u45 45),Z1928,Z1928⟩,⟨Z3071,(R Z7150 u116 116),Z3071,Z3071⟩,(R u69 (R Z4484 u45 45) 69)⟩,⟨⟨Z1076,Z5367,Z1076,Z1076⟩,⟨(R u107 Z2232 107),(R u61 (R Z6539 u28 28) 61),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3424,Z7799,Z3424,Z3424⟩,Z4745⟩,⟨⟨Z1391,(R Z5545 u29 29),Z1391,Z1391⟩,⟨(R (R Z2477 u46 46) u64 64),Z6805,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3756,(R Z4888 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4932,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1443,(R (R Z5586 u29 29) u63 63),Z1443,Z1443⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),Z6834,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,Z3828⟩,⟨⟨Z551,Z5040,Z551,Z551⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z5734 u53 53),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R Z2872 u103 103),(R Z7037 u77 77),(R Z2872 u103 103),(R Z2872 u103 103)⟩,(R u69 (R Z4252 u63 63) 69)⟩,⟨⟨Z797,Z5293,Z797,Z797⟩,⟨Z2030,Z5850,Z2030,Z2030⟩,⟨Z3245,(R Z7448 u28 28),Z3245,Z3245⟩,(R u69 Z4572 69)⟩,⟨⟨(R u7 Z1145 7),Z5398,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2270 107),Z6733,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3506,Z4792⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4953,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1547,Z5632,Z1547,Z1547⟩,⟨Z2651,Z6866,Z2651,Z2651⟩,(R u69 Z3976 69)⟩,⟨⟨Z586,Z5198,Z586,Z586⟩,⟨Z1826,(R Z5765 u45 45),Z1826,Z1826⟩,⟨(R Z2926 u116 116),(R Z7064 u77 77),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R u69 Z4352 69)⟩,⟨⟨(R u84 Z901 84),(R Z5319 u45 45),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5872 u63 63),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u126 Z3305 126),(R Z7562 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R u69 Z4652 69)⟩,⟨⟨(R u121 Z1268 121),Z5433,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2288,Z6756,Z2288,Z2288⟩,Z3570,Z4827⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4985,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5655 u45 45),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2677,(R Z6894 u70 70),Z2677,Z2677⟩,(R u69 Z4056 69)⟩,⟨⟨Z653,(R Z5232 u29 29),Z653,Z653⟩,⟨Z1855,(R Z5784 u53 53),Z1855,Z1855⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7093 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4417 u29 29) u63 63)⟩,⟨⟨(R u84 Z1004 84),Z5342,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2183,(R u61 Z6111 61),Z2183,Z2183⟩,⟨Z3351,(R Z7741 u28 28),Z3351,Z3351⟩,(R u69 (R Z4716 u53 53) 69)⟩,⟨⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5511 u29 29),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u126 Z2393 126),Z6785,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3651,(R Z4864 u53 53)⟩⟩,⟨⟨⟨Z485,Z5014,Z485,Z485⟩,⟨Z1712,(R Z5702 u53 53),Z1712,Z1712⟩,⟨(R u126 Z2809 126),(R Z6942 u70 70),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R u69 (R Z4120 u63 63) 69)⟩,⟨⟨(R u7 Z716 7),(R Z5267 u63 63),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1961,(R Z5829 u45 45),Z1961,Z1961⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7185 u77 77),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R u69 (R Z4500 u53 53) 69)⟩,⟨⟨Z1088,(R Z5374 u45 45),Z1088,Z1088⟩,⟨(R u107 Z2238 107),(R (R u61 Z6683 61) u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3433,(R Z7813 u116 116),Z3433,Z3433⟩,Z4749⟩,⟨⟨Z1424,(R (R Z5559 u29 29) u45 45),Z1424,Z1424⟩,⟨Z2485,Z6809,Z2485,Z2485⟩,Z3763,Z4892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4937,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u125 125),Z5601,(R (R (R Z1498 u77 77) u85 85) u125 125),(R (R (R Z1498 u77 77) u85 85) u125 125)⟩,⟨(R Z2607 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3854⟩,⟨⟨Z561,Z5044,Z561,Z561⟩,⟨(R Z1790 u43 43),Z5740,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2877 u87 87) u103 103),Z7046,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R u69 Z4272 69)⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z5297 u63 63),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z2042,Z5855,Z2042,Z2042⟩,⟨(R Z3259 u125 125),(R Z7472 u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩,(R Z4585 u63 63)⟩,⟨⟨Z1184,Z5403,Z1184,Z1184⟩,⟨(R u107 Z2274 107),Z6739,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3522,Z4796⟩⟩,⟨⟨⟨Z267,Z4961,Z267,Z267⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5637 u63 63),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2659,(R Z6871 u101 101),Z2659,Z2659⟩,(R u69 Z4000 69)⟩,⟨⟨Z591,Z5203,Z591,Z591⟩,⟨Z1830,(R Z5770 u53 53),Z1830,Z1830⟩,⟨(R Z2930 u116 116),Z7071,(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R Z4365 u63 63)⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z5326 u63 63),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R u61 Z5947 61) u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3319,(R (R Z7621 u101 101) u116 116),Z3319,Z3319⟩,(R u69 (R Z4672 u63 63) 69)⟩,⟨⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5468,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2344 u77 77) u125 125),Z6761,(R (R Z2344 u77 77) u125 125),(R (R Z2344 u77 77) u125 125)⟩,Z3611,Z4833⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z4990 u63 63),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1638,(R Z5668 u53 53),Z1638,Z1638⟩,⟨(R Z2688 u20 20),(R Z6900 u70 70),(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R u69 Z4072 69)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5239 u45 45),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1868 u116 116),(R Z5788 u63 63),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7118 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R u69 Z4432 69)⟩,⟨⟨(R u84 Z1013 84),Z5349,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2188,(R u61 (R Z6311 u28 28) 61),Z2188,Z2188⟩,⟨Z3376,(R Z7749 u28 28),Z3376,Z3376⟩,(R u69 (R Z4732 u63 63) 69)⟩,⟨⟨Z1373,(R (R Z5517 u29 29) u53 53),Z1373,Z1373⟩,⟨(R u107 Z2428 107),Z6790,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3668,(R Z4877 u45 45)⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),Z5018,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨Z1724,(R Z5709 u45 45),Z1724,Z1724⟩,⟨(R u126 Z2816 126),(R (R Z6957 u70 70) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R u69 Z4212 69)⟩,⟨⟨(R u7 Z723 7),Z5272,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z5835 u45 45),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z3120,(R Z7205 u28 28),Z3120,Z3120⟩,(R u69 Z4516 69)⟩,⟨⟨(R (R Z1123 u70 70) u85 85),(R Z5378 u53 53),(R (R Z1123 u70 70) u85 85),(R (R Z1123 u70 70) u85 85)⟩,⟨Z2242,(R (R Z6715 u70 70) u77 77),Z2242,Z2242⟩,⟨Z3446,(R Z7825 u116 116),Z3446,Z3446⟩,Z4773⟩,⟨⟨(R u84 Z1428 84),(R (R Z5564 u29 29) u45 45),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2498,Z6815,Z2498,Z2498⟩,Z3782,(R (R Z4900 u53 53) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4942,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u126 Z1535 126),Z5611,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2612 u116 116),(R Z6857 u101 101),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3861⟩,⟨⟨Z574,(R Z5051 u53 53),Z574,Z574⟩,⟨Z1818,Z5745,Z1818,Z1818⟩,⟨Z2897,(R Z7053 u77 77),Z2897,Z2897⟩,(R u69 Z4292 69)⟩,⟨⟨(R u1 Z814 1),(R Z5306 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2049,(R Z5861 u63 63),Z2049,Z2049⟩,⟨(R u126 Z3291 126),(R Z7508 u85 85),(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4625 u45 45)⟩,⟨⟨(R Z1203 u20 20),Z5409,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2278 107),Z6743,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3545,Z4808⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4969 u29 29),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1586,Z5641,Z1586,Z1586⟩,⟨(R Z2663 u116 116),(R Z6884 u70 70),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R u69 (R Z4020 u45 45) 69)⟩,⟨⟨Z596,Z5216,Z596,Z596⟩,⟨Z1834,(R Z5775 u53 53),Z1834,Z1834⟩,⟨(R u121 Z2956 121),(R Z7076 u101 101),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R u69 (R (R Z4392 u29 29) u45 45) 69)⟩,⟨⟨(R Z940 u20 20),(R (R Z5332 u29 29) u45 45),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2151,(R u61 (R Z5991 u28 28) 61),Z2151,Z2151⟩,⟨Z3325,(R (R Z7641 u85 85) u116 116),Z3325,Z3325⟩,(R u69 Z4688 69)⟩,⟨⟨Z1328,(R Z5485 u45 45),Z1328,Z1328⟩,⟨(R u126 Z2377 126),(R Z6766 u77 77),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3618,Z4843⟩⟩,⟨⟨⟨Z452,(R Z4998 u53 53),Z452,Z452⟩,⟨Z1654,Z5687,Z1654,Z1654⟩,⟨(R (R Z2767 u85 85) u125 125),(R (R Z6925 u70 70) u77 77),(R (R Z2767 u85 85) u125 125),(R (R Z2767 u85 85) u125 125)⟩,(R u69 (R Z4092 u45 45) 69)⟩,⟨⟨(R (R Z700 u70 70) u77 77),Z5247,(R (R Z700 u70 70) u77 77),(R (R Z700 u70 70) u77 77)⟩,⟨(R (R (R Z1895 u5 5) u45 45) u53 53),(R Z5821 u45 45),(R (R (R Z1895 u5 5) u45 45) u53 53),(R (R (R Z1895 u5 5) u45 45) u53 53)⟩,⟨(R u121 Z3057 121),(R (R Z7135 u28 28) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R u69 (R Z4456 u53 53) 69)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5361,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u107 Z2222 107),(R u61 (R Z6411 u28 28) 61),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3385,(R (R Z7764 u28 28) u116 116),Z3385,Z3385⟩,Z4738⟩,⟨⟨Z1384,(R Z5540 u29 29),Z1384,Z1384⟩,⟨(R (R Z2451 u79 79) u103 103),Z6795,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3708,(R (R Z4882 u45 45) u63 63)⟩⟩,⟨⟨⟨Z514,(R Z5031 u45 45),Z514,Z514⟩,⟨Z1749,Z5714,Z1749,Z1749⟩,⟨Z2832,(R Z6988 u70 70),Z2832,Z2832⟩,(R u69 Z4228 69)⟩,⟨⟨Z770,(R Z5276 u63 63),Z770,Z770⟩,⟨(R u7 Z1986 7),Z5840,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3202 126),(R (R Z7297 u28 28) u77 77),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R u69 Z4536 69)⟩,⟨⟨(R (R Z1127 u70 70) u85 85),(R Z5390 u45 45),(R (R Z1127 u70 70) u85 85),(R (R Z1127 u70 70) u85 85)⟩,⟨Z2256,(R (R Z6719 u70 70) u85 85),Z2256,Z2256⟩,Z3454,Z4779⟩,⟨⟨Z1432,(R (R Z5571 u29 29) u63 63),Z1432,Z1432⟩,⟨Z2504,(R Z6821 u85 85),Z2504,Z2504⟩,Z3793,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4929 u45 45),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1438 84),(R (R Z5582 u29 29) u53 53),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2556 u81 81) u97 97),(R Z6828 u85 85),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,Z3823⟩,⟨⟨Z546,Z5036,Z546,Z546⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z5729 u45 45),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2853,(R (R Z6996 u28 28) u70 70),Z2853,Z2853⟩,(R u69 Z4244 69)⟩,⟨⟨Z779,(R Z5289 u45 45),Z779,Z779⟩,⟨(R u7 Z1995 7),(R Z5847 u53 53),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3208 126),(R Z7367 u77 77),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R u69 (R Z4560 u45 45) 69)⟩,⟨⟨(R u7 Z1139 7),(R Z5395 u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2261,(R Z6728 u70 70),Z2261,Z2261⟩,Z3501,Z4787⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4948 u53 53),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u126 Z1544 126),(R (R Z5628 u45 45) u53 53),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2632,(R Z6863 u101 101),Z2632,Z2632⟩,Z3868⟩,⟨⟨Z582,(R Z5056 u63 63),Z582,Z582⟩,⟨Z1823,(R Z5752 u63 63),Z1823,Z1823⟩,⟨Z2920,(R Z7061 u77 77),Z2920,Z2920⟩,(R u69 (R Z4312 u63 63) 69)⟩,⟨⟨Z873,(R Z5312 u63 63),Z873,Z873⟩,⟨Z2070,(R Z5869 u53 53),Z2070,Z2070⟩,⟨(R u126 Z3302 126),(R Z7520 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R u69 (R Z4640 u45 45) 69)⟩,⟨⟨(R u84 Z1226 84),(R Z5416 u63 63),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2285,Z6751,Z2285,Z2285⟩,Z3566,(R Z4819 u29 29)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4980,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1605 u79 79) u87 87),Z5650,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2671,(R (R Z6891 u28 28) u70 70),Z2671,Z2671⟩,(R u69 Z4040 69)⟩,⟨⟨(R (R (R Z623 u5 5) u29 29) u45 45),(R (R Z5227 u29 29) u45 45),(R (R (R Z623 u5 5) u29 29) u45 45),(R (R (R Z623 u5 5) u29 29) u45 45)⟩,⟨Z1845,Z5781,Z1845,Z1845⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7085 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R u69 (R (R Z4408 u29 29) u53 53) 69)⟩,⟨⟨(R u84 Z999 84),(R Z5338 u29 29),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R u61 Z6051 61) u70 70),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3335,(R (R Z7695 u28 28) u116 116),Z3335,Z3335⟩,(R u69 Z4704 69)⟩,⟨⟨Z1341,(R Z5498 u63 63),Z1341,Z1341⟩,⟨(R u126 Z2388 126),(R (R Z6773 u77 77) u101 101),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3645,(R Z4860 u45 45)⟩⟩,⟨⟨⟨Z478,Z5009,Z478,Z478⟩,⟨(R u1 Z1663 1),Z5696,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2803 126),(R Z6937 u70 70),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R u69 (R Z4108 u53 53) 69)⟩,⟨⟨(R u7 Z707 7),Z5261,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1931,(R Z5826 u45 45),Z1931,Z1931⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z7168 u116 116),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩,(R u69 Z4488 69)⟩,⟨⟨Z1077,Z5370,Z1077,Z1077⟩,⟨(R u107 Z2233 107),(R u61 (R Z6551 u28 28) 61),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3425,(R Z7801 u116 116),Z3425,Z3425⟩,Z4746⟩,⟨⟨Z1392,(R (R Z5547 u29 29) u53 53),Z1392,Z1392⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6806 u85 85),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3759,Z4889⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4933 u53 53),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1495 u85 85) u125 125),(R Z5594 u53 53),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R Z6840 u28 28),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,Z3829⟩,⟨⟨Z553,(R Z5041 u63 63),Z553,Z553⟩,⟨Z1765,(R Z5737 u63 63),Z1765,Z1765⟩,⟨(R (R Z2874 u87 87) u103 103),Z7038,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R u69 (R Z4260 u29 29) 69)⟩,⟨⟨Z800,(R Z5294 u53 53),Z800,Z800⟩,⟨Z2036,(R Z5851 u63 63),Z2036,Z2036⟩,⟨Z3246,(R (R Z7451 u28 28) u116 116),Z3246,Z3246⟩,(R u69 (R Z4576 u53 53) 69)⟩,⟨⟨(R u7 Z1146 7),Z5400,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2271 107),Z6735,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3517,Z4793⟩⟩,⟨⟨⟨Z261,Z4956,Z261,Z261⟩,⟨Z1553,Z5633,Z1553,Z1553⟩,⟨Z2652,(R Z6867 u116 116),Z2652,Z2652⟩,(R u69 Z3984 69)⟩,⟨⟨Z588,(R Z5200 u45 45),Z588,Z588⟩,⟨Z1827,(R Z5766 u45 45),Z1827,Z1827⟩,⟨(R Z2927 u116 116),(R Z7067 u77 77),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R u69 (R Z4356 u53 53) 69)⟩,⟨⟨(R u84 Z903 84),Z5320,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z2079 u72 72) u103 103),(R u61 Z5883 61),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u126 Z3306 126),(R Z7588 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R u69 Z4656 69)⟩,⟨⟨(R u121 Z1274 121),(R Z5435 u45 45),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2294,Z6757,Z2294,Z2294⟩,Z3572,Z4828⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4986,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5656,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2678,(R (R Z6895 u70 70) u101 101),Z2678,Z2678⟩,(R u69 Z4060 69)⟩,⟨⟨Z654,(R (R Z5234 u29 29) u63 63),Z654,Z654⟩,⟨Z1859,(R (R Z5785 u53 53) u63 63),Z1859,Z1859⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7096,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R u69 (R (R Z4420 u29 29) u63 63) 69)⟩,⟨⟨(R u84 Z1007 84),(R Z5344 u45 45),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2185,(R u61 Z6127 61),Z2185,Z2185⟩,⟨Z3352,(R (R Z7742 u28 28) u101 101),Z3352,Z3352⟩,(R u69 (R (R Z4720 u53 53) u63 63) 69)⟩,⟨⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5513 u29 29) u45 45),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u126 Z2394 126),Z6786,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3663,Z4865⟩⟩,⟨⟨⟨(R (R Z487 u66 66) u73 73),Z5015,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨Z1717,(R Z5703 u53 53),Z1717,Z1717⟩,⟨(R u126 Z2812 126),(R (R Z6949 u28 28) u70 70),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R u69 Z4196 69)⟩,⟨⟨(R u7 Z719 7),(R Z5269 u45 45),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1971 u101 101),(R (R Z5832 u45 45) u53 53),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z3107,(R Z7192 u28 28),Z3107,Z3107⟩,(R u69 Z4504 69)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5375,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u107 Z2239 107),(R (R u61 Z6695 61) u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3439,(R (R Z7821 u101 101) u116 116),Z3439,Z3439⟩,(R Z4750 u63 63)⟩,⟨⟨(R u84 Z1425 84),(R (R Z5560 u29 29) u45 45),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2488,Z6810,Z2488,Z2488⟩,Z3764,(R Z4893 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4938 u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u125 125),(R Z5604 u53 53),(R (R (R Z1499 u77 77) u85 85) u125 125),(R (R (R Z1499 u77 77) u85 85) u125 125)⟩,⟨(R Z2608 u116 116),Z6849,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3858⟩,⟨⟨Z564,Z5045,Z564,Z564⟩,⟨(R Z1791 u43 43),Z5741,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2878,(R Z7047 u101 101),Z2878,Z2878⟩,(R u69 Z4276 69)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5300,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z2044,(R Z5856 u63 63),Z2044,Z2044⟩,⟨(R Z3260 u125 125),(R Z7484 u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩,(R u69 (R Z4588 u63 63) 69)⟩,⟨⟨Z1191,Z5405,Z1191,Z1191⟩,⟨(R u107 Z2275 107),Z6740,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3524,Z4797⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z4965 u63 63),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R Z1579 u29 29) u63 63),Z5638,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R Z2660 u116 116),Z6874,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R u69 Z4004 69)⟩,⟨⟨Z592,(R Z5207 u63 63),Z592,Z592⟩,⟨Z1831,Z5771,Z1831,Z1831⟩,⟨(R u121 Z2952 121),(R Z7072 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R u69 (R Z4376 u29 29) 69)⟩,⟨⟨Z917,(R Z5327 u29 29),Z917,Z917⟩,⟨(R u121 Z2115 121),(R (R u61 Z5955 61) u70 70),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,(R Z7622 u101 101),Z3321,Z3321⟩,(R u69 Z4676 69)⟩,⟨⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5472 u63 63),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2345 u77 77) u101 101) u125 125),(R Z6762 u116 116),(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R (R Z2345 u77 77) u101 101) u125 125)⟩,Z3613,(R Z4834 u53 53)⟩⟩,⟨⟨⟨Z440,Z4991,Z440,Z440⟩,⟨Z1640,(R Z5671 u63 63),Z1640,Z1640⟩,⟨(R Z2691 u20 20),(R (R (R Z6920 u70 70) u77 77) u85 85),(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R u69 Z4076 69)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5240,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1869 u116 116),(R Z5817 u45 45),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z3048 121),(R Z7129 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R u69 (R Z4440 u45 45) 69)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5351 u63 63),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u107 Z2216 107),(R u61 Z6331 61),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3378,(R (R Z7752 u28 28) u116 116),Z3378,Z3378⟩,Z4734⟩,⟨⟨Z1375,(R Z5532 u29 29),Z1375,Z1375⟩,⟨Z2430,(R Z6791 u116 116),Z2430,Z2430⟩,Z3670,(R (R Z4879 u45 45) u53 53)⟩⟩,⟨⟨⟨(R Z492 u66 66),(R Z5020 u63 63),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1726,Z5710,Z1726,Z1726⟩,⟨(R u126 Z2818 126),(R (R Z6978 u70 70) u85 85),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4213⟩,⟨⟨(R u7 Z725 7),(R Z5273 u53 53),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1975 u70 70) u101 101),(R (R Z5837 u45 45) u63 63),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R Z3121 u116 116),Z7262,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R u69 (R Z4524 u45 45) 69)⟩,⟨⟨(R Z1124 u85 85),Z5379,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z2253,(R Z6716 u70 70),Z2253,Z2253⟩,⟨Z3447,(R Z7828 u116 116),Z3447,Z3447⟩,Z4774⟩,⟨⟨(R u84 Z1429 84),(R (R (R Z5565 u29 29) u45 45) u63 63),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2500,Z6817,Z2500,Z2500⟩,Z3783,Z4901⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4944 u45 45),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 Z1536 126),(R Z5613 u53 53),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2613,Z6858,Z2613,Z2613⟩,Z3862⟩,⟨⟨Z575,(R Z5052 u53 53),Z575,Z575⟩,⟨Z1819,(R Z5748 u53 53),Z1819,Z1819⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7055 u77 77),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R u69 Z4296 69)⟩,⟨⟨(R u1 Z817 1),(R Z5308 u53 53),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2050,(R Z5862 u63 63),Z2050,Z2050⟩,⟨(R u126 Z3292 126),(R (R Z7510 u85 85) u116 116),(R u126 Z3292 126),(R u126 Z3292 126)⟩,(R u69 (R Z4628 u45 45) 69)⟩,⟨⟨(R Z1205 u20 20),Z5410,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2279,Z6745,Z2279,Z2279⟩,Z3547,(R Z4812 u63 63)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z4971 u29 29) u45 45),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1592,(R Z5642 u63 63),Z1592,Z1592⟩,⟨(R Z2664 u116 116),(R (R Z6885 u70 70) u77 77),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R u69 Z4024 69)⟩,⟨⟨Z597,(R Z5221 u63 63),Z597,Z597⟩,⟨Z1835,Z5776,Z1835,Z1835⟩,⟨(R u121 Z2957 121),Z7077,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R u69 (R Z4396 u29 29) 69)⟩,⟨⟨(R u84 Z952 84),(R Z5333 u29 29),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R u61 Z5995 61),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3326,(R (R Z7645 u28 28) u85 85),Z3326,Z3326⟩,(R Z4689 u63 63)⟩,⟨⟨Z1336,(R Z5486 u45 45),Z1336,Z1336⟩,⟨(R u126 Z2380 126),(R (R Z6767 u77 77) u85 85),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3619,(R Z4845 u53 53)⟩⟩,⟨⟨⟨Z453,(R Z5004 u45 45),Z453,Z453⟩,⟨Z1655,(R Z5689 u53 53),Z1655,Z1655⟩,⟨(R (R (R Z2769 u85 85) u101 101) u125 125),(R (R (R Z6926 u70 70) u77 77) u101 101),(R (R (R Z2769 u85 85) u101 101) u125 125),(R (R (R Z2769 u85 85) u101 101) u125 125)⟩,(R u69 Z4096 69)⟩,⟨⟨(R Z701 u77 77),Z5251,(R Z701 u77 77),(R Z701 u77 77)⟩,⟨(R (R (R Z1897 u5 5) u45 45) u53 53),(R (R Z5822 u45 45) u63 63),(R (R (R Z1897 u5 5) u45 45) u53 53),(R (R (R Z1897 u5 5) u45 45) u53 53)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7136 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R u69 Z4464 69)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5363,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u107 Z2223 107),(R (R u61 Z6443 61) u116 116),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3386,(R (R Z7766 u28 28) u116 116),Z3386,Z3386⟩,Z4740⟩,⟨⟨Z1388,(R (R Z5541 u29 29) u63 63),Z1388,Z1388⟩,⟨Z2454,Z6799,Z2454,Z2454⟩,Z3713,Z4883⟩⟩,⟨⟨⟨(R Z515 u43 43),(R (R Z5032 u45 45) u53 53),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1750,(R Z5716 u63 63),Z1750,Z1750⟩,⟨(R Z2848 u53 53),(R (R Z6990 u70 70) u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩,(R u69 Z4232 69)⟩,⟨⟨Z771,(R Z5285 u45 45),Z771,Z771⟩,⟨(R u7 Z1987 7),Z5841,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3203 126),(R Z7298 u77 77),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R u69 (R Z4540 u53 53) 69)⟩,⟨⟨(R Z1128 u70 70),(R Z5391 u45 45),(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨Z2257,(R Z6720 u70 70),Z2257,Z2257⟩,Z3456,(R Z4780 u53 53)⟩,⟨⟨(R u84 Z1434 84),(R (R Z5573 u29 29) u53 53),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2506,(R Z6822 u85 85),Z2506,Z2506⟩,Z3795,(R Z4923 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4930,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1439,(R (R (R Z5583 u29 29) u53 53) u63 63),Z1439,Z1439⟩,⟨Z2560,Z6832,Z2560,Z2560⟩,Z3824⟩,⟨⟨Z547,(R Z5038 u53 53),Z547,Z547⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z5731 u45 45) u63 63),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2856,(R (R (R Z6999 u28 28) u70 70) u116 116),Z2856,Z2856⟩,(R u69 Z4248 69)⟩,⟨⟨Z780,(R Z5290 u45 45),Z780,Z780⟩,⟨(R u7 Z1996 7),(R Z5848 u53 53),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3209 126),(R (R Z7393 u77 77) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R u69 Z4564 69)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5396 u45 45) u63 63),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2262,Z6731,Z2262,Z2262⟩,Z3503,Z4789⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4949,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u126 Z1545 126),(R Z5629 u45 45),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2635 u49 49) u59 59),Z6864,(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,Z3875⟩,⟨⟨Z584,(R Z5194 u29 29),Z584,Z584⟩,⟨Z1824,(R Z5762 u45 45),Z1824,Z1824⟩,⟨Z2924,(R (R Z7062 u77 77) u101 101),Z2924,Z2924⟩,(R u69 Z4320 69)⟩,⟨⟨Z882,Z5314,Z882,Z882⟩,⟨Z2073,(R (R Z5870 u53 53) u63 63),Z2073,Z2073⟩,⟨(R u126 Z3303 126),(R Z7524 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R u69 (R Z4644 u45 45) 69)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),(R Z5417 u63 63),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2286,(R Z6752 u85 85),Z2286,Z2286⟩,Z3568,(R Z4821 u29 29)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4981,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1606,(R Z5652 u63 63),Z1606,Z1606⟩,⟨Z2672,(R Z6892 u70 70),Z2672,Z2672⟩,(R u69 Z4044 69)⟩,⟨⟨(R (R (R Z625 u5 5) u29 29) u45 45),(R Z5228 u29 29),(R (R (R Z625 u5 5) u29 29) u45 45),(R (R (R Z625 u5 5) u29 29) u45 45)⟩,⟨Z1848,(R Z5782 u63 63),Z1848,Z1848⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7089 u101 101),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R u69 (R Z4412 u29 29) 69)⟩,⟨⟨(R u84 Z1001 84),(R (R Z5339 u29 29) u63 63),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2171,(R (R u61 (R Z6063 u28 28) 61) u70 70),Z2171,Z2171⟩,⟨Z3337,(R Z7728 u116 116),Z3337,Z3337⟩,(R u69 (R Z4708 u63 63) 69)⟩,⟨⟨Z1358,(R Z5509 u29 29),Z1358,Z1358⟩,⟨(R u126 Z2390 126),(R Z6776 u77 77),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3647,Z4862⟩⟩,⟨⟨⟨Z479,(R Z5011 u63 63),Z479,Z479⟩,⟨(R u1 Z1666 1),Z5699,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2806 126),(R Z6939 u70 70),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R u69 Z4112 69)⟩,⟨⟨(R u7 Z713 7),Z5263,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1937,(R (R Z5827 u45 45) u63 63),Z1937,Z1937⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z7173 u77 77),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,(R u69 Z4492 69)⟩,⟨⟨Z1079,Z5371,Z1079,Z1079⟩,⟨(R u107 Z2236 107),(R u61 (R Z6555 u28 28) 61),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3427,Z7808,Z3427,Z3427⟩,(R Z4747 u53 53)⟩,⟨⟨Z1393,(R Z5549 u29 29),Z1393,Z1393⟩,⟨(R (R Z2480 u46 46) u64 64),Z6807,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3760,(R Z4890 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4934,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1496 u77 77) u125 125),Z5598,(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z6841 u28 28),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,Z3830⟩,⟨⟨Z555,Z5042,Z555,Z555⟩,⟨(R Z1787 u43 43),Z5738,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2875 u87 87) u103 103),(R Z7041 u85 85),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,(R u69 Z4264 69)⟩,⟨⟨Z803,Z5295,Z803,Z803⟩,⟨Z2038,(R Z5852 u63 63),Z2038,Z2038⟩,⟨Z3257,Z7461,Z3257,Z3257⟩,(R u69 Z4580 69)⟩,⟨⟨(R u7 Z1149 7),Z5401,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2272 107),Z6737,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3519,Z4794⟩⟩,⟨⟨⟨Z262,(R Z4958 u45 45),Z262,Z262⟩,⟨Z1558,(R Z5634 u53 53),Z1558,Z1558⟩,⟨Z2655,Z6868,Z2655,Z2655⟩,(R u69 Z3988 69)⟩,⟨⟨Z589,Z5201,Z589,Z589⟩,⟨Z1828,(R (R Z5767 u45 45) u63 63),Z1828,Z1828⟩,⟨Z2928,Z7069,Z2928,Z2928⟩,(R u69 Z4360 69)⟩,⟨⟨(R u84 Z905 84),Z5321,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z2080 u72 72) u103 103),(R u61 (R Z5915 u28 28) 61),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z3315,Z7601,Z3315,Z3315⟩,(R u69 (R Z4660 u53 53) 69)⟩,⟨⟨(R (R Z1282 u73 73) u81 81),Z5437,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2322,(R Z6758 u101 101),Z2322,Z2322⟩,Z3579,(R Z4830 u45 45)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4987 u53 53),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1634,(R Z5659 u53 53),Z1634,Z1634⟩,⟨Z2680,(R Z6896 u70 70),Z2680,Z2680⟩,(R u69 Z4064 69)⟩,⟨⟨Z657,Z5236,Z657,Z657⟩,⟨Z1862,Z5786,Z1862,Z1862⟩,⟨(R u121 Z3045 121),(R (R Z7108 u28 28) u85 85),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R u69 Z4424 69)⟩,⟨⟨(R u84 Z1008 84),Z5345,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2186,(R u61 (R Z6131 u28 28) 61),Z2186,Z2186⟩,⟨Z3353,(R Z7743 u28 28),Z3353,Z3353⟩,(R u69 Z4724 69)⟩,⟨⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5514 u29 29),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2401,(R Z6787 u101 101),Z2401,Z2401⟩,Z3665,(R Z4867 u63 63)⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),Z5016,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨Z1718,Z5705,Z1718,Z1718⟩,⟨(R u126 Z2813 126),(R Z6950 u70 70),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R u69 (R Z4200 u29 29) 69)⟩,⟨⟨(R u7 Z720 7),Z5270,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1972 u70 70) u101 101),(R (R Z5833 u45 45) u53 53),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R Z3118 u116 116),Z7198,(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R u69 Z4508 69)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5376,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u107 Z2240 107),(R Z6713 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3443,(R Z7822 u101 101),Z3443,Z3443⟩,Z4768⟩,⟨⟨Z1426,(R (R (R Z5562 u29 29) u45 45) u53 53),Z1426,Z1426⟩,⟨Z2489,Z6811,Z2489,Z2489⟩,Z3776,Z4895⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4939,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u126 Z1530 126),(R Z5607 u63 63),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2610 u116 116),(R Z6850 u101 101),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3859⟩,⟨⟨(R Z572 u28 28),(R Z5046 u63 63),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u107 Z1799 107),(R Z5742 u63 63),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2885,Z7048,Z2885,Z2885⟩,(R u69 (R Z4284 u45 45) 69)⟩,⟨⟨(R (R Z809 u72 72) u79 79),(R Z5302 u63 63),(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨Z2046,(R (R Z5859 u53 53) u63 63),Z2046,Z2046⟩,⟨(R Z3261 u125 125),(R Z7491 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩,(R Z4621 u45 45)⟩,⟨⟨Z1196,Z5406,Z1196,Z1196⟩,⟨(R u107 Z2276 107),Z6741,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3528,(R Z4798 u63 63)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4966 u29 29),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1580,(R Z5639 u53 53),Z1580,Z1580⟩,⟨(R Z2661 u116 116),(R Z6876 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R u69 Z4008 69)⟩,⟨⟨Z593,Z5212,Z593,Z593⟩,⟨Z1832,(R Z5773 u63 63),Z1832,Z1832⟩,⟨(R u121 Z2953 121),Z7073,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R u69 (R Z4384 u29 29) 69)⟩,⟨⟨Z932,(R Z5329 u29 29),Z932,Z932⟩,⟨(R u121 (R u107 Z2121 107) 121),(R u61 Z5963 61),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3322,(R Z7628 u116 116),Z3322,Z3322⟩,(R u69 (R Z4680 u53 53) 69)⟩,⟨⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5481 u45 45),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R (R Z2346 u77 77) u101 101) u125 125),(R Z6764 u77 77),(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R (R Z2346 u77 77) u101 101) u125 125)⟩,Z3615,Z4836⟩⟩,⟨⟨⟨Z446,Z4992,Z446,Z446⟩,⟨Z1642,(R (R Z5683 u45 45) u53 53),Z1642,Z1642⟩,⟨Z2746,(R (R (R Z6922 u28 28) u70 70) u77 77),Z2746,Z2746⟩,(R u69 Z4080 69)⟩,⟨⟨Z691,(R Z5243 u53 53),Z691,Z691⟩,⟨(R Z1870 u116 116),(R (R Z5819 u45 45) u53 53),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z3055 121),(R (R Z7131 u28 28) u101 101),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R u69 Z4448 69)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5353,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u107 Z2217 107),(R (R u61 Z6343 61) u116 116),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3382,(R (R Z7754 u28 28) u101 101),Z3382,Z3382⟩,Z4735⟩,⟨⟨Z1378,(R (R Z5534 u29 29) u45 45),Z1378,Z1378⟩,⟨(R u107 Z2433 107),Z6793,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3672,(R Z4880 u45 45)⟩⟩,⟨⟨⟨Z493,(R Z5029 u45 45),Z493,Z493⟩,⟨Z1729,Z5711,Z1729,Z1729⟩,⟨Z2821,(R (R (R Z6980 u70 70) u85 85) u116 116),Z2821,Z2821⟩,(R u69 Z4216 69)⟩,⟨⟨Z758,Z5274,Z758,Z758⟩,⟨(R Z1976 u70 70),Z5838,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R Z3123 u116 116),(R Z7288 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R u69 Z4528 69)⟩,⟨⟨(R (R Z1125 u70 70) u85 85),Z5380,(R (R Z1125 u70 70) u85 85),(R (R Z1125 u70 70) u85 85)⟩,⟨Z2254,(R Z6717 u70 70),Z2254,Z2254⟩,⟨Z3449,(R (R Z7842 u101 101) u116 116),Z3449,Z3449⟩,(R Z4776 u45 45)⟩,⟨⟨Z1430,(R (R Z5568 u29 29) u53 53),Z1430,Z1430⟩,⟨Z2501,(R Z6818 u85 85),Z2501,Z2501⟩,Z3784,(R Z4902 u63 63)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4945,Z141,Z141⟩,⟨(R u126 Z1539 126),Z5614,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2619,Z6859,Z2619,Z2619⟩,Z3863⟩,⟨⟨Z576,(R (R Z5053 u53 53) u63 63),Z576,Z576⟩,⟨Z1820,(R (R Z5749 u53 53) u63 63),Z1820,Z1820⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7056 u77 77) u85 85),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R u69 (R Z4300 u53 53) 69)⟩,⟨⟨(R u1 Z823 1),(R (R Z5309 u53 53) u63 63),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2053,Z5866,Z2053,Z2053⟩,⟨(R u126 Z3293 126),(R Z7512 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R u69 (R Z4632 u45 45) 69)⟩,⟨⟨(R u84 Z1219 84),(R Z5411 u63 63),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2281,(R Z6746 u116 116),Z2281,Z2281⟩,Z3550,(R Z4813 u29 29)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4975 u29 29) u53 53),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5644,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2667,(R Z6886 u70 70),Z2667,Z2667⟩,(R u69 Z4028 69)⟩,⟨⟨Z598,(R Z5222 u29 29),Z598,Z598⟩,⟨Z1836,Z5777,Z1836,Z1836⟩,⟨(R u121 Z2961 121),Z7078,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R u69 (R Z4400 u29 29) 69)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z5334 u29 29),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R u61 Z6023 61) u116 116),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3327,(R (R (R Z7650 u28 28) u85 85) u116 116),Z3327,Z3327⟩,(R u69 (R Z4692 u63 63) 69)⟩,⟨⟨Z1337,Z5488,Z1337,Z1337⟩,⟨(R u126 Z2382 126),(R Z6768 u77 77),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3620,(R Z4848 u63 63)⟩⟩,⟨⟨⟨Z456,Z5005,Z456,Z456⟩,⟨Z1656,(R Z5692 u63 63),Z1656,Z1656⟩,⟨(R (R (R Z2770 u85 85) u101 101) u125 125),(R (R Z6928 u70 70) u77 77),(R (R (R Z2770 u85 85) u101 101) u125 125),(R (R (R Z2770 u85 85) u101 101) u125 125)⟩,Z4097⟩,⟨⟨(R (R Z702 u70 70) u77 77),(R Z5257 u63 63),(R (R Z702 u70 70) u77 77),(R (R Z702 u70 70) u77 77)⟩,⟨Z1924,(R Z5823 u45 45),Z1924,Z1924⟩,⟨(R u121 Z3059 121),(R Z7146 u101 101),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R u69 (R Z4468 u63 63) 69)⟩,⟨⟨(R (R Z1044 u5 5) u29 29),(R Z5365 u45 45),(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,⟨(R u107 Z2224 107),(R (R u61 (R Z6455 u28 28) 61) u85 85),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3388,(R Z7792 u116 116),Z3388,Z3388⟩,Z4741⟩,⟨⟨Z1389,(R (R Z5543 u29 29) u45 45),Z1389,Z1389⟩,⟨Z2463,(R Z6800 u101 101),Z2463,Z2463⟩,Z3715,(R Z4885 u53 53)⟩⟩,⟨⟨⟨(R Z519 u43 43),(R Z5033 u45 45),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1752,(R Z5725 u45 45),Z1752,Z1752⟩,⟨(R Z2850 u63 63),(R (R Z6993 u28 28) u70 70),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R u69 Z4236 69)⟩,⟨⟨Z774,(R Z5286 u45 45),Z774,Z774⟩,⟨(R u7 Z1990 7),(R Z5842 u63 63),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3205 126),(R Z7300 u77 77),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R u69 Z4544 69)⟩,⟨⟨(R u7 Z1132 7),(R Z5392 u45 45),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2258,(R Z6724 u70 70),Z2258,Z2258⟩,Z3469,Z4782⟩,⟨⟨(R u84 Z1435 84),(R Z5575 u29 29),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2535 121),(R (R Z6823 u85 85) u101 101),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3800,Z4924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4931,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1440 84),(R (R Z5585 u29 29) u63 63),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2576,(R Z6833 u101 101),Z2576,Z2576⟩,Z3827⟩,⟨⟨Z548,Z5039,Z548,Z548⟩,⟨(R (R Z1762 u66 66) u97 97),Z5732,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2862,(R (R Z7032 u70 70) u116 116),Z2862,Z2862⟩,(R Z4249 u63 63)⟩,⟨⟨Z796,(R (R Z5291 u45 45) u63 63),Z796,Z796⟩,⟨(R u7 Z1997 7),(R (R Z5849 u53 53) u63 63),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7445 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩,(R u69 Z4568 69)⟩,⟨⟨(R u7 Z1143 7),Z5397,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2269 107),(R Z6732 u77 77),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3505,(R Z4791 u45 45)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4951 u63 63),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u126 Z1546 126),(R Z5630 u45 45),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2637 u49 49) u59 59),Z6865,(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩,Z3881⟩,⟨⟨Z585,Z5197,Z585,Z585⟩,⟨Z1825,(R (R Z5764 u45 45) u53 53),Z1825,Z1825⟩,⟨(R Z2925 u116 116),(R Z7063 u77 77),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R u69 Z4348 69)⟩,⟨⟨Z884,Z5317,Z884,Z884⟩,⟨(R Z2077 u103 103),(R (R Z5871 u53 53) u63 63),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u126 Z3304 126),(R (R Z7529 u28 28) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R u69 (R (R Z4648 u45 45) u63 63) 69)⟩,⟨⟨(R u121 Z1265 121),(R Z5425 u29 29),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2287,Z6753,Z2287,Z2287⟩,Z3569,(R Z4823 u29 29)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4983 u45 45),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5653,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2674,(R Z6893 u70 70),Z2674,Z2674⟩,(R u69 (R Z4048 u63 63) 69)⟩,⟨⟨Z652,(R (R Z5231 u29 29) u53 53),Z652,Z652⟩,⟨Z1849,(R Z5783 u53 53),Z1849,Z1849⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7090,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R u69 (R Z4416 u29 29) 69)⟩,⟨⟨(R u84 Z1002 84),Z5341,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2177,(R (R (R u61 Z6095 61) u70 70) u116 116),Z2177,Z2177⟩,⟨Z3339,(R Z7734 u28 28),Z3339,Z3339⟩,(R u69 (R Z4712 u53 53) 69)⟩,⟨⟨(R (R Z1362 u25 25) u28 28),(R Z5510 u29 29),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R u126 Z2391 126),Z6782,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3649,Z4863⟩⟩,⟨⟨⟨Z482,(R Z5013 u45 45),Z482,Z482⟩,⟨(R u1 Z1672 1),Z5700,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2807 126),(R (R Z6940 u70 70) u101 101),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R u69 Z4116 69)⟩,⟨⟨(R u7 Z714 7),Z5265,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5828 u45 45) u53 53),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z7179 u77 77),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,(R u69 Z4496 69)⟩,⟨⟨Z1082,(R Z5372 u63 63),Z1082,Z1082⟩,⟨(R u107 Z2237 107),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3428,(R Z7810 u116 116),Z3428,Z3428⟩,Z4748⟩,⟨⟨Z1421,(R (R Z5550 u29 29) u63 63),Z1421,Z1421⟩,⟨Z2482,(R Z6808 u28 28),Z2482,Z2482⟩,Z3762,Z4891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4936 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u125 125),(R Z5600 u45 45),(R (R (R Z1497 u77 77) u85 85) u125 125),(R (R (R Z1497 u77 77) u85 85) u125 125)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6843 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3832⟩,⟨⟨Z557,(R Z5043 u53 53),Z557,Z557⟩,⟨Z1788,(R Z5739 u53 53),Z1788,Z1788⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z7043 u28 28),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,(R u69 Z4268 69)⟩,⟨⟨(R (R Z805 u72 72) u79 79),Z5296,(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨Z2041,Z5854,Z2041,Z2041⟩,⟨(R Z3258 u125 125),(R Z7466 u116 116),(R Z3258 u125 125),(R Z3258 u125 125)⟩,(R u69 Z4584 69)⟩,⟨⟨Z1182,(R Z5402 u63 63),Z1182,Z1182⟩,⟨(R u107 Z2273 107),(R Z6738 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3521,(R Z4795 u53 53)⟩⟩,⟨⟨⟨Z263,Z4960,Z263,Z263⟩,⟨Z1559,Z5636,Z1559,Z1559⟩,⟨Z2658,(R Z6869 u101 101),Z2658,Z2658⟩,(R u69 (R Z3996 u29 29) 69)⟩,⟨⟨Z590,Z5202,Z590,Z590⟩,⟨Z1829,Z5768,Z1829,Z1829⟩,⟨(R Z2929 u116 116),(R Z7070 u85 85),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R u69 Z4364 69)⟩,⟨⟨Z908,Z5324,Z908,Z908⟩,⟨(R (R Z2081 u72 72) u103 103),(R u61 Z5939 61),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z3318,(R Z7612 u101 101),Z3318,Z3318⟩,(R u69 Z4668 69)⟩,⟨⟨Z1288,Z5467,Z1288,Z1288⟩,⟨(R (R Z2342 u101 101) u125 125),Z6760,(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,Z3606,Z4832⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4989,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1635,Z5666,Z1635,Z1635⟩,⟨Z2683,(R Z6897 u70 70),Z2683,Z2683⟩,(R u69 (R Z4068 u29 29) 69)⟩,⟨⟨Z663,Z5237,Z663,Z663⟩,⟨(R Z1867 u116 116),(R Z5787 u63 63),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z3046 121),(R Z7113 u85 85),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R u69 Z4428 69)⟩,⟨⟨(R u84 Z1010 84),Z5346,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2187,(R u61 Z6155 61),Z2187,Z2187⟩,⟨Z3373,(R (R Z7746 u28 28) u116 116),Z3373,Z3373⟩,(R u69 (R Z4728 u63 63) 69)⟩,⟨⟨Z1372,(R Z5516 u29 29),Z1372,Z1372⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),Z6789,(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,Z3666,(R Z4876 u45 45)⟩⟩,⟨⟨⟨(R (R Z490 u66 66) u73 73),(R Z5017 u53 53),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨Z1723,(R Z5707 u63 63),Z1723,Z1723⟩,⟨(R u126 Z2815 126),(R Z6955 u70 70),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R u69 Z4204 69)⟩,⟨⟨(R u7 Z722 7),Z5271,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1973 u70 70) u101 101),(R (R (R Z5834 u45 45) u53 53) u63 63),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R Z3119 u116 116),(R Z7200 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R u69 (R Z4512 u63 63) 69)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5377,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u107 Z2241 107),(R Z6714 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3445,Z7823,Z3445,Z3445⟩,Z4771⟩,⟨⟨Z1427,(R (R Z5563 u29 29) u45 45),Z1427,Z1427⟩,⟨Z2495,(R Z6812 u101 101),Z2495,Z2495⟩,Z3780,(R Z4897 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4941,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u126 Z1533 126),(R Z5609 u45 45),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2611,Z6856,Z2611,Z2611⟩,Z3860⟩,⟨⟨Z573,Z5048,Z573,Z573⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z5744,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨Z2888,(R Z7051 u116 116),Z2888,Z2888⟩,(R u69 Z4288 69)⟩,⟨⟨(R Z810 u72 72),Z5304,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z2047,Z5860,Z2047,Z2047⟩,⟨(R Z3263 u125 125),(R (R Z7502 u28 28) u85 85),(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R u69 (R Z4624 u45 45) 69)⟩,⟨⟨Z1197,(R Z5407 u63 63),Z1197,Z1197⟩,⟨(R u107 Z2277 107),(R Z6742 u101 101),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3531,Z4800⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z4968 u29 29),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1583,Z5640,Z1583,Z1583⟩,⟨(R Z2662 u116 116),(R Z6879 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R u69 Z4012 69)⟩,⟨⟨Z595,Z5215,Z595,Z595⟩,⟨Z1833,Z5774,Z1833,Z1833⟩,⟨(R u121 Z2955 121),Z7075,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4389 u29 29) u45 45)⟩,⟨⟨(R Z938 u20 20),(R Z5330 u29 29),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2136,(R u61 Z5979 61),Z2136,Z2136⟩,⟨Z3323,(R Z7639 u85 85),Z3323,Z3323⟩,(R u69 Z4684 69)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5482 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2347 u77 77) u101 101) u125 125),(R Z6765 u77 77),(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R (R Z2347 u77 77) u101 101) u125 125)⟩,Z3616,(R Z4837 u63 63)⟩⟩,⟨⟨⟨Z450,Z4996,Z450,Z450⟩,⟨Z1653,(R Z5684 u45 45),Z1653,Z1653⟩,⟨(R (R Z2766 u101 101) u125 125),(R (R Z6923 u70 70) u77 77),(R (R Z2766 u101 101) u125 125),(R (R Z2766 u101 101) u125 125)⟩,(R u69 Z4084 69)⟩,⟨⟨(R (R Z699 u70 70) u77 77),(R Z5246 u63 63),(R (R Z699 u70 70) u77 77),(R (R Z699 u70 70) u77 77)⟩,⟨(R (R Z1893 u5 5) u45 45),(R Z5820 u45 45),(R (R Z1893 u5 5) u45 45),(R (R Z1893 u5 5) u45 45)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7132 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R u69 Z4452 69)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5356,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u107 Z2220 107),(R (R u61 Z6395 61) u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3384,(R (R Z7761 u28 28) u116 116),Z3384,Z3384⟩,(R Z4737 u29 29)⟩,⟨⟨Z1379,(R (R Z5538 u29 29) u53 53),Z1379,Z1379⟩,⟨(R u107 Z2439 107),(R Z6794 u85 85),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3690,(R Z4881 u45 45)⟩⟩,⟨⟨⟨Z499,(R Z5030 u45 45),Z499,Z499⟩,⟨Z1731,(R Z5713 u53 53),Z1731,Z1731⟩,⟨Z2825,(R Z6983 u70 70),Z2825,Z2825⟩,(R u69 (R Z4224 u45 45) 69)⟩,⟨⟨Z764,Z5275,Z764,Z764⟩,⟨(R u7 Z1981 7),(R Z5839 u53 53),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3201 126),(R (R Z7295 u77 77) u85 85),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R u69 Z4532 69)⟩,⟨⟨(R (R Z1126 u70 70) u85 85),(R Z5381 u63 63),(R (R Z1126 u70 70) u85 85),(R (R Z1126 u70 70) u85 85)⟩,⟨Z2255,(R Z6718 u70 70),Z2255,Z2255⟩,⟨Z3452,(R Z7844 u116 116),Z3452,Z3452⟩,Z4777⟩,⟨⟨(R u84 Z1431 84),(R Z5569 u29 29),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2503,(R Z6820 u85 85),Z2503,Z2503⟩,Z3789,(R Z4903 u63 63)⟩⟩⟩,⟨⟨⟨⟨Z163,Z4946,Z163,Z163⟩,⟨(R u126 Z1541 126),(R Z5625 u45 45),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2620,(R Z6861 u116 116),Z2620,Z2620⟩,Z3864⟩,⟨⟨Z577,Z5054,Z577,Z577⟩,⟨Z1821,Z5750,Z1821,Z1821⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7058 u28 28) u77 77),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R u69 Z4304 69)⟩,⟨⟨Z864,Z5310,Z864,Z864⟩,⟨Z2067,(R Z5867 u63 63),Z2067,Z2067⟩,⟨(R u126 Z3294 126),Z7513,(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R (R Z4633 u45 45) u53 53)⟩,⟨⟨(R u84 Z1221 84),(R (R Z5414 u53 53) u63 63),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2282,(R Z6748 u77 77),Z2282,Z2282⟩,Z3563,(R Z4816 u29 29)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4977 u29 29),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1603 u79 79) u87 87),(R Z5648 u53 53),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨Z2668,(R Z6888 u70 70),Z2668,Z2668⟩,(R u69 Z4032 69)⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R Z5224 u29 29),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨Z1837,(R Z5778 u63 63),Z1837,Z1837⟩,⟨(R u121 Z2962 121),(R Z7080 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R u69 (R Z4404 u29 29) 69)⟩,⟨⟨(R u84 Z997 84),(R Z5335 u29 29),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z2160 u41 41) u58 58),(R (R u61 Z6031 61) u70 70),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3328,(R (R Z7683 u85 85) u116 116),Z3328,Z3328⟩,(R u69 (R Z4696 u53 53) 69)⟩,⟨⟨Z1339,(R Z5493 u63 63),Z1339,Z1339⟩,⟨(R u126 Z2384 126),(R Z6771 u77 77),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3642,(R Z4851 u45 45)⟩⟩,⟨⟨⟨Z459,Z5006,Z459,Z459⟩,⟨Z1657,Z5693,Z1657,Z1657⟩,⟨(R (R (R Z2771 u85 85) u101 101) u125 125),(R (R Z6934 u70 70) u85 85),(R (R (R Z2771 u85 85) u101 101) u125 125),(R (R (R Z2771 u85 85) u101 101) u125 125)⟩,(R u69 Z4100 69)⟩,⟨⟨(R (R Z703 u70 70) u77 77),Z5258,(R (R Z703 u70 70) u77 77),(R (R Z703 u70 70) u77 77)⟩,⟨Z1925,(R (R Z5824 u45 45) u53 53),Z1925,Z1925⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7147,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R u69 Z4472 69)⟩,⟨⟨(R (R (R Z1049 u5 5) u29 29) u53 53),Z5366,(R (R (R Z1049 u5 5) u29 29) u53 53),(R (R (R Z1049 u5 5) u29 29) u53 53)⟩,⟨(R u107 Z2228 107),(R (R u61 Z6527 61) u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3390,Z7798,Z3390,Z3390⟩,(R Z4743 u45 45)⟩,⟨⟨Z1390,(R Z5544 u29 29),Z1390,Z1390⟩,⟨(R (R Z2475 u46 46) u64 64),Z6803,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3754,Z4887⟩⟩,⟨⟨⟨(R u107 Z529 107),(R Z5034 u45 45),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1755,(R Z5726 u45 45),Z1755,Z1755⟩,⟨(R (R Z2851 u53 53) u63 63),(R (R Z6994 u28 28) u70 70),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,(R Z4237 u53 53)⟩,⟨⟨Z777,(R Z5287 u45 45),Z777,Z777⟩,⟨(R u7 Z1992 7),Z5844,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3206 126),(R (R Z7301 u77 77) u101 101),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R u69 Z4548 69)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5393 u45 45) u53 53),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2259,(R (R Z6725 u70 70) u101 101),Z2259,Z2259⟩,Z3498,(R Z4783 u63 63)⟩,⟨⟨Z1436,(R (R Z5576 u29 29) u63 63),Z1436,Z1436⟩,⟨(R u121 Z2538 121),(R Z6824 u85 85),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3820,Z4926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22973 ok22973)

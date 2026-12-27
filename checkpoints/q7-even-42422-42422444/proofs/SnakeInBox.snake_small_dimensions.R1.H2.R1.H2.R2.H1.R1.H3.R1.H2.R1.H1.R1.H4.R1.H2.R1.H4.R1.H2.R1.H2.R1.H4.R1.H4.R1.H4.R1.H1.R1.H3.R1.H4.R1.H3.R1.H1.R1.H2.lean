import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s37738 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342697) (lf 286739) (lf 286739)) (node (lf 57727649128487) (lf 7896161321232462676012) (lf 57727649128487) (lf 57727649128487)) (node (lf 127008023044291) (lf 1103466580228128776) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 7231862349700968775702) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 663601) (lf 125353386082368) (lf 663601) (lf 663601)) (node (lf 8707709976289488437388) (lf 9150666023434607001652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107603027) (lf 1103500667773452336) (lf 6107603027) (lf 6107603027)) (node (lf 7584161841) (lf 8191147090228696973344) (lf 7584161841) (lf 7584161841))) (node (node (lf 14563844233) (lf 981870486714056732) (lf 14563844233) (lf 14563844233)) (node (lf 93694038668630720082395158) (lf 9150639005135377612858) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 136903762043093) (lf 7969741112153366380552) (lf 136903762043093) (lf 136903762043093)) (node (lf 134156258083004) (lf 828753596270444582) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 12819095703) (lf 1116994970222805032) (lf 12819095703) (lf 12819095703)) (node (lf 12819325111) (lf 8855401042256591503444) (lf 12819325111) (lf 12819325111)) (node (lf 1843297) (lf 8560036924712169029644) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 972888576092667978) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3539315) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678565896) (lf 9150666019036560490540) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127557845958792) (lf 1103483073171226636) (lf 127557845958792) (lf 127557845958792)) (node (lf 66528037642341) (lf 7969822184643240591382) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46731190509587) (lf 1080989263955099748) (lf 46731190509587) (lf 46731190509587)) (node (lf 131953275027628) (lf 8633995060882726027318) (lf 131953275027628) (lf 131953275027628)) (node (lf 48933972254741) (lf 1103500669518282826) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 1044923081460154400) (lf 2007251) (lf 2007251))) (node (node (lf 1270064576834265106) (lf 9150539909450900865052) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9076626847213796245654) (lf 1053958868151468096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 8191327221019652587528) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 972870983906623530) (lf 3318163) (lf 3318163))) (node (node (lf 12013838499) (lf 1080980466318344232) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 9150621005030519259220) (lf 5033746499) (lf 5033746499)) (node (lf 123709958095008) (lf 972854491232206860) (lf 123709958095008) (lf 123709958095008)) (lf 3227973))) (node (node (node (lf 1630343) (lf 1080949681536499740) (lf 1630343) (lf 1630343)) (node (lf 837765199746654370) (lf 981883680853590068) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 981897982156300482) (lf 1103473178237517846) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1117024664621465828) (lf 6493974574551758274586) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 99516339626117) (lf 6715389547731715719196) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 8855446061760190873654) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 7969624018563054534664) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 6789194542823244169252) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236557) (lf 9150638988642703196188) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 1026943867054456896) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253801626) (lf 8191020978444014092300) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326231) (lf 8191327243009885143088) (lf 3326231) (lf 3326231))) (node (node (lf 99517413499043) (lf 1080989262411497512) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940565910645915652) (lf 8855491115348650704982) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8634112179769926238370) (lf 6125039689778361270292) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375445))) (node (node (node (lf 1302663) (lf 963869285364187188) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 8634040095779488186420) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 1103500666699710496) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177933) (lf 972862187813601306) (lf 16175177933) (lf 16175177933))) (node (node (lf 118209782145171) (lf 9150395794262824747036) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996995733) (lf 1053944574500143162) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571222) (lf 7969714090555602108424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121032793) (lf 7305793448880598712356) (lf 8121032793) (lf 8121032793))) (node (node (lf 121506840682637) (lf 963869282075574312) (lf 121506840682637) (lf 121506840682637)) (node (lf 855787295844221098) (lf 9150539935839179931724) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1576312652513886294) (lf 6493974566855176880140) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3457321) (lf 1044939574134571070) (lf 3457321) (lf 3457321))) (node (node (lf 1324114368224616482) (lf 8633895976193365557292) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 125907840311429) (lf 8855464099248444571744) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497435301) (lf 7231952420594004721684) (lf 130307497435301) (lf 130307497435301)) (lf 3539291)))) (node (node (node (node (lf 1106053) (lf 3457387) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 8412679162496524402732) (lf 31339370061861) (lf 31339370061861)) (node (lf 13356277897) (lf 1103475376321282056) (lf 13356277897) (lf 13356277897)) (node (lf 1108013067185963174) (lf 8191102048734865047574) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1812127763) (lf 136348502523968) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 8855274924974350483510) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 1103490772705525816) (lf 14430150867) (lf 14430150867)) (node (lf 16175169712) (lf 8560118000500578123808) (lf 16175169712) (lf 16175169712))) (node (node (lf 14564139169) (lf 1053928081825726492) (lf 14564139169) (lf 14564139169)) (node (lf 93696104730989123407757334) (lf 981896874993221696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272279) (lf 6789194527430081380360) (lf 15101272279) (lf 15101272279)) (node (lf 16510599358) (lf 828753598283710502) (lf 16510599358) (lf 16510599358))) (node (node (lf 53330676293661) (lf 119852807749672) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819292319) (lf 8855419056655101018196) (lf 12819292319) (lf 12819292319)) (node (lf 6510338129) (lf 7453277316283856453644) (lf 6510338129) (lf 6510338129)) (node (lf 3359035) (lf 1044953867785797712) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 1342130966965354539) (lf 8264961099116549947444) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1486237360156401730) (lf 1103469879568367636) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 13282196226605860044900) (lf 8560145016600784257046) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10182836931262867980292) (lf 1117024658043895920) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691421747) (lf 9150539923744552026166) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 1103503968992739416) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023603) (lf 6494001601647080685604) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 8265123215508996046876) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772813353) (lf 1008923970718318656) (lf 31339772813353) (lf 31339772813353)) (node (lf 1558297154224275482) (lf 5903624713299868942348) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178761) (lf 8560118009296671146032) (lf 3178761) (lf 3178761))) (node (node (lf 15235080355) (lf 1026938369496236072) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 8265123247394833252438) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 5903633724897170210836) (lf 6913040483) (lf 6913040483)) (lf 3211591))) (node (node (node (lf 1155085) (lf 9060220968) (lf 1155085) (lf 1155085)) (node (lf 1053944579064422562) (lf 1053941275965259828) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053962173398212802) (lf 1103509462121775126) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1630361895557480490) (lf 7969714100451206758426) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7822230220957683957892) (lf 8412490002516081475612) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 9150611981338590085174) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 6051198663690790535176) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040055) (lf 792723699739787300) (lf 2040055) (lf 2040055))) (node (node (lf 1279039888305635340) (lf 94562295316520) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576050203) (lf 1117015860944044096) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 5903633720499123699724) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 8560145035292481929272) (lf 3391773) (lf 3391773))) (node (node (lf 125906229502117) (lf 1080992560946429992) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543875) (lf 8486511200076538052698) (lf 15369543875) (lf 15369543875)) (node (lf 57731139018789) (lf 720657309608706068) (lf 57731139018789) (lf 57731139018789)) (lf 3490133))) (node (node (node (lf 1695903) (lf 100064618348598) (lf 1695903) (lf 1695903)) (node (lf 130303739125925) (lf 9150566944242804670516) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062962225558880396) (lf 1103490771363348516) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906480301) (lf 6789140497428692369440) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416376981) (lf 8633895967397272535068) (lf 12416376981) (lf 12416376981)) (node (lf 101716973625493) (lf 8265096210403906191418) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 6493992579054663139336) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 6789167522324991524902) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8117288054694580748428) (lf 1053941275965161512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 855786745484361882) (lf 8412724216084984234060) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321435) (lf 720652911562194956) (lf 15101321435) (lf 15101321435)) (node (lf 3375405) (lf 8560199085085080240196) (lf 3375405) (lf 3375405))) (node (node (lf 127005875364007) (lf 918828887084367916) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687883331) (lf 8855491120846208843872) (lf 56630687883331) (lf 56630687883331)) (node (lf 9003074083391570215076) (lf 1044916484390387732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 8412724198492798189612) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638143173) (lf 1103490769484300296) (lf 15638143173) (lf 15638143173)) (node (lf 1108012517094375590) (lf 7305703369191469744150) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161191059) (lf 1080980467862077524) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 963870381587300406) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1103503966845255736) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 882793493264105504) (lf 974931) (lf 974931))) (node (node (lf 972878685320429716) (lf 8633995046589074866204) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 101717107859607) (lf 1053954470104891456) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 7969786148149640167432) (lf 15101272277) (lf 15101272277)) (node (lf 991329) (lf 8191327237512327004198) (lf 991329) (lf 991329))) (node (node (lf 15100813469) (lf 128649974513704) (lf 15100813469) (lf 15100813469)) (node (lf 35738356162593) (lf 8634085149367948017748) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 7453313345080875483148) (lf 53332287299617) (lf 53332287299617)) (lf 3522875))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 129204361732267) (lf 9150404814656219037748) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509478091) (lf 1103483073708097556) (lf 129206509478091) (lf 129206509478091)) (node (lf 15638257893) (lf 8560199059796312801302) (lf 15638257893) (lf 15638257893))) (node (node (lf 14295408787) (lf 85766202261532) (lf 14295408787) (lf 14295408787)) (node (lf 3959873587) (lf 8855401025763917086774) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 5682227753418909384712) (lf 117112149942421) (lf 117112149942421)) (node (lf 1108019663920054450) (lf 7305658340891777351716) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120409073868947) (lf 8855446047466539712540) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136297) (lf 1080981565829988416) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610379350171) (lf 6493920523659648335884) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195157) (lf 891809488611885104) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 1026940568519524392) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 8486511197877514797142) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 675621315348185108) (lf 15772459235) (lf 15772459235)) (lf 3162443))) (node (node (node (lf 112710479093893) (lf 123154362794024) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 8633995059783214399540) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1103472079396962336) (lf 42336231399437) (lf 42336231399437)) (node (lf 129758144315562) (lf 6494019610548032061466) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 1252047979033059346) (lf 810733699129049116) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1387139475112869908) (lf 9150639002936354357302) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 103367511432038939215151126) (lf 6051207670890045292552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023655) (lf 7010591500505180471332) (lf 2023655) (lf 2023655))) (node (node (lf 88521223397517) (lf 1008900880973791272) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414162721943142426) (lf 1117018059967332416) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305037) (lf 6272586616372495335436) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 891813888671662136) (lf 3178789) (lf 3178789))) (node (node (lf 1026919682631049378) (lf 7896017206044386557996) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14295867589) (lf 8486529214475047567450) (lf 14295867589) (lf 14295867589)) (node (lf 1603336999258325028) (lf 6493992585651732906004) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211609))) (node (node (node (lf 270349) (lf 1116992772206690358) (lf 270349) (lf 270349)) (node (lf 103915728511117) (lf 9150593965840568942644) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 1103490771497566246) (lf 13893198023) (lf 13893198023)) (node (lf 201218144985190) (lf 6494001599448057430048) (lf 201218144985190) (lf 201218144985190))) (node (node (lf 14563942551) (lf 8264979100320919928860) (lf 14563942551) (lf 14563942551)) (node (lf 9002839869819446395028) (lf 8265123232001670463546) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769429) (lf 7969732104954111623176) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521802424) (lf 7305703377987562766374) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8117414157133615890572) (lf 963870381587218472) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058221) (lf 9150611993433217990732) (lf 12685058221) (lf 12685058221)) (node (lf 15101321423) (lf 7453223273088327909388) (lf 15101321423) (lf 15101321423)) (node (lf 3375413) (lf 1044942873072304196) (lf 3375413) (lf 3375413))) (node (node (lf 1035927981531652230) (lf 1008900880973955116) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179227241136199) (lf 9150621013826612281444) (lf 179227241136199) (lf 179227241136199)) (node (lf 61029942616103) (lf 720658409120333846) (lf 61029942616103) (lf 61029942616103)) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 8855464070661142249516) (lf 57727649128457) (lf 57727649128457)) (node (lf 127557845958852) (lf 1103503963624030216) (lf 127557845958852) (lf 127557845958852)) (node (lf 57731273498665) (lf 8560081966206000955414) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12013756563) (lf 1117012563415990362) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 1035927976698970166) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 134703328395332) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 8560181050895361425440) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 8265096193911231774748) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 981901273039798336) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777877) (lf 8560117987306438590472) (lf 1777877) (lf 1777877)) (node (lf 794689) (lf 8560081977201117233194) (lf 794689) (lf 794689))) (node (node (lf 2885984291) (lf 1080976068271767592) (lf 2885984291) (lf 2885984291)) (node (lf 11806208975238511067168) (lf 8855464092651374805076) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 123710025179297) (lf 882782500161093644) (lf 123710025179297) (lf 123710025179297)) (lf 3440961))) (node (node (node (lf 13221798021) (lf 85770966990876) (lf 13221798021) (lf 13221798021)) (node (lf 102816082649251) (lf 9150422829054728552500) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416439491) (lf 1103500665894404116) (lf 120410416439491) (lf 120410416439491)) (node (lf 136905372803301) (lf 972859990266806294) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14295474325) (lf 1026906483658653724) (lf 14295474325) (lf 14295474325)) (node (lf 12148170915) (lf 8634058111277509328950) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406036) (lf 6493884492663606050824) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007221) (lf 8191102056431446442020) (lf 2007221) (lf 2007221))) (node (node (lf 981886983818403986) (lf 9150611967044938924060) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524816023593) (lf 1035947767908483136) (lf 66524816023593) (lf 66524816023593)) (node (lf 122610245001371) (lf 7305577262904345001996) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 8560199074089963962416) (lf 3211543) (lf 3211543))) (node (node (lf 55528894308389) (lf 1035951066443415592) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 8855464093750886432854) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 7231817312605183361044) (lf 15504007363) (lf 15504007363)) (lf 3440973))) (node (node (node (lf 112160656171140) (lf 136348502523944) (lf 112160656171140) (lf 112160656171140)) (node (lf 1351104630041640972) (lf 9150539922645040398388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793849541) (lf 1103486373048336416) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726117) (lf 7010591495007622332442) (lf 15906726117) (lf 15906726117))) (node (node (lf 14429642899) (lf 8412526031313100505116) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447603) (lf 963872580610555962) (lf 103916265447603) (lf 103916265447603)) (node (lf 122609976533143) (lf 6051225685288554807304) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 828752496758816804) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230797) (lf 819754091852234792) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399583387) (lf 1080992560946430016) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832738461) (lf 693631313797922828) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 8191327247407931654200) (lf 3309863) (lf 3309863))) (node (node (lf 1026919682631049348) (lf 8855247897879028072492) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14295801989) (lf 9150621008329054142554) (lf 14295801989) (lf 14295801989)) (node (lf 125909316706469) (lf 6789194534027151147028) (lf 125909316706469) (lf 125909316706469)) (lf 3391835))) (node (node (node (lf 401417) (lf 116557292929088) (lf 401417) (lf 401417)) (node (lf 8707709976289488486564) (lf 8634112153373526245428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192781) (lf 134701583564842) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 7231916398394055458848) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805747849) (lf 9150422815860589019164) (lf 10805747849) (lf 10805747849)) (node (lf 34638441930791) (lf 8855446063959214129210) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549304248956297302) (lf 6789149491433807593480) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2007229) (lf 8560081975002093977638) (lf 2007229) (lf 2007229))) (node (node (lf 14966595743) (lf 1116992771199516712) (lf 14966595743) (lf 14966595743)) (node (lf 1564735) (lf 9150639015030982262860) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 6494001588452941152268) (lf 14967070879) (lf 14967070879)) (node (lf 3506485) (lf 1044943972181082182) (lf 3506485) (lf 3506485))) (node (node (lf 22542605918217) (lf 1080958476085624876) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430101703) (lf 9150666050922397696102) (lf 14430101703) (lf 14430101703)) (node (lf 108203214782563847118798886) (lf 6125057705276382412822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359079))))) (node (node (node (node (node (lf 548883) (lf 3359083) (lf 548883) (lf 548883)) (node (lf 31338833174537) (lf 8265096202707324796972) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466157489704943750) (lf 1103469878763061256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127008828350631) (lf 738672807629848598) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1204243) (lf 126452897726528) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 837769590544482358) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1103509463866605616) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856689) (lf 8560081971703559094304) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14564139157) (lf 1008892084880932892) (lf 14564139157) (lf 14564139157)) (node (lf 93696104730989123407855654) (lf 9150666026733141884986) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384981) (lf 8560036922513145774088) (lf 14564384981) (lf 14564384981)) (node (lf 16577716415) (lf 7969822193439333613606) (lf 16577716415) (lf 16577716415))) (node (node (lf 14966579351) (lf 112155286831144) (lf 14966579351) (lf 14966579351)) (node (lf 12819325103) (lf 9150548947436481200212) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018385) (lf 7231889365801174908940) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522871) (lf 1044946171204337738) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 819754092523339828) (lf 1400875) (lf 1400875)) (node (lf 127557845942408) (lf 134699570298892) (lf 127557845942408) (lf 127557845942408)) (node (lf 62129454227497) (lf 7231979443291280621590) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 46732801122323) (lf 1117018060974129252) (lf 46732801122323) (lf 46732801122323)) (node (lf 16107577518) (lf 9150503894947532996662) (lf 16107577518) (lf 16107577518)) (node (lf 1531272257522516036) (lf 134704670638160) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007219) (lf 87968312852512) (lf 2007219) (lf 2007219))) (node (node (lf 102815008792731) (lf 8043744272225569259548) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653868811560468630) (lf 1080980466318344256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040025) (lf 8560262102494514708488) (lf 2040025) (lf 2040025)) (node (lf 3326211) (lf 8560262121186212380714) (lf 3326211) (lf 3326211))) (node (node (lf 15235063971) (lf 1117009263874179112) (lf 15235063971) (lf 15235063971)) (node (lf 6644359235) (lf 8855491114249139077204) (lf 6644359235) (lf 6644359235)) (node (lf 123709958062240) (lf 999876089399083020) (lf 123709958062240) (lf 123709958062240)) (lf 3260741))) (node (node (node (lf 1122313) (lf 1116978478555529244) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438178) (lf 1008905279020466228) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1053955576194228418) (lf 1103483073842315286) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1925227) (lf 6789122479731647971354) (lf 1925227) (lf 1925227))) (node (node (lf 117108525670533) (lf 774704902110019612) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 9150593966940080570422) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587207) (lf 8559919828922833928200) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 7231916400593078714404) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 9150666010240467468316) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 1035951066443415616) (lf 16711622837) (lf 16711622837)) (node (lf 990912328639266970) (lf 8559955859918876213260) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162395) (lf 8560262124484747264048) (lf 3162395) (lf 3162395))) (node (node (lf 125905692565667) (lf 1117018059967332392) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940565911115702276) (lf 9150639020528540401750) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1876069) (lf 6493974571253223391252) (lf 1876069) (lf 1876069)) (lf 3391829))) (node (node (node (lf 1433735) (lf 1035926879402246196) (lf 1433735) (lf 1433735)) (node (lf 130304007577771) (lf 9150548929844295155764) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793800333) (lf 1103503965234642976) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177901) (lf 999883785980477466) (lf 16175177901) (lf 16175177901))) (node (node (lf 7896026205551422750854) (lf 819740898383806492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 99517816152213) (lf 1080966172667019322) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 8560009900915381501960) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8120901689) (lf 891802891542118436) (lf 8120901689) (lf 8120901689))) (node (node (lf 103914386137229) (lf 981883680853491752) (lf 103914386137229) (lf 103914386137229)) (node (lf 855787295844221082) (lf 8855401037858544992332) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 192420978090070) (lf 6789122472035066576908) (lf 192420978090070) (lf 192420978090070)) (node (lf 3522857) (lf 8560262132181328658494) (lf 3522857) (lf 3522857))) (node (node (lf 1324114369164148775) (lf 9150404810258172526636) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 125908377182341) (lf 9150612004428334268512) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041039229124) (lf 7453313349478921994260) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3506539) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 8855401020266358947884) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638143175) (lf 1103478674856214536) (lf 15638143175) (lf 15638143175)) (node (lf 1044962122311188646) (lf 6494019608349008805910) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10134659219) (lf 1117004866834595916) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 9150422830154240180278) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 1103492971728814136) (lf 14698586323) (lf 14698586323)) (node (lf 16175136944) (lf 855771895499833376) (lf 16175136944) (lf 16175136944))) (node (node (lf 14564139145) (lf 1080949679992602652) (lf 14564139145) (lf 14564139145)) (node (lf 101717107957927) (lf 1008918473160097856) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885015) (lf 7305703361494888349704) (lf 16711885015) (lf 16711885015)) (node (lf 1818814) (lf 7305766428382346068006) (lf 1818814) (lf 1818814))) (node (node (lf 10805829789) (lf 123151745286184) (lf 10805829789) (lf 10805829789)) (node (lf 860289795624386718) (lf 9150566961834990714964) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332689952801) (lf 792710505600253964) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391803) (lf 8560289168072744091736) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966965346338) (lf 8412535051706494795828) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1486246156249423938) (lf 1103472078591655956) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 13282196226605860044840) (lf 855766399954960406) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10182981046450943836164) (lf 774704900767809564) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959857203) (lf 8265105215404137693238) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 134704670818392) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 6789149506826970382372) (lf 1859795) (lf 1859795))) (node (node (lf 120409073885339) (lf 9150566931048665137180) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279136309) (lf 1026938369496236096) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224209946) (lf 6051198665889813790732) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211529) (lf 828759095841849392) (lf 3211529) (lf 3211529))) (node (node (lf 12013887651) (lf 1080981565829988392) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 8855419057754612645974) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 6493929535256949604372) (lf 7181475939) (lf 7181475939)) (lf 3260743))) (node (node (node (lf 5167620109) (lf 112159246352424) (lf 5167620109) (lf 5167620109)) (node (lf 1417261) (lf 1080962874132135988) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1103469879971020826) (lf 1679437) (lf 1679437)) (node (lf 129207851638955) (lf 6125057707475405668378) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1237015) (lf 8486276978811053899804) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 8634112154473037873206) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 6124985639985762959368) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 7969786163542802956324) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279038238836817932) (lf 954857684640038952) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 32439015923739) (lf 1035953265466703936) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853197) (lf 675616915288408076) (lf 14832853197) (lf 14832853197)) (node (lf 3440925) (lf 7453367412465659838520) (lf 3440925) (lf 3440925))) (node (node (lf 125905692565637) (lf 1117021358502264872) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289283) (lf 8634085152666482901082) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339076) (lf 7969714097152671875092) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3539285))) (node (node (node (lf 1695919) (lf 1008906381149601846) (lf 1695919) (lf 1695919)) (node (lf 103915460059277) (lf 8412724202890844700724) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062970472097464460) (lf 134701180911652) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855504637150434525356) (lf 738678305187987488) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14563860629) (lf 9150404801462079504412) (lf 14563860629) (lf 14563860629)) (node (lf 103915996881045) (lf 8412670162993851039802) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 6789140484234552836104) (lf 53332287348821) (lf 53332287348821)) (node (lf 136904835801273) (lf 7969759143044550311974) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8117414157133615939732) (lf 1080962874132037672) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107381) (lf 8634085144969901506636) (lf 12685107381) (lf 12685107381)) (node (lf 123710025162959) (lf 7969714092754625363980) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440941) (lf 972885277557784644) (lf 3440941) (lf 3440941))) (node (node (lf 819750800901554310) (lf 954857684640202796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 179226167271490) (lf 9150639026026098540640) (lf 179226167271490) (lf 179226167271490)) (node (lf 9003074085041038983332) (lf 8560262109091584475156) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 8634085127377715462188) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564237449) (lf 1103492968507588616) (lf 14564237449) (lf 14564237449)) (node (lf 1908841) (lf 7453277321781414592534) (lf 1908841) (lf 1908841))) (node (node (lf 10403111059) (lf 1117009264881107028) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 981884780365217846) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134467) (lf 1103509464403476536) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 7969876233336327274528) (lf 974899) (lf 974899))) (node (node (lf 972878684649324680) (lf 9150503880653881835548) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 135802102669479) (lf 1080976068271767616) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930389) (lf 8560081958509419560968) (lf 136904298930389) (lf 136904298930389)) (node (lf 991297) (lf 8560262118987189125158) (lf 991297) (lf 991297))) (node (node (lf 123156108132508) (lf 131948912050216) (lf 123156108132508) (lf 123156108132508)) (node (lf 4362592289) (lf 8855446078252865290324) (lf 4362592289) (lf 4362592289)) (node (lf 6510288929) (lf 828739302619283468) (lf 6510288929) (lf 6510288929)) (lf 3162431))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431523) (lf 837768491032854580) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 1103486372243030036) (lf 120410282221763) (lf 120410282221763)) (node (lf 136905372803303) (lf 1044917583902015510) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 99516339626131) (lf 918820090991149084) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405347) (lf 9150548930943806783542) (lf 3691405347) (lf 3691405347)) (node (lf 119311307415701) (lf 5903588682303826657288) (lf 119311307415701) (lf 119311307415701)) (node (lf 2040053) (lf 7453232293481722200100) (lf 2040053) (lf 2040053))) (node (node (lf 837756402579759250) (lf 9150593952646429409308) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953542185) (lf 1117010363385823296) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733373595) (lf 6789068428839538032652) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227925) (lf 7969885249331675054128) (lf 3227925) (lf 3227925))) (node (node (lf 29140078370853) (lf 1080983764853276712) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161633475) (lf 8855446079352376918102) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 6051225691885624573972) (lf 15369789635) (lf 15369789635)) (lf 3195211))) (node (node (node (lf 112711552835717) (lf 125353386082344) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 9150503893848021368884) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1103473178908606496) (lf 44535388872717) (lf 44535388872717)) (node (lf 1062978719843958954) (lf 765696604417376282) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 152837888065559) (lf 7527082315773431414812) (lf 152837888065559) (lf 152837888065559)) (node (lf 11363446580124630417428) (lf 9150666024534118629430) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610110881943) (lf 6124994647185017716744) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023639) (lf 7231952429390097743908) (lf 2023639) (lf 2023639))) (node (node (lf 86322065875085) (lf 1026915279751708712) (lf 86322065875085) (lf 86322065875085)) (node (lf 105016045559987) (lf 1053968763756265536) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101304989) (lf 6789095450437302304780) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 909828285167910968) (lf 3195173) (lf 3195173))) (node (node (lf 1026915284114751620) (lf 8043591158634331406380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369609413) (lf 8855464095949909688410) (lf 15369609413) (lf 15369609413)) (node (lf 1603338648727093284) (lf 6494001592850987663380) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3277145))) (node (node (node (lf 401421) (lf 102263641604154) (lf 401421) (lf 401421)) (node (lf 103915460010125) (lf 8634103146174271488052) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 134701315129382) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 6789149504627947126816) (lf 1974385) (lf 1974385))) (node (node (lf 12416376969) (lf 8486340029205837201436) (lf 12416376969) (lf 12416376969)) (node (lf 9002857884217955877012) (lf 9150566947541339553850) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691900407449987498068) (lf 8191093033839028895752) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1121530463204868280) (lf 7453277330577507614758) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10805829787) (lf 1026920777309929512) (lf 10805829787) (lf 10805829787)) (node (lf 12685058205) (lf 8634112166567665778764) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 7969732107153134878732) (lf 15101321375) (lf 15101321375)) (node (lf 3391797) (lf 909835981749305414) (lf 3391797) (lf 3391797))) (node (node (lf 8486322024707295297670) (lf 1026915279751872556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893165251) (lf 9150639028225121796196) (lf 13893165251) (lf 13893165251)) (node (lf 57731273252903) (lf 7969714098252183502870) (lf 57731273252903) (lf 57731273252903)) (lf 3457381)))) (node (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 57728185999369) (lf 9150611975841031946284) (lf 57728185999369) (lf 57728185999369)) (node (lf 118760544960648) (lf 134699302109192) (lf 118760544960648) (lf 118760544960648)) (node (lf 66528037642343) (lf 792716005171658774) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161240211) (lf 1035951068658057312) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446953) (lf 1053942375476887606) (lf 62126769446953) (lf 62126769446953)) (node (lf 8043744303020015894674) (lf 1103500669115629636) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1666396739890462770) (lf 909815091028377632) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 50031738724379) (lf 8412670146501176623132) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322663) (lf 1008922871206674496) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885013) (lf 7453367386077380771848) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 7010591503803715354666) (lf 3162371) (lf 3162371))) (node (node (lf 2886000675) (lf 1117004865827602472) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 9150611997831264501844) (lf 1597507) (lf 1597507)) (node (lf 123709890961569) (lf 891789697402585100) (lf 123709890961569) (lf 123709890961569)) (lf 3547567))) (node (node (node (lf 1122439) (lf 85770967187484) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 918833285130879028) (lf 129204361715875) (lf 129204361715875)) (node (lf 129206509461699) (lf 1103509461987557396) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175145189) (lf 1044917584304865302) (lf 16175145189) (lf 16175145189))) (node (node (lf 12147925125) (lf 1080949679992406044) (lf 12147925125) (lf 12147925125)) (node (lf 12148170899) (lf 8855419040162426601526) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 7231754255613330292744) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 8560036937906308562980) (lf 2023543) (lf 2023543))) (node (node (lf 981886983952621714) (lf 8634112140179386712092) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11511056563710617616424) (lf 1053962166686400576) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 120410684874907) (lf 7453151215494289850380) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 972874282441506864) (lf 3227927) (lf 3227927))) (node (node (lf 55528894341157) (lf 1080987063388209192) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 9150611998930776129622) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 693635711844433940) (lf 15504007331) (lf 15504007331)) (lf 3457357))) (node (node (node (lf 112161729912964) (lf 94567060209708) (lf 112161729912964) (lf 112161729912964)) (node (lf 1351106279510409228) (lf 8265105214304626065460) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886871749) (lf 1103489671583268896) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 882790194729222170) (lf 15906726093) (lf 15906726093))) (node (node (lf 12282224791) (lf 8486313007608072929308) (lf 12282224791) (lf 12282224791)) (node (lf 101716973740197) (lf 981886979388473402) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068439) (lf 6051252706886319079432) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577650871) (lf 7969822192339821985828) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223348365) (lf 98960341893160) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276715) (lf 1117021358502264896) (lf 105015911276715) (lf 105015911276715)) (node (lf 8265136760400524181660) (lf 7969687071156861091852) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326247) (lf 8560262128882793775160) (lf 3326247) (lf 3326247))) (node (node (lf 1368103) (lf 9150395803058917769260) (lf 1368103) (lf 1368103)) (node (lf 15369543813) (lf 9150639022727563657306) (lf 15369543813) (lf 15369543813)) (node (lf 130307766132933) (lf 7305703368091958116372) (lf 130307766132933) (lf 130307766132933)) (lf 3440987))) (node (node (node (lf 663561) (lf 117656804573248) (lf 663561) (lf 663561)) (node (lf 8707655931444491223180) (lf 9150620987438333214772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7583965261) (lf 1103500667370799146) (lf 7583965261) (lf 7583965261)) (node (lf 7584211025) (lf 7305703374689027883040) (lf 7584211025) (lf 7584211025))) (node (node (lf 12416458901) (lf 918820090991345692) (lf 12416458901) (lf 12416458901)) (node (lf 34638441930775) (lf 9150593969139103825978) (lf 34638441930775) (lf 34638441930775)) (node (lf 1549304248956297300) (lf 7305658325498614562824) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 1941725) (lf 7231952430489609371686) (lf 1941725) (lf 1941725))) (node (node (lf 10671579287) (lf 102258876825640) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244535) (lf 9150666036628746534988) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967038159) (lf 6789149493632830849036) (lf 14967038159) (lf 14967038159)) (node (lf 3522869) (lf 8191327255104513048646) (lf 3522869) (lf 3522869))) (node (node (lf 57727112241189) (lf 1116987273641459756) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 9150666053121420951658) (lf 15503843527) (lf 15503843527)) (node (lf 108203214755541699262988326) (lf 6493992586751244533782) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408231))))) (node (node (node (node (node (lf 548899) (lf 3391851) (lf 548899) (lf 548899)) (node (lf 57728185999399) (lf 8634031084182186917932) (lf 57728185999399) (lf 57728185999399)) (node (lf 14564253893) (lf 1103472077786349576) (lf 14564253893) (lf 14564253893)) (node (lf 135805189808295) (lf 6494001593950499291158) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1543675923) (lf 128651921014848) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 8264979114614571089974) (lf 11879702695) (lf 11879702695)) (node (lf 6107586627) (lf 1103486374658949176) (lf 6107586627) (lf 6107586627)) (node (lf 16175169768) (lf 792721502729797664) (lf 16175169768) (lf 16175169768))) (node (node (lf 12416458889) (lf 1026906483658850332) (lf 12416458889) (lf 12416458889)) (node (lf 93696104730989123407855638) (lf 954875276826345536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 6494019600652427411464) (lf 15101272279) (lf 15101272279)) (node (lf 2015454) (lf 8191183122324250886182) (lf 2015454) (lf 2015454))) (node (node (lf 14966841503) (lf 116553870213160) (lf 14966841503) (lf 14966841503)) (node (lf 12819325087) (lf 8265123246295321624660) (lf 12819325087) (lf 12819325087)) (node (lf 6510338137) (lf 8560054939110678544396) (lf 6510338137) (lf 6510338137)) (node (lf 3178809) (lf 8560262138778398425162) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 7822239241346715402292) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 1103464382010146836) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 7305766419586253045782) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 46732801187861) (lf 1080990363466727526) (lf 46732801187861) (lf 46732801187861)) (node (lf 16107577516) (lf 8265096208204882935862) (lf 16107577516) (lf 16107577516)) (node (lf 1531272257522515988) (lf 134705073340496) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023651) (lf 8560262115688654241824) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 8265105201110486532124) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515577) (lf 1117009263874179136) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 5534689831825006821388) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 7453313364872084783152) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 981902372551442472) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 9150639019429028773972) (lf 13356277955) (lf 13356277955)) (node (lf 123709823844512) (lf 1044912086343876620) (lf 123709823844512) (lf 123709823844512)) (lf 3342661))) (node (node (node (lf 145138219294724) (lf 98965106622504) (lf 145138219294724) (lf 145138219294724)) (node (lf 1053944579064430763) (lf 1026919677798383668) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1053962173398221003) (lf 134700241387542) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 61030076604459) (lf 7231844337501482516506) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117110136348821) (lf 7527046286976412385308) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824083) (lf 8634103147273783115830) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 5682263782215928414216) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 7305703376888051138596) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888187405) (lf 810742494416699432) (lf 18143888187405) (lf 18143888187405)) (node (lf 136351858475188) (lf 1053965465221333056) (lf 136351858475188) (lf 136351858475188)) (node (lf 999919527894007962) (lf 666609718046916620) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244315) (lf 7305766438277950718008) (lf 3244315) (lf 3244315))) (node (node (lf 125906229436579) (lf 1080990361923141672) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758931139) (lf 9150666042126304673878) (lf 13758931139) (lf 13758931139)) (node (lf 57731139264581) (lf 6789122476433113088020) (lf 57731139264581) (lf 57731139264581)) (lf 3424597))) (node (node (node (lf 1695879) (lf 1080962875676033076) (lf 1695879) (lf 1695879)) (node (lf 103915460059301) (lf 8412697181293080428596) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472097464516) (lf 1103509462792863776) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906676941) (lf 6125057710773940551712) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805764245) (lf 7822239228152575868956) (lf 10805764245) (lf 10805764245)) (node (lf 103916265447589) (lf 1116994970222854202) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 6125057697579801018376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66527500640313) (lf 972867685371740196) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506572181645) (lf 1008905279020367912) (lf 121506572181645) (lf 121506572181645)) (node (lf 855787295844155546) (lf 9150548943038434689100) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025195735) (lf 7231844329804901122060) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162411) (lf 891820483728162884) (lf 3162411) (lf 3162411))) (node (node (lf 1324114369164140578) (lf 837764092986343468) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8412670172895966150788) (lf 8855473106447699329120) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041039229092) (lf 909808493958610964) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293535)))) (node (node (node (node (lf 1335429) (lf 3539307) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 9150548925446248644652) (lf 57727649128485) (lf 57727649128485)) (node (lf 14564253833) (lf 1103483072902791176) (lf 14564253833) (lf 14564253833)) (node (lf 9076843046387410583718) (lf 8560054944608236683286) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403094675) (lf 963886877550231636) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 918834384642506806) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 134702523088952) (lf 14295916739) (lf 14295916739)) (node (lf 132506990739632) (lf 8560145022098342395936) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 828750302433935496) (lf 1116978477548437532) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015777091751) (lf 1026932871938015296) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777879) (lf 7453277314084833198088) (lf 1777879) (lf 1777879)) (node (lf 16510599358) (lf 7453367402570055188518) (lf 16510599358) (lf 16510599358))) (node (node (lf 123705863954589) (lf 125351036977192) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356228145) (lf 8412724220483030745172) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510338081) (lf 8560081960708442816524) (lf 6510338081) (lf 6510338081)) (node (lf 3440955) (lf 1044953868188581976) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 96218878664867) (lf 8633895980591412068404) (lf 96218878664867) (lf 96218878664867)) (node (lf 113813212455107) (lf 1103473178103300116) (lf 113813212455107) (lf 113813212455107)) (node (lf 132506789404901) (lf 8560172038198548529174) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10537312403) (lf 810733698323644444) (lf 10537312403) (lf 10537312403)) (node (lf 3557187619) (lf 8486466144289054965814) (lf 3557187619) (lf 3557187619)) (node (lf 121510330785989) (lf 134705744560232) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859763) (lf 7010510435711887654948) (lf 1859763) (lf 1859763))) (node (node (lf 102815008776339) (lf 8412724189696705167388) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953558569) (lf 1035945568885194816) (lf 35737953558569) (lf 35737953558569)) (node (lf 1558295504352788506) (lf 6124985642184786214924) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260681) (lf 855780691592855600) (lf 3260681) (lf 3260681))) (node (node (lf 15235113123) (lf 1117010363385823272) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 9150566962934502342742) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 7010438369321756573716) (lf 7181492323) (lf 7181492323)) (lf 3293511))) (node (node (node (lf 42334217805837) (lf 116557292929064) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 1116991671687970868) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 1103483074110750746) (lf 44535388921925) (lf 44535388921925)) (node (lf 129758144512202) (lf 6493992588950267789338) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 152835740327954) (lf 8633850931400998748188) (lf 152835740327954) (lf 152835740327954)) (node (lf 31339638464533) (lf 9150620988537844842550) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 6493920521460625080328) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 8191147092427720228900) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279039888305586188) (lf 963864884028997672) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814629418) (lf 1053967664244621376) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853149) (lf 6051225687487578062860) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 882806687403638840) (lf 3490077) (lf 3490077))) (node (node (lf 125906229436549) (lf 1117024657037197352) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311491) (lf 8855446081551400173658) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339044) (lf 8191075026037589147668) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359063))) (node (node (node (lf 113261375897734) (lf 1053942377423388726) (lf 113261375897734) (lf 113261375897734)) (node (lf 103915728511141) (lf 8634085131775761973300) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 1103500666968145956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929895) (lf 7969732118148251156512) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805764233) (lf 837755296893321244) (lf 10805764233) (lf 10805764233)) (node (lf 9002857885867424759972) (lf 9150539925943575281722) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882133) (lf 7305649318299359805448) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521933528) (lf 8560054953404329705510) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8117414157133615939724) (lf 1116991671687872552) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107373) (lf 8855446073854818779212) (lf 12685107373) (lf 12685107373)) (node (lf 15101321431) (lf 6493992581253686394892) (lf 15101321431) (lf 15101321431)) (node (lf 3457325) (lf 999906875724660804) (lf 3457325) (lf 3457325))) (node (node (lf 1035923583015338118) (lf 963864884029161516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 179227241013314) (lf 9150666047623862812768) (lf 179227241013314) (lf 179227241013314)) (node (lf 1892455) (lf 6493974572352735019030) (lf 1892455) (lf 1892455)) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 31339370061833) (lf 8855446056262632734764) (lf 31339370061833) (lf 31339370061833)) (node (lf 15637979273) (lf 134699301863432) (lf 15637979273) (lf 15637979273)) (node (lf 62129454243941) (lf 792716003158392854) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013723795) (lf 1008923973335646294) (lf 12013723795) (lf 12013723795)) (node (lf 3288703017) (lf 1008906378532094006) (lf 3288703017) (lf 3288703017)) (node (lf 14430134419) (lf 134702523334712) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 8191237162221244547104) (lf 811091) (lf 811091))) (node (node (lf 972878685320429704) (lf 7896161312436369653788) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015642841255) (lf 1117004865827602496) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 792708308590264328) (lf 15101272277) (lf 15101272277)) (node (lf 925793) (lf 7453277332776530870314) (lf 925793) (lf 925793))) (node (node (lf 1335331) (lf 136347495432232) (lf 1335331) (lf 1335331)) (node (lf 35737953509409) (lf 9150593983432754987092) (lf 35737953509409) (lf 35737953509409)) (node (lf 6510223393) (lf 8560117989505461846028) (lf 6510223393) (lf 6510223393)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 129204227498147) (lf 8412553066105004310580) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206375243971) (lf 1103490770289606676) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175145191) (lf 8191327228716233981974) (lf 16175145191) (lf 16175145191))) (node (node (lf 117110136283283) (lf 954848888546983964) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 8265123229802647207990) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 6124949611188743929864) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007269) (lf 747687703466000420) (lf 2007269) (lf 2007269))) (node (node (lf 981871590655615122) (lf 8634103132980131954716) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023605) (lf 1008926169741606976) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610245066955) (lf 7010429357724455305228) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326229) (lf 8191246178216592326704) (lf 3326229) (lf 3326229))) (node (node (lf 55528357437477) (lf 1117012562409111592) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235375299) (lf 9150593984532266614870) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 6125012668180596998164) (lf 15369789603) (lf 15369789603)) (lf 3244363))) (node (node (node (lf 112711552966797) (lf 126452897726504) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510458404) (lf 7896161325630509187124) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920104516) (lf 1103475377931894816) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 129207784521898) (lf 7969759136447480545306) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10671546515) (lf 7822230220953321111580) (lf 10671546515) (lf 10671546515)) (node (lf 1387137825643986964) (lf 918836583665762362) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976631447) (lf 6493929528659879837704) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023607) (lf 7305739405685070168100) (lf 2023607) (lf 2023607))) (node (node (lf 103914386186389) (lf 1080958476085461032) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559979) (lf 1080990361923141696) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832804045) (lf 7010456379322219577356) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 8560199078488010473528) (lf 3162407) (lf 3162407))) (node (node (lf 1026919682161262724) (lf 8264952087519248678956) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758931077) (lf 9150612001129799385178) (lf 13758931077) (lf 13758931077)) (node (lf 128108474425541) (lf 6789149498030877360148) (lf 128108474425541) (lf 128108474425541)) (lf 3342681))) (node (node (node (lf 663565) (lf 1116994971229945914) (lf 663565) (lf 663565)) (node (lf 130303739076749) (lf 8855464075059188760628) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 1103500667102363686) (lf 14966972615) (lf 14966972615)) (node (lf 7584211049) (lf 8560036935707285307424) (lf 7584211049) (lf 7584211049))) (node (node (lf 14563860617) (lf 8633913981795782049820) (lf 14563860617) (lf 14563860617)) (node (lf 9002857885867424645268) (lf 8412724206189379584058) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549291054346977364) (lf 8560027915313891016712) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2007277) (lf 792724799251415078) (lf 2007277) (lf 2007277))) (node (node (lf 10805829783) (lf 1053942375476805672) (lf 10805829783) (lf 10805829783)) (node (lf 12684992669) (lf 8855473095452583051340) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 8560027917512914272268) (lf 14967070935) (lf 14967070935)) (node (lf 3424565) (lf 972886377069412422) (lf 3424565) (lf 3424565))) (node (node (lf 26940786663461) (lf 1035922479140831276) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430036163) (lf 9150666049822886068324) (lf 14430036163) (lf 14430036163)) (node (lf 56631493189671) (lf 8560009908611962896406) (lf 56631493189671) (lf 56631493189671)) (lf 3506533)))) (node (node (node (node (lf 873787397950718084) (lf 3473779) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582308) (lf 9150620983040286703660) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127556637982856) (lf 1103463281961631756) (lf 127556637982856) (lf 127556637982856)) (node (lf 62129454243881) (lf 7010591492808599076886) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7748434236364146507923) (lf 1080987064931844192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 1080963973643763766) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 134703462613062) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 972865486348484640) (lf 2023669) (lf 2023669))) (node (node (lf 1270046982634954770) (lf 8486457122796149047324) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 9076653869361651925158) (lf 1026937269984591936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 882780299124572168) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 8560172049193664806954) (lf 3195139) (lf 3195139))) (node (node (lf 11208532131) (lf 963886874261880872) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 8634112170965712289876) (lf 4765294659) (lf 4765294659)) (node (lf 123709958095064) (lf 7969903243938975268876) (lf 123709958095064) (lf 123709958095064)) (lf 3178821))) (node (node (node (lf 1237127) (lf 963856091224653852) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 954862082686713908) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314800843) (lf 1103469879702585366) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016101) (lf 6051252716781923729434) (lf 16712016101) (lf 16712016101))) (node (node (lf 14295408773) (lf 1116978477548240924) (lf 14295408773) (lf 14295408773)) (node (lf 12550856883) (lf 9150566945342316298294) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 7453115184498247565320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147495) (lf 6789167521225479897124) (lf 8121147495) (lf 8121147495))) (node (node (lf 1286173) (lf 9150620974244193681436) (lf 1286173) (lf 1286173)) (node (lf 11511308769138242404392) (lf 1080983764853276736) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 999920078253867210) (lf 666609716033650700) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277079) (lf 1044931877553176624) (lf 3277079) (lf 3277079))) (node (node (lf 88253503491431971867082756) (lf 1117015860944044072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953868503918561476612) (lf 8855473100950141190230) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772442819) (lf 7969687075554907602964) (lf 15772442819) (lf 15772442819)) (lf 3490125))) (node (node (node (lf 112161730035853) (lf 1116987274648551468) (lf 112161730035853) (lf 112161730035853)) (node (lf 97318390292645) (lf 8412679166894570913844) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 1103490771094913056) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 891797393983979546) (lf 15906726061) (lf 15906726061))) (node (node (lf 14429708439) (lf 8633886960198017777692) (lf 14429708439) (lf 14429708439)) (node (lf 101716973740181) (lf 1008908577555349562) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 6125039683181291503624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 8560118002699601379364) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638229) (lf 918833285130780712) (lf 103914654638229) (lf 103914654638229)) (node (lf 105015911276699) (lf 1117024657037197376) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 6051252709085342334988) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 1044936276002537528) (lf 3408169) (lf 3408169))) (node (node (lf 56628540153895) (lf 819749694476828716) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377247941) (lf 9150666044325327929434) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132901) (lf 7969786154746709934100) (lf 130307766132901) (lf 130307766132901)) (lf 3473755))) (node (node (node (lf 401441) (lf 119855827861568) (lf 401441) (lf 401441)) (node (lf 8707709976289488486540) (lf 8855491096656953032756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 1103483075587145776) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 792721500716531744) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14563942549) (lf 954848888547180572) (lf 14563942549) (lf 14563942549)) (node (lf 31339772698647) (lf 9150611983537613340730) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509781) (lf 7453232278088559411208) (lf 123709622509781) (lf 123709622509781)) (node (lf 1941693) (lf 7305739406784581795878) (lf 1941693) (lf 1941693))) (node (node (lf 12819095707) (lf 1008908577555300392) (lf 12819095707) (lf 12819095707)) (node (lf 174826644299830) (lf 8265105231896812109908) (lf 174826644299830) (lf 174826644299830)) (node (lf 14967038111) (lf 7453232280287582666764) (lf 14967038111) (lf 14967038111)) (node (lf 3359031) (lf 999907976310145094) (lf 3359031) (lf 3359031))) (node (node (lf 31339370061863) (lf 8265060173910305767468) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503909063) (lf 1103463281693196296) (lf 15503909063) (lf 15503909063)) (node (lf 128108608643239) (lf 6789140491931134230550) (lf 128108608643239) (lf 128108608643239)) (lf 3457383))))) (node (node (node (node (node (lf 1161964990027153412) (lf 3441003) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 57727112241161) (lf 9150539918246993887276) (lf 57727112241161) (lf 57727112241161)) (node (lf 15637995717) (lf 1103473177297993736) (lf 15637995717) (lf 15637995717)) (node (lf 1108013067185963206) (lf 6789149499130388987926) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1812111379) (lf 131950455947328) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 8633913996089433210934) (lf 12819243183) (lf 12819243183)) (node (lf 6107586579) (lf 1103489673193881656) (lf 6107586579) (lf 6107586579)) (node (lf 132506990739632) (lf 828750297735561248) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 14563942537) (lf 1035913683047809052) (lf 14563942537) (lf 14563942537)) (node (lf 93696104703966975552176150) (lf 963882476215304256) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136904298930391) (lf 7969759126551875895304) (lf 136904298930391) (lf 136904298930391)) (node (lf 2015422) (lf 8560118003799113007142) (lf 2015422) (lf 2015422))) (node (node (lf 1318945) (lf 117653516058664) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 8412697198885266473044) (lf 12819292335) (lf 12819292335)) (node (lf 53332690018337) (lf 6789194529629104635916) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277113) (lf 999917870841004112) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 1342104577746755618) (lf 7896026217641687826484) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 58829979623499) (lf 1103466581033435156) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642281) (lf 7969849206241004863510) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801122309) (lf 1117019160485757030) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466419) (lf 8634031089679745056822) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 134705744511056) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023635) (lf 1044923081863004192) (lf 2023635) (lf 2023635))) (node (node (lf 102814874558611) (lf 9150548916650155622428) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953558581) (lf 981902372551442496) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297154224275530) (lf 5682263784414951669772) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3383707) (lf 828759093828583472) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 1008923970718318632) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 9150666041026793046100) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 8560262104693537964044) (lf 1859683) (lf 1859683)) (lf 3162439))) (node (node (node (lf 1122437) (lf 100064618266664) (lf 1122437) (lf 1122437)) (node (lf 1053944578930204834) (lf 1035926877187342388) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1053962173263995074) (lf 1103500666028621846) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1630363545429098570) (lf 720660608143589402) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 117110136283269) (lf 7822194192156302082076) (lf 117110136283269) (lf 117110136283269)) (node (lf 6863008549520194945170) (lf 8855464076158700388406) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775720983) (lf 5903624711100845686792) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 7453277329477995986980) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305635348) (lf 819749693805658152) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1531963) (lf 1080987063388209216) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 5682272791614206427148) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 7969849224932702535736) (lf 3375389) (lf 3375389))) (node (node (lf 99517413499013) (lf 1117019159478976552) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295802051) (lf 8412724223781565628506) (lf 14295802051) (lf 14295802051)) (node (lf 55531981545509) (lf 7231844334202947633172) (lf 55531981545509) (lf 55531981545509)) (lf 3473749))) (node (node (node (lf 1433759) (lf 1116991672695062580) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 8855419039062914973748) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 1103483074781839396) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906676909) (lf 6493992592248802672672) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659209) (lf 8264961085922410414108) (lf 10134659209) (lf 10134659209)) (node (lf 103916265447573) (lf 9150503897146556252218) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 6272631650169745866760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543862660726840) (lf 8191327236412815376420) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6936696433977169445004) (lf 1026919677798285352) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 846779546229620890) (lf 9150566957436944203852) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195727) (lf 7453205258689818394636) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195179) (lf 7969903274725300846660) (lf 3195179) (lf 3195179))) (node (node (lf 127005875298467) (lf 9150422824656682041388) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 9150621011627589025888) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 999880487445594132) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3260783) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 9150566939844758159404) (lf 31338833158153) (lf 31338833158153)) (node (lf 15637995657) (lf 1103486371437723656) (lf 15637995657) (lf 15637995657)) (node (lf 1108013067185733798) (lf 7231916392896497319958) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 12013707411) (lf 1008922873824018516) (lf 12013707411) (lf 12013707411)) (node (lf 855780697969082534) (lf 954863182198341686) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14295916691) (lf 1103500668310323256) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 7453367399271520305184) (lf 974947) (lf 974947))) (node (node (lf 972865490509791368) (lf 8412634117704157593628) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015777091735) (lf 1035940071326974016) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885015) (lf 792708306576998408) (lf 16711885015) (lf 16711885015)) (node (lf 991345) (lf 882796791798988838) (lf 991345) (lf 991345))) (node (node (lf 15100813471) (lf 126450682822696) (lf 15100813471) (lf 15100813471)) (node (lf 35738356228129) (lf 8486511196778003169364) (lf 35738356228129) (lf 35738356228129)) (node (lf 6510288977) (lf 7231952416195958210572) (lf 6510288977) (lf 6510288977)) (lf 3506491))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 8855256909476329340980) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 1103475377126588436) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835916005) (lf 882787997719232534) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12147925139) (lf 819740897712603164) (lf 12147925139) (lf 12147925139)) (node (lf 3557187603) (lf 8634040096878999814198) (lf 3557187603) (lf 3557187603)) (node (lf 121510330785941) (lf 5460866824533992112136) (lf 121510330785941) (lf 121510330785941)) (node (lf 1728691) (lf 7231871364596804927524) (lf 1728691) (lf 1728691))) (node (node (lf 120409073901723) (lf 8486511165991677591580) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524816023607) (lf 1053959967663112256) (lf 66524816023607) (lf 66524816023607)) (node (lf 122610379350219) (lf 6272559594774731063308) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178773) (lf 7453367408067613327408) (lf 3178773) (lf 3178773))) (node (node (lf 8338730055520019054755) (lf 1008926169741606952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 8412724221582542372950) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 8559964871516177481748) (lf 15504023779) (lf 15504023779)) (lf 3342663))) (node (node (node (lf 95118293049477) (lf 117656804573224) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131661) (lf 8265060178308352278580) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 1103500666297057306) (lf 44535388921869) (lf 44535388921869)) (node (lf 129758144512170) (lf 6789149501329412243482) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 152837887811602) (lf 9150359765465805717532) (lf 152837887811602) (lf 152837887811602)) (node (lf 1387139475112869924) (lf 8855491097756464660534) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 103367511432038939215151174) (lf 8559955857719852957704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 8560081973902582349860) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397525) (lf 981879282806915112) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414164371814629402) (lf 1080989262411497536) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305045) (lf 6125012663782550487052) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 8560181064089500958776) (lf 3522845) (lf 3522845))) (node (node (lf 810742502000967812) (lf 810742495222071340) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377182403) (lf 9150593986731289870426) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134550210374361710628) (lf 6125057704176870785044) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3178841))) (node (node (node (lf 106505) (lf 1080963975187660854) (lf 106505) (lf 106505)) (node (lf 97318390243469) (lf 8855446060660679245876) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097415308) (lf 1103483074916057126) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 201218144985194) (lf 8560027928508030550048) (lf 201218144985194) (lf 201218144985194))) (node (node (lf 12416458903) (lf 7527109337371195686940) (lf 12416458903) (lf 12416458903)) (node (lf 9002857885867424759956) (lf 9150548933142830039098) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769431) (lf 7453223270889304653832) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933496) (lf 6789194543922755797030) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8117414155484147122316) (lf 100059853537320) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107357) (lf 9150593979034708475980) (lf 12685107357) (lf 12685107357)) (node (lf 123710025162911) (lf 6789140486433576091660) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522861) (lf 8191327254005001420868) (lf 3522861) (lf 3522861))) (node (node (lf 1035927981061849222) (lf 981879282807078956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1468229559387742274) (lf 8855473108646722584676) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 61029942616135) (lf 7231844335302459260950) (lf 61029942616135) (lf 61029942616135)) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 57728186064937) (lf 9150593961442522431532) (lf 57728186064937) (lf 57728186064937)) (node (lf 15638143113) (lf 1103500665089097736) (lf 15638143113) (lf 15638143113)) (node (lf 66527500755045) (lf 7969786155846221561878) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161207443) (lf 1117010364392734806) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672361) (lf 1026920777310011446) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 1103500668712976446) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 891800692518862880) (lf 811059) (lf 811059))) (node (node (lf 972878685320413320) (lf 8043735265026314502172) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015642841239) (lf 963886874261880896) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 7969822176946659196936) (lf 16711885013) (lf 16711885013)) (node (lf 925761) (lf 792726998274670634) (lf 925761) (lf 925761))) (node (node (lf 2617548835) (lf 1008918473160097832) (lf 2617548835) (lf 2617548835)) (node (lf 4362477601) (lf 8634103163766457532500) (lf 4362477601) (lf 4362477601)) (node (lf 123710025212065) (lf 7453367388276404027404) (lf 123710025212065) (lf 123710025212065)) (lf 3408193))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 8633913994989921583156) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314784459) (lf 134700107169812) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712016103) (lf 8560262110191096102934) (lf 16712016103) (lf 16712016103))) (node (node (lf 12147990677) (lf 1008892084880736284) (lf 12147990677) (lf 12147990677)) (node (lf 12550840499) (lf 8412697182392592056374) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406084) (lf 6272523563778688778248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007253) (lf 7969741127546529169444) (lf 2007253) (lf 2007253))) (node (node (lf 981886983952629915) (lf 8855464061865049227292) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279119913) (lf 1026940568519524416) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245066907) (lf 7231790286609372577804) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 8560181059691454447664) (lf 3162391) (lf 3162391))) (node (node (lf 29139809902597) (lf 1026943867054456872) (lf 29139809902597) (lf 29139809902597)) (node (lf 8338874188302428700867) (lf 8486529212276024311894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 6789095454835348815892) (lf 15772475619) (lf 15772475619)) (lf 3375437))) (node (node (node (lf 94568470126724) (lf 131950455947304) (lf 94568470126724) (lf 94568470126724)) (node (lf 1351106279510458380) (lf 8265096207105371308084) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495237412451287052) (lf 1103483074513403936) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177963) (lf 792718202181648410) (lf 16175177963) (lf 16175177963))) (node (node (lf 12282159251) (lf 8264952078723155656732) (lf 12282159251) (lf 12282159251)) (node (lf 1387139475112755220) (lf 954865381221597242) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 118211661586583) (lf 5903651732698609958920) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 7453313358275015016484) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230805) (lf 1116987273641295912) (lf 121506572230805) (lf 121506572230805)) (node (lf 105016045559963) (lf 1117019159478976576) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832803997) (lf 7231817308207136849932) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 972878680488017976) (lf 3260711) (lf 3260711))) (node (node (lf 8412526040113556504708) (lf 8633886968994110799916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369674949) (lf 8855473103149164445786) (lf 15369674949) (lf 15369674949)) (node (lf 130307497681093) (lf 8560036929110215540756) (lf 130307497681093) (lf 130307497681093)) (lf 3359067))) (node (node (node (lf 270345) (lf 112159246352448) (lf 270345) (lf 270345)) (node (lf 6936768500368374268044) (lf 9150611980239078457396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122059683872966) (lf 1103483075184492586) (lf 122059683872966) (lf 122059683872966)) (node (lf 62129856913489) (lf 765699902952259616) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14564139159) (lf 8855274910680699322396) (lf 14564139159) (lf 14564139159)) (node (lf 1499191) (lf 8486511182484352008250) (lf 1499191) (lf 1499191)) (node (lf 1549304248486510676) (lf 6494001586253917896712) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2007261) (lf 7969786164642314584102) (lf 2007261) (lf 2007261))) (node (node (lf 12819112095) (lf 1080963973643681832) (lf 12819112095) (lf 12819112095)) (node (lf 851282596235411612) (lf 9150621000632472748108) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14967070927) (lf 6272640659568023879692) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 999907975236288582) (lf 3473717) (lf 3473717))) (node (node (lf 31338833174565) (lf 1053936877918748716) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503777987) (lf 9150639029324633423974) (lf 15503777987) (lf 15503777987)) (node (lf 61029808136231) (lf 720658411133599766) (lf 61029808136231) (lf 61029808136231)) (lf 3539301)))) (node (node (node (node (lf 2483101701) (lf 3506547) (lf 2483101701) (lf 2483101701)) (node (lf 89464347826474012186542088) (lf 9150638997438796218412) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1044953874094915720) (lf 1103472078054785036) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 66527500754985) (lf 7305739397988488773654) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1220629) (lf 1117015861950873696) (lf 1220629) (lf 1220629)) (node (lf 11879694508) (lf 1116992771199598646) (lf 11879694508) (lf 11879694508)) (node (lf 46734814781461) (lf 1103500669249847366) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 999887084515360800) (lf 2007267) (lf 2007267))) (node (node (lf 1270064574820999186) (lf 8634031075386093895708) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 9076653869361651925142) (lf 1035944469373550656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843417) (lf 909801896888844296) (lf 1843417) (lf 1843417)) (node (lf 3260675) (lf 891806190077001770) (lf 3260675) (lf 3260675))) (node (node (lf 11476967587) (lf 1008922871206674472) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 8855473099850629562452) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714764448) (lf 8560199054298754662412) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195205))) (node (node (node (lf 1368199) (lf 1035913685262712860) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 963869282075672628) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314768067) (lf 1103472078725873686) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712081641) (lf 6125039693076896153626) (lf 16712081641) (lf 16712081641))) (node (node (lf 14295670933) (lf 6641602571436743295004) (lf 14295670933) (lf 14295670933)) (node (lf 12282388643) (lf 8634085132875273601078) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834291348) (lf 630578719991365640) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147479) (lf 8560054952304818077732) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236565) (lf 8855491083462813499420) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416639157) (lf 1117012562409111616) (lf 12416639157) (lf 12416639157)) (node (lf 999920078253867162) (lf 7969660049559096819724) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293463) (lf 96764405874736) (lf 3293463) (lf 3293463))) (node (node (lf 88255274378863047984037892) (lf 1035953265466703912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512599404548) (lf 9150621006130030886998) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15772442787) (lf 6051252713483388846100) (lf 15772442787) (lf 15772442787)) (lf 3539277))) (node (node (node (lf 918828892453707908) (lf 98965106720820) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915728511147) (lf 8486466143189543338036) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849485) (lf 134700912476192) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177957) (lf 909811792493494298) (lf 16175177957) (lf 16175177957))) (node (node (lf 14429905047) (lf 8855247889082935050268) (lf 14429905047) (lf 14429905047)) (node (lf 103915996995749) (lf 1026922976333267002) (lf 103915996995749) (lf 103915996995749)) (node (lf 8191327264458147414166) (lf 6493974564656153624584) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147481) (lf 828752498772082724) (lf 8121147481) (lf 8121147481))) (node (node (lf 103914654638221) (lf 954862082686615592) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911211163) (lf 8634031101774372962380) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 6125039685380314759180) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424553) (lf 8560181067388035842110) (lf 3424553) (lf 3424553))) (node (node (lf 1324087979945549858) (lf 7896026213243641315372) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 117111747289221) (lf 8634103170363527299168) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474179749) (lf 8560081965106489327636) (lf 128108474179749) (lf 128108474179749)) (lf 3490139))) (node (node (node (lf 663585) (lf 123154362794048) (lf 663585) (lf 663585)) (node (lf 8707709974640019669132) (lf 9150639001836842729524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 134701986218032) (lf 5839167571) (lf 5839167571)) (node (lf 7584161873) (lf 7969786161343779700768) (lf 7584161873) (lf 7584161873))) (node (node (lf 12416360585) (lf 963856087936139292) (lf 12416360585) (lf 12416360585)) (node (lf 34638307581975) (lf 9150620990736868098106) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 747672310303211528) (lf 14564384981) (lf 14564384981)) (node (lf 1810621) (lf 7453313359374526644262) (lf 1810621) (lf 1810621))) (node (node (lf 14966579355) (lf 1080966172666970152) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 8412679184486756958292) (lf 105015911309471) (lf 105015911309471)) (node (lf 8265145767599913156766) (lf 7969741114352389636108) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3408183) (lf 1044943972583931974) (lf 3408183) (lf 3408183))) (node (node (lf 26940786663433) (lf 9150503889449974857772) (lf 26940786663433) (lf 26940786663433)) (node (lf 127007486173379) (lf 1103464381204840456) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288167) (lf 7010501420816051503126) (lf 135805324288167) (lf 135805324288167)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p37738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42de1ce83eaa16b198438050b38116038a394c729008942c601082cd015142be2d8865284f709ec82250ad8e86047a855c2ab069942a623f88368e3f1cf438f50a79faa074a852c6b30e01428e3c8869aa13f12840555095874a100a7e8c5550e013ed682e88378e461dc23c3c39d07d91d5e035838a86771b4c382427b8eae1e1c19d427784f61bf413b483587a61192419c03104e620c60af805690531cdc85048238bbe0742410c7250d35207e0af81610e01206e2a8819287570eac1d486b084eb09d484f48158da6204e2b687048eb31df43b844878eb20fb219ec6e5067912162428486902302ec7da48098d663f4226dc03d09b51fc635990948fd720a440d478190521e023afc8290ebd1ec641487f08e9320d43a4473390461cca38dc8310e351e6e41887b08f231e6c3c8477b8f361dea3b7c79b0edd1d8e3cd87628e9f1e6c3a747df8fd61f7a3e4c7eb0f911ef63f587bc8e9b1fac3a64803902a20223fec8150ff91eee40a87ba8fe720543f94723906e1c8a400c83710051fe641b87f88f2b1e5440047e98f2a1fa23eac7950fa91e963ca87a48fcf1f9c40947ff8fce1ffa3f1c8110fc51f4e40887d28f0f20443c3471d90661c723cfc8330f3d1d4e41987528d37208434d481d903e1a6a40bc81d0d351c8e40b869a800f1c8c003471f8e3e001a38ec71d000d1c6e38d8006a14302240665065807e419281ac6cb206940e636690388bcb1ad42f242f18d720bc2179c6b905e507ae01f81ea83e700fc0f941ef807e07ba0f6c03f03d907c601f81f08ddb1acc37644b98d6e12e2071c03d01c5178e35a85e28bd71ad42f545e78d6a179a2f4c6b50bd112fe35b84be89771adc25d44b78d6e12da25ec6b709790bbe35c82ee85eb1ae417a42ed8d720bb2377c6b30ddd1bc635986f0a0171b2c8054fdb8d723f6a7cbc03f1f2d427e1398700a13b021c09f811ca13716f400e50998cb61c023b6c77702d320543b6416782d21bfc0b350978cd209e284ac50b0d9a1bb2849c66908c9100e02084028e8720c43a1509180320f92847c17500d942360ce81d2a1170ff4271508981e6138a843c51f0b49421628f859ca10720643fd47b390661eca840c28300d941fe28485a4a0fb00fc142806ca0f70e841f6507981b60c7a40cc83510321a6a83bc73b0e891e8641187a08f5f1e543d75075a05a4172839c03104ce41c60cf81cea0df0f247d9504d833a4132836c349044d41ae241855f0a5140fe01f903e8ee720d43b9478b906a1e2a834c26f053d419e48487131281415e1379056a0cb0a140f550638eee1d8640a8760a07f0a1481f47d9906a1f623e1c8350f85418615582d0a0bf0aac1a7505d85560b3a82dc11b0556416a3b2c8310ec9416e167901d069d1e2641b87888ee71dcc16750598b9a412e34d904b0fd9415e01880568ecf20cc3b35055804e015a3acc7590fce1eb239dc8230e75414e33e8b30a0a302bc0ea504f82b6410a39bc8310e6d4136146803f061a07aa3aac1b9175d1ca639487548f4f20c43d3472990621ca2398c8330e61412e41b8816a0931d44823c199037b0b3401081bc8e431c843ac4805906a20120ecc28b048907460e8800d03b141160cd81dea08700bc02b5041807e0a3481fc19d03d540f6007801b039d40ee23a859c8f071adc1e88555096d1c963928782a03b40743c450398d6e14043785037834e06a435850358d66145c31b86eca067037c19050318236051a817c2d1205b209c815c8350ee540a635c82b505dd409e7ea801c94330a6c50c50258062074a811c36f016e408a3bec8370ef9408e35982b706860bba810c63f0d09407e35b84890a06155c05c84b8a03b20dc3b8501b8902129280cc2a9202f0774181481b90361a6a3e2c8290f891f5e3eb88370e8d405636487068e4f1c9c3eb8526a02714a41a790118fbe1fac3c7500f8f82403641b87d6a0171acc31986eca0131acc31f86eca00f14a4802c69b0fb620a440d5003899e1f043e6c8370f9940061b183650586090a7ffcff90d613ff63a5877590521dd27fdc4830a513fe600b80190b813fde14582409feb0a2412144878902121c1de80070f3a20c438d4ff38cb6152c21b84649fe31ad42f186fb096d3fbe23f84a29fdb06840cf83669fd70d8c1b38fe9833e3f9e14582429fcb067c132824089cb0eb42724fe388e20eb42244fe186da0d9a7efc6d309c51e4e41887928c07010427086b10c06100a7eccfc71fb2138a7eec7ab0e7b204439e4fdb86d60adc17644db8306136c36a80e29fb31b4c7e34fd780ca00727eac1a103461ac27e9c47308913f4602086ed0d961b342014fcf94420db45814fcd8122126a7e5c55108d53f2635286ab09c13f1e0bc857e9f8b1b4c5da4fc38aa211ba7e0c06103253efe4fd836d15c91bce35986f29f7b2f8c7ddc6b30d921bc27dcc2a31f6f019c0c94fb5815e070400e44e588e2110226fc4e50d4e137a7d9c1cd038a00727d8c55906ea1c027d7c5590e013eb60d282409f57209c3f7c8350fdd3ea635086691f4f15443804fa58d5e1a9c0bd817d063d3e8e213852c9f43024404d816a9f3f026c09a4f9d8d561a9c3034b8197022e4c2768bb2970313bc2788b809f371234247801c9f330ac41bd834c9f2f069414481f29f2b157c7c9c4830a4d3e46197833912ed3e3e0ee832d0439) (ReplayFast.packedGroup 6 0x15fc245854922ae12dc04f83b905a2477c2e55265a01218dc43592650e2a2292932c1dd24c94a1e0fa81f91a214a168ad9174a5070aa40dc85a922ea4a06362904a9137010401e848909c521ae43581dd113549fe3648704a4fb18f41a181d4a4f71b3c3774d1383ea344a93cc041007e183a93bc36b0e013ebe1b98faea4eb33741008cdea4e7081c10c8e70a4e3097414f526f8a9a1c02936cddf199a081c6e9526b807e00f41c082bd064549a60ff81f91d81499e01f803d056a0c82932c71910d1498e2d7860ca4c3002400981d506e2074a92fc8510e32212292ec64b0c0d496e35586af035d49661b683628f43155c25b4429889a10a41de87a10f6939d674181ff1ce9495e22e9255874e1102929c1930b32044a928c6d50e0d493e81b81eaa49b015c02d924b86de3eba924c15100ad439604290e4a48f0ed435851f3806e0f942598420a37314142ce44fd89fa47648dc80e523e549160c69230a487200c3ee480190021dc2920c6bf0e221c3c3898b47102a2cc22e2c7710ef61c8c41785c50dcd48fe01f806ca00f0ac408d9006a47b14a491dc7d7029148e63688704a46f122436d86b0a46b145c3c152338b56172a348c6910d26472a918c5530b4145e619f9178a45f05dc8c452098b5e4822916c7bd0fe948ae2d882310c9d45563ba87b122aa0b428afc5ab22be191a914c2bb016a0bca913c66d0b5a191a912c3c907b60072848c00b2121488e28a9156a44300cc02f521f866248760ee8f06a43716ac90cc5cd22b7456c3fb52178a461bca90ac6cb0c6e1bba909c51b0de148461eb841ea41f197c342520d85f63ab2905c5b70ca9482631885e2a40f1b44383520586f21c1a901c7b10f193abe7698e0105fa3aba900c78d069d47fe148825aa3fb1b248fdc5230de147e636491f4a3ef141c8db51f58a421bc28f9c4890ada1b4c27051f1877647be40e91ed8f92128a8f5c7c9103947a632f8700a3cf109c7ca51e58ab211aa6e2c1dd1c9d36de6e28db7028234ca8f1c511096d47862e691df8fe61dda8eec2a905a1476e36b908aa3b3153c27e91429aab36fc0a08d2a9a8f351c6a782ff1aa9475e0da91d58b5617328e9c4270c8d474631185cca39f109c29351cd8b5608942138648a39712948e4c2d1238f1dec3e551c58a52470e2ae8708a3831fcc2e551bf836a45d28dec451094d46ee3c5877ea37315b42cf51b78d9a1bc28dac145027e35626b5c1431ad546ce366850f0de146c614481a503d946be142829ea35b0a147b751ab8066016a0d5c1ab035a1ac28d4c6b1035a0d9a7b7c19d03d9135e26b83af08053a5603d8ec88ac7160c2b14e939d26160c2c88e949d273dbc2c58e92a34f05f41af8132a34b05e403651a3850609748d0c19f0481467e0bb918a86970d2c40c519da33a344c1018ef8a33b085c0fe82151a050c2601e8308a25f1244897519b8e26224a8ccc5ab0ba1465e59087131749465638b8bfaa3271c5c5ee5191959e1c5c54d518f8caa196c22043098082137a180c3010d260c228c6c6450855462e143838aa13f008c84f466f8c8a19ba8c4c28b00d9461e32d864ea30b026409d507782ee01b208ec11d20ee033a8c1c039003946062dc917f8db21ac28bec5ef07d945ee0bd809301c545e615a837305dd45de0be835f05160e2a53aca7522ee25b43118a76a2ef189c310896694eb2a044b5862514e945d62d485cca2e711fc27584a4a0b316a482c51718a42154c2cf516f8a9e1c028b6c54f096d45ae248853ea2d30234099516787a212fa8b2c48b0f05458e24584b6a2c3195c380515f8b961ec44035131a262115a8aec2a922b71dec16751598d5a17a28abc549091612e28aac6970b95454e3e187ef0b961a542515151891612f28a7c1c905e5453631d85e2a2971b6c18f514987ae451e24484baa28b0f5c25f5143891212e28a0c2b505e144fe1ee85e8a27b4074830513b8db6037c18f5139846e3f8289bc5b10c9944d62a584370a7944ce2a6912ea26320043db512f825614fa7f8c3d71fe144b606184bca25716d42d9801ca253122c29e5127853a01b2892c36d0e01448e34e8704831b063403651218a2a167288fc0c505e5447605c84b8a2371a9c3825119814a052a88bc3570e0144562b48704a22708dc3275111846e0d82887c7bb0fb944361558350a217145c8045109833e090a883c70306c544160c48148a20716ac3245101890214b287fc00b039d43f637e86ff08c943ee2a58542a107420c2fc50f98066016287bc44508920e9c7e150f585d200d40ea4d8b80f601bc03c8d8aa1e71ae435a81d4a1e316dc3264e8f8aa605c26b3cd6708a63a3a877c5470aa204d40058058a1db009c02c50eb8ae215a40368011026911b6334846ca1d314dc7cf50e78da61c1a872c2fb0199438e28f85a289a7038c2698116a1c302340b9814f0265437e372862aa15f196485750dd826604dc04d853ca13716fc84d50db8b821ac286cc6fd0d0941160fc9044a1af155c38050d58daa1c121d8c3b1075e1ac2869c37305d91ca62a8846484e31ca4822416384e2058c82a50d18fd61f6c29350cf8902149a866c2b505d9432e23a8402a19300f40c0806ca18f0a1c14f50c58da615b438450c38cb6194a860c5b10bc542fe32b8650a17b105c088508f807a423a85dc185071542e627f84890f05)) (q (ReplayFast.packedGroup 6 0x29c438c8a4ca6f329fc3898a48a6ef0a0c1245375801e07529b9c33506562a5a9b8c71316b14d9e00a9366a6df124c00e536d8d320b3a9b5c18b00d94da61dc861324654d9e0328448a6cb0ed4224536387024d7a891d1231f4d4d868938688a6bf1b54386535d894e4d6e3e487f4a6b31c2c1458249003611249abc06921a94d5624a801c89bb142426e535387a648229a8c3b90bc54d3e18f817b82f6024c09a534d9f2a0aa42d69004a697209c81587c305a21a642525349826a4962991c6c526454d1e9a38333064e25da9a3c99306522a729a2c5230831403e2409101201e128a9a1c333066a272a9a0c69d0e014c369a0930ca48b0a2c92253418a960dd499fd1230e014b1e9638114a67b16b4851533b8fd6201c3245339a66a4cde38b871914dd4cd6521871514954c36986854b223614fa999d3330e321c5c5f45333968a1c545ac53318a7e1a84892532f864e4772996c32b23b94cae3bd91dc87c30f84994c1cb0bd14c9e31d83d308394c964a180a5174d4c8e3f58806a6430f4c2f4531f972a1c4c58d531d8e262d1298dc32b15354c66088841302194a5694a84a8a62f06240a353158e321c44592530d885e4c32989c1a505120922988c6c90e114c36986870aa61f05cc0c94ca99952160c2c88c62a61b0a2c8d3817d002201b26f3c6b50e0137362748de70b06164474984a11b99379e6f38f6d0b0e3a42985c4f109d6298a654cc610b1632a26f3c4a11bce161c6e453098e021a7438452738c2a4a12269c18309a510a61cf84289ceb49cc73a521f8c3e487a875c17f21d549a61019268a26f1bf489b52378d6e48da8b8c19122e141de1439076823b022408e50ef8aa643ba972c6610d19478e2a791e28617152497241a7834e0c2a953c17f254d34862ac8d20a457197491553078c2a45d2897c54d225d4b5e15b92d6a60b196489b4fe585163f928bcc0b722f143a60bf90e89f5b0a247d653038d4e1c1a980c03103ad4bfe0e88d70a5fb1114221848b074e12f297dc06b08854be637d87050e161a9c97bc35f0a7d4bd637e86fb25e704ac978c53f0d5e0d9a677d2f119de07fc76352f183ea07e468652ef8a464b82976c6a906c14bae0dd8258a5d3146425b52e78a221692972c12b25754b8e28e92e18c7a49e296fc2bd063947460dc91d0a5bb13fc25b52db86f2494296cc50d09bd4b5e1b58360a37f18648df52d5850a07c210fc619036a087c8ba92d38fde1d72968c01700160752185c30b03dd4b3e0ce81eea59b16c432c85e4a31f463c32752cb8d5e0c82964c2b706d60d8a1f7c39d07dd4b1e859811683bf065c0fb81de8337066c0f252c58da612442ba84dca2d715d48b54e49806a03226b5c3bb2331356e6ad8d6b1c914b0e2a784b8a5831b642d78606a57f0d9c12e8fea91932e841dd8b76918b231446483bb118d4af60cf81d2a577122c29f52b98d620eac950c5bb00393fd60d28ff49d633ac40ff92a0a1ab43541c548bf8cb616f421a864c917322e495c88bf0372232295cc1b3036a236245cc8ab117206ec45652b7853e198c151527d8aa60dd493e52b5a56a2c6c2768b48a56b13ac2778b24a5670a140f648958066015a447c895111e13bc446489589e213b444a41e18bee0782958c55509794abe0a88058a55b15b491c52ab8902128a954c5250afd4a9e29c81349fcb0d547f24845839e17a241cc84d1072029442252a589361ac26adc145027e356a951c03d0225206e03085591035497e92f887ea54307e4762529f8db60c8a94ec55722854a6e05587330e891fa635584bc8ac315843f48740a53308947cc529786de04d294ac7cb0ef60b5a949d2410dcd4a460dd82d72513477c2e9527d8cc61c0293cc6c90dd9347e68f8451197d49ae36a926aa4bf1c4c44f4faf8e4620927c5c6d10c211d863bb8761043d3dee2d785e49a27344c6814f598d723eba307d02b05ad182e30786a50c153c462aa91429c6b10dc3264d218cd201542374d118da249e244dc6d31135335e38887191111331e3898858998b06e482e4cb39966331c6578141198932ce6888cb30286335a688c145027e32c267fc1bb0ba521ae3ba82ce90a3197c2f1484b8b52172a23cc52308f1211e333870088f321ac23c86cd1f760d0c376884b24bd11e643584791f761b241a183410dda212c4278845108e0aa431e88530d921bb43098fbb064a010401d841b0c6e0ee442a85a90b964a243fa884d0f923fba425c063007e00ec00480130c7a07544258d0119e207d477a8d109097018c01f8009002607544258eb704163bd477b484b80c607e40ff8ef51d9511e64358cff008200fc01e803b0012004c6908e351e223dec23c820303f2081c7ac8ee724fa3e2a23cc0410076214442784cb0842106c31f863d0c6e184c1dc885710a6215423c85a91096172c1e887f523da2132435d25f10d600f401d8343022a044c05b8fc090d721ac946c6cf06821bc2435c04100764a34210863719fe163c435528d99fe01ec946528f899237e2946c6c90dda402431e803b007e018c1518cf70012004c0ea8ce524ca0a6c43281b91141499642f81b911013ac6758820b1de133fe29191fd0d921bb41a0834324be499467f4ef5a0120a8a67fc6c90dda18f4004801303aa018c80482a3007e00ec67f8eb504163bd2945c837059d4a2603280611136) (q (ReplayFast.packedGroup 6 0x2444466893b11d224d448483bb037616a4154832722b617425efc9df26c62f7c916927f121948b69b189df17be1c649e585ab245a0eec9f287050d761b2436988eb124e0aa423f8816a797277c49c93e7125948b693f891297bf1c4c48288c3149f23ec9ea88e291af277c46887130e3223849f388d693bf15341b7933e86af48e43ac8425149e277c1ab8b1113ee2d345a983bb037601342d48aa188ae48b42e84357884a4d8c53c80a50e322f7c1ab83bb154201349e584570a8e1ee455f8775265d2a8650f93e714250d5e9b1923915422dcc5bc8b6b05524cbc36285a92622151c3bd869b214a11f41ab4bdf97e64f9c5ef4a798dba29e4389931d162227dc2a38fc5877601349e54a798e262d324efc759149e02949b19123084a29e47e289df13fa0eec9f287770f8e12a425384e90d3211fc96282d5037627b24fed27f1629277e9b1912313fa0eec9f287770f8e12a425384e90d3211fc96282d105aa0c9c0dd89dea7cb1fcc9f249fd8e3216ac9b1923913fa06ec93f93e995464c245bb82a9064e1b1416787710e4611fc40a8b6493fb27fc4fe93e7a7864c442a38443214a0ecc1abc3570a7d3f16212875926c6293c53c8fc524fe2d427e2c42524724d8c3ac8a4f014a29e49f193e7009a04f438c8a510d664f0c36493110886006c00c800f07660ed40eb805f01921ac46958353036642942a389b694a302949e38bf115923f142d686c5055247742a38a50a7cf49fc50d53e3a4fe2dc29f0c6c9279314748044a79814a48e438993b10a8e29842d58a7307764f2c02689f513ba185c99691df246529ce5878a8d13d2185c99681bb23c129860528a9713e62c345a582a90d824cb402685ad14a31dc43bc87230e9a4f22527d239084a293c4ebca5113ae29cc53c83bb009a16a422b87b90f621f142e586130c2e29fc93c87f109d23fbc5304a4fa47210949ef93e1149e0eec9f1804d08ae1ee43d893e5a5ee48ca9f1c9db139e4f0c988871908864f8c4ea4a4f94a628ec9e193110e32110c52793e38766151c29f835721494f865228a770e321acc9e186c9262229ac221854707660ed485283530d614f7e3898a3b148a273c523804d0776185c9eec457245a48ca9edd3c308854f66018805ea7af148c80453d583760aa4195915b1ad54f4e154832b059d491e1d99246a7a307740268d7aa79f18e434253cd837225429e5c0a508ae1ee43df87c50e9e129c9e4d11908fa046429f53c795920c9c5a853c589da13c45d748458036003c42253c380d622129e0c04d08ad4efe0dd804d04b14ef62a38a56a73f0a44346513193b629dc529804d077644c48814885853e1a22422c3b5074e2112400c63b0bc91d6693f836d0eb24c549cf931e8eb30db44008759273e4c723acc36d110a4bb49b18379273e4dec3ac93bba76a4ee6388871312051d6691c80a527623f1454f8b5705521b144ca81dd06520c0c3ac91dca76f477c16a4fc5814a1c645f38ac30b5a1b14154832723ba1dc4391847f1f8a1c129d8c0a50e221c4c54a8b4305521b0499685ad0ee21c8c23f833b16514e9e0dc8994a7031fd43fb877b0f924e0416a531b866a4c6a9cfc547267d4e0634c84a6a5ef184c342480b8f9212a2400c80124fe4bdc9c44801a4fe202c35a939f263a202c35a939f274e2214212822326f64d8c40093b5014a4e0438c8be7158616b41548327276219229c0cb57153e16b432488070eea477441dc3291329200638887131686240c54a85ad014a4cb440086489017088c41d8885084a48e49b192f710164c769c091558e224c72405d37b22aa4c2440580a5276b24cc9d9c7191219202e4058b4915862f8c154832722064ec640082d090171c645a891030776201c40587c50f7a12a49d7c58f08a94c2658a871916dd4bde1b68547273e4c2435092f6a2ab1c4c388937b1682240c54a8b431616440c1dd80a50656185c8aa8806a75b17c418153ab866a0cdc4c853a98c7648942f185eb076a072c00e53a7a7424e9612e8688a7470cdc4c153a18b5e18b42f2495d867225729cfc54722494e7624c81310a7d4e6e0dc9174a6570294995539597c613ac5dd533187763fba979c6d70c0d448e1d68471088522162a6812b266120ee1b6854b22464bcc29dd1230a760db499f86852736117c13f863b25a114ee891854b224a1ad41b686a306c21a74978812f0a760464852842f07060e04036803d0082335c9ca84e700924e7441d8713210a227a41dc881111220ec442886910f221ec2d5911905521b0423f874d10394e7642f871310cd4e6e1b692ed070a04d438286a906cd4bb69768708a73313b449253979fc20d840be8134a72b002400981d504fd4e4e36986b0a7231b5c308538f86560cdc4bb512d8aaa0f7c8965359a1c2167a986c5190f05448e986912326b14e368088350a7174e2c38a870f17294e2e5c98711174d448e891836d24fe1c1434e8fa727134c5498f5387a70e1c5c389871917d94e1e9c387110e1e2d1a9c3cb5d0e2a2d22891c36d22460db4111842524fe48e4382869d0d761b4c36a8fa7270b4e143888713152a2ca45a28b43055211fc2d6933aa70b4e049a68719179e2f9c56184810b5a0aa499d534d967e2d5c5a48b33153e12049a65383855240129c0cb5b26ff1c645f55123a4fe448c9bdd37b26fb1c443898a42a6f7) (ReplayFast.packedGroup 6 0x4a2e38c8b94a0cf0af41b44de191ba23361a988cd1bc21ad432f8a7924924494222844700d21c1493f868900320ed41d386a90bd209749e3931c9bc349fc6f04eaf8e3229226f0c8cd26c6378433092491d5e15442d0859d030e13a499f836f26f24a2c5ad89f7169a242498d9066a5171c4c5688a1f17e64f9c4a050678376235a6f0c8cd26c648e41a98445088e01ac034870500360064354869d0d761b4c6f082431d5e4f1c2ce84e926f2419c389931b13ee2d345a98b3b153606ec2d48481248b0aa4945506797862fdc5688bf316f211fc2d482a923e13abe466931c9bc3111403484470032038c035801b03e60e9c0078663224a0d140ea931d0aa603249bc8de1169a264454d8b1103723aba6f0c71326862fcc5bc8941077602946f048cd86a6233493f90670d6a197c53c836d2492449422284470aa601a4382868900320ed41d386a9026a4afc2f4506786a6233483386610aa249242d093c324894f9e0dd832711ad4f8e91991eda3da1fd2833c353119a1114223806b00d21c1400d80190d52419c12193c70b424f0c37e8367032204d29e3c6ff0aa604d41b353a987764e029b3c481269b11fc5d6506786a611149b1923900d6111c00d81f30e0a1a7435488cd102a0e9c007801900d21094331836d224a1a142a98613026a03241a28fe10446419c9b38713269a16ac88188070f6248cc2e683bb0372260a9a6cb4b152e2634482937326994d9e9b385ab2206201c3d892330b9a0eec0dc899aa6cf2fc45648939278e270c9a6c0a503ba3752833c345269a29345228a3f147611fc2769066a69b1c4c53b8a7b1462294c4b6832d0776077477d48cd86a64d3453c9249119929e632f8a78919b4d3432f835326ce111c466801b00324ea290bc3250c26485a9e5c1bb037225229c2cbe30e322d429a6c353269a49249c2866127854e169b3870b07064e0e1c2806ca49319841b69249267d4d369b1923906a61094222844700d61c1493f801b0d521aec369937b270a1bf4331824306ce04649f185ab27964f949a68719179e2b0c240938322014f96388871309da2ca29e5d3cb269a4c2438c83bb201e2f3a9e5c7110e262cd49e58b0aa7c74f7c5f1871926994f7e388871316814f2e1dd900ea70b0d4c222927f26f6111c00d800f084a4e1434453b182b209fa9c2d3630e0a1b4c35d869d0d5249fc0359239053e0db4892855b03aa4ec413f822327094ec61b6815904c20d9a757c3bb1d5d1d663dd88031ad61d6422b53458c7e4d129d6c1eb0c214be619482cea493156429d5245a6ce112487b800f1062493492480570d460d9c9228362a5eb1ec43cc52f18776454a898c09f05ad419e1dd84a30f8e1fcc3dd88031ad6115c88181b100923f16111827e8f7f4f0c3df844494f321149e184488f7f15443df85a094e701ac14f47bf8aa24f0c85284490f7e43da527c3351319235636686b091871a7434f86068f7f003c41844dd8aa216721a9c3530cc6197c33084dd24724d8c93f87bf118623544fe8920918748e446e89fd17422aa45b08a0717362c940dd804d245a1ddc3f988c30c2645d24fec71313d62c7458f8a8f13af06ec30b82a906564a1246eca590e2628f2461c16904b60a4434544dd86a6198432f86630df6109491c927f0f7e1374461906714f22de45f98fc5143d230e4eb88dc89bb0d4c33087bf24fe4d8c32f84dd13fa230c5278939122623ac48681bb14c335ac528d1df2459293e3898a4f1209230e33188c30f7e233a461c6630e261efc46149fda4fe1efc4fac8e10e2623423dfd2f925e913761a986fb0e160de4330927f26c648e4891865f0cc610943df84dd13ea29442d581bb1f8a4fa44fe4a51a7c62d440268a5093eb02943898a610b563f1453944dd814a137450d89ff13c628744fd85ab07760aa499786c5064e1ddc3b887f310061df491993ad0c8d137638993b113ea124436984dc8f7f48e4330865f0cc61bf437d93cb27be4dec5298a77226201341dd822308ae4bc43df81190e9e05249eac1870b414f2e9ef89daa393088c88144a9a39212a29dec47f0e454e0605293812331202e40587f4a73f1484805532d8e322e4294ac6c927ad42a6353870893eb02944fd89f513ba27b499686c10b5a0aa485451178b5a2e721a9c3530a9628125efc4e924f12e761548837265d2e5e3b885ad16bf0aa43628722940b1c2c38286a70d3a445c29f4a0385520b3a4efd1df05ad24ee3568fea923f2b0c49a8a16923b16ac50148e58db6037c27048d7814a0b5c94a877907721d3423780490299231e1a086ee8eb3094488143578c6a1a121a9c75924724d8c4ef88cd06ae0d4c463891f123a239447e891b11aa06ec2d6922d0eee1fcc2e6861724fe24821a9c759119a0d5c9b1923911ae0d4c5028b5f173a2a9c5cb8b21037601342d4922d0eee1fcc0b485cd04b6184c9cf4353a6c60d4c58e89eb151e06ec1548bdf0eee0b3c194898486a74d8c38983530e3224ec0dd8bdf0eee48b455493e7154948b61548327059d2f7e2d587f314074bdc2e6493b940e4f9c501493585520c9c0dd82ce86a72e6c35993c30d924c4422183b3076a1ac41a990a50a8e1c645c648d78eb223341ab8a3d0e26296435993c30d924c4422183b3076a1ac41a98719277a4292466c84527b50d5e3ac89df26c648e41ab88d717be)))) (q (q (ReplayFast.packedGroup 6 0x3e8c3ee87bb27fa0ee49d7900ea7fb197c4eb94470d8a2d5a435d43315860aa450b889f09560dbc9c39413127604644359438927718ec32f943112760b0c162922494f34ff437186e10e224c74a1993fb0e264e1c585863b14f2109c1a28f54a7fb4c74a1993fb28921204389871106de4e1c54a93fd1616197c31d82a90d82109ca2383b928495126389871109562c6aa23c93b0bc604642d39445a00a3e8a9e7c0df279d50460cf9410a88716bc2f352f387fa4bca9d0c65f274151063548706a87f1574382543d8cbe17aa435c9bd0fb606cc435542586de4aac80787c70f961f2408c87bb0ef620b4a12845705a20b3c3738049013e06c4309816f0df61792a1dc4810a5150e65b7941d179e3e8c5f5543780b605ba94fc0df253d50d62408fa2a8670e049285431a84a3fac2f2517f8d6a16bc8bf541f8b6a16cca0f512f8aea44baa17c3cd0bd150b619a8a8ea8571b0435e8a9892b32564197833112b525664ac8339144528a6521832f145150a655483291345509e15486c10605509635685b51fcd50765e78481172950562538b949dcf39b441dd415064e20ea736c335066e0cac4b7458b9cda3b9c2c58ee4a81f0cd419b8984a8130cd419989bc944b296451e832f1449501e9fe94129f43005c24d94068bb7506c1b045d79f42126a259c47324fd12ae2ab940f0956122c185812b0aee50242a144aba81e0f8c1e783dd06de155c35a94250d921c042ed85d724f212ac35884b30a02501c162941d1fae3f1c93f542586de155ca11d1e9270d50862449392a83f0dbca0d801d024e3f9aa0ec36f235605c2a0dc2c3058a0072a0cc6c10d7e2a42a0bc3790e1150564bc8333153d504e5618327169150461418242a81f0dbc2ab91e927e64e1aa06cac10e2e2a52555c6bf0d822aaa9e7c2bd07021b549e78322a81701ac2bf51e98d6a47a2a04c3dd074e110aa03c6b5058616d435853f38aae4fcaa02c5570172146425f44ab8d4e12ac376540383660b3aa00c1191f4524ee2f1893b0bd54ffe2448501096d4ff6195833515294d4e3329352a7f71ad4332924aa7f33f540e751038d9e0af41b783611fea440a9f9c51b27e54fde15e838106c54fd615e838106c14ae636892b8a7e30e9c223435386a644849f853f3817212fa9f8d27f119a4c729f7c66322494f368ef9174a32f4d0c5ad48cda4fe2332881c34125bd405e0dd93cc923b0a1434348cd86a644849bd88cd123a111c38286a9202e0e9c1d98353278e440a48fc91f1691440e2238445074e0ed400c8069084a04d48cb86631fc21a1434482230c2609742f493850b56440c40387b10b9a06e49f6c99525d31c644de5197874e0ecc00d92e91fcd24769bd911b119a405c1a986610d6e1554380912514f24fac2129363270a16ac1a3891d0e322a7c7df82a90376465c3ed87051f2a1b4c599491d8cc22d2450b8ac3037624729f5cbcf27d31c6459f53e78db216ec358501786a6405c890937aa79f3fd41b053c3867225827f3c3671fce0d8a80bc8cd06a6405c9e1844707660e9c89093b9278f155c05c84bc929f06ec4a753c386a64f0c33090170d6e492c9dc5017919a0d4c212813d278e4f3c222844700d2448400c813527ce48e49b187050e161aa435d83791fc2088c88187130e22201c5a18a9513161e04154832b202d4f9e46693cf088e006409e844500d204d41d383b300360d4c03582430e0a1aa41b392e98dfe4ba29e7c35327860d4c2aa8661278e16ac35b923926c644943898711168627c454a861703760aa41959218a78f04f44668353278e1114223806900320ed41d38135279e198c1b691210e0a1a2435492bf0bd24f7a890c54f22414f3e9e38447003204f42228069026a006c035835304861c1453c86a906ce1bfc89093dea78f0d4c35b86610aaa44941a993c314f24f7a9e1c55522414d160dc91978eea1ec416a91970ba14cb67d586e6940b1c6449948cd919a197c1a985491409275e32f85af0c5a178a466c353119a15243308a04919b0d4c185854913ae44849da8353091615249a285ab119a275c9968425278e2c549e189faa78f0d4c245854922424d142d588cd13ae4cb42128719142e2dbc9e1c1bb009a2a841dc92e8a68b0d4c2a489d722424e1299fc6d70d614c36245930c93af0d4c2a49121119a4cfc38993df0e2248e49b189f11686275c54a533f86a61524996d12126f5465e1dc809f097929468f082d6919b198c1a985490d6e44923dfc519097114ee2a4848b007200d425e4353a67e19844668a5106a6465c359924b0a762c843df932ca32f23345289196908b197c422533f919a29441a98447074e3f8c99f934517494cfe52888cd0e262c82924d2d30439294693f8a509bc3197c9e74a0189062802528c8cd06a6378491c936314a22c9458f8a8f065616b4154933f0cbe4bdc924533f919a4d8c54782a924722c7c2d6832b06a62c7430b92498d822c6421287050e161b4c1bc8b170906207434d87230fbe1c944128527060a131c3734a51919a0d4c52886b50cbe29e49249125088a111c03487050d1200641da83a70d5217a412e93c7267d29466f088cd06a64f0a48eca5112394f0e9b184250e0a1aa435d86d30e262e2c5cd8aa9170616ac15483270906207434d87eb0fbe1dec403852d059e440c08c81bb04463f84503533f8e26) (q (ReplayFast.packedGroup 6 0x27ea811c57b0e09403e15b86b9225e01441b7931d270e1c649f58bdf09022c548078427077616142c7910f0a4d1716154832b0e4647bc2e28825059e172437349b98c2e18944dc4aab80a2408c90b931d263e4dec2d59433280e4ad43898aab13e22ca454a81bb08fe491295acbb508fe4866561948f123d485e811805122064c74388871926f616ac59989fb08fe06eca198a9f05521b1c34d910b8ef620ec167510380a24c52811c05106de1ae415b945320464c749c38bdf28be4c7c8818713142e02dc4de82f3036a3fac6b581190fda4034a1c5103968a2ca495a948aa14b1fbc3e191d528fe1292811d453056e1ae4028836f270e4c54388871917be2cfc5998b5b162a4ad48074bdf8cc2492a5c8d1c7094d2c26a339198957f511c3b84a618d8e0aa440e4a13884e44b2259d35b1ad5014602884b309562d0438b929517c112ce25580510e321c5494a8b4e80a32c24897902309660144881901f14c2284c5a28abf1721298680f8bdf0e2e2984a3e8a1494c3407c8528bdf221606eca3e871717262984a06510ba8fa4ce2852d47d28b12f7e2d589f11616290c58d8a95166a06ec1dd82a91ad6456c3fa84e90f924aaa584c4b309561acc1b78b090aae442c3804bcb8a3649e25b5d1df23312c2681184b300a2440c5848a13168a2e44a4c8abf96d629b455f8bcb077606ec91687770ef21fcc3e48cff17be4aaa584d0a52046014488185ab16121c5c94a94931429429635984b3292d2c264f88a4316522c6c54a81bb161112ce028836f0ab2429499991030b56503481193390552485c38b8a150376456c285836f0ab24294811933900a2485c38b8a150376440ca0693330b5621fca2d9493161212cc5c9521786de1564852805122065034811933905524ccc2d589f10376456c287836f0ab24294811933900a227c40dd9103281a4ccc5948b0928f62c6a8adc6c924f21bc4309832524312c2615485ab08fe1b1c34d88170ef61fcc167921723a90146359836f00a2155c38084ab1612442e33586c92215443e8878454a25b1b1c2419482961301442ab87190e2a0dbc85288872666440c2d58a9d2046407c99c8b3105521b1c2598b3d0906205c3f993688967155c095848b28ee150c896947280a3408c96984b300a21b24881949b0a1e49e43788613064a527438c8715161212048ad83bb084e24ec91985850e4f1c9c3f6515ba7ae2c4a584cb09152629044a78d6b0552456aa4dc6c9293652769eb9332a93716aca4d86c90e321c549eb852313f22c4c598933924f206ec275861328c1526e38c8b0915262c9c52083bb055213ac3639456a3db0eec23f91ed1ad54b4e028949889671c64364871527ae2c8a028c7190e2a0dbc2ac90a513f22c8c99986c922062a74811933903760aa40288b310a1e1bc41929279059e184c96940518e2a0dbc2ac90a50e32440c54e933909662cf424093330b56157ca4487db0a52046402854998d66525e255854d06de1c0494a866aa92b0ff4305549395822f345378bb3292306ec15484830d8e20dc916548f8d8e52361548836a9172cd48078b0a97bf184c5ef494f8372253aa44c2a90d8e1faaa43c5012285521631b87f0a90740147ca548183760a4c12a547f813e06c4179547d8d9a142c80454798172146c25c50a58cc242928d4d1a91fcd51d63b787f6a8e710cca0d44b38ab20dbc095947528ee1abc259913306ca15742bc838308f201b2a31d22d25a7477c8ea50018376486a2fcd2d3044112ce1ad901480a3148c93c86370d921bc4a3d86b3249615641b7947900a10f562d686c50cda01960ee85f880a351f4a3186af05860b1403284e300820fd42038fe308ce014400e406586de01941ea8067070615fc98843d5a0020e14a394065858a0b0c2598065078a0f547eb406580ca1ab4357855908ce0144a0d83f3076d51ce2bf927ea8c70dbc7f3836706c6518c009828b070a51cc036547d81d203bc0b5547b87a25012a3cc55906de44bca3a94770d5e43ec219845b08c2100c20d810502d951de2ac947506de3f9c1b3836300260a2c9c154758aee10bc2a054738af60fe426f547188e615faa37d2430c8d51b600d849aa827129c9ad9232a7e7504ca1d53698a364fcc9b49278a8d7109c22a54698376280a807c42707764aac80787c70232200c8e48366a8c73f9c1b3801728c5519e80687eca8cb0ec420154638036126c0d5546187764aaca2ad35b0ba524ee1dd93e289574bbc2559455270e497c49d545fa61251763898b0aa3970aa424091caa8b72ca438b8bb2913b00c40e7487f913a1c5c43f545996da1c5c5854fa180363e82a2bc47f23dd5156a2a92ef095551568118cd712764e1aa29c36f056e04ac7f59451816e0bcaa27c55d24fd513631e87f0a84b439c2bf870aa83f1b44303506f89260fd41db493b8c760dbc15b9425283e197c49d8a7920de1792a25c473088941be093906ea8931cc43d45447a01a14a2a18d00d2869509606081cd05e5504e3ed87c525554be615481b325f14ff691285e2a75f0f6c2f351038702440a4a8d3af13e20a6c4a853af85320a5c4c544ab89564e1c2a6836f23d145362398442895712ac9bd4a798cbe4532255c4ab27d61c44435c713166912ae9fd8a79286621ac38c84ab06de4c549c39309263a335c54f84810c7624ec21382a90232) (ReplayFast.packedGroup 6 0x67c123550b856e0bbaa84c17d027543fe00b90feaa0f0e9c00e5505933e07745c75503810a033aa80c3b3088153fe28a84be9daf1abc3568ed6a297037ca72914b29fb0a340f6534d86460d12934c585269a2e2a0c5c18b19d649a475554fb94c6465e4d68333166529fe8cb8a7ea9f34f0c51f940f866e261a4afd40f147a0ce44af54f783660872a7ac1b320b9134e269810ca9e702cc00e54f185720aec00e54ef857e53baa69c34501ae043a684c49129a5062e0c58d08a9df0b0400e53c3866a4f0aa65d22905e60ae400e5409a812532a5d4c4a3255611fc5d4418b841607d467c4125824a062c0b554ed9a323ca40ff8f06a9d71b6c24a82c10d6153a60b8816f031604eaa73d4dd1649539636d9032a3cb01548f254e3816e0bd2a70c1910b45342677792691a11537e16386b0a9bb268c1998a58a33b467410d8217040a33daa6dc08f01221ac2a6cc5230dd9535e32e8700a9ab026c35854c1a9823bbc1038d0888db156423648c78d9e231aa69c54d0a79534615582a91509533e44488490c3e220aa66c09509c55026a048b49066e262aa65ca7112ca0ce452154c9937a07745f354c7893214faa62c9cd29870ccc5ae54c18402086467c483b92b220eaa5fc5b12227197488954bd8cba0dd4a5d483b907628c4526832d12d952ee2a987009cdb1b749c349599cda2562a5cc70f170100560048015007601041f2841a9f9711d4210442d9f9643dc2168fd2a85b50b436e832b144952de8bd810ea5134a2416748cda89623329b8c70f26e152c611194b0a96b04ac2a154b381f2106a584cb091f4552c62128648a95f28740dd8a7aa95b06ec0dc8956a95716742d2857103193b5e1db941a9d7b3af476f86451dad52a641386e6a94f120423f8baa934b11fc4d254a586fe01b2a51c2a9200152861c09206923f141448f549f8db21822a4dc7130e1e27e2a4cc6251325525e240847f164d525638787131645524e1bc90c4a91f4864028548d8e2e2d6a90cc5532431522e29086eca2e315b48b854838ad244caa3fcb150e2e2deaa3bca2103762a028dcc0510ada154c8dc5475949a51ce38b8a80a8c72224a2fc7171151516e28f8422a8b351d412d54538d96147431b86eca81b14742d25307a0964c1a091c36f070a048c1b15231832248c249ac6c7291a24d2a00cb250e2e2e9a9dbc5530a3a49160c885a4a433064484350258ae21c12500c481140116162408483170512ae1c187068617155c25c4051861612ac2c2805127be2f8a5b5d2431f45284e0cf90248b0b1c442c2475989de2dfa2c2c75906170144185931c8a572dac167430ba4321c4c295830b0b0a16ac5098051248914ae29582b7280148665098051061614ac15b8a7124321612185c30b0b09284e5098051263946a60dd93b72331284e3888585203e16142d5852b057a1a8c15380510e324e1c5998a9f17be4c241858a1327d50c2e29586af0aae0dbc185812b0a8615dc05c8557097a05bc22e92fc8a57014498e85852352503429580510b56514c389924593e206ec80f8713166a50cc59484832489514e2c291a9281a14ac0289219a03e2f3c2d58bb52866120c90c52a18b724a82a23c66107a211922e2c6c10b8950e63e084a4a8634f9c00e540d80a24c742c2940d00a250c49bd86e109d216ac2ab86b70e2614ac1b780c505e6455c25c81b108fa17343f6900d06de3fac08c8051270e2cd45ef8fa328bd50c62d58585281a01449bd852b06de031417981b105de0c943899433152a262c3608625265a1732a0ac3cb09795036295805114e214ac028836f0b0a03141798feb02562f3c08c81b10d6e2fac80f8bb5090650343f6900d1f464e1c5ef8b6ea81b44bc8cc452b8e2214aa9dec6990a5114ae2c2901f2866014429593bd263a50042c286b700a216ac9c3871917be2ccc54f93090552284aa00c05126f54f3e59f833313694ef62c2805127d646a6095836f06c61adc245830b0e0646a2295c5850e2214aa98fc4ff228514ae028931d00a20dbc06282f31fd604ac091811903620bbc35c85ab270e1c649f58bdf162a109c4ca931f0b9a1fb4806906b0a562ccc2ae833aa63f184c30c8b572472481c826860b07fa11d42bf512f87725012885c63529292aae9de87ec923f0ff420c45858b0a12ac9ef85850eb312ac02893848b0b1d642c2931f0b0a442c48f8759155644bc028836f263a1c4c9bd85ab166a06ec24093cf248b2a54a0386c124894c7e38989f0a217247c3ac8aab225e161415b86b900a20dbc98e93870e2616ac5ef8b3528be522c24083bb0dc2504c2e5809f0fda0bcc80694011fd5247e2c28051263d1d6655586d30e0e16140288beb172a285c1c08b4915861d6453881bb123e518c3bb86130fe635ac9c3933316dd1d662c2805117d616ac5ca8aab225e2f3c50b836f0d724e1c5ef945f084e0eec885811922021f6c3ee87b10eb1442e15b941d17d60d9c7f5822305e6192404f88070f8a50522c2c7110b09440e33083568b0b2aac2c290e6a01f1c545ee458580a2443c0288aab225e440c807871527d61c641c08a4d16b62a7c5ae81bb055216148ea910b0fed16162408613281a16149998b15084e1c9c6b5540da6d22c541dd8d6b26b64aaa9b4c6132667198434252d38c32265295ad00d2875403e388900ea42f50c43f6510f8e32))) (q (ReplayFast.packedGroup 6 0x184c35a86f50c4e18943428bb8abc71c644ca49258c261bd434286130d6a1a7c34e86b3124a567a740c2870e0d24961fe8606911b008c74048618d6e1ae44928a5b014a2df241ec6b70d72223441e80a510c1578635b86b9162e28fc05288feabbf0aac1128350abbb1974aeb55db846e08fc0e940658d8a0192aecc6570d0953de96a8686a0c7418ca7b55d78b6e193a86bc6b706ea435aaeac1b906520aa490d55d18c22574418a86b0aba70a348208fdb07155746146924eab9f0ecc29a8448ab9b536c00e55cba87e1c9aae4c2331fc1571e017805ea0070eec80155c58cce07247bd55c38aaa0f7425b462d8c5a483aae0c6d30afa1c22adfc47321e1531e0bf94c6ab7b1b4430455bb83ba0ac41814d13ab76344c67a55bbab7607fc0fc8eceab773aec1058ef8ab7314441f255b78036004c006836f0bb543d60ce90f4ab6b122436d80df09c556ce35b85490e0156c62a38553026956be37d86ff04f956b6013805aa28703a48a14727890216ac1dd85cb084e1c9aad5c037096d400e7f7847f2005497e24191ce8ca7197411b836506c21ab404c92a70ca5390e2db8cd69aa7497c6a981431c8556a633285eaab4f155c25e52dd89124b72ad2c6f90dee05aa92fc1451aa539160a2813f1a9d372e0ce8319051a07aa6e3c4c92a05370636281dd24bd36f62aa84be9aaf355c0a1813f1ac9355e6ab81451c89358e6b18d2c9b7334fc6de81411b9536d66dc81411b8d358e6da81411b81354e6b1813f1aa5567e5f7959f1386273430a89c6ab47270c4b681bb12ad56860d981b514ed2fbe5f795a11382186c4df55a18c2e18844e24bef8c3e18943138beeab3f567c5fa861d17e1567e30c862317f156760ff8d80ab37022406755999faa43d2acbc17d06be437292ac47324a956562928134ab2706ac7fb4097812e038a973c54f25cd5646158834e9bf305fc09942f99bfa0be46fc4f0b9e163bf417f8f449e170bf417d8f0aab1f00ac0ea81cf0cce178aac6c8e7116e07744974289834a0a240f5558b850a0a8aac4c471075a100aac3c3a72299554e32c9552ab0b185c2fd5583886e43eaac0c5470ad214fa2b3c5670b3955fe05291dcaafb3ff4818557b81be04527dac2ab1f6955e628086ecaaef53c400e80af05dd55d61b582f2aae7027c9615571817e146425d43b58d5614fc2a183b5229955be2398440aadb1abc35484e0a3031ae48c0556b8aaa11baab4c5b70c11559e21f853caacb12542715563856244141bd87470f120d3a684c5751a1140468088528aac317dc2f88f4eaabf05cc09940078f5e001aaaed03703dd556e0e789751fed55662639502aaaf132485b424587420faa0d6c245048206b4326555581264a9a740c39d09420ef26f6ce811cf613346f655538b62193a95dc5492575554628d8fbaaa9f552c830554da3ba552e8e39172aa8f0de48e15545837214aaaa1c71910fd54fe0dc9272aa630f5c3339208a26716dc889488f89d2447444751078d521a9c095913306de441aa85c6c9111107861bd905e832f065c0f0511d8aae4472a71c11b20d51efe2ab80b90f7d52d628c9156a8f30f5c53c54478c2e45d2a06c2ab0e454bd620884bc913f0a9c391487f90fe4b1c44f863f29b24b1c364889ea4f718fc93d52c78dba2a6a92fc2b106f60c0a888c36d2221494e2919278a3eb0c948fe51918a5e1932688c6351a21458e1eb9208a27f07540e9900b86e20ad419f82ee99af195c327446d80aa11b2567c37329c52ae62a8940c955f1534a5a4aa78aae51e254dccd724bd2a1e2aa944687c319a41f04a2d8cca44fa094c54d02512786333953092eb0daca8548e98a92458a27ec54f09f9180e367834123e9121e1d8860288d305dc929446788d21bec23341e18bee121c0f0486d8056409a3e6d51900a113462868420899f151caa142af814a4182156c3710e0106de4f09087055a0abc51681b7263647e456842af902a2abc2a38ab90906154c474854f154e1bfc56789e110da438c28f855d0ae615c4963806d055e044404f80af094a04d43e0900d150e14a2157c0e701c60aec17742ad95360c940db8a2d068655120dbc55311d2153c55380a5159e205455785471572120c25287cb0ef60b4415682af05ae1f043e6900d0d222784871855d0a52149c26784d10742428439c871d036e25d2567c81513c213a42d2854f2a7e2b4436493d723212b2e2b985a0950f046c5438383259127864f08a9a958b40c47fe906093c32b3caa389e12a8e1c124f0c5992a822b4437886ed20160c9431c8acb12ea2b143838571030e21b41bc90770d122a6c33189e1052646fc97a8398aa93145496155478d9255045684acf8e2e2b3aaa2c71315a1550e2b485a0aa831c4c54d553f954e13b4557553d81ae0c82a9dc6a70d520272514d407145150b6a168a24aa731b6c27155378d5a1a9418f55358902129aa99c55d0b3d54c62da81c30bc954be1ba8de78cbe15646f3552d858204eaa95c5b5100154a624983b6aa4f294c199899aa7474e8c51d5525a79e29a2a91c1cf033a5392a90ca41066e26228c0c2b52301547ea8a8688aa3b089412a4f55884e3d52a8dc1911d1d54661b794baaa2f0f3c24684bca98f06141b148018cbe2002094c129298d21164228442aa2b0a0c327551385060902a88c067053d543e9558b34aa1b) (q (ReplayFast.packedGroup 6 0x340c75d821b19c9340e10782111a05330e7f0817d06c132d60c785a28433330c10c8cb9040232d210cc207043235e2661cd8d2b3a330a73ad19d298253b2671ce7524ea338a6ebcdd71cca081c66d4dd7842607ec66e4ccfa4da3c5466781ff1bad53d604c81329e2b3c541008cca9a27344cb0e94f52c36344cb0e94f519d1587e4ad93cb13195876689820d042607ec67b561b84023392b0cc6572a2a1a1ab0bcea100e23692b0ac4590a5e49528e9c5ad23a54cfe244933eac27109c6c4c04d1b11450619f9140ac23154c8434db9809a02940a644a588fe13b42524d5b9ab636e2b07c3d725b951be2a7851122893ec6213946f0a4d3c5610382191ba538f629186cb8d961bb26e1c2251e2936fe3348fb09b671aa435686069ac3370c6b081431c8135566aa8db29abb357471e81431b7d53d6103821904263aa23b6d4f50eda54726afc1431abd582669585c91a6d1d863b082d2a2cf145c8b352e58dfe1bf41e9863b08de17ac82b92e4abef006c00c82c6abe719942f148078906109ca4488070c8d1fa62aa83dd0fd228b287dc019092e43ec6fc853ca653199c1f19328abcb08dc1b6950580b209faa6ec5b5038628b2a07c575067544ee37d8684860b13bc18249258e222ca2447c7110e1e2b023b9c9250ee60cdc19a888f013e44ec4c353c38e1e2cc29b5c71115291dce447809f0d661dcc599913b864a1acc35c883b01be44ea3b9c925059a1f5435983330ee631b428689ac8ee74dac447892506661dcc35986b70d7253723b9c09f0dee1be405293c30ee605c29e1c6b311791dce35a86b90ee54dae44787d50d664dac286851f2bc941fe38c8ac2924b1acc35c892514c61f54447850d0d721acc83f8a7119461654630507f8dee41fa9b5cc81072a3182492c6b9124a223c35986b90dee41fc9bd5197877648ca89dc50d022140ce38b8a4c96ff1c5453848e591ca2962535c4310c99223e359888f14d62df68cb8335281d29ae35986b914c624969e18a3e91cb0eec529488f813e143441ec69d0d661ae43518325107640cc01f95f711c91f5604f84e9060a2dfc41e888f0faa239647295f303252396192869d0d461acc35c86a11076037c89d903311ca138c146847526d5223e41e8b7f124a13a404f869d0d425414b048113192629ac20784a1191a138c5be483d96fe13a435986a12bce20f44478896ac13541418284e90d3a1a84b0487d52be6138c1fc934c93ab1acc35b86b913aa29529f2c3f909c51f565bf87d50d664f94b06d39117694f965bf93e48fab1acc35b87d4ac1705dc3845609860a0414b02960896fb1adc5be56099816581e0408c1496fb163c5be560580f601e463f534d8d3a1a8c35986b920ee41f49a65603810a0342a82d5050609578603d8c8caa0b03bc64680ef01da01ec6064b7f902a2dfaa14cb9b0372268a5bfc30503222dfa80bc45d21f129ae0898c87082a324a4ead30b14b525964b28a6b036a275238fca630e2628fa182c4e9013e1c7c08b86b30d720c141a24a11a02e28440d989b6a82f06e445e4b7fabc21c4ca144305813e13a438f810f01be0c143598b7f09e24e4638c8b3296ff027c274871f021e037c5bf8304993326b438989868eab1d544d34b7fac062dfa632c7131655316e583871316c92dfe35993e517691dce13781d089b31a5c167430589d2027c38f810f022e580c18284d90d661adc98a44d981960c9434f86b30d6e1ae45ca8b7d14ae57fc06f8aa505521b043b9830703b64e44a824305ac0613a404f871f021e032c08b83250d3a1acc35b86b909b22dfc06f8ca5172a295caff8aa50d820aa43b9941706091dce3b9877e96ff1adc6528b7c89b3580c274809f0e3e043c35986b709b21f565c1871116f91c7e274809f0d661ae438f832502221f545bf80df10752dfe35986b70d7226745c1833714a91f5625089250faa1c7c27486f70d661ae42d28c5b0d661ae420a8b7f1931316e6538b7f8b22502238fc9250e3e12843ea8b7f00fe329a5bfc9250e3e12843ea841500fe32623eacc65082a316a38fc92509d21a74350871f0faa2dfc62b8c6501e6103c2714b7fac061c7caff859116fe03cc6464b7fabfe16443ea892509d21a7435084e3081e329a3eac6b50d6e1ae44ce8b7f0372295238fd603124a581438f8c6701e630fca8187410faa13d4624c59118d51c7e492871f192603cc62495030e821f54afc471f8d721ad401581d5032a103c20a871f01e6321c6468c890b2213d485b87a70f9d1c7e274869d0d6e1a842718b7d0b22326464e8c4500460e74042871f1b8d581635a86b918ae319462880f3005630f40ea8085032a103c62e841518b6008caab839d000d580e27496018dee1692affc6b50d6e1ae45c6899f0372295aafec5a92097412c2e555fb964a1c3c5914ca589d232a46528c5eabf313d438884f6abeb1e9c3ce4ca58b0e1644652542d8b522d7aa14c6b30d7257d2512d42d28522892afbc6a10ada2392afaca630d661adc5c180a5124d4dae9b5806d02fe5692af9c69d0d4205e40ba84e0abe31c645f355ef958657b638c8a9eabd71c5c5a855e98d3a1a8406e84e102f2043aaf3c69d0d4200f402084e2abcb1c645da49a98dea1a12492c6130d6a1acc37a89252bca26b44d486210d0a26aaaf2c6130d6a1acc37a95e51776188c3428bc4abcb) (ReplayFast.packedGroup 6 0x198c1ab8cea860b036c0c3801f0eaa1ad437c86b30d72198c1a28311061a0c145ff810f181e43d4602871d240e33aa38ec6b70d72092c13094c11812054c0cc871d18010c1607f830500fe30da182c0db030e0474138c0ff0d721acc1a283110cc61f5426086f70b4a011c0cb83051d75065e35a86b9033a075206dc187003e198c06d8c07032e31d413880ff01e630b462087d5099231c4182c40f0d0909c600f8c07032e31d434e86a30d661ae4637883b0642039cb008c2d04270c14a0441978d3a1a8c35986b9021631bc109883a81b7036c07ac01f0379036e0cb81870d661ae407380f501e6580406d8c39186250242c88c3681b7061c0cb866301ea5804079803d0d661ae414e82711076502406d9127060a1c4437b86b50d3e1a7435986b70e0a32ac4d4847308ea10542328c9f1f16326c2fb873f91922fc2182c6b30d6e1ae43ea830509d6539a138cc8f233a319c8348270832f065c03f873e909f13240694753881e49d239fc071184509c60388c20832f49d4138826f003e1a7435183211e2a18d420b8415081e065a138c26f003e06f420a840f030e1bdc34e86a1210e01140de841709c63aec08e41bd80fe305208ec07f1945011607f81030835007e03b80450d721acc1a281bd061a047417b959d04c231ac00f8c5518a607e413841bd823a01140de80f700ee30f40818c29010a1d4c63541bd823a567413081bd00ee31520ded59d00861ae43598045023a31ac1a281bd0e7e043c35b87552982054c17b824b033201dc62c8c3d18961c7638e90a08e7f03a482341bd823a31ac37b81bd0b4a46720dec07718c1047635c86b3008a0d14ace826118d61d5437b869d0d46092c07d810901de04740c78191037a1cfc191907d0b3a11d464e93e48e7f1a7435b86b9061a1cfc41c902520ed1cfe0fc807b18e506f637b86a30df230e46178c25037a309caaf813506c2159c186934d185a0104af381f9186a132442741bd83320bdc85087390e7e1d9c390906d1865047602286b90d6603bc08480fb068a0bdcace826118d6092c0de8c39185e30945db819918f204f40a88c272142047439f83490e4230ce619830d208a30b263cc193261e05dc61380d318661c7639c876720d906f602286b90d6603bc084834505ee56741308c6b003e092c8ce8c7b188e066404280cd0e721d9c38e81bd03264c3c0bb8c4f20da325a0dec39b04c21ad434f86b70cc6013c02a83e519360e741cf8c9f1942193c89140458d721adc3aa959d037a1cac1308c6b04965784107801f008931166218c4d18ee1a74351867307160bdc19090a120fa1cfc38287e7192a11cc3378c8a8ea706c4622472b82b653020dec6f7210e50a4ace826118d6007c3aa86b70d72092c10781bd29820116022872b0ea601ec63c472d877611fca0941bd8d721acc41d82f718d6083cace8261003e010c125813d2c3606f4086815300ee312c61e872d214106f6107801f01d6011439587310ea6587461781bd000242c2b0ec20f033206f4823c077185131e663c9047186d586e35c86b318d620ec021811501be4f944eac6b3176e2df44ea559d80f65672affc0eb083557a626487d498d701ec63555a580720f92635cc6b2b3b01bc61154ed8cc64bdaa60c02f019131ae137807b18d5317e01b80c890c31c4c4c7475590c253043aa80fb00f601dc62f54c1853a005c34e86a30eaa022c35c86b3298220ec19081ed29a7198c1ab472d8e7a1cb402254c1abc22182300c6010d0950a603b8c568eab020c35c86b525a221846228754a093102c3424c458d661ae4125807b00ee01bc61b8c5f184604240788261191a311463c883b05ee033439b8c6b041e41223aac75510c24f9603d8ca2983b1acc35c83451076323a3aac8610086004434e86a109d21d54af480d927ca449a3aac861053a13a400886f70eaa16942ce91a508ea30740778c9d00f630da64ec7d500f632742648c44983b13a402186b90d66044c06b883b2bc11d5602187550d721ad496886a30d661a8460e809d01ae03bc41d926d98ce46746184c1da61e05440378c1d183e46765db87d48eab13a435c86b525a21acc3aa8bb718d631442c8940929a6319a430c6b90d6a4b4400b86f70d660a748ce9275081e18d420b841503da49b40cb80e701b2035c07680931076421c62b95a5191a319c6478c310b222edc430526d8d721ad496886f70d3a1a8407f810501e6421c2718ebb194601fc6304ebb8eaa2edc61f84c918d12ede35986b70d722edc75d84eb09de296275dcbb70d661ae475d95fe976f1ad43598bb72bfe13b45f181b913792ede35a86b30d6e13ac27794288eab1ad43ea89d5185630dc61485910ea9065e34e86a109c61ad435186b30d720c8441d8c67190e32546478c43191231bc1ce84c90bee065c52f81b9176d32a635986b91946323c6549408a33b305478a80d717fe005c34e86a3053a46749369275080e18d42088c1103da305c19084c901f61f545fe52758cc61a12936d19d053a198c3428f1501ae2ffc00880170d3a1a8c31a81ed06460c8483b810901f6106c60b8bfd08ea1f542638c18a33b01fc6014f158d661ae41a2883b1819035606a809c9d7713b45384ceba36246b413f421381ea0c82097c12f259107ee0fd8edd1e0e07e468c41fb8426081c0fd8cea84273aac1098cf89a07))))) (q (q (q (ReplayFast.packedGroup 6 0x2326812806c907b1224ae1480f879e0f8c25a94ca81670dc415d80b3229d1ffe2a582ad8d720ab23f3c3d11b791f961eb84bb0d5629e23f1c6670bd11eb61b9911e8f2b13b49984793886e430a3c2c1c7018e0bca3b9c66923c9094e22e93f0849f093c78c82511d9d093e129824f1d7d1d6e1cf918c8eab119c3348fe30a9611ba3a9c0332a0d1d4635187008e430d14375810e8e3b0adcaba46e589de13c458b46718a6204d2337c283054506fe14181be8c570a0c9384629851240fc13f4605a06e07b22f3c5b10bd1159e01d92a28ac7197414044718daa0c7a049c2c101260c64234d2591fea0da2215c70506fb1a94326433d83560922150c7410f5e0fc210bc17f0e1108464278fdd2aad07962a784bc83c713341f841bf84ba0a82000c001195e01ec69e402d8a6a463cae740258302038a001c39f0855000669e800100fe34a2000c0251a7200046a180031a790096082802501da078c0df80011a8600ec6998211042e34ac698802b235a40fc302831f07ee53ba012c0ed03c606fc69a80011a8634940128d4102f2041c23a8d3f20fa34c401681051a660bec19e402d83c605e483e8d31037e34d431487850f260bec0f240259a4a11a42f6855d020e34fc2638025005a1f941be402d83c646c46978d450002350c3f3802d08e234f469d86770cdd00b60f1907d005911a66a28d250002350c0838d3f098e34f433b856686fb158c69e402583c606fc0338069004a07b4302870c83c734b46a280011a8617c408380ed020a34fc6928d33040a1b9417e81e30eb61e542f884690c550cf61c6833c837f06fc6a18001881e000469c41bf9a7a06fc1468613256e1a14ac541bf810234c20d2c03b00d905ce1d59182804b067469581a5081e350c0d484090bce58241be907d1a6e00942068d2f032a19c412581bf0ea21d9438e817702e634d48368d268e3b34f469f8d290b2226dc2b985a28ce306740d2840f1a8606a420485e72c1246bc1becd2f1a5634c413b824d041a254a0f2c38d06f900066a280ed1a4a0004016c71d1a61000601684151a6e42dc3d587ad0e7a1c840828d330ce234b42fb82fd03ca000406846719a66034c17b82fb25aa34d431b81772ba620ea016c67109921d4a001c753000600b2314c1051a6500b61f384e90c261062001c02d1a8a17bc001875507e1000e0408d31020a34cc33b85ef0c52000c3d587ad0e7a1ffc86f8205042203b46968d2b1a4a40fc26482f701a118a66a280810bde45f433b8d310f5a04143ff8d3321be1b9410282110c5234b469585c3207e067489f4755899219c23a9c1071a7d1cae23995ce8e3b020469e467181da3492300c5391fc5159e33885630fc6203a234c6771a790c4689e905e860b02e48b442cd9cce16447644271a7be4e12109cb4109e22c720efd10f142d066e6a98db6823b16a4ac240f5827203c61b68cc281b72c9448680a5149902a64f589f109e227ea010cb19160a497c58b401f803e036c07a8c03004203ec08480ef17fa305c5ff87d50992131c6088c1900820472010c01f01ea3c5417b80db18061a743518c0d004202a41908c07007a05d48938c1b01e211d42398c11182617dc1d083ed0f5a1c840ef819b180a097460440f1982a305c37b86b30d72167460c8583281102a601080db003e03d46018755053a198c0788601015103c660b8c0d1e2a1bdc34f86a30df21adc35c8ceb236246b43958c09180a044c5fe883d13aa0b340ba908f063216740c88567181e0d8423981351836193c6098c010c8a0d2451b40a981ea008431a8420804303d400f8c0d01b6300c78a869d0d460a7433180fd01e22ff4190831f007e05dc8938773209230440108c0506ae46b2010cc0d17fa0b340108bff010a133460c846908e626a409e8c130c6a02a41d081ed0e5e065438d40f581b61acc35c80f5068a20ec62b8213020e3072109c6b90d6603d441d834501b6315c0768c43060a30c401d87d50992131c6448c91023b05e408e40f5860a00ec06d869d0d4603d4082810b01e630a46308c3d04e21f5426484c7064631746318185023903d606d80f518ae084c0838c8e84270c1407a8c3101b6315c01d87d501da036c62b869d0d46310c18f84c9098e05dc6448c91023b11d489340f5860a036c35986b9023a03d407696011852084c63040f5823a1d4c182869d0d461a840888321063e138c07a8829007605dc89382f7060a1be43318685082a18d467583110e3920a66368c3f18d257a461543118322275461c8311188d1c7637b90ed032613742398464862302141668021027a05440c880a913aa1cbc4148c4e860b00ec06d86f70d3a1a8c35986b90d4203fc07c80e70202421c62b8c6110760c8418f80f518a2275427084e307f2061489340db8d661ae406d82f7068a20ec38e41bd873a45f206dc01f037a036c08ec663082e1a1207ac02b032d036e0c386f70b4a0c1407a80db0622039c08e86b30d72011c0cb926d1076037c6104311830e1bdc2d2830501ea036c3aa869d0d461acc35b86b9053a198c088802901920c4413081531fc2232418f883b183a323463b8c4d190a16441a48a849193061c08881530052065c37b85a50d3a1a84342840f09c623240c28c45023a308635986b92812275462448c9830e1bdc2d286b30d7232a465294090e3b01fc64643118df2) (ReplayFast.packedGroup 6 0x20548de8719269b243448187f10c664b2e38a890aa37b1c448de408f8a1a037c08892cb002e12540478c47229546f69f38713281e205459a86ff2c1e2c6c24093e506ea240c08d93ab269a1b749c392e51616501c83087710ef240343a687c9220246f40a55407902a1b741b89408a7cf20549ef88150dfa4f9c36e8357270d4f9e37e8815269a4eac9f293e70e262d0c2d48a7f27fb06e44c553e78dba184c3429386a7cb20541b68711277b1c4c56e53af89124c7c281914322fa0e9425b53ab8dba4e1640a837126f53dee3188f7a982b494460a95dca6f3027c4768a33014a4c7c56b536f87a6179a9a7c90309e223f29a6c81506ea0dc49a693b90dba02949bd534d902a1bfc04f86dd263e4e22184c56d06114cfe1bd92a2a0771bfc81d52b7a56e178a998c019001e0322987c0e1013926a636d89a8a597037c088957b00520322962c3a52285167e077859e9ffb046c1578ffd1a6d4ade89581cb0bd54ac64f093fca547046c2409011a022564294bca832afe28ca6f9c041084133864588627121526a627189a9051a41f23a5cce101e637ca3a3c1470e961d1c3ba900d277a0b42944c1872a654a1606d9061149949c61bd9590a4db0c948d9526385563022926c2ab2435492e35682c127f9257619a895c9c470e44711522f8aca13728f2c325236d34ee3668d3b2071467687c8276867b1aa435186af06792ece388870f1765463604a8024826704cc2a151838e2a2dea8bec0b1017a0072536cca114d9311e36b8c46a2cf1adc99f50fb886643ea329c36d0ca5047635e811c9b830cb46e051598cae1a22001c44d000537f62a78dfc9ce314647384c5d807648ba3ffc6690ffd284e18c8c5c88031b5c200426784ce284a3c2c3710f09453e2aa9414a29315548b347298cc21ca28a2c5b72b79450e28195b4a27b131485b512989fe45220adc15b1895430632c90c0a0471b4c81151238cae43c288fc54f29fd21b601d886ca21f195ca8f50f58aa2421a092c54d0249437e1959426a1630afc9f345618ac2540a84ac1d103aa067cad74a378a7228da813c035204d423e2a885a48ce30dbc1ba951282af05fc04681570ce1422e29c8fd2a0fb1a9c965506d8a9e144c2ce48358aa2199441a5049851a07c269cc5a90c2e13b469c5047817e4c7a822c519228940de2ba8549258a448c8944f198b52321430a935b18413c5636695789d5f198c86b4a6d9e2a0142524ca491d5e29b278ac66924953b4636295ba9d7f197c31d868c9a7334e47f74ebb884642542104e9b89161efa738c0bd07b212ea733c1e7035d38d615388189bfb144c25c4db78c06038a6c2c54f0a26180c6bac097216612e26a9c3c7096d34f636a93f7057a0e049a74a7d8cd24492524cd3d14fa1c5c5244d419a8219840c787050e161a2434e86d5050e0e2c2a8866127de0d4c394846b006649326a2c3bb1a724cc26a1c6b722dd35062a885a09a7f0e1c9284d3da7c24de269dd14309c534e68e087c69a6f02940a34a7f8b9a477c681496994fe4eac4b48339149128be69b8a4b15020cbc5174d379a6e2a7419a8ad29a6f0c9c1958b5c9a6b1b5c2714d33867e55dc05d90289a5f15e469785410a7a34c60be90a89a5b01b42bb8d2d1a5f1bec2154d2d8a8214f486e86a70d564d8c38691770ca934ae2bb87049a530f4c53c4d278aaa12da692d0ff1c913476afb83b09a3707c4146836087ab18741ea4cc38c72330a681c2ab05a933ae1b7812b1fcd337e2a985a493bf06e44ef91d099bb4f3416b4605863e0c8414686049987197c2f24caf8e4a31e2323c42716d6191a655c11b2b2132a62d48c20994b06e4a304ca18cb6492a64fc75d0439179e32c85e6993b037c81e8c1129de548a60ac3791829326e1588818992f0f9c2714c9183761fbc81584d989b21732645c34123653216275933098831fc41a241fb83f6310263dceab1da20bfc6fe48518d5a0b0415f922510a131e62d486c30d3531de155928898eb1b448124c7387a656a2638c617250904ce099813902fe14f2636cd1d089e346a635c28d217531a6237854b0892119a631c63b25993186368870898bb0604146838a82df00d4018816e98b30eeca09409181224dba2b5c56b0b4531561948c3c98a70ad48c0943098a344ac0e487e2989f023409a4c4d9d3611446b44c4b805e0162528c1b90c4a2942407c6fb0dfe203c8ac82f29893126424b8fb2988f14348454a2994523112102c06b0506463a0fdc1fb040a340a622d40714e131060fd8d03040607dc67a4c3f8cb638d2123c01b117e091a61ec1b918260b5a61cc437217d30de3198684986b30d461b8cdf03f239c261bc20b03ea337261ace6719b607fc7324c33802e002c0e94c2fa8b21732616c185240d30ae32e823706da09fa614c6611f4d309e0e6871c980303046004c2587765512611c37129e20bca610c3bb0b9530761ef92b0983716bc31893ae983316dc007800d0c2207ac144806b231d305e15a833f01760bc260ac2230699304e8ef85ce880316e42008606982300d40158112981f0074057913e981b0ad419f94e4981306e490d4c0787fa498a602c371229d300e237846b074e1122600c1c70e392ffe94b836097fb11cc8d2424f849e36346ba824d1b092a1636c831e946f05fca3849d5857a54b24d4c6a70d5e0c7a423c6b5108d)) (q (ReplayFast.packedGroup 6 0x17641e9831301261ac4aa9849927e102b60ce802b01f20bec06880af015a07541e990ed2c2d034603f80d085f700ec0ce802b032e40a417d802b01fe00ec0ce80d101f21aa418d8a85244a00740ea83c5016e43b4b0b80811d190bee0688413081240fc82092cf01ce3e7407f9215188e0bec03f8e3285f71a2c7418f7f1ef23cdc7af8f4f0cfa0e4417d8a9c9d071a2c7448e8d1d060e442648f8d1eb63e2417d867d15393a3603f8f3c9d1301fc7b04e8387224f0c59940d181f2104c2048e991d4a039c07f8df51d121324068903f20824b3c7ce8e831d1a311c1c682fb1521034620980f91d4a102474c80e71bea132407f8e891d4200ac0cb819d0076034495981ed29fa3a0c4d48e8d1d4e1a2c1c6905281a30bdc2f686d907e21eac39e80d1010640a60b9922505c607527fecffd033a00ac89f4ffda58210249044fdda0521bf42f14a85a35a039c5424fd1833a00ac01d836d25ae176c0ea80190b66199c958459f8a8e12448fb86cd0aca167c2704fbf8b4a05e42ce44b189623f327d6c5ad0cda3ec27b8d4b30b4939267248c5f0bd13da6865841a9e3b0d04367921288c7118c87c4d3b80d2110269bd0d50e152e065c08bed178a13ac5d34d2d8cba16fc662c2350c9d2ffe5ff836899873eb40ec831c81270a248d886d929de49749898447012630be0988b8f893202721aec17d06ba53d22c3c5a90372161a5c2c5bd0b7e45f257bc63f2bb12bd683a86e695e31adc7e842fd85fa4832574cf711e3a19147b44ab5807600a4ae64aa58d4e1a9429f86fb0c9d28167ae95611e0d277e2b49238935f10f4696497d9fba566a494c2a51e4d2406333863b256e278491248f1852606d4617480b8776202c6104895a8ce3e8a235c46b112a1192323c4830236191a2e7d5bf0afd07861ba890d0b9e0dd40f089390f0318ec86c41e186ea023c4938781127a0784490847f06e223841b688f90556243463c877b0a1e22f23c0c3750f02250c31cc6fd06ad07861ba81e10c721e044a1808f0dfe1be437e851123c6169425f86a70d5e03e4342841b0c6a40eca32478186ea1c5c486463986ea24342e7837106ea238448688bd06660ee41b688f90dfa0f5c49c86850372184c63b45cf8e2e250a2c6c387240d161e30c85ce8a1f0ccc662434f8a321f9a0f0c3752769023e1ba8815237a023c0f08a05102a46f4a0781e1011e4c5c1b8836d069e2beca0486ff0a1e161c04f93e68b0f2f3c1c9c11b20c21dc43bc87890e9a417c1c990308a1f2f3c08d849d014a0abc80e87710ef22b0c80687890e9a1b6c8e2434f8e32023a0f0c08f0e32503c40a83750dfe0db41a78d3b011e4c5c0f08bc915e226bc4948b8506660abc3b8877d1b82322c55a41e18dfe34ec0f088f115d22bdc052926d12fa143ca268af48a1f16a44ef947d15f107860f08919125e12041558c8b11ce1b1445b8dc10efe40ac40c922d0b4e16a40d8892d19864f920f0c11b0a1e2e3c6458aa503c21e344cf87811b81143e08d926d1ffa0abc3bc874d00e24462047d317069e46f440a837506da1bfc0478add12062d245a18d3b16360294287944d1681143e2d485871315023ea078375262e0d3c8de836d0dfe023c59f890116722b6c69d8b19014a143c59b89890b52161e0dc861914fd143e047940f237a2cfc3f886392755023e8de850f011e2c9437f960f0a1e46f45a8850f237a023c59286ff069e2d5c98f809f25a60d3c8de8b570b52092c7df9317274e29fa287c7150dfe023c69d8b230dfe0db41a78d3b262e2b5c58f898505561fc428786390b1a2c72047d317069e46f41ba837106da092c38a808f0b0e241c48688ed12160aac3f8850f0c7222c4482858d8b5206e48ad45878dfe029480d87c10f9640343a7858723ca3efa2c3c11b20621634a1d408f8e2a4c5c1ba836d09d2023c36691b70dda0c9469b85870c7e2b8a69bc63f1215161e08d8ffd055e161c95a8770811f127498b91bd06ea0dc41258fbf121a036c08d934520be0de494b86db238650ec3ed87e10eea1d3c9428d37064a061c0475297a37a092c7df931706ea243408d849d06e2036c9a2905f06f21b4c8e1943b0fb61dd441d9284a3cb322c28791e511da4de494b9335a38e406a98bc81506e24c5c99a8371262e205499b4d3b9e2a143c24493ff080e34ea9c2c11b24e14d3652088d1023628ca98bd47d270946ee93891bb1b81300e37f86fd18050d3e40a8371290a0d3c9bd50b182fe04da1a7c815237a0dd4a079485269a1b5c1b8824b21623efc59f8b490556046c98b80db164a4d141a78379238650ec3ed87e10f8a1d3c80d85931a6d4d163c6878f0f8a1d343ef901b1a6e161ca1d5317a37a521412590b11f7e4d34a078b3f02360aac40a86ff09124e1c316920724722d441bc855d20be404c4ca878d0d2a4d12858c815237a52141b69415269a503c40a91bd290a501c98b871910fe2f3c08d901d21622b0a80ed32f203a49c298bc815290a0dc498b871928114c5ea038815237a503ca42934d0dae0db498b94158e322bea98bd0610ee21de480687890e9a471408d93eaa38b417c98b8379179e50748e25407902a46f4a42934d0dfe027c052871927cf4c7c5ca53af8e2e2be29d5c715167942c637f86f9091242c49d7534d86ea20548de934d275624cc3f8863327cb1c5c49853ab86ea) (q (ReplayFast.packedGroup 6 0x3d672b80731ab103362f6819d2bba033424c80f5026903361f780cd1cc2394c72e8e5b09921ac41f8872b0f5225f472f40cd81120e7478f8f651d2e1ac43958f730eb61ed439d80cd00fa0bdc81f8f30873b0a842648f6b1e421ac41ce872b07da3e043d4897d8f661d6a150c2a1019d0fbe7bb8f871eda398c264897d07dd369626490b700fa3a421c7cf311e763c5c73e8e571e5a3c9c2648349071e2b6222dc07f1c8102b60de80ff013a032c041819d08b64b3ca7e80ac9a931ebc89e4c0f96a21c5c5fa4ba38e222f8222dc02b037a0674041845b015e00ec950801d07ee507a4ebc101037925c679880731b3506f60de879fa59e1d2e0ce8c0e8cf30db41b045e18ff217ea243c29305362882200cf9b097906f60de904d240d0f0603f8e84837b00ac0de8631033a44fc6f54391872213245c084c71e6a3ddc33e8f7c87230e442668f8701023d021c8cf7501023cca0f5c1eb07222ccc198898687230cbc19689ac86271c3c4c941eb92e22acc19c8a90837b020c0ce802b0076116c71881bc813b020c0ce802b0076352404e80e701e60c4c22d81bd012a0ad416f81eb2aee019c20080e2862703cc073819d005600ec96780d7227e44ac719409d9a92020c0ce85e1259e53f404e80ff015b54dcac786d51c1902766a485e1259e231c0ce94fd2566275c041802b227e43047418105067e042cac786ab097636c46d780ad013a36ac6d683911b5102b66fa8e290722386204ec043010635244eb85e1033a4acc96788c7005644fc86094fd1d06042c19f958f0d5612ec0828db11b5e069c0f6803b039e199c95b809d0b660c4c2e1806b2362065c05686790782121c2508e231bdd121e6d2874a87832e7c5d3861f134102b670b8e0f0942008c2438e11015a0e743d4879f0781121e2438e15211619dc6f88ba29b5f36bc6ef8e0f1bee36aa6d7ce2d1bee36ba6efc67916aa377c5ae4df79bee2c7c5ab898f16aa12843138e369bef386c6fb8b5d0cda2d6a70dc9930cda26426fbc61f0e1e38dc2508b229b6338e47178e3b1bee38ac70d8db10722128458f8b250c3e2612741d5371c673f74ac74e319b660fdca7845e1a40e06740418d4908b600ac01d904d20820c540de82eb0bc20fdcabb49d79a92020c0ce802b13ae1034080810b1c62116c6d981bc9c630674959868a9c271b647064c0fa9fa49424ebcd4901060674015803b08321a2c8d6903f08b6275c1fb8c0e9a93352496786d51c25389e8be84ba9c2706746a494fd0e0d383615a833f063d382e2418b189b9700649534d499bd6372c0ce802b0c62075489f80f90c6e18d420b8d49270d37c67058e1b0c8a384a699c26f1a65352e989827c9a9345e484790ed1a9237c40388d4a9a9301d403f8d489bd7410490344998d62125e24c84969bd3311c2499354892f125c00e4dcb9b96481a4b9cde9159225cc19c8a969bd337a44e1832d16a137a6198832f1319371e5698b5d06f62c0a238c4711b8e238c198890c9b8f0cb419c88ea88e322bc45e832f1161116e01581d50b5e563a17dc713130509be1d99180837b0bec17786fd241102b670d8e11037a383a041c415010600ac0ce803b04de116c95992cf29fa1a2c463959f079253bc056810508e102b60ce803b082a020c22d92cf118e4acc345959f244a00ac2ec819729fa09bc20980ad1b8e1b54a6d4ddf8c3e264a6e3d53b0e0d02b604680ac88b71054204802b0076178422d4da58722389a5e0c8e1150b22f4199890c934f53145404773aa4e2c52303c4ed09e2269a2f0c6d9033a4b04303908d03aa16e41b88d3288b71054204802b032e00ec7ce8db32572105414490410056116c8468fd1033a07ac81f826f005607541b88409082a36cc0338f9d082602bc04e85e1212219a413e845d00ce02bc2f090910ee61ffc09b45e18f7e455c09b445b8812105422d426f882a10240ce802b0076039c079826f259e36cc22d82fb833a42340ea837105dd09be89f80d7244903464e6895705322652056c197033a44fc08885d90bc2492c912831329a9024e5a7949916b9020e04180931c6603b475080711b4a01f479e826f235d024e04980d1010602b4209802b032e067401d868b150a0bec8d8913f118e17641eb9553244a53ac06b8e371c62386471d8e0d0c8a19f45fd8bc109da2e8a542d041240e4b3a22dc5d9283d03460ce802b074e2a1414481eb259e01ac068908d03aa57741b8844308ba116c13e40d1874e0342542c3a7015a067401582fb236207b4035913f01a30f4caa98442812746b417d903e810702b4209840901a2020c81f9041259e024c7418f78812717b40498a851b8e1324a8180811bbd371e7528deb1ec604148728f5a950b1d043d78a8509920fc2049cde91f1213241509502810702b420984090056067401d82f7010637a47c48f790992580c89f874107920f4c3d782451f06541c04992c12aa64bec0f6408385ee02b42098409033a00ac01d82fb256646c40f6806b227e0f241e99553244a110c0418dc71d07020479b4dc7819a1d043d78a85099209140408f38950b02047a142fb8db202b4209840900564b047fe8607211a1bec33486ab0b7212e41f240d180fe034481f807d1e7903462048f7908263e2426480ad1bd2371c3a087af048a3e0c0c380cb005600ec0ce950705820e9c0cb913f0222) (ReplayFast.packedGroup 6 0xec1d183ed8c7e10821d1c3090e2e21ba1c7d54306110bfe184871305fd0c16020803d0a1a54e217fc2ff23fa0c2418285630e710c16433833310b10bfe18487130bda47f41848041007e00f401d88930a32159c08a809f017e02e40c388671f8216043a08897060a21c415486c7265e1dc41c7837905fe387c7038e21098613ec39187cf0bea0e8c3d383ec871f027c18491fd10e24cbc3bb87f30bda224c2a786b700c60184020803b071e0e2c38b88a91ee24fbc21083b907ae21743098cff11450c1605c8843017e219c04f8061007e00f483e926b060a21d4ac090612afa22623a0c03b007a146408a8567017213f47e045eda3fa0c24020803d0bfa17b428f8567013e1d04240847f1132225c2b292d88e83010401d87171152344420d8421114e0ee4309863b094e228c3e385a923811cee06283732b4e1abc17742ff871e010401f8f0b05fe1324781438f807a0e3c70e84c91e8d1ce6438832d10b117f638983088bdb47f454d445b8bfa3b521c7c041007e00f41c743f18e2e0c221c7cf0b1c4907f60fe8ce886130e3c444830923f90e3e1c7870f110d0e3e1c78d1111050e3e1f88309008200fc424845b071e17b442f83370bff3b5475585fd8bee3b7a2f6c3091fb6158c184806300c200fc01e886907160cc463d438f88b60e3c31d888110920c24031806124ca06d47ed885b06e24334176838b2881141633182ac88b70024009838f0c76074c331926103aa43cc0d883f1055a116c43b8c29258d116e1c7863b1102184c1f891750fea1f2422d88790a9e4b1a22dc38f0c76220422583f1093a1c443ca801510fe141443d438f8bda0fc436e94cf0612116c43483f1071e212419b885f0ac71b549334479877634e222dc3f1061200fc90f8848871f010401f8a0486130c24443845b071e2224a859008871f4b1c22d83250612221c688888300760e3c6f988890c762124440847910be0d14932926b18e20aac4394479864a0c244438d11110600ec22d8df30c7622042d48849071e222435e86130082106c1dc8061007e00f419f85cb10d21fb43f981dd0efa1fe4415811d0dce205443d84ed098a130c26488790e46382418092e7017e0ac42b48379032255244398f9f2591116e22d851f10fd116e18488870e220fc6444950b27ad0c2642483090e1e2222184c45b08f214741f8830910f50fc622d84790a3a4b8444094531106018c33982a30d86158c2b4887d09060fc41a1885e87e316a48e887ed0e462d7c15583f08ac711e428e92e1007e00ec0048013068607549328ecd19e607fc75c445b8aba1c3c93f888887e321a4935887287df1b2431b94d8873b16dc7c5439b89da3fba1c8c20b1a010e3e01d863f0a3a37ca1c6c36b18510d2632e875122710cf62458f9e86371c3c38889ba862b0a2c19e42a18e2a2c0a108d1b125bd078e76086eb1d95026e04d9436837f18f428b86ec837b18647c741978aae12fa0aac6a50d4e145c7f841538a321f920a0c3892b8103d613b808f0ac64c4a069c509196903365088964813b02746aa40ad815a050c0a08dc8815b000409f8d68813b35740a2813f1a9902263b7951c81070134000407d87021c1a038c07d033a53f405686352b1603340de819d005602b403e94fd0c62075405b80bf0bfa18d407f92150bda410417b8315063603e4038855d21c6103c04e80cb25b2275c0418197007657443cf83ef011243b4225839101a61ce43a087b30f5e078c1ce8f730f0e3d943ad8f1e8113067431881d505d617f40cb839b0bda03d44b88089099a0a82066c1bd033a00ac056807d29fa18c40ea82eb211a17f431a9041062a0c6c14680710aba103c0cb803b04ce06fc134879f08b611dca52407d815a0274065819d005601f48d882890c62384c0ea407d815a01c42ae807d0bfe1c3203ec0ad081e027406580710aba4b640de80ff13ae03e4041819d005600ec95992cf03da0bdc03380cd20ce01f41ce84cd01a6020403f87411cfe352473c407d871e054c03e8e9682a71334069807d0e823a743d78da480e302b420781bd01fe275c07c809d0196020c015819d007601c495992cf236207b4a7e8067135208440669067071e01f47438e9d1cee3a2c723838d06922b642648e96819b03340aa8153016e073c0ea866704f9084617b80f9010201fc73f8e7b042239e2066c08d0e7645a400e88e925ae4cc2038c0cd089600ac0cb8083013a06f407c89d7015a103c2f685ff0bfa067431881d5016e0b8c876807100fe0fc46b3879f8d620ecc55a43f1889e11346b24071889601c47488e9f0d620f04626407180e2366c6d18da109920a84358808921d235621e0c53508e65402066c1bd01f203341f883c10f0f3a8c03e8f3e878303341f881bd01f20f0239dc9d517fe04ea1e0c0810781116e3268d4a87e302b48d682850c6a0a8a066c0ad081e06f407f89d701f20274041802b033a00ec3cf85ff0c6218d42fe81d5019a562c17582e3032e06741cd90410e0d0e6e05b85ed05ee1ac469983ef07360e741f8907b0f0e13247b343ef9f4a1264627439d810201fc73d439b8f561cf4850808108b503360de819d005602b43cf863103aa0b8c05b80af211a17f431a85ff0bda103c4eb80f9013a032c0418197007603340df828904ce2ad417b8e130736469c4b883ed0f561cf4850884f1cc1)))) (q (q (ReplayFast.packedGroup 6 0x444c11b86ad0d4a42fc7f08a370e0922a640287fa871b1ae41c648a7830e0532452c5670e09228e00486d320464314255938290271b2440948a1868647e2156c6690559226e2f69112913315a489a4897801252aa449ca7d1942523a448c6191275222e3e484a4910f00243308437110e222469793609113198421b8c39187e06b43528864910f00240358069135d220e38587050d4e1a9436a853f22ee335a440c6b906e6458243fc569222a17f438586a70daa335c8bb958090fb06c48ea487b8b521b0c9834879a1ba150243bd2f1295121d6851927090e70024330857326c121c608d91ba8a1f143c8ef91be90df067c66b484b90961e341a848698d521ab415c87071fee335a433c5ad23d50926124886585161c1a431cdbf10bf007c42ec6610d11216e216846b10b6015a418c5510cc213742d2842d106211ac42dc00f1fa5022604491d490b319a402a827e90af46fc0da8293011302243fb4855801240949b04853851606b43f29592909f149c92191cc8acf42fc2b38cd6909b002491c9207030a195c72195bf2311212e15886c10fd5212632b85b7224656fc272844100364eb2421c42722bd21063528706907f027ca1c483988fe4f8a40dc01728d91f9635387b587821c123d9c4e52ba11ebe61082b125011eb636185a921450d261b683488f53017c91080310bcd1e7e3cf835f2b051e7e32d84370ca11e4e1b7926e8f0f06ec939475b8a9610dc3c995970a811ce600484972ace00722fec6a5222917d635885ed8012426a2f1c54b2131161e51b864c8acf16f4ab745638aea1382268c6611f85130e1e58d2687e3002406094f287df079ca4f42fd98da32ea17ccc7b05fa0be46ff43ed8cc22bc21d1c47f19350e3e06287ad0d5e569a184d16100a10c1632e864e85ff00f417942199ba633340fc8dd0839f33bc067ceb31de6082c67e40c98b52515a031c04d04b5018630c928280831864425403f8d6a1964380403d8d5e4b0a01dc54922a100560fc8e048027338c0a2821880231fbc91940098ac60bfc00883410612331c00482ff00220cfc1a08309008200ec20d83b9002617f443388a30b0e49ac3fb88750ef6143a009c03d05fe00441a085ec80130bfc00883410612002431d838e80130bfc00883410612331c00981b10011004e18480c900c600fc01d8c731a260a8c00a954280130bfc0088341019217f4449803d114e0cfc43383250012004c0e780610d56169c18288970d8611fc9358fb510e9018633380110bfa0bfc19f834101920c94020803b0bc60ee42688867112e01843e5877b20ba49ac43a40619126010401d8fef09d2108201ec2ff002234441a084c280230c243898011019e00f42fa863b0192224a01ec011019e00f49778892807b00441d182ff0a320324318863d114e0d1444d87388023004406782ff0612002400981d524c2074c1a185fd112600f4a2f80610cc6350c86b81928193010401d83ee802300441f680cf00c60a8c0648041007e00ec689884d07df146490840c987da00441f880cf05fe0c2431e8345007a1e1a008c3f107da033c17f8063007e00ec15180110c26344c426885710a600f430a834507de2152008c3090e26004201ec03d0076146405f810e80230bfc067875b07e2004401d8519008203241dc841a81931d6c1f683f105fe033c00880c906121c5c45040c987da0bfc1f8803b007a146408780bf068a0fbc04f83a306121c5c2b34011807a00ec00880091126148c1a180c9021d159e42b8865114a16a462a43f187da0c241f883ef071d0fc62fe83ed0612159c3ad82ff01f601840c9879f07460fb4084946f11361ce41a283f110ae228443281b90b521d06154915a8e730bfc1a187390e82225a3cfc3ed019e0c243c3c71711210fb618480cf07da17d48cd43ed8a321d6c0318061007a00ec1f680bf0e3a043c1c58193260655223adc3092432550a3a8c63724f11ce617f8309068622a414d8858819f033c1848739019e0c24b0895428e730644aa144c386120e3e2fe945e819f0c2438984c3093a0e8c17f830900c200f401d801100120e3ca3185230686032408781930b02033c39c88390536210405288648e731274004801105fe0d0c0648063054600fc01d80130e7207746678ccb0c7a082c0ea8dce8e731ce418440cf80120044064806305460c2401f80cf1ba6077439cc71710ad033e39c803f007a20e40ee8e051dee021427c87cf0e6e033a39cc00900220324020803f007a1d4439c88388ea3010401e8ddd1b5613246ed474180c6010401f803d10b20a8c39cc1dd1c0a3bc42648ef6871f0c24261838f09d2517c24e82ff0612018401e803b002200241a180c9021e064ca2985678e2e22921c7c49d05fe0c24031801100120e3c41f88a7114a148c1a182a310aa0324431829b014a37721c7c309071e514ca2f44c38bea130c2fe8566898717f42fa84c307460bfc1848041007a00ec445932707da1ae442c81dd0ac61ce408782e71852550a39cc8590d72228c184806300c200fc0c9881b18521414930836b10ba21d41c581b506f63ab22b1c563061117d617f834307d917b62fe88a68acf344445340158a3e0052261c3090986158e28f95428987112c24e8015808200ec210863b00290fb617f804100760d1429183ec87470c241d1871310e10e8e1c7851f0082) (q (ReplayFast.packedGroup 6 0xb147fe503b81fa25d2814c573204f063c8714ffd935e09740784eb992020dc475c4e7d8c2639f275cc1c91f6a02bc1794e45838e02ec38e4811856e20444ba4e3f89fe439c6b1c6d300da43242be84e0955b3ae4556440589c21014273402180422c826afcd631c8a357c71f4ff18b5a3f762138dc89fa314c43854fc58aea1c127e0c3f308ed1d669e287589cb70e14ae04aad9cb61c4c73d46bd8d7a2ab27dac6ad05720aec7d9ca9b14f13e9624091ce9cf739ec30b8625131d3e6e98d8a48985f0b146174da59fb60adc6d24d5d8902357239dc0c506e61cec1778f8d87b20f1c62a4f8786e6434c17a80c118a93e0e1b983f118aa0bba7c0c7130dc906060c2818109bd396e3168e5b0c261a1437d920718ea3dfe7108f7d850e1a2a7bcc0bf29693dde34a85d091cf1c444734f758e264daa7b9c51911d13db64ee81bb152d301e4f581bb16391b5e36b8c069ed701346b74ea387a22a1c8b28ea29b930ac46e44aad8d7e1b045564f678e2224ba7b2c0a509513d8e05f871c9ec307144be4f5f856236aa7acc54322ad36763348af0825b15a4096435d884e3672096c35d0e11035609680d49e9f27cc5a6822515bd3d363888b409e971ad43328fa69e8f1c4c4c94d4ba22a352a7a0c2250ee21e2490290aa9e7b151c0994f3b855e0294445c88b0ef10cbe9b98a2b065e291279cc06728153cde37f90449e6b34fc36a8d4911913cce7e98704908f0dd44234f318d7e1af4796c71316593c9e389871113e13c862b8806c9e3f432c3824f178e262b8a1e6c3cd2be53c2e1c490789c4b1c3c7124ed58b1a3524779486190c2189c9288ed5070e0e24779cc7500d93bc6018803502e13b7e8128e209daf38bc9c34ed590c239b24bdc8b112f6046c4c44e5787ae50f2313c7130c3f395c313861f16a921864308eb98c26483a634c65f1a520f4c2d98c689d5b169c9a84ea78b4203f42ce4ea39fc6106272bc9930c36263a303c6071cad3a861b994ba9d3f25f466695489d3b0ddc6a14e99a362193a74bc3d728093a363889408923b24740f646e58dca2ca42768b1a9d174e6448c4c6998d229cc3454e89a64e00c4ac484669d0f45341a9483d8a0620f2742c0690325352636a83891a913a0e91095ad084539fe30995d89c3714648ab8e1b11d139762a387009c27184c73f48619cba384c72e86170c4a218273fc6631cfb26bc3464e13949e187c7094a4f8e2626324b3ca4f12cd39ee5a5861f131939e600d800f03a539de95d84730a8506b60d686508a87122c2a48133011a150a731c94f12c5398635b86b09cbf1adc24586b0861f043c18781169cbb38cc30986850df638bc72dc6dd04e21c4c388862513152e361dc8fee8eb31d645c64e57933a13bc4cf40c7884e2c1a05ac0c70169394e05d81d29c8315541e5c3df097212dc1e58ccc87bf1554246897d199a0f7c25f4deb84f237ac13e4e3bab5612e271cc6fb0b4938de2a78e2e9c671b7470a86211c631c4c0494e2f98ea16347104e2d811a04e2715c713166138a63888be49c4f1c4c5254e258e26242a55fcabf20c102d605a801c9c4703fc2114e218a3e3efc0364e1f8a8e169270dc3c71999385e160953c9c2b1c3c3898b4e9c271c4c5a54e118a3e225a5d1c70f1745383e1fe9142902320441764e0983623f1244dc2b7180244e4093889a9c0b1df486f4dff89022e448304df7887e1932269c4d30b4101561ba80550ab205b26fac6611eb137ce05f9222855b15441564df1856208946d54def8abe401a6f5c03103a937a615e818302fe11a41914d018a363402429c65710a61c1a6acd2391ab2481a6efc28b0acd377624180609bb7195c87387070e161aa4352858706c5374e2af8483200d3746158912c9b93089499d4db1823636be2418b6a9b5b0aa46384dab884e120c08d938d0a5936a62a785152a921a9c6d143099d5e0c226d1cfbf1b450c2635b8557061136966888fea9b4712ac4644da186f2404a2e7d239185a173a6cdc47d2ae521ce2b888729b2720c46144d8fa47614b25b5cb6b23990c261b7830890a7214c2b34abf82362afa6b4c55d2021359e241811b0aba404a6b2c54f0916455cac0856926b1357608d8fa29ab30614a05838a9aab1c2c0bb90d48af715ec036445188a2347e68f844f089a363a68fcf4b08a6364265ecfd503a90bf617e8d1f089a114c65e44519b263d4c2288f4c9a9b15cc3854d4baa1204ec6a4c5730e1121661ba88589a67155c28a92449a5f11fc43d4d11826a313c619871c912f154c44b48f18b521d8e02688f0837b06d48df82930fee1d8c0de4d0186863eea200c3550acd002600484008933002424c44978012125a67ec0091c4d33ce0048de8970b00245c24ce38012409a666c00922f924060048900998f00249584c9d80123272428c00910a1308e0048c22989300246244c51801231425fec00917f90246004809099770024950480f8012203a629c00918a5232600488c88ea700243a94173801205ca650c0092255176e00485da98f7002476b4c6d8012541a62ac00929e1313600494ca97ff0024a774ab58012506a54dc009244928460049080940b00248d249d7801246224eac00920ed26be0049126831b00240c64811801220424d4c0091f6501b6004806c803b002400e497d80123e6a452c237114925c61bc90e692cb) (ReplayFast.packedGroup 6 0x61c2b4934d028d470604f854f0a2a12dc23e8f7114960aa441b91dc9ee3153c28a84b7091a16947b8912101f2432c31a945aa0a71ab4602411da3821b7408e8eada70e3a5e32f8cc78c761a1244ac1c9112a301435682bb1d2d225604f80bb015e1294663411d8dba4e1c75686c106ba1b7438893df165216ac08e86e527121b9c23f8827104a326c44f887d86d62b7208ec5ab0d820d7405f8f79069e2cd45858483084e473c3fd88270dce04744f88dc915ba0dac15b8f631fd644d408c889523a904765858427090616ac36083710cc60d5c5a1898b03ba0474262925f21a21f6c15387b110fa414a8e7c5ab0d821fbc64d91d515ba06c47b15127883618d4ac44ead8dba3ab4195937a9d5b1b749c3819706ba449c31d91cd0d821b9437388270cbe1b749bd902b0dca1b0436e82a927123ab4abf88fea39b054ca3c80bd016232828e2c1b12435449e893835d239a471452184ef147d47365a084ef1655471638895d51315470e161823306ce03c462751278d820d74893511da3ba2912756c7c308fe3fbc756881894f31b9c27693c288db447c71981c105fd065e90c91c108da065c372871116362ca423f835d0d821b9c41387c3104a1b747f784a5270e0ee404f862d14f22d0c2d38b5f1936290c56e8051016707240598c050d5a3a5e15c8a9b0fc5331e3338ca11202331c59189850c620f5458f446d832e1c441ae86c10dca1b9c41388050fde2c6c5948b4110ee11fc2d5923323aa2c2c64d83b903622b74236948e8e771294583419786ba02e439d84e9223a065c74b847d07721b0436e871127be4e1c18485ab15ba0ac482551c1866245a239dc35d0d821b748e088270dce1c44192873b14514706a0283b91d361fbc3ec923328f63a5c5868b411656479c59b51b786ba27c459491b72172155c2a48b0b12062cd40268427235a18eca3c90231d064d946cf51bd947e27b4a518b2a98e718ec63948438776210a2ddc1c907ae16ea750c2a91d4146be8d7898aa36f583c59451af86ba290caea8b40a35b1b743878f231661469e01a92bca34b06e4501519b8e2625bc5118a97037247543fb87f30ef620ac349c2cf0d261b9a8c6c2931415462614b89eca30309fc9bb8280a2fb2c8c43b8b12a2d31c444c55165879e31527e9cfd306a5457e96a8688a2a3077477f514f920a2b7c7a782b1069a0d441bc811902362cdcac0856921514106820828925ad44fe2a38504a26b27c40da898a93d344d40da89eb10ee27a289ac98510ee260a893c6e7104e40ac893512da3aa44ae9e5961f036a273a893c7110dba4dec9ef898b03724f4a88cc7130e1e2a7287dcff9272543ce5828427163143962408c9aa1bb52ec9c350d395ae08944f54ea1856228ca72bc6dd271115ee2be857a9bd30dcc85048938d723a82395d1e321fa1cac89046d792fa08cc92d45bb86e248a462887e30d5a1e1205ac6af0169035616280d486ff0dfc6f4459f8ab2224a283c5070b3d00b6239802c825b1aa4096456f8c76395a258c6310dad0fbe2dd83ee81a715bc06941558c7a05521d4c3a9096143262a590fa879b16cc1e6431586b60c5218bc3172319294619b8a5098a71ae462943b3833e556a016c3b30059216632e95e490a318ec428446d90b252c42364e278e1e389a817c35d149206dc36082a9205e1b9a745ce8b09e213bc48a50a1904e209444fc5ab08fe227c8524e778cc6350a306c3b70d4e18322a1c815270d110e2a1844300d245a473b509b9f4e4e1a096c6af025a5602846c3ab006f00dc1f24f2389fa4e1a789c6af229e02d260ec483193502d615c80b5183a315213dcf231eb609ec7895081870a41f61c1806c9ec30e14a638c609c17382c58b4e3387b20f1c05a8ce192fa552204dc6fb0d62536c04d4b5984463f8230fcb2b094a2c721aec70f06b9175e1c1920689531b4424c435d86ba41f21d7c0bf23b10d7640a851f06ba12a40c88cde86bb1c4c55686dd06ba02fca37809286bb1c4c55686dd01261ae43898aad0c26187c2d78e3106ba1b444ef8ce10d6206442a98373075e175a1c7c0c5071e569c0e68f60875f0ebc7ce46e1969e185c5aa435d8e1e2ab4254907d1c6638c467086132b8a147c9a98e830b5e1ae438986e12936242c5ac8b130da231d44ef804d0d6254041ae8b3c9c672ab47194f91973218944d04f65822a41e40124ce18c263382718c1cd183536ce7c8899306622a72670cdb307ee31525d5c36b15c512a638784a9155a389a563d4cd0d6112a63878aad20fa12a436e86131c62153c288946f07ae108c07c85a4923f109c86844a9a1021c3c3708ac710c22ab49c7907d0952184c3898b2319c20aa49a98f650772482448f866717552b1e4308aad0e262a72254c70f0dc22ab456382a910c24e3c83e86130952189445d89c913423d942d583b90b8a247c4d544a985522e6449b80a52afe12a43bc83b90f92247c2528bb88b8b13b423f85c4a1032ab43134b6b82362daa5d5d57f014a1de43a687c9094a406c5058b63175636e42b4854727a9296e27884ed14b5222e052888b2afd2b1e4308ac70c4a25da83ec6dd155a4e1a83dc33d1fc141e608b808b02292a261548a88a0ef15cc8904e3f891238fa83ac4ff228d3ff615b8ffca0a702fc179504d87b200d425f4d538a3212e428c8d5319990cee2be833aa07f))) (q (ReplayFast.packedGroup 6 0x209c388938727122b7431691e9168615342d690e516691cee010901f0fba1924360835d0dba1c449c3937b271228a431690230dce2d0c42288250b5a2d7c684873a8fbb192401086dd011e1f743fe85bb270e47a4402d40f0ab51ff632480210d820d7436e8711270e4dec514898b0c5a1b9c5a1882503ba1df44b890de8fc7199c04795b28fbb008404786490d820d7436e901f0fba072405b8acf05e60c9435686e70fc6209c1dc87c30e361c44a8793888fbb008480f808f0c921b041ae86dd0e224e1c9bd9389145218b48f486e71686153441285ad16be1cee2408b348e37199c04786b524dd192625480210d820d7436e871127be2c2c324938910ee0cc44c546498d82140c24480bf09760ee44c5923306624cb22ebc6dd0e224f7c9bd89f11452528a277c6dd0e2228a2254c711235d00863898020894b423c82784d087d3154487a859d209e03e42b488a708cd0ace0c88553016e0dcc74782b302d5031e0e480c6877f16bc25440c7818e3fba1cdd1770e150c5635483150e0d05c62a78515017e06441b9817102d611b4159d5ad296d09660c8908e832f199428f935307a620d47e1958920aa106a08ec63b1a5231cc2da889d18d1028652d8a5509de295a032c54f0a2a36ac20a84be80bf21cc26e402180ca0084198831280431b040cb811d0042019412c85d706ba1c3c5918b3114f2209c41587fd0e1e2c8c48587c3094a028404f839b004611fc27686c10a3e2254a4d82b326a618c4718805f162601346d342b39326242c2e18b550b5a077440c8c9b0bf60acc57183e90e360dac613871d0f3a3d2c96783bf00be01346bf45d78a9e02fc822425980ca065c360835d0dba09643878a2f14962c8c4858a79205a55fa2e2c6d107bf04b4358425980ca008408e819712b20962180d4dd07be570a12cc54f0d820f5c8228f7323c6027c23e86a70e1e292c4858b3d23821c142d6855d0ae22d5455f8e210bae2b8a063c4a50772027c82987e280cb3a5c010c06500421b744b9406580421c3c6d980210662031c2e2811d032e1b74032825903d61b8c1ae847f12764f8c1dc88fd13050966063802106622612032c6e30d720d741b88663227e187c4c2893b1f4e260a010c0c70b8a04740cb86c106ba00845958905163a13b437388270e921e2c3e187d9100a129404f870f169e01944f9914f06d60adc1c6871d161a3fac0268119029250d40c384cf166d019635c83710cc644fc6148b37161a0d5c21394351696046408d85ad15be192415b8b588043031c2e286c106ba16ac387802116462cc453c847f09da209c4128c9b1756227a010c197023a171406380210d721b041ae83010b961fec41386e709d213b447f89ed130e01943ee8b0680cb06d48ea87f70ede1fd43de85ab0776013422b8259084e1914593806513be2cb22e5c5ab0fde172c8ea8c2107721cec47ec72926651cee58384ed13d10c0635c835d11fa27ac18088270dce13a44c281b523aa1fd43fb874d0ede1cec0268b050fbb13742b48d928e7727ac47e82590446434c96b836b056e0e141b381191a2205240c38e1e860327ac3f791d5036a2612010c70f0d820d741b8802116462cc453c84ed214100861b885ab0d721b041ae8663227e187c0108301104e1b9c2768b271f4e2c1c61083bb18b21fb48f3809f201a0a9c15882f30d123e8c56c8119257d0c0689f861f06e216ac1ae87ef1032475415381b10e760bca010d13f0c3e198c1b885ab0d721b041ae88fd162e2c647d390f3180e1dfc3fd88270dce26141ab8b1f03ba17ec26284c90042401c18087dd15ae0de440191c925ad301e89f861f0b561b041ae87ef1936475456b81b10e761c72394c7290cc2147c7e19055224d2b56ac4841a914f3f8c20d473b813e147c1b887d90f8616ac1ae913f0c3e206415382ed01f6423c871855d0042316439d461fa92e382a063c5c5023a065c28a80bf1be61ae438782ff018e2cac4828b37169e36a46c98f4f15be3d7c58640c78a2a02fc360854f097212fc1dc847d06ba48cc8f387ed0562403405f8df3069e14542a784b908fa44842ae861f114e031c29348a78c3e497c6d48ad48c3f36a456d42ff8a9e12e424786af0d4e12fc35c837105fe07040b945c58dba20ec45381970b8a29144828b1d1d4202943bc87c90c3d17161ae811d114e1b0488e91bd0b8a28f427686e71f5644b22e2c5ab0552486c2e28c06a23b1c3c360835d223a28fc51e8a4b09da21dc51d8d4190e6350288ec5ab0552486c0dc89850b8a261a750ca45120a55fc58e48a78dba20ec4534dab8a2a4b0c08b8113091e063c0714d7586da470a453c197023a1c3c2a785150d820d746ba91bd114e0d3c91192c3097e11f41dc8ea123ce24145868b371b523d3c6d58ade9d4336a475048a78a9e145404f88a7120a2d3c4f9911d0b4a3dc43bc818707a21d340a6804d1619229e04f854f0a2a16ac8e891c10fea1fdc1e8874d0ef6477446889cf1476169402688a69aeb1c3c2a785150d821b748e792c3097e11f41dc91e523ce2d3c83b86631aea1a141a284150225479e2d5904aa3cb153c35b82a91d424fbc52551cf8e1e153c28a86b70d82027c8e791d1148a24145a785a522424fbc0c3856915be2b1459b51d18b5648cc1dc91c0a39f153c35b87f50fee1d343bd91dd11a2292c2d2912127de) (q (ReplayFast.packedGroup 6 0x232217fc4ed16550ace36a9114843f0f443954171885a1372054cb0b07762c6a010c0212a82008488c8e970151047682785a4815302a4010835d023a05c435c821f0e2644643718a97151e2054548847f1276147c90c8a8d0aa2137461485050ad220c210fc171023a02a4010835d0e26446454b8a8f102a506454884ed08fe1b9c2eb88271bd20dc42e541718dba20ec08e80a900420d740b8871322322a5c5118a8f102a3504a0c8a9113ba13b464894a882e31c4c5468a97151e2054a0c84ef15210476054811d017e00841a785150a9e02fcaa486a708fa0ebc6f981710e260bfc5468a9711c62a4c6d189dd16d62a0a08ec959015200841ae8713152e288c08e89dd1eda40048ea82ab0fee2a0c3bd91311b51047628a8d330e262a5c2d588e3144644642a786b723361b7c9f788151aca2a0c5488a930556120c08e904b013e0ee488f40a99eea008601080a91d2e4dc2063c51f056502a638980a900421b041ae86dd169a031c35c846d263a4dc440a8df518522cbc2b18b2109da15ac413821e8ad7454c1dc872921b1158e28a8df3106111b60638021015227dc360835d0dba2c4498e8815165e192405f85150a9e37cc69992c31b522cec484847d0d4e2b84382804d023615742d281872479031e01080a913ee1b041ae86dd1f36292415494690376324498e93710eee31c441387f316a61b9c67f92ad09d20ee459784ed1642153c7b884be815311b41b886b9018e19a47d380a888db008406387130e222d146a09370818f1c4c06340d389221b4c2b140c7804211b405480d30b762c840638815165d031e360835d09da031c3e4882d043f15ac37340d3815211b40108a490552034c7cd890926e218b45a9899103ba087c590957f014a1dc4817877d09da437ca498b2e843f13f410f446d8152205423645098d2a129a236c0a900422c445a686c106ba2cbc284846d0c932c8427688770ad70cc44c8446d86e2145405f846c8a13008459780d312121b041ae8f9b14920aa49b8821f164213be2768876843f2cbc35b85150a9e4fbc5708d651676120c08d811d013e552435387050aba3684383411d958a4a2455f40d3a43202a68aa80218e26008427780210152047432480d30a12205410f85651cae1c449dc89f115ba18b41588225168616b4972880523d1142601082138da6408c72d813b895601b2069c21f0c92047405480210ab202dc1b991b90e7614240c8816b042615ac41a844901a6006409d421f804220543dc8649004202a408e8565043e3d34a0786dd0b561c449dc938913e22b7459a82b1044a1ff2402c54b166a1ff6240811b1095087e36e9387023a1ee432480210152198415b836b0d72396c380854b1a2236947f583671fea0c9438893df13e2262c89a821f0fbb0d5c5a1421f83ba087c03d8eb48f73192408e80a90042156405b83730e7606440b58213291e034c8c2813b1866514239dc6dd270e04746fa80a887c3072433482f307c21ab4a1743e183920bcc61186ad07c1192601088150dba4e1c01080a90cd21cea2ebc6e7104e16ac71a90a48acb1554823411d80420474277c8151cd912a628184891a4d047605484ef023a13bc054866100420d7425485d70a121544917885b09b912a627780a900420d7425485d689df02a4010808f09de1ad461486dd09de20ec01080a90aca20f40478de70c5a1b7472b871127724dec59a8b432afe12045cb456589de008404780a90a9647a2277c021102a159405488630d821b7432484ef0e224ee49c4937b27be2cd405282a923ba16ac24088368c93503c0104565804202a404783ec8953142412c42138a121594a7040a98042205405440b38d6a52ea054c71306ba008432480b3095213a436e87b9269e02a43888b1b161601349c387dd042618b432f863b131653dc5a18e830fc707746c047dda32e0eec3fa87bd08ae109c3ee47b9816612a41ae80210c9213a4388890313e22c2c026903720462cd422284270fc602fc82391470772488422b8d9f0f721ec491993df0bbe203a3f1c0210c9202cc1ae871109d213048db85d689531c4c32480b300a2008480f86c106ba1b74054871116362c2c56e82b1044a12a41b993870fc6084c32f863b1f6a18b44c594f728a22d0c0ee950d1dd91f8e1dd91e709021f76a078b34895302cc028835d0c92008480f871115ba2c2c58d86dd01521b049c385d7204621143168d0916862cd42d684811fb902ce25480b300421f7436e9387100a14123eed0470df61b749c3873ba0460cec38dc9af0d1112a638984a889e343e414044a98c920d7436e84a909e21c449c3866306ae46bc5a189010c760d144c58017123a4872254c6490dc6008424486b70dba12a43888b0b16821f8c59a9387084e1b4c3169023068a262c5a1955d088a4542254c5c3095102ce389871b016e008480f864906ba1b7405982130e224e1c9c48b0b0da614142a695cb16691c6e38986490042407c278835d0dba1c449c38b0b204646bc38d863b166a11146208f5489e31b7451484f11449192638980210d820d7436e86490e761ff43ee8711270e18b45a1898b06621b9c412877d21ce503c1bc855b1da221f48f447dd8ffa192435a80210a06122405f9047228e0f3c1f1880f18aa17649c9473b8fba192401086c106ba1b74028901f0e760dcc8b483310dce) (ReplayFast.packedGroup 6 0x27345fc8b0315a621c44a150459e964f6496782a50e2e26544fd890d153e2d5c58a902f852e35e60ee804d1af140b65c58aa91742268c4388aec9feb4b3c1728f4b27b21ae48b78ff18a3e35fe387949b0e26446458c899312162c4c5aa804d03ba35fa7f7c51f020a106a7e5c2f3270e065c7e54fdd8e2e26527e5cfcb1b4300846d04fcb8dfe179c9668411032e0f242ce956f26091ff661987fc9993557c664439b8736554a7e1c9430e2a24ca7d7d18316dd3eae2d68dc89f53184c860835c9a9f077408d804d1a9d36c650b8bb515f62f3c5f589331b622dba3dcc9bd15862f9c3dc893290df1ae47c38c3310de1a2482b91a308de00e43f44f878b623e1a1d9d5532ade0ecc385486f90a62d34352886e9f37545c73c4f8799ae443c8d04f83972a0eec5b7412f870a04ba7b8cad3178a2fec5d38cab056211fc36385ab214532d6aee9239240e08c465a4f6d856e0dac9648c4f298e1c2a7afcad9270d208615888209a5f2f9c6978bb49eab4a2c5924f0b8daa3c2a6f3cb5115fa2fc45cd8ac91bce2fcc9b386c505624cf272bce5716a119265ea8bbb0c92157c5f14f51972e17a27a7c93d177e2f64a718be69a632b9438b8b028f5b2fe45e28b03174e2fd45698cab08fe1eb2655c9431606371c5698cab17b921e6453887922ea24e2324cb511cae192243cc8a722ea2bf4564938517a9150643c8d310a813c5e9b384a69def19a484d486590ca2eaa776cfcb1d753bae4ba85470ad23a9a765d161270d3ade38b871912613a8657f893d177e2f645668b771be2287272dcbbf17422ddc6428be6914f2bfc49e8bd9270a2b3242dc85b16f521ee158887a8123157404888a69caf2bf41bd8ac89b5736ac38b871917c138d62748e3184e2382e6b28df79abe1fd49c487c91fde58326f3cde7159137a65b88bf315fa24e45648bd5143637c45dd4de797e62bf494c8a1a9b6b4b2c4814dab96821c545a74da5977e2e842758be693bb2dc457e893915922f8c5ea8a1b009a27726d0cd091b3f1c5c6784d9985ea1bf43274d83892a43ea6abcd571b6a00021dac54d220e04ac1b383b5046612623d6c2b10f5936064fd8a9f16ae2c54572861f167e2d6c3628ff098d315a409486af0d5231a26b2d30907764e226afc5d1233216a45fb4d478b52350623f91f09a770eec5844d398d4a335a684c9fb121a2a7c58a8b3315ca2cfc6f88b5a8b3316643824d078e2e2d5a678cbfb16f62b4c5e28a2112862f746f88b02999f19b43234ccbabe22d5a664c6a72b01056e0ad85a4996b15cc1c54cb383b21c1a048c717012227ea634cd4b2b0131567fb8706984f1c645f148a79b8e229a610c64f0ca216f42204217826e05f410b439b8dfe0e6c29f4c079fee0a2c1c5801b1a7502460488b14973f1c5c4fd44e18e2e2c52048c90d153e2b9459f804d173d022e00e80910116138221dc43b0c992fa642c802f18552eae38390bb0e092e7e08d8d46944b1ae45129420972f0eac9524b758d52193409692550e092dceab7864c96d71b743888713271209c459480a916b334e45a14b538bda37dc00e4b4d8cae214c34486a52a26335a5a5d56f08824d5c3854b2796ea2ef43ca8b9e95ab2b542324b198e1e1c4c59184ed16612c5e389870f22322c4c59e8b2316aa0ac42408b11877657f2586c70f1e2d2c2e0968e1f222a0bc4582c6a721c25602370c6d1247231ac383461b8dc2188430d8b4a95c738543898b050e1e2b8a582c6bd0e1e2a7459e8b550dc22cc415884830b523ebc9494ae18da6503c429c8530e0922663888adc8eb715a42fe88990eb642a239cc5690a8e247439c4ad98cb63e9a567c65b15e12b162db92f295073f9c52a8c4e94f30d9c5148c4e94b7198452bc3d12ad529560338243145128be1dd935d184128a61b0817d06cd28961f191648c1b183457349f787623f5ca3248d589262352306cb15154627fc94c8b78876f1a9c35283b6848f16f412388948b7316e430649f188fe57f24f4d4c71969277608d956293071204825403d8a2a02fc01e49718cb6193248ec5472739242632d8fc2807b00f417745458aee151247ec715176a2bec5618be3179e2f9c15888fc91ff100c20d48fd890621ea464d2a3179d19263248b9a914f2e9c569894317ba4a8c581489f8902316244ac435218521f627f83c707ea107a2b1c56316f1219e272841890b70eec5d343fb87f616dc8c74563974a2fdc2b18bf29097562420c44e789c2102c27348458762138a41ecf870382071c7c145f7889e17dc5b941f983f232ca41bc6951395004e0098cce905b33240fa8cca83f302740fc8d5e90572b0c38a8ad28be70a24aa945ef8bde17c42f98f508bdf3bf42f78f08900b16fc0e947fda57a1fa62f6864e8f7307746af439187224a1c67881ff1d950e4677b83911d6d09463dc81f91982094468347b99d6e35fc1288eea8a8b10e42a2473b88ce156a395c70f0e222fa2394cd831b2e19146cc46e384ba504210aca210e2a285a101c215041e080c75446df8d5e12ea34ac99b084e26d2324c93915fa2b249518bd48baf45cc23f86c70562219a2e5cbfb0e2a2faa2b5c75d0441158e30a846d8b52202a216c3e3018600ea004c0090fd10fa643985a080130f742aa866508de00c400494dd00ad0bfe17f8b1c843f0f4410f87830fce3ea41f443af9a7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9c12b86b905da1bfc552851f210e3a9c07c85711dda184c30f8d931c4217b4887461f900a00846f38d090222187c43d4aa584ae0bb437f8047017e0b9c28f8fbf21662a92555d0f501f23bb42ce4aa5ab3e190415283b30caa1eb443d8299181e3ca470c8ecf1e8607ac26381b521c90b9e0cb804704ae0b9c4db851f1373387c58590e1189256024dbc0211a121c5c74b8cf085e340b449042e784ae011c35c865905ce3974175851f16150b9e2d89151008e095c17392cf1c5a571c178899f8ede11c443cd05313f511c63b782a510f211c46988883162a2a7c5ab8d4f167d220e38b832d15a521e643b8b15121a2a7c9e88b5690ef0a4c38b8d8716f601344a1476f9fba2732178c04704ae0b9c28f92cf017e571c6bf42e78cb216c417685e7259a1bfc20883c916e6167212bc04705e21dbc17482e7064a1ae408180ff017602fc0578257270e1984380854b1b61095e43c938710ee220c0ef938710ee21e412b82952b1210fc01b841a91e32bfc47c8ae711e22b924cbcbe3127206245a84257a71209c4437825691071ae40108657052a06a48b085ed0c9e2d4c297823b0e164354a888f81072121e64ee839a8edf0bc43b780468e7f06d46af91bf0e7d1dbe19280fb020603fc05d80bf015e387c3b7908f100a00846c08de7022221ec2c290e31f963bb43098e32900b195c14a85ed0c9e5624603870b24aa106a3b7c0bf07372b8c3d687170ca90bc602382e905e24e1c05780bb19422002178ce97008e0b9c7a580fb0206387c1748da100cb387c2d886590bce0f245b985a2808f011c17782f10dfa1bfc032839b100a4e1c3b780210f7121be01082e585ca077a433c25713f51dbe619886f11061ff42bc802b01c61dbc0864833934627344cd89bd138e270c78c89ac900b4e1c1a78f7913b91e06196907e8737011c1cd878105dd15062758ac2873701949c3409189d62aa2032c04705de0bc40488c33073601942a091151992133a2a0c6b921f6449a032c04705de0bc4048839b1cf230cc37f86fd00ca15a443f93db0a823cf2032c04705de0bc4048839b21f60084684887b1be2436430980651bce187e2c28e331f950e6e37f8879073630cc37f86fd0a3e43d47df859d106611ac071857118221ff487b439b8dfe21e46d086411cf21bf485495a507350ece30f8ae28737147c2118867005620143264091808e0bbc3c08090822337c44ab4091808e0bc41778197012251bc37f88790042367c6c04091839a0e6c4cb819728de44dc2d892cf0dfe1bf49ec83b30a3e006421d8fbf0272038c08881132aa63174048870a932f065ca3792cf27b23fc21cdc56918920e6a30fc70f1b65011e30f9085229e45a4023888900423de43dcd38903be09c48a982e504af2a7c5ab8b3315ca0ac436285a9155646fa0fcc71903f2285a023d1690c3e42141928f7910ee011c01081df276a008412b82e58e322bec0fcd13117d5011e192861f210a453c8b48f7910ee195c14a9177087a10fc0d4805d05ca0bcc37f88830af228dc0fc8047132e3a2c82287b8808f03cc0238b8f00da1fa411d801c83f301749dd81f90216356a172c6570d720b943fe9161001a14cc297870b0e0a3fdc552499785e607e437f8539110506a60f782890352335a43bc8770c0f181c4de89ad09d6268a43bd3ed0d7a1c444db8997133e26e443b51778cae1dbe7db8884852b195c85f864d0d4a219212bcb2513f62a7c5ab8b3315ca2c545ad822505621b142d6847f009a1a6c3b7829504ad45a674b914e9f6732847d9516595862f9c8dd8afaa2a700849f65151aaa6454431d9618a2a34684a958240a29f187c842938696cb13ac5b250df8a8e15a426781090b3942162a388798ad2421230fc61f21be21e489acdb113b937be2d48deea2632f9c42b8be29b6319843448a732a2215fc385828721a9277635c912d004234244ee87191b6144b632b88530d4a335c3268c070e1611ccab7857f0036019c12048798c3e1ae487d8879224f147c6c948798c3e437c87d80211a1221ec6f888791bce16147e58e33223b18647504e338b5606d414980890ec62b9a43cc61f21be43ec0108d0910f637c414983252a9214542a790c30d4e1aac25f861310ca1c149738e33030e1c1c1bc8c6b035e06c41cc87970fde1e2c43c50fb8cae43ec420c5510d1229cc71090c71082545287dc6570d72214c352910f11093f2e7e58b009be326d44e588bd135a25e44c08df113353f2e7e58ad09f0f3e1c63150f39f962c02872c9b5134622f44bc933f1301437e74b861e8b0b24ac489892711f224f447589410b0a109c3618faa9f972f6c4388bf69afb2bfc5458af315ce2c040ee8427009a01746be487ba0a6255a30fc61f270d195659f8b51132a27ec54f8b5716662b945ae848310f5187e32a8fcb0c82430c3d68c0f21be26544fd8a9f16ae2ccc572861f10f706d443d50df8caa3f2c32090c321a71c5c3d650c3aa9214542a786a70e0a15c42d281051d7519569c38fcb064a19541a78ae28cab00847e5832515c6552428a854f21521aac3f284bf05e600e495e865495c72c6457150a98dfa428eaa490a18d56426e3f2864c9f973f2c9c3505393c628744f388cf10e2283a009c1090216004a827c933208b24847fac4eb124d3f2e7e582e51e9636847e582e50cb23fd48228bdd16ba) (ReplayFast.packedGroup 6 0x2fe45e2885b01910bd638a8faf17ce351c5da42e197c61c545fa42578d72011c1b8865d008a397415082478266011c02286b906e2197472e94b9008e011435c83710cba39744478047008a1ae41b8865d1cba0c6c12386bd008e04cc02286b906e2197472e80652b3e095c3ff86e7104e1f0c3878ba325e22c9c5b185a90745095e35c83710cba39749c542478d72011c1b8865d008a39741cd40658cba0dc40e482e10bce0f6c1e49505184608d40578a9a808b04cc023837100ca0114123959f04ae0a8432484d305ea181c2a08ff51265150626984cd170204b493485990ff61c9438a8be7176a16a40ee9007098a17ea266c54115650bd615084d324d213341928fc3105604b415885c717da2f9c69785a903621c8c41f82f4899b3f0c2cc877f0ff620ac096959f0e4a13342e3c5c70e2a2f122e3c12d0e4a046c2af900727e616a42e388fd17f1133615889bd17ce2ed40ee85a90bf60c1c26690068e4b403c5e74599825a1f647a785a919362acc55e94e31585134e096926917422e544908aa9170637bc5c542a185422bea12bc04502660194a5c80470266019402282472b3e134c5d182570b310c6e198831a8b331af43738827271616647b385a90caa326c4734655890211fc49145998d7a1b9c41387d90e1e529c2cc8c9b15822aeca718ab08b3316a4714404580ca04cc023865d06e214142ad846d0d120a745d586a519ae193412e958908b20bb402282f289a701941cdc70f0e222be2170c1c926dd091e0e485b10bce0c1411a8a9b07b60f240578c2280cb0e6c03286b9008e0dc456c813309a60b84acf824685c3011c23682e0848f0bc4123812d24d21eb42cc859b8e2e2a7a2ccc2b109c20eec82585a91a0d0bc61788b2489a70e6c096813324d2019435c804706e22b6457f898115fa2bb457385a90c320eec8258d31054e0b82238c9a1135611e44e2439b80ca1ae4023837115b204cc1cd847108da567c2cc8e1488e30b84269839b0d72011c1b88ad90266166423842e185c2011a2ccc6bd162d134e032804705c2567a238c065008e0b8470a439b808e0e6c586846d8d5a1aa45d5823119ad0e6e0238b0d05c31ae41b88ad90cba1a2414e8bab0d4a335c326825d2b122d2c17982ed074e0112032c0470b620c1411a81c90bce019415d8a9a80cb072435c837115b23014176810301f6019216fc2e127d60e6c09682de85c304b44bc82e11369091e5ea824713850ece38c8ae485bb0b7457d4133808e19741b895b3008e16ec35c865d06e245bc09982e385b20b6c16e95ed05ba04b415893eb05c20b8c1cdc90d124e24f42418caf1b810b8e09682dd27d60b7e38c8b5705be2cca170c9c7135a22f416fc5a91ba50b765a48bcf137a24cc08d916485b7505457242d997aa270c57e824792722fc4564811b23762d42099c04702661ae432e837122de091c7ba42b98e262a52123c19b0e220cc435e8247277a0ac443587131686240c59485a903ba120c34d90070e4a093e2638306848f0cc431286e7104e20943c5877d277a091c1278b43165216a460e424fa4e2370408d892e848f2cd46e08bc883371c44389898a8267011c2dd86b90cba0dc48b78270825b04b455986c3159904b636286c7177d044656186c517cd02d65e186c715a1022630c95ca808f066c0238089022200840968133219202d43dc4133811204b46d89386825b044404486b9008e1aa415d812d0aa204cc8128c291b260b641708c030b3241542694133808e04b4088819b004219548698047011202fc7894111808e0ae435480890d5a25c421b8c55048e10c48c740898336011c3548089022200841278d2b0f720aec3578549026602fc97e424f849e02240cd89dc849f02249c3411185b602260cd8047025a093c0108de91a12044443d861f052644740da808911e1093e023812d03360ae435686a90d5e21a462a82a50c82567c16e839b0caa21ec12782df21a5093e17195c7049d0e6e1cd819b008e21a409683b287370b740cd804710d2567c32082a505721aa462a86af0d5a0b7c17195c7049e526a16fc54f258612f46cc8f9b007256e216ec19b008e21a4320812d064a0b74861839a8337011c0cd846d05be3d2c756446d8cca1ab4990419b808e066c7da938685b7011c43493868337011c09689b708da4f6402382e305be0b6c15d812d02721ae435786a92aba21a432c916f0e02267c38787131afe242c6d9859b033511b6023846d025a26da236c6ad0cb22dd42f3443f976a1cb45b742eb974a2fdc2368b7885cf2f0c5f584eb1749095e18d8331111d011e173885708e220141758ae30f02011c444886f22a5011e2388805008e095c173885705d62b8c3c092e9087e21ba3c0cb51132a219c592443fa5d21e049748295087e00dc32b80bb0ffa077c1388d65036a3b4a571c02111122daa2ebc02116922a7c5ab8b3315ca2c942eb8b5a955707147d94aa587ae179a42bc2e705d644d4402ce9705d5187e0108ad116b643cc4a045858b6234a2238c0bf008d0bae9c382e7808e0b9c28f8e1f160a4452173c2e7008e1ae405d80bf0c3e0bac9678e79257a074c0d184711852335c01084471bce0444684887b0b0a35f47e588571d4111c630f92cf008e02fc17382570c82147c2388551155511c671695c707661954238887a8c3f011c05780bf0176)) (q (ReplayFast.packedGroup 6 0x1b4491c920710ca05ac2ae944b030a35641c5901f050e09c418a8b3f15ca2c5459289fb16b61204213884e862b4c7498493eb0e32109c4de8afb142e0a4c6e142e5807a0bc401082dd1bea044416d831504e20b945ab8b3f15ca2a7c58a8b2513f62d6c2d48350862b00f416e8df505e2008416d8111203e0b945ab8b3f15ca2a7c58a8b5116922d6c59985a9084e3742172c2e525d10bc601e82dd1bea1ae487d82f082230b7401e80b706e6197c0888c0503921aa4236831504f20a745d54111807a0b741b991e90aae1ae432f94bb0c5a37d4178802102222d5c59f8ae5153e2c5459289fb16b616b41a8c481084e1b146e44111807a1ae416e8df506e6197ca5d82f1004247a42ab862d27124c7498493eb0e3212042138ac315f62f9c0888fab142d0bc6570912c857716dc32e82f082d702dc1b986b90aa60644747816b1a960aec179827518650bc636886e121e2139430842dda70e0b6e90c803c83f307e418d42d99e964e1a099cbab1bbe1c1201ec03d0da63f1409942ad80420e8a099c2ad02661eb401092390aba00f440a920705b20de49c487b905ba0b6caf792a327d10b7656188c915f50b6682382478df60d5a099c2ad007a20543d6802105ba091c2b282f10266187c74b82d927660eccaf685ab05624fac38c848116ae1b140ee86190d361fac84187910fb60d42099c021138e25e44da86c5090204ca123c2ad007a20543d6802105ba1b4c10b9023088a1ecc2ad850510ca454c30f88790f72143412382d90e7e16ac0da87ed0f1218346b293eb009a109c5504247804221e430f865f0c7653dc7418725044a57b4123804d1aa235dc08d86548f7300849da47b3807a140c05f9147208e1bfc24487ad0d721ecc7388f8d078e31346c1801d03464e4a3d9c80f0bb228923d6c2ad007a1b4c32b8bab21ce1cb61438688849306ac12447258042279c4c08d7d11f119560ee8bd88c9300dcad282f28bc3270c4cd883727b9171e213804686a3046c1a886452201171614b89fa8b771c644dd44e18e1e3d1a156c2ad270d0b7e1118425215d0ab640a803d807a0b7c1569239240e0614266c38b0cc60a7434443fba4d22f6c5d68bcf171613345b342ada70e00f44ef85bb007a0b7c15683fb0b8e17842e284e10c9117162dd85e1007a0b7c15683fb0b8e1b4432a84e189c2171232acb0115da2bcc57395cb15f919264c08b030c462bf2270c4e11ee1171601e82df0b8e178460745bb807a0b7c2f085bb0d72171460786d11a6219245ee8ad312862f146e387050236120c6b4464985be0ab435c803d0b8a0fec270c71709c22a7a2e2c48b0bfa1712270c2b109c224345998b5b167e1b1c2d5811b090651122f0d387007a0fdc16f45d78caa245424189168b8f18c4ae243fb855a0dc436886b90b6e197491c90f11cba481c1e087b287ef32d401042e3aaa618c4144956885bf00f416f9207247206141c582870c6a1a2a16fd387007a1b4488a82a504ae00843688cb3042e0b8c16f8a211606250c5fd8b5d17ba089408d82931ca10b7e0108b9f00420b8c15282970e2e24345728b5b05be2cfa1f0c6350c11087e288821e85c70a944ab89cb130222f406889b505bf089408d8e5084af48e42b986d1222a481c2db86e10716184414583f707f507ae4cd89b51386272c42189a280cb16ac2d689be808f489c45483d4808b12044d2403d807a0114023806504ae07ac01095ee83d7011c022803d00ca095c8a9802103d61ffc16e82e30c920b6c15882de85c7011c022803d00ca095c010915303d61ffc16e837107c2027c38c85d683d7008475c831b03d60dec72b8b25162a2d245ab8b3305c62d6a2ccc47f099b13ac49d431b95fe2bbc5808afd15f62bb457382e388fe13ac4484257804204b4156913f05e249a4099861f1d720b6412b8acd151623ac5518abd0c32046c90b919684af16ac096824705c60ac412b87eb16ae1e3445342e3877616ac57f8aef15e6077430c804112761c9c3f684c50bc1095e15885ad19361fac3bf87db1b822cfc6ae890c848f2b9c4898b77162a21c45b341338042272c4e38979130222f44ca89b50b5a0ac408d887480cb4e1c01e8045008e0ab48428021025a49a4032861f04ae16b40998ab3151623ac5698aa3199e2af2099c5ad1a620ac412387eb0c3a04ca12bcd0717f1091e0ee85ad21061fac33681338f1a32aa032c0210edd00f6023803d0a0a152433183711a8601942dd82e2807b4e1c02385bb0c8200f2064c59b15a500f60238371017e430c01e40658042011602383710d72197409980451cba019428288870192091c1bc825705b657bc0f5c12d056209c418d8f55099a15041dd8da50b5201043f6877d1da218640f5904a8a832d945b744cd825a0ac418d84cd09a7186466544cd825a0ac418d8f5526123594978877f19960ac42d48ed123de07ae23f81ea87471c64592431b938e26b44d186071a8e266a12bc04700ca19740228133110e032435c83711cba2daa123c7070e161a948c840c98392318a032c6b9008e0dc432e80451cba04cc032959f048e04b412b80c905ea0c6c1cdc4cd15510c6e35c83710cba39743ff82b117024e2c38a8faf17ce2ed41dd89f085eb4e545cd40c984ae091c09686b9008e0dc432e80451cba04cc032882b0d720dc432e8e5d0ffe0ac49c582e105ea) (q (ReplayFast.packedGroup 6 0xc6c0cf92bd01aa011c8a240d5856e0dac15d8fe6808f1b442db86b11832126c272840b209a1bec8784037807a1b4415b836b0d7216bc0e286b105c63f9c52a8f9e802700f415b836b0d72004c722803714f202fc05791c3046e007402385050cc6156c06a811114f208bc28f89e9189e0d8c0a490e300da03e41f9841a8293198c381885482234fc484683a50a3e27a462783630e061a24871847713a9035605f85050ab60adc1b581c91fb6040c07d814313d2168c032c571135d011e01b80bf002600f415b836b14f208dc010926923863914057801d045e027c032959f03d6044402380d505c20524a09871710b50526173856317f503563208f6d070a035428f841907e601b206ac0bf056e1ae484683a50a3e1c0c21080f921c501961e48c50806f004c01b806524ea00f438e81c11c8a14142ad897d00820adc1b585192ae20f1c20a801d01aa050c0c992bf02f6043a0a1c6630d110196009803724ea00f401b8da90026010401092690cc61c740d882b7180a25d41b586130a3e27a41a8806506e6103c0a483f302850526020851f24d2198c0d8832521960e2c344870b030e0a4495f837902320e8c0a48b1516b62cfc5928d3b16a10e8e49c892b1226248469d894082930e643cb87990e921d7c0a4806f04410dce3318fef21c615c40a1cffd0d1101964e58065134622f44da899b138628bc1dd85e102862c221a8d091026a4afc3444041846e34e44524037a70e00dc01e82b700263014320897506d6010428f835106e600641f9908113d24d221b9c51f0846432c08290e286a3147c20c41ebab3e272c0f589cd0cda271a020c2b7180a0dac8488649074a01049cb42e581e204d2020c51f12ea0adc1b5822f084204144f48f2121c500de01e80130e3a07047228ce1270d004e01e82b706d61ae40098041013e29e405f95c705120d442ad870123d245841728a8300423f6c00d810301fe111c01b8373074629cc3418eba874749a42ad916123d20e4468982f505ce184c9c48c5926110d4602080bf007a0adc1b58a7900260d44541801b033e3f6ca95810301f603fc01b838b9ed2438a1b9c9a312ae22f44cd8837138601341dd8d9686a300f415b836b008229e400991592a2229cc50842e5856e0dac35c91e922c20c6c7f5819f057729546884041807a1c7400982b706d60b94a88804105763faa020c03d05ca1c74315804085cb45641728ebf06350b961b5871d056e3fac0cf8a5505773a5c6884041aaa60c6a009c03d056e0dac152801314f2571c14482bb0ede0d4402082e905c90106009803d056e0dac53c82bb0ede0a241528fdb008203fc6894351921a2c545ab8b5d153e40bc4fd42e58e2e220c43b8a20808300f40098641017e0adc1b58a7905761dbc14482a51fb6040c07d804115063e849c38f6d0e06168a088cb8b02222d82020c0bb015e08fc020801c85770adc1b58a790512571c05f8ff1270d010605780bb0bda3f6c07f8d130c8219641e485e880270a9401e82b706d61c7496793d9008207140098a551fd6008409a8019088e0b9415d804780422d5c0238b5c85cb0a9441b8957117a266c0688d888083010401e871d27b24b3c4ba8325054a567c17282f383f20bca18dc2b706d60d9c5148d1085e70a944ab88bd133603440268d8c85cb1af41728da9270d0b96acf82dd8e1e1c4c70a8b1922f90b6e2558ede80274e1c01e86b906d619648b780410e3a4f6496782a500261dbc0fc82bb16ae18745ae42bb8e2e28844a18b7b15a62fe41498d7883f307e44868b1516ae2a7c4fd804d0fc507e638b8a2115a62fe414981dd1df1004e38e93d9259e25d431384e1054a1c4c3878b131662242c59189f9009a13b40098da680834e1c01e89750e3a19040e285df0bba4f6415282b706d61ae4380804114aa3fac01095b10ede006422381f91442250c5fd8b5d16f62f74149961283f300843b7871716ae011e5ad8a9f008e04ce58a8b5b084e2cfa020c0410a3e27a487185712aa608f403640419fde1394982403d807a01046fa82dc824b3f5486d40418082503c01e80410a9a04942829387007a02dc020854d06e61ae40c88c691d1e09d4a284125808200f41b980b7024a0b6c0fc82bb05ca4e1c099920707160a1c179868a862b4c746b28ae885e704cc178c635270d04ce010813285cb0b6c020803d06e61534a1142bb80823a6c01e41f985b6010401e83730a9a1ae4765416b972a2f8c5f58bb51f0620e2099d3ed03f21e02096c9a31736188c5d3411195522e9c5d085c7174902264e084711331010601e86b905ba37d4088816b0cc649f4757812d00420d5c0208b57167e2b9454f8995162a2d4459286190b5212043d74041a5d202241389309271257c41dd80410fda1c643be8dc11585022618d8ae715fe2bb45798afd16021b4c044412d85ba05ac01e8eaf0d7249f40888df5016e0dcc15d846d05e606c41728133025a2ccc5ab8b3f132a2c545a88b4905e22c92096c12d24d24ba418a827106a22ddc55185a9104237021a8c12d24d24e241dd871915862f9c15886192bf90c565738aff15f62bb45798afd15de0bc630c84eb28c104ce369813321cd0b9601e816b05ba37d415d81111d5e1ae493e87131cf62264138942b0e224e245a18a95166a02a42d482b1130505ae088803d05ba37d4178802105ca) (ReplayFast.packedGroup 6 0x8e415641019d0a03e408040fd8c26027c01084e901fa102c840857703f20bac2d583510473202c98441eb82b20dac73c82b70c9204bc19281eb14e6100c11c941106c20e0c0d2841c847339e45398403052206c40a7861306e638c20f5c68b05d206c40ac814f06d639e415b86490c2607ac1b0823904a2043c20790810aee11dc0fc842527124c749848d6523aa37dc3fa8dcd0f7a285c9e0893284a33a140828100847313a4084840b210215dc70581f9932e2d445dd8a1b052637b20f5c1b122124af47db802b1c6a043a0a7c607029d056686f8eea829f272c4cd89c3134647b44d641239ef2004a078c03d056e0dac35c871d017602bc02380f10da248e465d86b121d20d9c14483e081e300f415b836b01e20a2468d40f18112008405b803d0e3a004c7ed810301f6387c9f680ff01e2375c269899681e3022401080b7007a1c7404f8f6300263f6c08180fb1c3e4fb407f80f114e63aec05b8089004200f47b1871d1fb6040c07d80ff013e004c70f93ed01e229cc02395c7056e0dac35c86830e0203141c1810100363f9c121853102460b9c17a8351087e13ac9c8412382d6077c128858a82030adc1b5864911fd03c61c88c3505ce0bd4063d3890b2610fa062cfd12591022605b8013007a0adc1b586b9011244e432e81310bc6031c0e380c4818f2fa438e4089802600f41b586b90bc6031c32b8089270d0306152959f0c8207e44194089816e031c32b82a5007a004c06093d9208215a491c959f0c820bcc01e80c7002615a405b86572472190407880c120820a940918975011239d407c81011c3d048e35e80b72b3e0c9416e40898e1e0222078c0c70cae4e1c6f98012818f00f4009836b0d72397406386b9002600f41b58e5d270d031601e95db0fd10306009803d1fb61c7408180fb1c3e030432b9386818300f438e80bb015e004c3f4803d0e3a02ec057823f16a502de01e82b7002602dc0e6836b039203047f5813115564e1c06080b7039200f4009836b056e3fac09889a9189215a42a3853d087203141b083830a8e3882062cfe90e15030601e836b056e1ae400980b7189216c43589553039a071432c8739077e03046ed8b53260a0d7c21e80af12ea54ec07b80f30c763aea060c0b7007a07340e280130e724e1a05bc03d0e3a02ec0578ca11002011a01bc487006e2d72023c03d0e3a3f6c009810301f6387c9c34037890e1712009c03d056e0dac0099451018202dc06a8013018202dc75786630a0a1ae401e8bdf06d60adca288037018a07046008047208206c41b38119024e056400e827d05223ff40788cbb07fe3e2a078c02124d203c434283f30c2607ac091814f05ce0bd42a08d3b07f507ae934842508ee15740f583fb0a521f6c3d887c522ea396a0f5cb7117aa109c5f9414f804205ac934812303d60feca30852d15462c540a78b7683d72d445dd8bd515922fc47ca814f9f1e1d7c3ed4123974a2e6c5c591d528ce14b206ac25d0285031644d803c8183011c01b803d06d60adc00994511cf202dc02882b702461ae45ef86570d1229cc2bf8441085502de9c38047806e00f41b582b70026514435c8553008e49f44408e791fd602dc06280c107e23f340a792bd1faa0d8438185a0816f00f41b582b70026514401b86b9008e49f473c8c330aa606446998e8f1de2126c13381d31faa48c43818360808f004c02386b90b3e00f2023c03d06d61ae40098553056e51440238275016e0352078c9cb1336270c4d18d3b136903561b5951a808f00f41b582b70026514482080370d7252ec33582a5008e384201bc03d06d60adc00994510d72072401b91e90cbe154c3e680c79bb60e0c4424037807a004c9fd8036808f0e0c11e828e806f4e1c01e801306d60adca2881c9018d004e01b803d0026011c1b582b714f203c406a91c303d6097442e41eb9fb6040c07f80af0176007442e8261078a1d5420d40d5802600f41b58047006e0adc53c81eb01e2035411c829f10b9088605780bb003907ae02382bb0025011e01e804706d61ae477b8012808f0884023803d056e0dac01b81eb14f1088601e836b00261ae477b80470c8200f415b836b006e29e41448013054a03c401080d5033e3f6c07f8d130edd03c601e823f015e02ec45f801c806f004c0789103006d03c601e89750e3a06c41928013056e0dac35c8037071a19841f6870105b20b844b2802124d20b8c1b3836101e204641c181351f3e4fb400c81250e061a143448613052241a481f831b0eaa119c212837304422d5c5ad8a9f164a2d4485281dd193d0dce27482e705ea106c8ea80430bf1088601093ed24d2309c1a8937f23aa42943f687f50eba40343a682210a5a01bc4959105179d0d4601082ad17290c6e203845908ed0b8e01e871d05c20974009885d006d0b86009803d006e0b64330871d0636067c06a823d11090b6674b8036857719846634037807a004c1b586b91dee00f438e801306d61ae401b8047807a004c1b582d8806f0c6c0cf8f5f01a9004e009803729a600f400982b706d64e1c3688c751ec204ea01bc013007a0adc1b5804714f200dc0f5d1a7007a0adc1b58a7905121b4435c8f63015e02ec65d86b11f9a04461d88610806f1b4401e82b706d61ae42d780370d623d8c1d48fa10bce2a0a023c013007a1c7401e9041056e1ae401b8c331cf2)))) (q (q (ReplayFast.packedGroup 6 0x1b7474b854284730404110c6dd1d19081e1e0864c83f319341e0870c83d7179c1ed80e507922ffc32c85b10d6a1b5484d86b083a73ac40238cec81370f2435a8bff01362a6a0e6c5e9082a17920e4cf5922ae23a41d38442838f155c00580c329d10716a6d8e4883830afc733419d88221692059c66706ea02ca0cdc3d7025d05d6052869126961b9a0b9c77f049d05be3338f7a82d71054208811720f2317a098c0a5172255fa097c6312885045628c8cfc81cb00842f392cd080e04c427480e50b621ad4aa982351536045424a812e822b00842d888010262045458c41598dfe0a02098c02102021b74098414f90b200cc6154131a59a179c2088415068a20ec7ab807b1a2d04be3698ac681cb0084966863b01c9048e08b811302ea038a072c10112b2008408086dd068a17cc07284e0822b2a94010411184665412080c6dd017503ae30992cd06b9039696685e718c61054152818a81ab151c29f40d196c2013450340bb802645e405d4037806e034205dc0130daa0cfc06a836b07024fdc7ed89751a7a4fd496f8131033a02ec0a791b081ab004c19f80d5181a408c69f82b51e1648fa06ac0e501aa03ac123850481d7039406a801301d618d4316833f056a43641f78e5305dd03ae07280d500260cfc31c90cc81ab004c0728d3f056a0cfc36a86b901aa402c1b88663017e02bc05d82ed03923dbc0e0832113ee03ac0738101022a1ffc088411580261b5415a833f1a7e3dbc19080e701d61ae420d83a907560492088d08d0835040634491a30fd1035600986d5056a035419f8d3f1a563c2c03640f79a7e195c44240d581ee039400986d5056a1ae40888c331cf20454091810109361ac47ea8db101a904060728013056a0cfc69f80bf0201048e072811100261b5415a833f1a7e3dbc19080eb0203040417741159e6a004a088c01301ca34fc19f90cd02031bf444240fd83364fb207bc01301ca03dc36a833f1a7e3dbc0e68e17155503de07280131a7e03dc0099141015e02fc60b865f067e1b5415a86b901fa3e1c6618ca1035e126207ec0130daa0ad435c812281ef54ac0f640e58a86004c08080fd01ca03dc038938700260cfc09792070a3e48e42cb8a13022903de07e80f70382004c36a82b5201603940e380af0d7232ec088822081ef03dc00980e503d20ad419f8f0b1de64e1a07bc0fd01ca004c36a82b50d72056405f80bb01ee3f341d4826f076205ac2dc40f7856a45fc07b416b81ca03f43188e7882b3004c19f82b505de1bfc07286d5063a0e1c9c38c751c41053e24b8c52825f38bc00940fd80260cfc07290cd0dfe3b5a072c543002603943a5801301ca03f4080c2b3270d03f68a080bf0daa03f4509870681fb0cfc15a86b91c1a181440d94fc81cb004c19f86d5056a1ae470b832101fa02ec07580e702021904acf814f01ca07044fb8173083d039600986d5056a0cfc19080e501ce03ac05d80bf063a0e1c17b82c9054a39e48d080f71cea3f341598607025d053eacf864100261b5415a833f0642039c07580bf063a0e1c86681fb0dfe0dc41528edf0c0e3d0c03c8d22825f09ec7a18f5b072a3a92080c013067e03f436a82b5064203ac08089b9270d040635c80fd0176004c19f86d51c2e0ad409781c513ee02fc080832101ce57fa097c013067e1b5415a80fd017602fc70b86b9219a1bf4091cca11ea104062ec8b9681fb004c19f82b505de1b5418e8387270e1bfc36a8ede81ef1ae485340f18cca4c8206ac6b91cf2074cad285c100562d343208422818f1bf434440c58b7a2d2c85f40c18e2e252201ec1050b49004e01e8213002502de229844d1ae102d645e899b009a255a044c70f16d9011e7588cfb03ea342a009c03d056e0dac35c8013008e5144095854d220e0d9c7f6816f0932125ca418aaf0c9629b41da8cea808f004c05a87ff016a02dc28280c1008e022401e8013056e0dac40880c5257e3ff429885331f81031605a8143016d030601e80b5016e198c282804705d2071c0e08013056e0dac06080c506ce04c48bd85310a660074063827d1f823ff2063d0ed255e043a062c0b5016e198c9d28046818300f405a80b70cc6141402382e9038e070400982b706d603dc617801d01aa0d9c29885330d0a1c142058411076d02de9c38013016a011c2a38569007a0dac15b86b91cba09a41b081c1038e247400e84970a7a10e48404047816a004c3ff80b7007a1c7405780bb016a004c097836b008e198ca82823306be007424b85450e3502de01e8fdb0e3a004c05a80fb0206387c9c380c50a0902d6009803d06d61ae405a854b216a4e1c2a5856921be133c81d859c816b030436880b70112008407881b1024600f4009836b056e05640a78e790c9230cc7f593d920821ae49038fe904e20bc491c855d229a14dc305886d07ce108c2748315016a4c246b282fd0e52081c787844f1e1902d605a8b791786400c5d240c1816e022401080f1024600f4009836b056e05640978c3301c64f6482080c103d625d401a92bd06c2431c01e80b701e2004c04480212082048c9ec815901821a2c01e836b056e02dc078801301120084820812f1866038c09193d90362056406081eb12ea00d495e8361013e053c73c86490c2603f40808f65081e42042bb81f902d60b9c1a88d65018e10fc7498e9082d700840b582eb0b56) (q (ReplayFast.packedGroup 6 0x38921c6c2e11c4d0b9e32d836d046e30ac02982e70bb64204218865087170b8488c43718446575a170c0930042196c170837106da08dc13390bf070a10c438d43718126008419f82e106e20dcc16c838b0e221af404980210cb653443898add152a240c59a8b431652046c2d48483103a401c3ef855d0a5a1094215438b8042024c170837126f90dce873833b09990dc617988730e16467c8ac43518cb6390c344801f04be30a2170c09300420b8432d83571e4e1b749bd87130e2206ec54a8dad16850cfe4438c3f0d561a943cf870685c3024c01082518cb621020f2c23f14f1024e2e186dd0176024a09cc01902690226388808881271c4c09c835d0c42024a0edc35d0c26576454e861b14064514903877103b60de4702413992b20084170803b03621b7409c871103ca2a549c382a918e221345a141e58042074412b865d0362205469690a103aa00d401c81e5067e0aa46388b1f04a22cb219fca8f04a22a4209cc02100761b74511870f26f6292c43f81d125a20d144ad884d0082291c967934d02723712197c2ab15110b8646882e106560cdc45742e191a200ec0d888e3055231c448393b90042095c0e840c78f921e5201dc6dd0176031c04d93df0e263cd404d80c7120a29141708b2b00420cbc19f89f304ae0dcc1a8837100750dce73f861a86e33cec58e854f0cba34b48508d52867f026c0638021067e39fc70a433f8136031c1708b2b120a2914197824b067e00841a88e150a9e195c28a8da91b4602f40588b850d4e1fa4326916d047e31b21a8cb1d05fe05d219fc32f004224145228adf06ee3cec58e86b70a9e458470a432187b212fa170c71305c100ee01d8ade85c3026c06382b38e2220545a0424f98964602110c325049d031e36e80bb05c20884063424f9c1e093a13dcd49075d07061dd84a6818f07040638f35051d070636e80bb038250cc06341c18e26031c13d81c110c21c4415982e115ba0aac9fe921a85c33cd406342b38dba3cd498e427b8e26070452480c70dba1b5413d8a3d0566273c387937b06a2292a159ca330dba4dec27e82e1147e29049a68dae84f7292443091970e221fb4521900d056609ea0e0c71303810b8635b848b0bfa0f7a0e0c0c70dba0b840e087110e1e0dc40dc83210556417463887710f120cfc60a8b54867f1b5438394d30e0a0e240a48b4286431b543888b0d06a22b720e0c2e1018e218436e837703821adc19f870f064206e4155905d18ee31c43bb83b90fe617343478af509d223a436a8853270e38dc5aa43218daa0c820e0c0c710c20b8436e86d50e1e0c840dc81c1055631dc63883bb163e2134a4a41c195ae0eec0e0432191a2273c9bd8a4b036a013443f885300ba307a170c0c706421c4438789930daa1c1c1c482e113150dc69bd8a4b06d71b541a8cd4905c10c86063837706421b5438789930d6e195cad98852867f1c445868add0cae350a190c985018e218404d83bb0382256cb0f8c76838328cc4f281c111d9031e36e80c700262562063c713018d0bee29284e4818f031c17d8a8d00421b7405d8a3b03720aa46388b0f0e1e213458940c78e26031a12bd1331969031e19086c105f61894010809b0dba031c16481b905520bbc1a287111dba31c43bb877b0fe620bc2e685d30dce169c1dc83bb09d20cfc9c38641292a1b442a782db04ad0cfe32b86350c9a2d0c58f87e522d9031e19086c105f6189401086dd01760d14387937b149621fc32b8815147e13bc51e8d43109a291c0d480c703ba3aac0da9121139e097c2b3432185f61894010871122322a5432b887f102a506454884ef151e448497385710ace1a241418a0485f70bec18ec31d12b10bee17d83210c42026c389802101271b7473d884d01250c8638986dd06420b241a28021013625bc36087110e1e262c4c9865710fe20544c384ef130a350c19f803b018e0a7412f80c5818a335a19fc8b12c3e252402e8f6a86431c4c36e801312b50c7636e8012863743b487c841a862b13b452e43138e56172a17ec6b311a90bce2a883e885e31c4c8d642ef86524692176c6b728410bae2de843a85d318d4562402d8d5600b2173c5bd11290b8e24684c2837f228405d415582aa06fa170c66310a90b768118e3e85b3195c2e742ad855a1dca133c2370ca64bb2128c4ed02e9053e02791130d5a17b40939138807708dc42c814f17d2002c01d91130d5a0b9489c424f8d6e122436d80df228639c430283f517fd07ae0dc89d883830294948419ba3be33fa0b7c0ff097d04be0dc8c7081d706e46d640e5abee491a04dc25102de09440cd81eb01ca094407586d90b5e04bc60d8f7b0dfa093c65981c10135093e02884ab1c21079e1b793f481d7094409782512742040413382512742079c58c825127420404075824e83cf094407280df07b612c40f38cf2857718ec333868484a3094436e8eac84a3486412842b79e621b9a156c95d274509461568e6d01ca0adc15982510daa040415694330e1e4dc43899241161a1c148d68b1314962d5459e82ab0aba120c2d6891e856f2a9412842ad8ade0942147c71128b909f6244850319f9084636a836d070208449fa427b94764d34a1a8a4084df54ac8a5426988fe5032128c10101d6091c74b825104cf1c3c12ec71314960cdc18942519632093e3878e250e262c8c0ba8a4a848f) (ReplayFast.packedGroup 6 0x35600f829d0aca2bfc5ab80bb24fa29ec49e856f135e35242b98acd0e161c140be86a701aa2f6408d901d013e552420f456f80d215c469b45658cc60db46a18ba10aca1a2400f8c291cba52ec5bb8bd9127a120405d8041204a15c453d84d717ee1b541a9841f084e2b341a281311ea6378c1dc8c4b1a3d15960a189af070a3532284c5d10f9214222b1c1b3138d156606b832d1599151606b89728a8323ac0528aa8802b00541c8453d8a7255ba29bc5372b4514eea5685348a6f14d4ad094ad13b514d64e195a114350c9e19392f90526418a299c61d052e077483192f88a0b0a4c282452d852e14160d9876c8413082428241fd83fa07da282cb4f131a0a5c4f9415d8a22153c35b83d10f06423c10f87e7213224242ce90fd02ba0ddc135802c89e349542ce41cb8396070c00e44ef81ae256226bc0d71075134e745904e877f468c34341f7877e587c52281b313e5062e0fb818a899f2d3c49b818917c1133638c8a1489872f6455e81dd136912c65399158894f04ac93786a31fc10e3e1eb838e83eb14443f3404790363f5200ac015094e12c40fa80470992334a258cced09923342253ceb1041607fc947417982ee05e4988445980ce0a8a1d8c3b11e3d005622c84c91bf6005466a429b93da1c5c5054299853625344c3829913550a6e14d91891661126680a8c6b24fd125e03582a2890f0774465447785124b5413b4471a48e1102236c287202911660238ec485370a6c8c64453a092405212ac2c11ffd088697a84b8841308241498a188413254c14c89c081af035c10480ba81af3cd406b416b87460ccc8f140d782d60884316816b064a088431d82551202006400589e10daa035a221d4f929f50886110816a887f257ca734335866a5492110c221270d097612e89a6815b02b472380ad236a36ea21ecfb909e1035e5ff80d6887312dc1e78ccc863f42f408640d7803a035c70b94fd063d0e8e33385b5038617a2199c6ab265225f20b5c16b064a0e8c19b927b066510ae7ea83de87ff450c1fa8ccc879b3854af543a382d636aa19ad521066a0e8a1dac54f0a2a3a7c4be83cf096d095679a825486730cf4627954884df0b041da4255a3ea3a348fa816b064a0954199850d193a0ffc42893a104dd09568fa842b02d60ccc1ff83cd055a10e45e091cd29ce50249bd871916fa0ce4316899516ae11fc4b4805103661b0c2d68ae51d7e0894a0682910ed2095221cc04d02d60ccc8e694e728124dec38c8b7d014a26548b981b30f8e3afc0b491fe879b18ec35a935307a631cc69483cd21fe1aac3528ca110da3a22199c9c314ee0ccc5a843398d6a1b5438395530e0a4c141c483812b2611cc29a857e866f259c19c833714890ede24583b6885710ac4ed43b78d6e14ec9fc42218c7a231a0b5c209017605aa10dcd3f00d905ae79a816a83b3567c3208ece82d708249bd816b0442184c10483b70b8606e419986230c32086ca628b571a7e39fc91c920729da25a40c2838103b207442158ae50d16089453981a519cd08861049409076e578a108c8bd0c3224f20b5c20926f610e4104940907fe0edc1928d3f042205ac7578863055a08845be843ba046050403642218e324c546b28995190a06e4a2a4211a94208420b5c209064a0ffc21c816b12d216aca04843b0e3208241db899515ca06e453f822101b510ee104832507fe10e40b589690b5650241db8a8516fa10ec9e78719132a2b940dc8a7f013e52d406d443b8e32265457281b929c6519c8ea416b8daa198c383838902d6408c38d416b8daa1c1c1c4866302d634ac38d416b8daa1c1c1c48d2d0e0a34fc33182d90afe1a240f6819305d611cc00f8e170d0a42fc3268fd704be09843558e7122c205ac39d443984124dec1ff8209281250cc10483b70e3226542158ae5087203dc98e4439a3ae08943f6878925b642aa215c957066627ea210c941014a2e9220fcba1014a24f220cd05515a90ffe104938687f702944d1420f96fe2a02104c3250d9e47ea0f5c20903d62552104c1b5037625aa101ce63129e06d44e941fd8e3203320fbc1f7040607f467241f7841207dc1078cf687ef046c53443f18236417a1f7c71714850fa625981c087cf1c5c5fc43e194e24c2c52c43df835654121edc2bd070244421e5c55508c90f1636a807d10a50f0625d84d70835075e01a81d6877f170c89543b79e6a08e21dac495261d0ece249801c875f212c84943ab812601b21d4c65d280a1efc1ec86ab198a25f20e3c04f038d0e8e19c896284b30e8c12c88630025076e35386ab03b50e8e00992190026008412c865b0ab24564a888a7307460dbc9a084ab053d0e8e444918b284909661d18e6d04b2004a1d1c51f1cd9049e0938366872b18442058608871b25f42fa438b85c2338a18ec8bf230e08fc00e42e180364dd2009c31d0025076e4328cd68127196c53540138dba004c01086dd0b86024c310861705c21c4c713938716aa095c0ed81bb293505d62aa85190795024e1c5838d05520b8404980210cb61b741ca8e250e1e1c4c9c3855102ea1adc5679125293606ec6388b552bae0d54903439587160e3415486c105c2008404986dd072a1c3c38993870eb62cf40ba82f1159e120c1bb83f70a2a2d542d48c7920961dec1dc91dd013e36f20bac6dd270e1c4c3878b2302ea205458c439585c2))) (q (ReplayFast.packedGroup 6 0x172c6ea80871e06427c39787372ab2381c780807f0259009e01985e31af6171401380311e0a02147278f030b96375402c845d1b7a3c0477d85830942016c27a84fb0982131c36e80d11c0e134c076813f1ce5016e2e58dd5010e1f443e787310e6e427caac813f023d00ce2f18d7b0b8a009c0188f051e06172c6ea8efd098a00cc02c844b08ba3bec85b95f5111900ce0188f051e063bf426285c50b9637540428e4f010e178c6bd813d02263bec0198f010b06105478385ef0c1653845d840319e0216f402d85e31af6117477d8f0108963c0c2e58dd500623bf4446879d0f4e555c03f811f825a381a018c05b0bc635ec2e58dd51e06117477d84a1004611842258031010a393c043811f1d56048484f8735081e1e9478385c90785048620785cb1baa3aac7818efb094236f478385eb0de617245cd8aeb06ba046c7f98b86823f016c2f18d7b023e117c1f0411f8bc635ec02d8f0108c231bc08f80570b6a207c739411f804e16f202dc4730b9637540428e4f010e178c6bd8f0302423bec08f805d00b604f4007909f08821cbc29290ac823f178c6bd811f004e171208fc1211df611cc2e58dd5010a393c04385e31af63c0c02c813d213e1cbc3a185b51ce605840a884450a4a047a0a8c37518de535a090c5e31af631bc8d596152b0e43e4055c37529ad00c604285e31af63c0c2e58dd5006214bc0a880ab094204820a8c0310a5e02142f18d7b0b96375401181219df611748d583492b0d02ae1a385cb1baa021472780870bc635ec0a88e7302421d1439981cb01563bec09e901683972ff401885cb1baa021472780870bc635ec781909f027a1714013905521da08bc2198ab51fc104860188525068e172c6ea80851c9e021c0904031868e11cc0428e4f0bc635ec78185cb1baa495c77d8023094205447398bfd00623f8c2228efd1e02112c446879d0f4e555c03d8e07033303b467c4151810e04fc94d909c8063190c2e58dd51e06178c6bd847324ae3bec250802312ea0d1c0428e4f010e08f4774803101561cbc3b2822b045206540cc824b1d56554c98040318bc635ec09e803100b2003cab740318b96375404285e31af608f47748f0308e6495c77d84a11b7a10d40a886ad156a0814013805300623bbc755818b049a252a0a8c23d028b0e0c1b440858bc635ec2e581451e0a11cc29c817f00da021409e92a7026e005c0058019013225d402c805721164444230822f06da0a1c9158dea810b3c0478185e31af6051478284730a72495c77d85cb1baa1284011817f00da05447038085213e1cbc39a87650f4e1e94aab8efd09ca180422583bd000a08ac0e590b08457190c1a3823d04563ba20a8c5e31af60514782955502a216e20a2cf010bc635ec0a281cb82a2173a0a2c1450bc635ec78085c51e06160c2ae85cb1baa43b422e845f1df636f4250859d123105167808f030bc635ec09e84250b8a43b422e8efb0b963754011844b20aa160c08c807f010239cc77780ed04c2415c7038ee91d56131c0cc8561090a363a096c0ed1ce504a60838e72806704b422e90f90b964a7422e90f9074e46ac41e803307ca199c09481610a9a39cc12980770b62554c67c9073039904a6019845d074e0f9487c91ab028a04a412984e509be34b406c87528253199c2e58491025214fc0e58ca102a2073408b414588ba0e9c29e916b24a904b620985c4822744f4a24909e81a3177428f8f010b9e063c2e58145022606440a28e071df63c0478185cb1baa12842078f070de604b41ae8b83098e3c1423a80d10cfe2e9a068c92126d2384c87680d11af504b67838f01218257640968f910cee3c220a2c14501da17120a2ccdf0b4639cc77d8f030b9637542508117028a103c78386f3116a2484312835d2182246a0a2c1830b9637540a2813f1af6393c013805921de55542d045e380ea3c021f0cc6f04e9028605083e08bc32cb430c8b2a8bbb3c0420485bc8b9f01fc73945cb8b6a39cc07c85c59e0216f603d8cf88b7339cc2dac07f1e0116462c885831ce63c1423a8fc68b43119c84990548b171b2493f90bb0e0d15de61d87008adf06ec2e68569a3be41722b1d249237d04ae09583488ab31c5c4ad44d18e2e2f12252c2df0cda371a20fc9d70e0d0f9e9928a8085bf00845ad8ad106f62c0212dc2af0ee240343c4910105be44320a6c481014a2e7206ac0d50ade0f9c57f80bb14f6332c0a6809f1b52107a0a6c0bb14f628742b18b57199602ec12d8ba114f628742b7893d0ab20b5c3bb87790fe605a43a6814d16ee1454665854f16ae1c5c5fc80bb14f6287426884a5097d05360268063072e0532268c3b907ba4da467f8bf084b72d5c38b8bf9199602ec53d8a1d0ade24f41f38aff0ab215dc16b87770ef205a43e48569030e0e5c031825b16ee0124451908f09a22efc2748b8c8ad315bc49e855905ae1de43e4874d1b7205345bb80490cc2154426888d7077213a4a9a84dd0ad22f622bbc0bb14f6158c50e456fa432332a2b2c6ad1bb60d6c66b43e78aca03565ab871917ce03541f3456596ae0f9c4e380bb14f615642b28bf1295e41743bb81690fe628745ab850529022fdc1118cd70b4e39fc2e64565943a02ec53d82ab0ab22d5c4e3850528062fdc3b895530f12088c8558f9906f2494456645598ab2271a06ac66301aa1a222acc55916ad) (q (ReplayFast.packedGroup 6 0x1de43f98508860f16dc272864c81a30c1c0688a5c860f06e42c840cb85521b143be87f916be0c1c2fd847d0196325a1eec281005642520e4c1dd0652000a0b1c9d50e0d054e3878182827f012c79a802081131c4c17f404b9f02012c01040098aaa00241ee8665017a04fa025c15309d21b74025938707a2155433083ed1d46296c31a8ad502c61a22025c6dd263a040438883ef01ae054c04f80b9007606c416b8771201a1ddc3f9835d23aa012c2c18bb3239a2eba025c6dd0e2204041f780d702a6027c05c803b03620b5c3bb87f306ba4754044870f09d2072422f85a1239a24b40258bc68b4324c40258bcc811302248e68b688b0700ec38987110dba16842c1828e8b431adc2458e1b0daa3f522c1d3630aba497c59a4153a866160c080871107de117c15581010e220fbc06b835d0dba4c749c38153069e09c48e2803a8b07035c36e93871d5e160a2c8c1b31411160e080835d0dba1c4498e938726f63c9c22f81530556400413845799d5e4e1a20cc635083113ce2b9960b15950866036872d0e0d082e38b88b0839f0e440e9801509e61f3c3d38245039d07fe10c882d041607fc6e7434381760d0c8fe456b851245122b1c71717c9158638c8b548a971c5c4c6453f8e2e25ea29ec039214d0ae615c8ac288c3148c54a871708c22b0229cc3750df64ec210dca4906ba4752039cd8b010201cc65f4141a046050410d45338b520bbc0dc861923c106d630c8293036a158a297c715023d14a638a812a89ef0aa43c341bf8362026a095c9930b76264c27b81bf025510be2178e868253035c094450b865214ca1e6c673079911de967847682d70f5c0b541c786ea071a044c0891f5d141e5868d3089eb0814444428f851e4c22249c0d726e50ce606b8ee68307389c54040978306025a0fcc6fb0d11072e35381f8829315cc0a441718d4a2dca0a6c493108905163308170825714bc4bb8993025613d44d5412b8d9225ac285897f0a4242144d9852f12ee264c19c8119025626842a78fbf24fe15c40a2852124fe157429789770d8e42144d9848324f20aa428388bb0eee1dc43bd8169201a1c8c7c98425029a18bc4e085ab1392095c878920b12aa196c11193bf1331053684289b30906271463c8155138104ae29789770d8e04ac4b585071176264cabf814d014a1de43e4901b039627042d4945313890ce684289b3090614bc095896b0a1625fc28388bb12ee264c19c89a12afe1dc4806944f0a510ce624186c90a42153c7df927f067215742b885290fb61dd40a2d32f013e37f4357806d083e0512285c507117642144d9852f12ee264c08d837b037e25ac095850b1356120ca2790108a5f264c389860313990c46052848102362afcaa383108a17141c45d8311013e02948ec89a08a0f264c27b91f90a0e25dc226917113561b1c84289b309061b24285896b29160aa40c886131a66268487a945325de26644e28b111381142e28383430899141e1a08505932613de38989cc89eb142c7dd834328fa25aca26947d138252144e285a90d8a1c644dd91710a0e13f445d89b3029a268226fc48123d654d2126c24d25991356a648ac287df0fbc537929526f5134e811833b135e45621c4c389135d131e31995d88097046c83087790e9a012c0a544c58b62196400783e32652554c2f391a10c9a01ac2204491a2be000a242c1bb044a41743bb816925d601cca8e446fa5f2273222fcadd275e4a5422f446b83720a4c648856a88c318fc93c445f95ba1c4c57d445d8e2651ca226c0bb068910de0098e1483cb12dc25f86af091a0794666443585ae340c06b8a8a841f02ec1074433945a026a217c2051fa510a62d894788827154453e43e18d8e05321e1c0a51bb10efe05d84d6877b15045184353864a048606b8120869316cc2f4423d847a0dda12dc11b04b5093632b83bf2aa508a64708941127223acaea88bc840b0814330824d187208a42a5834906a610cc845885d218e0e9ea208368873f22e4066818903ed0d6619286ef09ad094e29b8edc849b08a421b854b0cc2094c12685790cc208a4217806d05061a221a4c6b924ed0936126853e84a70d6429c87010d720d4a126c3530d4249da114c54b040a1984114879308d508ae29b871303ed08a63508aaf040a152c330846a840b19842a5836d10be1c020eccdcb0a79072e27492e083334dbc04d416187723ea20a8c3d71f5104fe02b846e825b1c6408f41298dba04a2095d34712d504a6009897282433eec05d883a823f2c6c9c48717252a2e4a089d3890d9e4f5a083c54d0255025e26a809681a325840da89d0810b3b142648dfa80b7016c387805b1c2a4e1c0428f350689021e2a885530075021626b81eb03a20a9476080811db1016e15284d703a200dc29b8ec1068a076476a93868067135c4de8b4917d6285c57d850514e100c666c8e4b03fe3932013c1f10da2493a011d20f0fe2150a001c5c5006210240198f031e0200c40138eff0b96375477d8023073e113425083bd08521e743d185250f361f4c0018643081e3c1c1ae84fb09ee16042608590806716d409440318b6a39cc780803100f60662018cefd0b6a39cc70385c5006213240838f028063381c0138eff1dfa09142e58dd50f561cf4a8140278b723c042de81070b8a00cc01384091df5009e013813d0b8a021472780311e0a) (ReplayFast.packedGroup 6 0x25f2182c7d518610b7616e88bc8607019c36886c901aa187419486d50d4a1aa41a18345039241241448477259e07bc33c8305001a01641818f49094a3d72181c0f10c81019e36886c901aa1b5436986bb0d4a1a7435486a7068604aca618ad3178a0774154834503924124144802703de19e4182806700d61c2c00b801b1b8e2c0c5fd8df901c6100c1818e591e3616b470e8f450efe132c1a5430d91d622f4467850b12850bf64d688bd13460294aa7917315164cac3e542ed94060ef421a42dd87f625b2069c32f01a50b0606a8ac912f228c454581b90ad2085a15fc0d5098613542af827c850f552c16b428582e21c2a13ecab314c607244d6426f81e2026a127c343202a135a126c63b0499092606b8a8b14720ca44c040af86864e1c12792ab09021f043e4900d219e1574057818317f6092440a8705178a1b545308ad2849316b412440af849e4aac3e387bb08aa115c024880309024e1c225867b0cfe1c5c5ad893b23a60f3406a8c750c62111428f80ae849f464c59f40e1826e04d400580e0849348e406a42178c324e6a0fcca5311c201344ed41e7857a079c1b490e918c107a62d781e90c6256f20f6c1b90a09071e9fb853126c506ae431804083470a4c03141818d56123c245848d1a5a444c0e3801c829b096402586dd0e2605340c087111e4e4e249c380a929a62d620c0c01300961b742bc8f26829b05343898924829b0964010814d02af408ca0790e70676275c610414d8042012c32b865d2935012e38886dd270e0d0c1f781bb0dba502402580210cae0ae4154871318e21f72025c34307de06ec36e940900961b5438993b9029a1c1c32b943306f2117c82e82ab0ee231c43c48b4306e20d320a6c34307de092c0288b45090a117a025c24b0b861b7409e801301ae2184389871106860fbc06681d1192200ec413814709d2016c4c5814d168a012c2d58a51013e0294788811e829b0d0c1f786d501ae1c1ca1984f506f2117c82d8b34828f218406b86e70d261a3c8f04139828e1f5c7fd412580e2000a07acbe503ba2b02070c5db02720d9206fc3f7147102be7c28da7089e3e22045c4ff2172122435b901f01164b7483a8f732ae202c405780f501be049413e83a31aea1bec07086d30715038604786d301c1049637d808f07ea16e4170831b0501037e2448e712172407c02c808b25ba1bec011808f0c5204941fe83f509fe41d47b980af01ea02c4ab886b700420534366944d23661bb41c5815701be03820a6c4d7068a0354228899b14a607245514125891213fc04590750836039c7ef40f589ca512c20d80e725b102be05780f5053a0b7207ac08b015e07e496e40af81ea022c83a80b125ba1bec24495711ce2407c27f90b90046023c07f80e923b62e1405785e717d2541411a827d058e21f417e8640815f022c83a80b1091255c401186b7068a1b34a26838a81171224738901f09fe008c1e380af0116153c2a484b51a5a04940c0814d03463a147ec840724f23c8a0d1c4ff021e4c6420a8f150899060606c801c829b13fc7e4956d05d904961e380af011634b425a865d091239c427f801d01b2049408784150d09049685c80af011615242a7901f00463a14092823706e5049632e8c208117022c05741038cba07540d18cc4815f02bc87340f5a0723c8a057c3d7091239c435b83430da632f480f90b909fe122405783f921f2358c143828b04ed02be80f90b909fe40dc36983c7091239c427180d902f602bc06fc01d156a5722057c6d3091213fc0c0901f2172008c35b824923164672046c1a10039008e8a180df011a040c05780230db6122435b8c4707ea0492046c0231916407c85c914301ea0e9424480df188e1adc36d80af0206023c046923681eb42e4281901f01be02bc36d808f09121adc8a384b7017a1beca82814d03563332046c08d01e90386070824e820712241eb91e30b4103d62e0812501c300341ef40d3859e060a057c0af057e0ffc89440afa03e02bc16082bf057a0ad401186db011e122435b8503095241d425b838b0df6093a057c3d9057e0b04962801c811b198c791402380460afc16080af011a00741d69142811b023404786b701a612d4a6b40d3815e008c15f82c10d5a41bc00e40af817a023604683d920e9023601182bf0582007496290748117023c35b94d68047022c36d84890d6e41d480f802307b217d2045cb85246d015e4ca88bd031226f2011c50d0db6038424a84050046002c00b83b304de05fc07086db00da034c25582168047008c02b86b50bb253aa02bc01700164144011c0e10db61434ab28407118e102400b800b19e6015c00c8ccd0b7a03ec011909100464cccacf8e6f00ee33d202bc01700323334057808d01c20b0400586db0b8a0d040819565011611d467984070046424402b929f030a4ccc02d808f01ea0a1c03640f58cd2275c6f540578362002c00b830d03da46c4142868b20ce015c07a805a8b8b14342dec2c101c2005c36d956507fa452a2ddc3ef20ba4ef22dcc5b32a5116d64da89a3130237fc4b645a18b4218ec01145a1a89a4e1a1d9c3f92aca0ecc27142e598621c020d0c1a1033e0b947f645918baa39822c1c6b30d920ec2284c475219618dc404419b833651a20abc0e902ae139a0d3cf97034e412433c405780ae0164047909685a706e41dd82d30eee))))) (q (q (q (ReplayFast.packedGroup 6 0xfe640b8717100604cc91342fd8d921b4406a850b1fb90b061608e97292a1b241608e9728010b7638b81128583024484283430d921b5436886d3074a03549348a5915522e6c03089a2847b01b48c382310479024636a8091029a1b2413886c91d590ade3529112850f16a42d68bf2812302441a186c926f5024604886c9270d024674b80910d9209c2048c6c906860a1c26b82a90d921b4406a85a901221b5436986bb0d3a0adc4de89ad134611fc16082fd130209a48f7877107760b3c4cd8dbf29590b0636489a30da626b44de82a901221a741a182c11336167c16e954c85831b2436880d50b521aec6a042b78d921b4429980d4850f1b2436880d50b52024436a86d30d3a0d0c4bc8aa915862acc09081b90c323514551828714da0b02143caa9077a0a1a048c6c9270e1b4c36a8091029a3a5c3ac40918d921b4c1a180a10daa1b4406a83f90122181c090853305ea197c31d94f7056d0fee08984eb16650fe636986c907f22f8c31d865f0daa1b441a194f7188a0ada1fcc11f0d921b4c5da847f0daa2b0c36880d50686028403089bc847708ec3f4425383a2094a0e5c34321fe011c0e594de87ef41c432743f58a9e1454278916c81a71b7406940e58686039422440d381a6389a1efc11f0e32044a134c6c304d10f5e1f7905d08bd062651881dd12d9015e0c48056871349441c486888313035426a81dd153e062447543ad965a0eb41eb8b2d0e324f845d843d79e5a03521d6c71717790e963898113822657ec0898b23074a0ecc59292ef07590ece0899494875b044cafd811316460eb458f94530a5d0eb658e83d7151e044c5918343147a2614154953e822726140898b1d1bc203ac9c44113868628f40dc83d7075a2c7c08986191309044e0898a8f075a2c7c2d485cd06861fdc8ae8a3c8227044c075c9851d2e2c7407581b9068628f2075c3df164a03ac547812f104e1fbc74b8b1d075a511c58f40eb87be2c941eb83b30cc63a5c58e83ad163e0bdc009889301d628f21efc3b30cc640821ebc12113090ece74b8b1d13d60d0c51e83b3164a0eb458f8985237e1fdc3bd92f90c062a3a1d9c6dd01762c741d68b1f0c2e1b744f58a3d087e32444fe8827025d0eb61d680bb075a2c9474b8b1d147a2134590802106ba04bc41387ef07ae47521d6d39f068628f43169207163a0eb406b838115ae0ecc592812f104e40ac82e83d7837226121d9d20707022b5c06b862d163a131c61b8b210cc612144f543ad8c5a2c74368814d27ae2c921d2c6030a5d0dce1a1937a8677048480c427d868a09f215bc34309d249e41a286070006035426a81dd0123024455941e9944e077452f41e782161bb20efcf2703bd072e81e90ff0935051e35a85af0db20af43588147070207a488481e6828f19642d782bd0702072c8bf413f9d2e0d0c713412f9a7e10eca19833b0e22051c43080d70e260d0c1f782ab06e62ca435f86e70dca04fc32b842906ae2d044c5812f1685051e1b9871310c2035c74b881506860e9437382b70d7e481c91c8b2b147e05240a389ec874b1b5481283431d2e13a409f836b0cae1c1c34489d503a2021c2d243738dba3cd49c341478376051a19dc7111e6a117a0ebc6b71faa14f40eb84ba838b1ad40e24305860a323a199c571083d0b4e1dd81b902420b4c34b86990ba24d6c0e0427d84fa0352198c58928d50cb6199843909710b56052933505a9048619d8331065a0ce419283430242148c5264371804a043219dc3430672035c19284ef1462148c0904339a3ea0ce219ac56b2bad054e74b8152840706ec8f0922c82fb05f40bf931083531b240bc85730b461baca4540cb86860cec10181a914ce2f7419a94530a3a4b8c5eb8bd30b5226cc0dc80cb17123c743a08aba81970cd41a18a670d921474a298bd72916184c8fc832525c62f4c4d980cb0c062aea065c5a905de077403087710196529a19acbcd0e322cf20d4c33b04063a5c1b88af717aa4fac32b835715ee26d406a834314d22cfc0d4836b2866283c2878af2835306a419a43718676080c74b834306e618fc31a8a6917aa03544da82170fee1dec1d293eb17b60d0c28c86b72a4a29a44da81b920ba2bcc2a793ef141e0dc46d143a58686549453489b50372035410b87f70ef6417457993eb102a49a4030943315790dce19d82031d2e1a1494a86630cc21bec1a18a6917b62f5450781bb27d60dcc28c92e722420dc42b881630d150dce5b38b8b275248644954371868629a435386d5096e12e455e83b9013e0aa48d44365985a48e21a6c4b319090cd61a18a6901aa26d422681c91579080e1018365066a1c4c74b8b36866b1b741a18335155a1c4c5208adb05560d344f7900103762cec638884d16710d361a18a410dba0cd4a698b3918e206e44c4420384060dc41b2837306990e8e2a88e2086e71b741a19103286606a412c844d06e50dc674b836484070dc4a19820300420d9431d95d8840750cc1b280210dba0d0c19a865706ae074422681a900760dcc101814d18ce54621b9ca65156e2f440e489b086e350cc010804106cb1c4c59e426f833209bc04d86a50b663ccc41a434da86600821a5d2d102690cee19d870f0e2e2cfa133c36d04cd0cee1a1833b0e2e290219dc7171312148c9778fbb0ea22cdc1a08b39037216a43a08a9286531c6422f431b8f0a) (q (ReplayFast.packedGroup 6 0x1fbc38383872342389c062871302c1062e033807c82e3019c0c7807d068642140da83a503163a5c0b8418b802600ec0d8871305fe062a0dac18f00ce12ac8629023070a01b20c7c815007603c48428343031e3a5c0e8418f8686063c43081718dba05c4a4a418f831e209c58c9292831f00ec0d8902b02e503c679a80f082e74174586416184362912078c06701e2052638381490e0903c60098e150686008412b8e970be61b741a2870f0e26389c88c812b010f07245aa406786861a7436a809100ce02240788087297a054e00987131c4e3a5c522408781e202241a18087018f3a5c713408781e202241a18e2701e2031c0338091210a1a9434e834319ae195c326915903a212c4043803b0882458400d867081e30d0c3648089149a03c453b8e9708b903c604483430d92293436886d508ba03541a1817302c1031e044806701220d0c36486d50da21a9434e8ad9018e03540a98a7701e2335c42e825f02c3276c526818912da135c0da40f18d9203c20a9c6c91d2e03c61a19474818f0224364834302a6031c413808905821b5436986c90d760d0c71393330c260efc12c83150dcd031e34e809100ce2b6432d80890582421436a86a506861e2c3ec80c71c4e335c326842504b2088c1a18a45145629947cc90cf146a15741aa870a818f0d0c36481530113024490c8088815f1c3c12e408986861b2436986d50122421416080af01123a5c0b84089811202bc36a86d304b2319405782c10daa024404482590e2613b42499085166e2a5c8e580a502c1022605782c10122421436a86d10da61aec07880c709da032c1d684810112185c3898a91160e0aa458840c781e202bc03382c101221b5436886d30d3a063ca5e803b0362031a0c7c0f1015e0b0404886d50da21b4c1a1871303ee031e389818b018e2a3454884791531031e389832b05524f4c6388779161e031c1d6418ba10a2cdc54b82a905aa058690c890481e302bc03382c1012242141a186c90daa1b4c35d869d1d2e196404d81b1031654640c7870f161a03c4a53825d0946058457a418f815e3a5c3698b18831702bc0488e97058242141a186c90daa1b4c0b8ce250e1e1c4c58c9119014a09748e58b3c81e31f2c3bd93d3223102be03380af0daa17cc078865901223a5c36486d3210a49a416086a50686063c2f392cd039a0ee41e49553082205c42ce8553068a135c337818b12f204c445e418f8122421406580f100ce02bc0c780910d3a019c0578659297606c436483432aa64c1411181b70e160de426b81b10d921b4406a86d50d760d0c10881d90ee20bb20ecc77d0f1242ac0ec4211815e3a5c36486d101aa019c16086d5068652fc692830d068a0a9401b83c283b3260419d8a8a836f1094048869d00ce02bc32c94bb01e20b0436a86c90d520d0c2ae870303b2433c12783630fb61dd4176418f8cb242141a1955304ca3f9481e828481e302bc03380910d4a0d0c1e980f1121241cc8c340c9831e0eaa057c06701221a9405786570c9a0324218910f0745032605780670122456432b86a519ae0324175902914210326352910f0cae1934842817108821c2c81384b1056e4352057c6c90daa03241608091210a032c36486d324d21b4406a80670daa1aec352869d068602bc2a88ad90a3e3efc90c8093047902be154947f181e16a458883bb0c2a137c17e94bd07cd019e36a802100ce024484286c90da649a436882c106861aec34e80af20660f3401080d5050e421430a81b705522d7c82590590ee20eec0dd8b9f04220fe45bc421180420d0c6df8210836f00842cd40af8d921b5401086d101aa019c1438091210a1b4c93482c10d761a741a180af0aa206dc1818669224a3e9c0f080a5077a032c2018061173a26521decac917762f541f08b508607024484280af0d921b4c36a802124d2019c36880d5050e1a740db82fd01224864048869d210a449a0dbc021210a0d0c0c181732432449a057c6c90daa008436880d500ce0a1c0489085068602bc53b8a6911ca060c5248a53084e05cc90c853703f22a820b9c0d50cc60d1426b8189092102be04886d500421b2484286d101aa019c14386d324d20b041a186bb060606dc5fd8bf515a62f145ee825d16f6216c1548427100e02bc8f3881921a217c40b941b78d921b540108067077a2b240db81b912f10ef6048869d24fa1b2436a8021210a1b4406a8067050e1b4c93482c106862d7c3b8821189ae55fc49c821104510c0e36486d500421b4406a8067050e024484286d324d20d0c29b84d7036e2d7c3b88a02836f1b2436a80210122421403386d324d20b041a181b715922a8c1f4921907790bf65fa8ad3178a2d7449a8a2080cf3a5c36486d101aa0bf45fd85ad0d92024474b90850da60d0c0c186d101aa49a436a8ad316be1dc4033846f1441019e1a186c91d2e060c059806685fb0244364834305fa0f54181903301223d2c36486d3210a49a436880d50daa0d0c1ff8abd13c602cc0f0836d0a82100e54f84d707262a2a1ffc5ad0d760aa440b8803244e109441a43039d2e1b543648343036e292450f80b30606272a1eac6c9291a1b2404890850da649a436880d506861b5435d83d5146229a452985c712d90f562d690850b360aa440c88170ff6200c1ea8695244d0fe62d682a907f10bf6364834320661b2436a82fd0b35) (ReplayFast.packedGroup 6 0x7c6c9420f803e3e9a100c01f24f907d600f8c2883cb007c8b041d9803e57420e6c01f2b31072e00f881e837f007caae4175803e51920a5c01f27dd03b600f8274817f007c7ea40bd803e1ac2004c0090a2e48d4357914907a242e47dd80ff206a160c20d4009838251ec076930d01960f442aa8519069e12dc04f8e2d0d4e002433286690cb6198473682151f860a84107831319660aac08d82252bbe39543c6878f0eea1d341688d0320620c940dd85931f79002628c81c128f602f405f8009037d02fe076834f017e51ec04f81c1261a032c85c817507de238451c8a6301be538c3f0874f0296012452d820e82eb072c98683d1069e05d41e5842501da02fc2aa8519096e11f404f80cb0a76073429387db0eea0b5c6818248839b0f442aa8519096e1a9ca1f41cba8f6146400441758aaa0f440ba8519096e070405e938715e2296c1ab826b04e6457c92d41bf829a4f7a08ec01f0e0103b6a3d80ed003e0f442aa851103ea087c56c890906da0472076c343261a0f442aa81bf0a3207940768e40837f0d0c28c82e3037e4e1a0e0c0e7043d032600f9124817b007c1e885550a3250141a780b1096e02f435386af0192196c1c68a57038208d482141c18192196c1a780bd01621fa2064c1c1039614641e894050012032478e805a83970f44a0285190aaa42e452d866108323a8a0e0c51907a2155425b86a705c63dcc3348f3308c906fe2178a86836f007c0458489214d062e006800f0b810026180800882e7193c0cf83b4829f0d0c277413f803e36fa094c44d1251049600f8bde811b0db4046410b81162592080c01f082503e61dd8f770381032605f834e814319041d7407185ee0084064803b01f20284080806b03a2022c038896481f30bdc0098e1505ee004c064803b0e260404010806b1e9a195c0388e9c8193040417b80130dba09c417b801301923852076c5bf002e0034696831d06ed039e28a8e410b7e005c00685510cb63efc049823b00d903262a882f70e26004c094890501ce2cac522888b0766008432d80c923ba027caa485150d4e1aac26e8fbf0c9a11cc10c40c985ee1c4c009812901ce2cac15480210d821dc43bd882f067e576459b861309061b9c39184e90b4e423c88780c881cf0bdc00987130565028617b843680e3197473b826d0d11007e076810b09d205cc00f86f70d6a1a7c34e86b30dea1a84073810501fe1a242d280f9081e19042718611014201c441440f982e6039c08286f7021613a407f85a5003e1bd434486b50d3e1acc35b80f92b3e4bcc5c086070c46053a07cc01f0dea1a2408586f70df21acc35b8cad1906329c2bb867d0faa13045c040e78d661ae426b801f0dea1a24092810b09d205cc37b86b50df21acc35b86b901ce325463e8c87191a062c90c867d027e03e40c18c9305ca4c942508f9081db042c27481730d661ae407980ed09ae062c0734125821613a40b9801f0dee1ad434e86b30d6e1bd4350841508121a1c461959f195a320c653867d02560484649803d21122e02085c10b003e32040408ca2821706dc09288c3003e1bd434381730d6a1acc35c810b2b3e135c64941b7882e05ca0dad0e7051615ea092c40d02e5039e0da8c93003e31f40b986b30d6e323c0738607014208040928c6681cf05cc649801f0d6a1acc37a80e70d1a567a0dac173191a04fc03f8c56835701ac5c1418b8dee421a0b9c1732c0e007cb024173803e31fc03d8c0a829f1d6417a401f8d3a3a0400f413f81da103c20b80f91886322464784c90609028635a86b30d6e1ae40508607176e06e43ac8bba803f0a7c00f82a281cf13043508c470a1a03cc0738304823f0f7c033806b17360b749e48b988153019ca4e931c80d7053c03593df027e0d0c27780a900d6004c0978827205650cc388811f277a0f5c15781b9116d053e36e806b1d5904fe03586dd06e502a603586dd01524e1a083c36f00421b741a1865d297e08dc8998337029e09fc3208bef068a36540378d190056040a054c06b0152053474b93de818b041c0d540a980d61b740338343025e209c3c580a9027e34fc383943306f205cc43181b5018a088c9bd8711031506d632b818f9a560e220c5d0ab08bd05ce09f80a928660934035804a827f1b740359386815f26bc0a140a9815e04bc41387ef10c201ac36e87110e264c7409f93df24660ee469080a8827f1b749c38711025e209c81580d7068650cca9781bf0b7502be03586dd270e3a5c025cf2700964f7a035cf3500ce02bc09f80210cba154c84281911dbe43d403581718462308209fc8151e6a0084842806702e21c3c09f86b50b62072c842826e827f05cc09f8f35031638520b8cf35027e05cc0b8870f03171b741a18e2704ba38ac12c8713293644645899469238e1e520b8c0af1e6a00840b8813f1c2905ce09f949482e31ad432c951882c304bc413902b01ae026c0d88172827f019c13d9025210a008432b81530e0a30842b9841e815f04fc0578d3f0aa2019c76f41538cb61544078c4f3043102be0788013015e0d0c842871307662a5c5228905166e205405282ff239503c601080f1068604fc7a58377210a019c0cc83d3102a24247d0889c815f1b741a180ae827f0d0c36e813f015f035c00983371d2e02ba09fc34302e2054c0b880f100ce062c8428343007606c40978827027e))) (q (ReplayFast.packedGroup 6 0x12a05bc06b210a0a540ed83f4814f34cc035407d8026170c79a804a80e3004c0388a9680bf505c470405984e2151484280cb243224e405b8067014e2bf402c807d1591016690c8939068629dc5a890850196151405b80a715fa016450d805f17362dc4abf877702d2270c29a81a2816f03045f980b715fa421406584fd1776120c2a7851516a20d0c53b8f351b4636a456486bb0da2027c88b80d4818303042a785152432421402f8343079a2fd40f2865706ee42846d180cf87ea0df2060c05f243224e484280cb00b22bf405b8bf30cba15145a8834314ee0e4c04f90a2816f486449c90850196046c27e8bbb0906017c5b88b511f461f843c88f3524e22b2202fc2710aa2017c6998067181e198481280f080bf09c449c90850196151402f80a715fa019c2a882da80bf09c4842851501ce0f345fa805f0421029e1a18a771736028e0338310811b019c383407589063fec361900480b30db41e6827117ea39dc0338148809307843318218808b01ac5d340018a420002002c1bb05ad00060248001251a01147dd832524f2001484283430dba160440a927f0ae618fc31e8751082a0a942298059093a36140049255039e010a02cc005068600049469279276e1d44229863f054a105431e8049077201147dd8325210a032c02c80ef00ea280414d8015128a251c4558131129501d61a18453054a3eec1928043002a09d41d68717156206f45dc4059957209ea000c00100930d0c7dd86c90ea2205478f860304b20fcc0d4806d07064052000c0010835010e0958019818215642a5871712de13dc4c74001a4f2103c7dd8105211e169437f85530a9e168c2b68049210a0064ab780430ae20014ad68fbb03521b2407f8001083e04dc0704043800a56b47dd9279008601143098325068618fc31e80f300b101260028e390b4615b42b8855d0b4a153c2a9908f2b5a3eec93c81a9008601143098325210a032c36483432b6236dc07f80750002175c1a488b9009218fc3a880a300b22314212826d0a4e0a9c3ed87750f620b3c45688db237e2362000c5a50a9e011493c80050686356c0568d57013a18fc31e800080eb0d0c7dd85a50a9e03fc2d1856d24f206a46db95b10aa6001484795ad008601143098325210a55bc31f863d00b2356c0568d57013a00060fb80750002128408f871703d5016615288b90092028c02c8ec91dc6023470140a3854a3b0c7708e01011b132414c40599172231405b890f116623ec23588d2809335cc03a8ee4808b00141a192e303a100f601e8293052e242a01ec4871181001601e85210686001497182e124fe15b4284403d8a4200f420d8005007249e42ef834305c20114364805907ca153c83680ed0ae2058c0248d8b00e6343a024c5210686001493c803d0836177c01c82e100b20f94364854f01da0114836857102c601246c580751981016600280390686148493c85df03aa421436488130382011a024c521007a106c002803924f2177c1a18fbb05c201140ea819f032a4b440d4824b210a032c36486dd0b020f9424e854f20da03b42ae857102c6012409e813509f61f443b38d8b00ea32c465b811b044d0126002852124f218fc84283431f76040c3a886c903aa02fc23e92d105c2184c19280cb0c060644046804900b211ec48888b311a6498c4874059825624dc46f832f181224fa024c8f311de23dc7d688f4808b423c2d2854f07c900f600285211f7642143648343020a00ac2d285a30a9e15b402392e303a90016002846d0d92148477a400784c6097c08e40058d92001413b87050ae60cca002c5211f76001437d86ff04f206a4003857124fd001e4eb9014800b148490c8813210a1b2493f85730ae201b420f855d24f23eec02483430dba160430184ab093218fc31e875102b61bf402c803d24ae43e4203819d02ba061c07d80ef008a0e440e98015000e13e400287cf0f4e0faa003c1d3002a073c0ff839109f2001c3e787a7048a033a003ccef03d2091405380a30742001a022c0cb0256082c29f923d090601144ce40598ea23eec02c87511572041456a40598d9243b402c800f1e3e106a0adc235212e056c87c8059223e0034005800f03160b1c24d80bc82b31bec0ac4137830a421409b838321d509ee31e841b212236dc62f872084eb09d4598929504f509d64c38343147e0a2c142827b28a609d2145c27b1bc22cc414292e304f50a1638a8b2884f72ccc1428b2b05160abc13d8827025e34cc0a6427b96660a2c157940507720a14595827b0686110c51f87ef192248cc4f683a9165d0abe0358b3285172ccc14582a1801201aa145cb33050a2cac009812f104e40ac3f78343147e09ec221803b03621362142cb3300d64734178409b8aae05ac04d838f0cb216c482683f684f70d743108617166221341d64275965606e409083ad04ea2ccc63882a9152204bc41387ef042d09d613983ad165609d4089851304f6027c961847d00c23c74548427b965617840dc812119ba0eb213ac3ad090201843018a9084e74214065401f803e4372072c01f01c909be00f94bc84db007c238426b803e10aa12cc01f1a3902ae00f80aa804f007c0134047803e011a12ac01f0761092600f8254847b007c1e2423b803e0e2a11ac01f29ad08c600f8ad8844b007c429421f803e2b8210cc01f24dd085600f94ba8423) (q (ReplayFast.packedGroup 6 0xb9c1b68055011215941b68585040a28a40a1c34b06cd01560a180bb00220d7c02a8176828702ec0a18261046e00ec1af808906da004415d805902ee05b40b385570a9a027c06594ed051e227c9c44177846e0aec02c814309ae1b8c119808900220e04a69844d20ca0354001818900ae08447348719037202aa044c6630d120db41c28249135d00461bc81770286072c1b6814b04a6004473b859701121c12008c3bf053a0a440c3866303260c2415d80c5024a016401d868500da184c811825907321e5c0f2801084b306a40558113030209d40dc834c84a70d0c1b6829d00da4dec124d0251cee019a0e5c14302ee462c36a81cb204a26ba0e5c17702860d0c8c58291030e0de43318193027a0dd4757813f0396012406592f726f6198c12481a90156044c0c08685028218ec1148ca500b1092606b866307321e5c194878b2056417470490aa80bf4dec0f293812711004e009805e80b3004c02c404980260122123c013050d015e00980568313004c0c4424580260e6a120c01304f908e600982528453004c1fd41f9802607e2113c01309a1088600982be8437004c2da40df8026037a108c01309a900ce0098032841f004c114420b80260f9a06ac01301a902d600980b483ff004ca3b41f780264c92099c013026507be0098f1683d3004c42d41e5802635920f0c01324d100de009803683b7004c6e341d38026078206dc01301b5073e0098fce838f004c5e241c180262bba0dec013176906b60098ae48353004c5a441a380262d720cec01316c106660098aa2832b004c4ff418b8026294a0c0c013162905ce0098b7a82e3004c4894169802624ca0b0c0131285057600988ce82b7004c5264151802628e20a7c013146105360098a9e8293004c554413b802626f209bc013140d04be0098a20823f004c4fd410780262fb2081c01315cd03ce0098b0281e3004c54540e780262bb2069c01313c5031e0098ad28187004c48640c18026260205bc013141902ae0098994814f004c49340a3802623aa04dc0131345021e00989208077004c01d8b5a80d71b541c0935f06fe481c15e836d24b20aec0a590e9038e092409a403b868629249a1806b2866004c1a18a49268601ac01d894115a2021c5d284212afe1de43e4871917d64214065901b2a6a13a48ca8013210a00ec74b805907762de40808210810f4c74009834314922b449a1806b210a13f42a780cb1786120c38b8bfb1d2e052c02c8a1f126a0a1c06a8c750da20d9409d406b80260d0c5248b01055600ec4a0871917d64214065806b09fa2f0c1c9809f1e6a552416f86a71ace1c12035c013210a032c1a18a49007625040518ba48077486498e402d877211f49e340218916032a00fc65d02e1004e00f803b00421b741a1806b010e004c016809b00b619642d883f70865026e36a80091d360892016c0130daa021c01d806b0aae0d0c00f80210dba0034061809b00b6195caec8d3f0e0a0884120802d0359026e035801f00760084150842d0989004e0358009003e0084009809b1d2e02dc9ef409b80d61b741a180870076008402d809b1cd9021e01d806b0752008200fc03b0042004c1b7806b0aae079400f83db020d007e010803b06de01ac2ab81e506861b7402d8659003d01c614481ef209256da01dc0711d2e01c401d8e6d02d601aa038c03b00261b7470a871304e20dac038403b8686021c0e882a10075021e1a180c700d60d0c04381d10155021e387834301820084053814f0cb216c407381b3010e3a5c0cc806b0012091c0b080d30d7a1dec0a8882f0dce39b4274854f209a05ca043c0e7014e06cc0a78087025e209c81582d7013e008432c85b10182066474c8343057a01ac36a8381076e0c8c0bd8f3727ed021e05380210e1e0d0c06086dd068a17cc74b8713010e4462073ce97293503861498a9c8183008406080e1109a03ca070c0210cba03842db806b0da20cd489980090dc20e741ca840711d20c1a070c0c1004216dc36e86d901ce1abc15a80e1240e42140ec80f10cba0a8418340f1909a016a070c0c101c1039e06080f101ce03ce1a186dd00b503c615080210db216dc05e87b52245039e060802101ce03c400983511c2903c603580e700421974aee8d4304ca0dd401d40e78042039c060806b0b6e1b640098e5f05b22e8a073c0210b6e459c03540c1804219648b1806a8043008479a80c101c3004c9ef40c19d2e0a841a18e27004250cc0b040ab801200ea053c0a71d2e138204dc0090a22026a053c013149d012e2ad811c8027012c00980d70472029c010401380961b74150806b01561abc0098861025e209c3f7902b018200ec0d885d30b9a0ee434b80e11a5a0c6c4be8035059e447c9bd40e18026218409788270fde0a84060803b0362173434b902b06860b3c10d40c181c202ac035804b0182198c0c0937081c3004c09788270fde2184035912f2465030602590d700d5004e03580ab009600840c080128157012c060834300d60a84073803b017202ac070806b0542039c01d812f104e1fbc43095a7077248cc52481b90e262642055c06b0542039c01d85570156012a073c12f104e1fbc430806b0096170c0d882e10ba60ee40708d2d02290386430812f104e1fbc2e983b900d6478c8ea9154818300840a680a784de004a03ec669041d012e03e85c3014e) (ReplayFast.packedGroup 6 0x19432b8515000200ec74b8059210a021c052406580020194003803a80cb019484280cb084e190c225808900021b4406a86d50d4e421474b834325ce4484342954923c6512c38181d122be08ac20380fb049e116c75940898e0e431c3444065a24241dc0328688800f112c00388150896421474b8343047a022403387050e0e08942b3838306b608fc42481f304aa0354050c4d703a208ac22685fe8113195c22590851a860224382870708020892044c6570896007e84290a1019d001e32b801f0d4a019c66b854f000e1a2200fd08500820dac5d59025003d021e74b8059004e421406585ab0142021c05180a700ce078438380c90112039a053c0a3010e3a5c02c8027210a032c79a85ab0a9e052c06f40a3810e04f474b8059004e421432180cb01423cd421385ab08960d0c05180df00ba233405380b701a6047c24186c7173a027c6d440a79d2e06ec02692fe81473a5c02c81e1035603ac0a48935026d021e74b8059004e421406580a11e6a16ac05181e1035603ac0a48087126a080409b40a39d2e0164013908501963cd42d580e51a66030c05380a329220572072c1d31ced037e1a180df04ea110c0e083931b36032206fc427090603240d680f105521b1c5ce90d1013e157488d92c281930aac08d8fa30fb61f843f587910d76481482f40a5804e0154065810b00be3cd401d83430b5623740a7871f0d8e120c69989f5014a054406f82b12889029601d80cb00aa042c02f84271e6a0d0c46e8d330a9e23340a5805d03f2113426b8d9080bf00ec2d58027033a060462d854f00be3cd40cc405f89060d0c0c59489126a1e340ca8eaf029605c49c2810280ab009c02a80cb0076017c0508c5b0686062c0c082ad093a019c24085ab0e0e02940b88201112e065469f8935033102961a1818b014a0e4c1f0810307020662050c49d00ce1c1c050943f0e4e184c89d40a1893a019c812859d09e61574393806d0c263df202fd219093a0154023803b0196109c24083430b56170c02f93f12122317c050871701b628bc33f8de481430eec240849d0b56060c0b0820b27020394517405f80aa011c01d80cb09020d0c2d580a10192438c2ae872700be3ec433a80e58b8607b453a40c9893a019c2cb8704814300ec06584270776127403384810b561c142d2855d0ae2512c0b1872700be3ec47978675041a141202ac49d00ce0d0c01d80270b86154408587050ae201541dc8e210192016c84980e50b1a0282064c3430202016a02ac49d00ce15443828571019612041a1802700aa07bca09908f0f8e1f2c0b187f30ef64664064867f0d0219d479f40c983fe060c12e866901924184079410b89ba07d4847814510e6057c4184055893a423c02a87172432036a02ac191041500e638c814c8067135c82e402b827e00aa013c027281e032a013c10b0a864ccc085881500664e2401380d506864dec2a180550c2645d426b87f700721dec00882d7024a02949dd410b902a00cc9c485250da6150c8118055051e042c01d86570e0a06d4610410ba87e017a019c6d30e0a205436984890686022c2e1851903ae002429280270a8601540198567047a46c422683bf00063b64057cedb0b1e0842019c8150aba00241478343004e03549bd80550076109c01991750fda1fdc806877b09ae4db42934033804e035430c8032804f20542a1805505d218d41fe9239240e440c01d8f9d281e442c2ae828f01960a3402f93890a3234d418c802680bf35aca338fa480ab20541a1937b037200ca029c1130e2e0112027d387210a032c24083430306097410581611bfe04c42838381018d011e0b98717030100e682e87770fe6085c019c0ab0e32205409d402d8056077c1a1937b00220aac9c3940900663a5c10f8059109a06f40dd80d50d8641742d487770ee21fcc13487230ba200b49c44033868600cc015c13d00220a3c1a1937b270e198c757804900ce4e2401c803b0056011c15d8058808f0d0ca04938926f60044155828f184a04ea01cc84d049a1c14342870701aa01642b3861306f2088c6549203215500ae38c93871d5e4e2409e8049019612041a1937b00220aac147803b0266534c06a85ad00560aec0a6805916be1b140f287b706624342015c03b29a603542d68eaf02823a5c13a822900b253b46a24011865206b2005c0110cc60db40448055005600e401d82bb070a0e04757808b1b3a0a3c023827f2a0a43b4625800b089a0dc2023c36d0cc656cc065842706863abc02c81b1008e1abc15386a9058a013c1dc8519047612ea027d19926f61fb4295900d28123e54221404786da050a01cc089021600ae0448039024e0db43318055005609e413f8039011200440a5838507020244342844d135e1c148118d2b289611d42ad80530a72013c0b280e31fc2043420a8c7a805702ec01c80550112004433181b102960e141c08091024e00ec15d8059015e00ac2ad8d2b1cfa017a015c36d0cc6014c25380e3008e07541a280350056043202fc09106da198c147938900be055c25395cb0195055e053859902d102be81180ae824f198c0ab896480a70b140934039817604fc0b3816d06da0aec10292d105c20684217801d00a600e4233416d86da081402a80110cc609fc1c0834502da0b14a60866304261a1418b831e82db0db4331836714f205ec18f868482cf)))) (q (q (ReplayFast.packedGroup 6 0x1c5c0b08045020e097409781e900aa0c44283804f04cd028e1a1808300b202840c080a30352153c06d811305a602aa051c7150345020e00580538a9e014c05186fb068616c40508067038a030c06d8181035a52fc3d48083023d028e02985b10146444c28340a381461bec1a185b10142153c03381c50f521c5c0b9816103ee020c09740a38686004a029c34300260d0c26b80550a9e028405180530e2e030a029c0550a9e096c02940a382c2096c02240a18aa6002a04cc34300ea024e003805a8123001c023408f844e09d2046c717023d021e1b78215001501d600580750706384203ac075045e1c2c046800b0ae20634973407586de51041b04073a4720352036c02100ae12e2035c52508890196292844680af152406540558a8e032a028c12124c5012e090852c8093048410e4039852201ca019c339187900ae0908760803f0484a9f4013800e060c008c71702b5002e9c3800780aa000e31f801100aa184c00f800706860354005803300063a5c02c80d726f6077c38c81bb279a0f5a001c00b0006001c015400b800604f402a8613000e04941848067002618ec024800b018a01640658709007615749c48727051d004e001800706120dbc092801f01aa004402a861306860144a198e970cae016410c85a90072004c9c440398072062a009c0cb09020eec65487ed0fea4dec0138719285a1f241228ba88023007c1a1929501aa056c00894331d2e053402c85330155004694a8003000e00ac02a803301ae4a540d6834302b6007c06a8613023e3a5c02c85a90add000e025801300ca000c102801106860154309801f000e18ec31f80d500b208ac2d491750fee1dec9bd93bb03be0a3c17787630299012e003929501f900e60ca82030331000e02a863f00aa18ec01c8007003e0354009801100aa0d0c824822b077e11340e8804b1db2000c20580ae80970d0c05040398e1600e402a863f0026113201cc04b0026019400380390e0e376c1d386a701221bfc11f8d528073012c00883430026019400387070d521b4c04886c906d211a479c91cd2212090c00b84db04560be401c404b8e0e015c025801300ca05fc09a82c5002e313c874817b0022015400386d301223ce4121819306c2043437f84150979015e00386570e0e439c35285868097004c80a844c8027004c0088e9700aa184c00383430c7e00ec02c822b01ae0d0c928838100d9004e07b80118cc6004402b804b0026047202fc6ab040d004e00987050cc645641c4825f08e642fa025c01100ae50cc06b80130e0a1c1c0c280550c76198c309800706861bfc025805f22b2134c1f6857f032610c404986510b4e098423383b9082a18fc2088059061e027c10d8c3d26f5012e00880570026198c0c7804b0022015c00987050e0e061469680550cc6001c2ad90a10afe064c1758519022a333420a830e8097015c3318007281e012a02bc011000e0194269896480271b5415b80648023015431d86630c26007c003834300221aa436a86d301221b24032800b01aa00ec02c824706da496433c95b302323e5c06583bf04821134107800304220624110805720d601d43a387db05961ec48ea40118022019402a87070c7e002a008c0111a56198c1c44011a52a004c06587050aba015431d801f01aa091c1a1805900d6035c3318613000e0e2481180108097008c047804a8027001c01d8f1d01510046036801300224dec155811b24c601d464c406d802249349bd40558d0a197c32b80870076198c02c834300da001c03286d501ae00440ef805526f5021e03688c700c901b693a95d900da1b2401d8007012247343458099053d01b600f943300da1abc0df80072bb2014474b86850cc2021c82a834303a20d6405386ef0472035402c822b0c3202d46b74087a4a60d0c0e8844d014901b6255806d053e1a32036ce972bb2028c00f84ab000e014437e8fe714aa021c695806c814f079c22640a386863a5c0e89433003e12ac0f880072bb2014438383850d161a140c98a73034a19840518c410dde02960fd80fc8147006c00b801f04aa038c20e91f3252a1134086409987061c2c25586d3202a34fc003834305060e9c0e883bf0456113451b8ebc810f04d47cf8099010d00ce31f803281131c6413a40879ff202f2032d2950065017e09f833e80ab06ec7a0905c807300e415c40418aea032a019ce970686001c02c8033008206e49bd4041800e03f2019c059003e035400380330eee1fcc8ba861901f900ce003834326f60164019812105de0102019c34300660302020d05d01e1007e31a868b29a6431c9034007800e421400f851f0215001e84280cb0002001c02080011d2e0164003801f000242140ce851f00a9010674b8059003e127402f401f803e010442e810105e621cc14e8d548083000474b8059003e0dac12b80d50b5209bc1a18815000e4214065818b18b601040c081710332120c08182a92912046c1bd9200803f195c84280651a86094400f90250e0e08941aa8c2080cb019c81281530cae019c34286130e0a421440a800103c2001c74b80590686062c62d823d032a08940cc81bb09561b1c154884920b20352003c001000e421406580010076109c032881503c2019c382855d0a4e1f6c3d88707204a3a5c02c834301121c9c8ea808711b90226309913b1efd021e0dc809a80cb) (q (ReplayFast.packedGroup 6 0x6c55a82330cf100de1b681108063146c0024001800a001c0009338802300446a9402fa06a0012016c005022600040964029a3ea0012013c5230009005614b80e0801f001493c80051f7600146808557001e05542aa863f1e3a1d442a78019064a1ba401384ad096a101c20a9221037e00a4077804303a20a9400a829901a235b40378ce88053043c8bd802e804f00143748d0102aa003c78e875100ae155c2a78019005a00a40fe81d1004e00c2014c01901f61b7c0144027800a18fc0e882a5004e00d674a8ce8804f074401a83ef072e009a01ac5950b263b92018ce6b00f6336a016c00502aa155431f800f054a34042ab854f21da03fc08284bb006205f4016839f117202b40408d60806300146808155001e18fc2ab8057091e56542a7802f83fa00b60e8809d0131008638287070eae4aa2007c0051a023c7431f81550ea2155c2a785550dfe1bec01086e9001e1abc24784ad095e00b487683dd08da0a8a016c0190052043c0718069078100a67428175083500860028d011e3a18fc0aa85570a9e155400c86ff0df61bc43538021096a1054091811725a210f2013c2751682262c54a8ddd1685003e002800f1a02009c014800503aa1b2405f40298042118c00286fb0dfe00642a780570502116424b92a924fd009e0028d011e3a1bec37f800f004212d42a78555079e009c3548ab504d61bb416385df012a105421e810e804f00140109279000a1ba42c8402382aa0012010c0051f76008425d80ff000a12ec0aa84230dd20732010c0050976008471186f28043349c3d084bb1896001431f84b70df6349c3d0800f0dfe54143378158801f001400c800f1c761d441ec84bb005200d4017842302b218fc24b88fe803f000400240138d5e28a419e836680231464246897d199a0c82002c00500120042005c023004202fa002c007007a009c002824b000e00f4022800b0022019c0094005805a001c01e81610346011400f802703ee001401d800b002209cc40a84810726071c01880f3286601da013c0bb03050016003803d025e007c022802d059207dc01f805903fe00143bb87790fe61f2407c81730016009c118803706ed00fe016800b002220540cb403d8e2e00f201bc011068600da01ec02d0686019c00880070186036c0058273102a023c38290f50aba061c09c811b0a0e00de080819700b500c62d585ad010e0162016d2190015007e090812a8027001c1a1807d04e609740e98311039d004601b80070022041c40a80070022071c0038011020e48640088007068609740d1810704e6120c018818305560d1c0b0811b0726027c10595490d4e1c142ae901306f249440ed40118022007c00580310076004c02c83430e2e056c01680aa8027001c02380b304e60d0c018803b007a035436884d700261c5c06183112a62044a01ec03104e6109c913880d0f2216b4336800706861c5c00980c307e2191c1bc90c5011d00b631180508023007c046803b00620044025804080230d0c008401f877e002c016865d04e6007c36892070b6e48e4878805f05f6076200fc343002600b401e8f350062074c15580d5007e007c020c7170155007e06a801f02d6016201fc2730236019c1888113029246ec04d403d8cba092c00382351a86013a016c031068e00f40169219007b00c41a38343000e0ddc005805b000e014c01f40378b02002a018c03d0062024401b83bf000e0d0c020812f030604ac0d982a500b6002c02a8161009a018c3b5877525f20b5c063809f03ee0e049b19549223e43a402e83e320ce41c46b64055801609cc003834300b60a940208183025e04ac0d98037077e020c01d842700aa31d4035807480ab50cc06a800702560d0c0c18345018e01c40e4404186861c5c0ad8717023e010401bc007006d010638b80ab0082035402a8007054a01ca03acec71e4a051c1a24073877e0d0c9038f2b07020d1202ac3bf000e19ec90383810251010638b850b2866053201ec007007a141c01d804100ea50cc00c834300260db4003800b008e023c1398d430906109c33380590b5601dc38b814d05521b1c86880550aba01ca03bc0c703461b1c5ce4075808200641a1801306da01d401d8007013e50cc005804704e6350c213866700b216ac047848300fe1c5c03b80c680ff09cc241836d1a86199c02c85ab013e0d0c0098075029a01de15486c72676088c2a785152a923efc357907a8083002c03387050e0e15c40c2907c807b092c00383430cba00c4009836d007a002c2c0804f023900f632e836d1a86002a018c0070a0d008e00b82c31fda067c5149594803313f400580230912140436681551a0200648ec94871e2a40e48a3830b1e22015c192808b28fa18dc1ec8407036e48840df84e301b20374077959503fa0a9404e8031007a3ad403f8e64807b563401e85288063078c75482cd2b19006668081550d9a14040118489093a1304045947d154e02c415280012aa2494c1a980e901f603fca4284e708a601042be9595014200640e88391186a57e43e78737073e00c4acd807719a102860e882a502560e4461a95f9099e1f3c0f587370062566c70180811bf5026675b8db480473c740118e971e45008e1a180228127001c6d540239e3a008c0494087a6a60352041c0990cb2021a02ac5ad2646489a027c06701460d0c04180590142) (ReplayFast.packedGroup 4 0x1abc00c803b003e013c02f802100d601741c186d7054603b46c580391a0a34546868d0b19ee32e468786450bed00f60d3803c805300a4307407b8052280a03bc02924e5016e082803c8097012c01e4043808600f201dc045007500fe07d803c807700f4084803a806b00fc01e40338066024a002c067000a00c601e8031001e10540b7400580b6001400f8951054a0d0c01181d1019a00d202dc715000b00f41a1800100ee04ac01f801f00ce184c0028b4715820c9c02280f4800b001404f806700ee04ac38c8057005206cc16b87770fe62d3c10b8015808a2d52002c077025600641a18001011200f401481b3068600fc0338031001e12fc41184b9091a0ee4036861300320a942af8005002a066c02b8208800b00a4766805b012e0014042407793f2007c2664075800e1c642b14073803e001c09580718e2a1c5c4c5406f8ac22f92020c04500810016284800480d7160c002406988c20012033cbcb0009018e2c5800480bf05e4002405d88a6001202dc1e300090166a6c800480af4bbc0024055a2b60012029d3d70009014693c8004809f4054002404da0120012025c6e90009011e3648004808b18dc00240438dd60012020ce3d000900fe1a08004807b47f40024037800a146c007866706020cb400681c3006d00ee36580048037))) (q (ReplayFast.packedGroup 3 0x14008800d002e006c0128009003e000a004c0b9280a002408740038046010c00780370686012c0298005002200d411982c306da00bc01e86130016004c0d784b70972169c1dc809f000200cc001403780463a5c0028847006d008e0118038807f1c5454a4039868600e4000403b803e024a01cc02f0a32011c01a8059000e007c0498003037200e419780550b5201ba01cc7150e2e534403b8b42800701c40014021806a2a72001c00302550076609807a80130f1c1ec800f007e12e4353848f009a00d4002801d001208b4119806280130f1c004803f00da003c25c86a7009a00141ec848f003a34b4032805b006a) (q (ReplayFast.packedGroup 2 0x1d2000c3430001000e000800700120054004801f0002011438a8b428003015c01d8003000200d400f8069000e001438c80208003000403985a90c3206e400e806103ba06e430c82a9093e00ac014875d00f20122004c02700a1001601a801f0e2e00fa001c02d00ce00c4021800f006a012c011801900a6) (ReplayFast.packedGroup 0 0x686000c0208001003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37738 : (runProg 6 (evenMask 217) (s37738,get4 s37738 0) p37738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h64 h69 h76 h84 h96 h100 h104 h119 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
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
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37738 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z977,Z5268,Z977,Z977⟩,⟨Z1805,Z5966,Z1805,Z1805⟩,⟨Z2649,Z7207,Z2649,Z2649⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R Z4446 u96 96),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1128,Z5415,Z1128,Z1128⟩,⟨(R u57 Z2089 57),Z6518,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2896 64),Z7441,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4983 u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1362,Z5582,Z1362,Z1362⟩,⟨Z2271,Z6814,Z2271,Z2271⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7592 u104 104),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5113 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1592 127),Z5758,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2454,Z6969,Z2454,Z2454⟩,⟨Z3575,(R Z7833 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3841,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z996,Z5310,Z996,Z996⟩,⟨(R (R u100 Z1869 100) u104 104),Z6062,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2677,Z7253,Z2677,Z2677⟩⟩,⟨⟨Z447,Z4682,Z447,Z447⟩,⟨(R (R Z1231 u72 72) u84 84),Z5460,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2151,Z6658,Z2151,Z2151⟩,⟨(R u121 Z2952 121),(R Z7481 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5019,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1391,(R Z5613 u96 96),Z1391,Z1391⟩,⟨(R u76 Z2287 76),Z6878,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3326,(R Z7678 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z845 65),(R Z5154 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z5781,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7027 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4110,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u69 69),(R Z5344 u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1919 u69 69),Z6182,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2714 u84 84),Z7296,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z483,Z4922,Z483,Z483⟩,⟨(R u121 Z1277 121),Z5491,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z6727,Z2189,Z2189⟩,⟨(R u57 Z3022 57),Z7512,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z654,Z5052,Z654,Z654⟩,⟨(R u76 Z1430 76),(R Z5632 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2345 u125 125),Z6898,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3430,Z7727,Z3430,Z3430⟩⟩,⟨⟨Z895,(R Z5180 u84 84),Z895,Z895⟩,⟨(R Z1736 u36 36),Z5811,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2556,Z7069,Z2556,Z2556⟩,Z3707⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4278,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,Z5386,Z1105,Z1105⟩,⟨Z1960,Z6334,Z1960,Z1960⟩,⟨(R u126 Z2812 126),(R Z7388 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z535,Z4950,Z535,Z535⟩,⟨Z1320,(R Z5517 u96 96),Z1320,Z1320⟩,⟨Z2238,Z6789,Z2238,Z2238⟩,⟨(R u64 Z3088 64),Z7539,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z693,(R Z5079 u84 84),Z693,Z693⟩,⟨(R Z1495 u125 125),Z5715,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6935,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3512,(R Z7789 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5218,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z1757,Z5840,Z1757,Z1757⟩,⟨Z2605,Z7129,Z2605,Z2605⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3806,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z981,Z5279,Z981,Z981⟩,⟨(R u100 Z1848 100),Z5982,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2661 u119 119),Z7224,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4462 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z5428,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z6542,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2928 u104 104) u119 119) u128 128),Z7451,(R (R (R Z2928 u104 104) u119 119) u128 128),(R (R (R Z2928 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4987 u96 96),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1366,(R Z5600 u96 96),Z1366,Z1366⟩,⟨(R u76 Z2275 76),Z6829,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7596 u119 119),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z774,(R (R Z5119 u84 84) u96 96),Z774,Z774⟩,⟨(R u127 Z1598 127),Z5765,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u64 Z2462 64),Z6986,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3589,(R Z7844 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1047 u5 5) u23 23),Z5320,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6110,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R Z2687 u36 36),Z7263,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R Z461 u12 12),Z4722,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1239 57),Z5471,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6690,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),Z7490,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z632,Z5029,Z632,Z632⟩,⟨Z1396,(R Z5618 u96 96),Z1396,Z1396⟩,⟨(R (R Z2318 u46 46) u61 61),Z6886,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3351,Z7695,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z853 65),(R Z5159 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),Z5789,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z7038,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644⟩⟩,⟨⟨⟨Z247,(R (R Z4138 u84 84) u96 96),Z247,Z247⟩,⟨(R Z1075 u69 69),(R Z5348 u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1923 u69 69),Z6226,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7303,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z491,Z4931,Z491,Z491⟩,⟨Z1288,Z5497,Z1288,Z1288⟩,⟨Z2198,Z6734,Z2198,Z2198⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7517 u104 104),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5060 u84 84) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1461,(R Z5636 u96 96),Z1461,Z1461⟩,⟨(R u126 Z2380 126),Z6902,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3452,Z7739,Z3452,Z3452⟩⟩,⟨⟨Z908,(R Z5187 u84 84),Z908,Z908⟩,⟨(R u100 Z1741 100),Z5818,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2576,(R Z7077 u104 104),Z2576,Z2576⟩,Z3713⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4318 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1109,Z5395,Z1109,Z1109⟩,⟨(R Z1973 u104 104),Z6374,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2818 126),Z7401,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4962,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1328,Z5544,Z1328,Z1328⟩,⟨Z2242,Z6795,Z2242,Z2242⟩,⟨Z3106,Z7568,Z3106,Z3106⟩⟩,⟨⟨Z700,(R Z5084 u84 84),Z700,Z700⟩,⟨(R Z1499 u125 125),Z5732,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2430 127),(R Z6941 u104 104),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3527,Z7806,Z3527,Z3527⟩⟩,⟨⟨Z961,(R Z5236 u96 96),Z961,Z961⟩,⟨Z1779,Z5847,Z1779,Z1779⟩,⟨Z2611,(R Z7165 u104 104),Z2611,Z2611⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z5292,Z985,Z985⟩,⟨(R u100 Z1858 100),Z6002,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2665 u119 119),Z7241,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u65 Z422 65),Z4578,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,(R Z5434 u96 96),Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z6558,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2940 57),(R Z7463 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z595 76),Z5008,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1375,(R Z5604 u96 96),Z1375,Z1375⟩,⟨(R u100 Z2279 100),Z6835,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7627,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5123 u84 84) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1614,Z5770,Z1614,Z1614⟩,⟨Z2472,Z6995,Z2472,Z2472⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1053,Z5325,Z1053,Z1053⟩,⟨Z1900,Z6130,Z1900,Z1900⟩,⟨(R u100 Z2695 100),Z7281,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4908 u84 84) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1248 57),Z5478,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z6715,Z2171,Z2171⟩,⟨(R (R u121 Z2964 121) u125 125),Z7494,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z644,Z5039,Z644,Z644⟩,⟨Z1403,(R Z5622 u96 96),Z1403,Z1403⟩,⟨Z2325,Z6890,Z2325,Z2325⟩,⟨Z3413,(R Z7713 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z864,(R Z5166 u84 84),Z864,Z864⟩,⟨(R u65 Z1701 65),Z5797,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),(R Z7052 u119 119),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3661⟩⟩,⟨⟨⟨Z291,(R Z4162 u84 84),Z291,Z291⟩,⟨Z1082,Z5369,Z1082,Z1082⟩,⟨Z1931,Z6294,Z1931,Z1931⟩,⟨(R (R Z2769 u119 119) u125 125),Z7332,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z4939 u96 96),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5504,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2212,Z6750,Z2212,Z2212⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7522,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z680,(R Z5066 u84 84),Z680,Z680⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5641 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6920,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3488,(R Z7753 u119 119),Z3488,Z3488⟩⟩,⟨⟨(R Z912 u84 84),Z5199,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1749 100),Z5823,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7084,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3726⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),Z4362,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1116,Z5401,Z1116,Z1116⟩,⟨(R u71 Z2016 71),Z6422,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2850 u23 23) u39 39) u63 63),Z7412,(R (R (R Z2850 u23 23) u39 39) u63 63),(R (R (R Z2850 u23 23) u39 39) u63 63)⟩⟩,⟨⟨(R u76 Z579 76),Z4972,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1338,Z5559,Z1338,Z1338⟩,⟨Z2254,Z6802,Z2254,Z2254⟩,⟨(R Z3120 u128 128),Z7581,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z704,(R Z5093 u84 84),Z704,Z704⟩,⟨(R u126 Z1544 126),Z5741,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u127 Z2435 127),Z6953,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3563,(R Z7817 u119 119),Z3563,Z3563⟩⟩,⟨⟨(R Z968 u84 84),(R Z5240 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),Z5855,(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,⟨Z2620,(R Z7197 u104 104),Z2620,Z2620⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z5300,Z989,Z989⟩,⟨(R (R u100 Z1865 100) u104 104),Z6018,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2670,Z7246,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z430 65),Z4642,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1197,(R Z5438 u96 96),Z1197,Z1197⟩,⟨(R u121 Z2128 121),(R Z6610 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),Z7472,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,Z5014,Z599,Z599⟩,⟨Z1384,(R Z5609 u96 96),Z1384,Z1384⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6846,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7641,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5145 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1627 u30 30),Z5776,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2487,(R Z7015 u119 119),Z2487,Z2487⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4050 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1060,Z5338,Z1060,Z1060⟩,⟨Z1908,Z6154,Z1908,Z1908⟩,⟨Z2703,(R Z7289 u119 119),Z2703,Z2703⟩⟩,⟨⟨(R u76 Z479 76),(R Z4915 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1270 121),Z5484,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2185,Z6720,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7498,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z650 u69 69),Z5045,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1412,(R Z5627 u96 96),Z1412,Z1412⟩,⟨Z2336,Z6894,Z2336,Z2336⟩,⟨Z3424,Z7721,Z3424,Z3424⟩⟩,⟨⟨Z879,(R Z5173 u84 84),Z879,Z879⟩,⟨Z1712,Z5804,Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z7060,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3674⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4182 u84 84),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5380,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1955,Z6314,Z1955,Z1955⟩,⟨(R u126 Z2803 126),Z7353,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z523 76),Z4946,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1315,(R Z5512 u96 96),Z1315,Z1315⟩,⟨Z2233,Z6765,Z2233,Z2233⟩,⟨(R u121 Z3059 121),(R Z7526 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z687,(R Z5073 u84 84),Z687,Z687⟩,⟨Z1481,(R Z5647 u96 96),Z1481,Z1481⟩,⟨(R u126 Z2394 126),(R Z6927 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3505,Z7763,Z3505,Z3505⟩⟩,⟨⟨(R Z916 u84 84),Z5205,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1753 100),Z5830,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2596,Z7118,Z2596,Z2596⟩,Z3735⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),(R Z4430 u96 96),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1124,Z5408,Z1124,Z1124⟩,⟨Z2044,(R Z6474 u104 104),Z2044,Z2044⟩,⟨Z2885,Z7436,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z583 76),Z4977,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1346,Z5569,Z1346,Z1346⟩,⟨(R (R Z2267 u12 12) u36 36),Z6808,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u126 Z3206 126),Z7586,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5100 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1553,Z5748,Z1553,Z1553⟩,⟨(R u127 Z2443 127),Z6960,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3569,(R Z7825 u104 104),Z3569,Z3569⟩⟩,⟨⟨Z973,(R Z5244 u96 96),Z973,Z973⟩,⟨(R u100 Z1796 100),Z5866,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2635,Z7202,Z2635,Z2635⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,Z5270,Z978,Z978⟩,⟨Z1817,Z5970,Z1817,Z1817⟩,⟨Z2655,(R Z7210 u104 104),Z2655,Z2655⟩⟩,⟨⟨Z387,(R Z4450 u96 96),Z387,Z387⟩,⟨(R u71 Z1158 71),(R Z5418 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z6526,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2917,Z7442,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z588 76),(R Z4984 u96 96),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1363,Z5584,Z1363,Z1363⟩,⟨(R u76 Z2272 76),Z6816,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u127 Z3256 127),Z7593,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5116 u84 84) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1594 127),Z5759,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2459,Z6974,Z2459,Z2459⟩,⟨Z3579,(R Z7835 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z5314 u96 96),Z1023,Z1023⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z6082 u104 104),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2679,Z7257,Z2679,Z2679⟩⟩,⟨⟨Z450,Z4686,Z450,Z450⟩,⟨(R (R (R Z1233 u72 72) u84 84) u96 96),Z5462,(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6674 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),(R (R Z7482 u104 104) u119 119),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z628,Z5021,Z628,Z628⟩,⟨Z1393,(R Z5614 u96 96),Z1393,Z1393⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6879,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3327,Z7683,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z847 65),(R Z5155 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1675 1),Z5783,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7028 u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3637⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,⟨(R Z1072 u69 69),(R Z5345 u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1920 u69 69),Z6194,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2719,Z7297,Z2719,Z2719⟩⟩,⟨⟨Z484,(R Z4924 u96 96),Z484,Z484⟩,⟨(R u121 Z1279 121),Z5492,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2191,Z6729,Z2191,Z2191⟩,⟨(R u57 Z3032 57),Z7514,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z657,Z5054,Z657,Z657⟩,⟨(R u76 Z1436 76),(R Z5633 u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2346 u125 125),Z6899,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3441,Z7728,Z3441,Z3441⟩⟩,⟨⟨Z897,(R Z5181 u84 84),Z897,Z897⟩,⟨(R Z1738 u36 36),Z5812,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2560,Z7071,Z2560,Z2560⟩,Z3708⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4294,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1106,Z5388,Z1106,Z1106⟩,⟨Z1968,Z6338,Z1968,Z1968⟩,⟨(R u126 Z2813 126),(R Z7389 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z545,(R Z4953 u96 96),Z545,Z545⟩,⟨Z1322,(R Z5518 u96 96),Z1322,Z1322⟩,⟨Z2239,Z6791,Z2239,Z2239⟩,⟨(R u64 Z3090 64),(R Z7547 u104 104),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z695,(R Z5080 u84 84),Z695,Z695⟩,⟨(R Z1496 u125 125),Z5722,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u63 63),Z6936,(R (R (R Z2426 u15 15) u39 39) u63 63),(R (R (R Z2426 u15 15) u39 39) u63 63)⟩,⟨Z3515,Z7792,Z3515,Z3515⟩⟩,⟨⟨(R (R Z942 u3 3) u23 23),Z5220,(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨Z1758,Z5841,Z1758,Z1758⟩,⟨Z2607,Z7131,Z2607,Z2607⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3808,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z5282,Z982,Z982⟩,⟨(R u100 Z1852 100),Z5986,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2662 u119 119),Z7227,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u65 Z415 65),Z4546,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),Z5429,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z6546,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z2929 u104 104) u119 119) u128 128),(R Z7456 u104 104),(R (R (R Z2929 u104 104) u119 119) u128 128),(R (R (R Z2929 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4988 u96 96),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1369,(R Z5601 u96 96),Z1369,Z1369⟩,⟨(R u100 Z2276 100),Z6832,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),Z7598,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5120 u84 84) u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1600 u96 96),Z5766,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2463,(R Z6987 u104 104),Z2463,Z2463⟩,⟨Z3591,Z7849,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1049 u5 5) u23 23),Z5321,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6114,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R Z2691 u36 36),(R Z7264 u119 119),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4904 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1242 57),Z5474,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,(R Z6698 u119 119),Z2164,Z2164⟩,⟨(R u121 Z2961 121),Z7491,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z635,Z5034,Z635,Z635⟩,⟨Z1398,(R Z5619 u96 96),Z1398,Z1398⟩,⟨(R (R Z2319 u46 46) u61 61),Z6887,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3352,(R Z7696 u119 119),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z854 65),(R Z5162 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z5793,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z7042,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u8 Z262 8),(R Z4146 u84 84),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1076,(R Z5349 u96 96),Z1076,Z1076⟩,⟨Z1924,Z6234,Z1924,Z1924⟩,⟨Z2764,Z7307,Z2764,Z2764⟩⟩,⟨⟨Z493,Z4932,Z493,Z493⟩,⟨Z1296,Z5499,Z1296,Z1296⟩,⟨Z2204,Z6735,Z2204,Z2204⟩,⟨(R u121 Z3046 121),Z7518,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5063 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1464,(R Z5638 u96 96),Z1464,Z1464⟩,⟨(R u126 Z2382 126),(R Z6912 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3454,Z7742,Z3454,Z3454⟩⟩,⟨⟨Z909,(R Z5188 u84 84),Z909,Z909⟩,⟨Z1743,Z5819,Z1743,Z1743⟩,⟨(R (R Z2581 u54 54) u58 58),Z7078,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3715⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4342,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1110,Z5397,Z1110,Z1110⟩,⟨(R Z1974 u104 104),(R Z6382 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2821,(R Z7406 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u76 Z576 76),Z4964,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1331,Z5545,Z1331,Z1331⟩,⟨Z2243,Z6796,Z2243,Z2243⟩,⟨Z3117,Z7574,Z3117,Z3117⟩⟩,⟨⟨Z701,(R Z5085 u84 84),Z701,Z701⟩,⟨(R u126 Z1533 126),Z5734,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2432,Z6942,Z2432,Z2432⟩,⟨Z3530,(R Z7808 u104 104),Z3530,Z3530⟩⟩,⟨⟨(R Z964 u84 84),(R Z5237 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),Z5848,(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,⟨Z2612,Z7168,Z2612,Z2612⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,Z5294,Z986,Z986⟩,⟨(R u100 Z1859 100),Z6006,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2666,Z7242,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z424 65),Z4582,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1193,(R Z5435 u96 96),Z1193,Z1193⟩,⟨(R u121 Z2123 121),Z6562,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2941 57),Z7464,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z596 76),Z5010,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1376,(R Z5605 u96 96),Z1376,Z1376⟩,⟨Z2280,Z6837,Z2280,Z2280⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7628,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R Z808 u72 72) u96 96),(R (R Z5124 u84 84) u96 96),(R (R Z808 u72 72) u96 96),(R (R Z808 u72 72) u96 96)⟩,⟨(R u64 Z1616 64),Z5771,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u64 Z2473 64),(R Z6996 u104 104),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1054,(R Z5327 u96 96),Z1054,Z1054⟩,⟨Z1902,Z6134,Z1902,Z1902⟩,⟨Z2697,(R Z7285 u104 104),Z2697,Z2697⟩⟩,⟨⟨Z472,(R Z4910 u84 84),Z472,Z472⟩,⟨(R u57 Z1250 57),Z5479,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2177,Z6716,Z2177,Z2177⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7495,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z646 u69 69),Z5040,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1405,(R Z5623 u96 96),Z1405,Z1405⟩,⟨Z2330,Z6891,Z2330,Z2330⟩,⟨Z3415,Z7714,Z3415,Z3415⟩⟩,⟨⟨Z875,(R Z5169 u84 84),Z875,Z875⟩,⟨(R u65 Z1703 65),Z5799,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z7054,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩⟩,⟨⟨⟨Z292,(R Z4166 u84 84),Z292,Z292⟩,⟨Z1088,Z5371,Z1088,Z1088⟩,⟨Z1937,Z6298,Z1937,Z1937⟩,⟨(R Z2770 u125 125),(R Z7338 u104 104),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z4941,(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R Z1312 u58 58),Z5506,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2222,Z6751,Z2222,Z2222⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7523,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z683,(R Z5067 u84 84),Z683,Z683⟩,⟨Z1474,(R Z5643 u96 96),Z1474,Z1474⟩,⟨(R u126 Z2390 126),Z6922,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3489,(R Z7754 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z913 u84 84),Z5200,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1750 100),Z5825,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7096,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3729⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R Z4370 u96 96),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1119,Z5404,Z1119,Z1119⟩,⟨(R u71 Z2018 71),(R Z6430 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,Z7413,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z580 76),Z4974,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1339,Z5564,Z1339,Z1339⟩,⟨(R Z2263 u36 36),Z6803,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3123 u128 128),Z7582,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R Z5096 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1545 126),Z5743,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u127 Z2437 127),Z6955,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3564,(R Z7818 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z969,(R Z5241 u96 96),Z969,Z969⟩,⟨(R u100 Z1792 100),Z5858,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2623,Z7198,Z2623,Z2623⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z990,Z5301,Z990,Z990⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6026 u119 119),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2671,(R Z7247 u119 119),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z431 65),Z4654,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1200,(R Z5439 u96 96),Z1200,Z1200⟩,⟨Z2131,Z6614,Z2131,Z2131⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7474 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z609,Z5015,Z609,Z609⟩,⟨Z1385,(R Z5610 u96 96),Z1385,Z1385⟩,⟨(R u76 Z2284 76),Z6857,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3317,Z7643,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z823 1),(R Z5146 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,Z5777,Z1659,Z1659⟩,⟨Z2493,(R Z7017 u104 104),Z2493,Z2493⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4070 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1062,(R Z5341 u96 96),Z1062,Z1062⟩,⟨Z1909,Z6162,Z1909,Z1909⟩,⟨(R u100 Z2704 100),(R Z7292 u119 119),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4918 u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1271 121),Z5485,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2186,Z6723,Z2186,Z2186⟩,⟨Z3018,Z7499,Z3018,Z3018⟩⟩,⟨⟨(R Z651 u69 69),Z5047,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1415 u12 12),(R Z5628 u96 96),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2339,Z6895,Z2339,Z2339⟩,⟨Z3425,(R Z7723 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z882,(R Z5175 u84 84),Z882,Z882⟩,⟨Z1729,Z5805,Z1729,Z1729⟩,⟨(R u121 Z2548 121),(R Z7063 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z4202 u96 96),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5383,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1956,Z6318,Z1956,Z1956⟩,⟨(R u126 Z2806 126),(R Z7372 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z525 76),Z4947,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1316,(R Z5513 u96 96),Z1316,Z1316⟩,⟨Z2234,Z6779,Z2234,Z2234⟩,⟨(R u121 Z3060 121),Z7527,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z689,(R (R Z5075 u84 84) u96 96),Z689,Z689⟩,⟨Z1484,(R Z5648 u96 96),Z1484,Z1484⟩,⟨Z2396,Z6928,Z2396,Z2396⟩,⟨Z3506,Z7764,Z3506,Z3506⟩⟩,⟨⟨Z917,Z5206,Z917,Z917⟩,⟨(R u100 Z1754 100),Z5833,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2598,Z7121,Z2598,Z2598⟩,Z3737⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),(R Z4434 u96 96),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1125,Z5410,Z1125,Z1125⟩,⟨(R u8 Z2046 8),Z6478,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u64 Z2886 64),Z7437,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4980 u96 96),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1347,Z5570,Z1347,Z1347⟩,⟨(R (R Z2268 u12 12) u36 36),Z6811,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u126 Z3207 126),Z7589,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5102 u84 84) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1554,Z5750,Z1554,Z1554⟩,⟨(R u127 Z2444 127),Z6961,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3570,Z7827,Z3570,Z3570⟩⟩,⟨⟨Z974,(R Z5245 u96 96),Z974,Z974⟩,⟨(R u100 Z1797 100),Z5869,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2637,Z7204,Z2637,Z2637⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z979,Z5273,Z979,Z979⟩,⟨(R u100 Z1846 100),Z5974,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2659,Z7216,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z389 1),(R Z4454 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z5424,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2100 57),Z6534,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z2925 u104 104) u119 119) u128 128),(R Z7443 u119 119),(R (R (R Z2925 u104 104) u119 119) u128 128),(R (R (R Z2925 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4985 u96 96),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1364,(R Z5598 u96 96),Z1364,Z1364⟩,⟨(R u100 Z2273 100),Z6818,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),Z7594,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5117 u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1595 127),Z5761,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u64 Z2460 64),Z6980,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3581,Z7838,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,Z5317,Z1032,Z1032⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,⟨Z2681,Z7258,Z2681,Z2681⟩⟩,⟨⟨Z459,Z4698,Z459,Z459⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),Z5466,(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6678 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z7484,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z629,Z5022,Z629,Z629⟩,⟨Z1394,(R Z5615 u96 96),Z1394,Z1394⟩,⟨Z2295,Z6884,Z2295,Z2295⟩,⟨Z3339,Z7691,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z849 65),(R Z5157 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5784,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7029 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3641⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),(R Z4126 u84 84),(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨(R Z1073 u69 69),(R Z5346 u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1921 u69 69),(R Z6214 u104 104),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2735,Z7299,Z2735,Z2735⟩⟩,⟨⟨Z485,Z4926,Z485,Z485⟩,⟨(R u121 Z1280 121),Z5495,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z6732,Z2194,Z2194⟩,⟨(R u57 Z3033 57),Z7515,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z663,(R Z5057 u84 84),Z663,Z663⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5634 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R Z2347 u125 125),(R Z6900 u119 119),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3445,Z7734,Z3445,Z3445⟩⟩,⟨⟨Z899,(R Z5184 u84 84),Z899,Z899⟩,⟨(R u100 Z1739 100),Z5814,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2563,Z7072,Z2563,Z2563⟩,Z3710⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4302,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1107,Z5391,Z1107,Z1107⟩,⟨(R Z1971 u104 104),Z6342,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2815 126),Z7398,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4956,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1325,(R Z5519 u96 96),Z1325,Z1325⟩,⟨Z2240,Z6793,Z2240,Z2240⟩,⟨Z3091,(R Z7557 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z696,(R Z5081 u84 84),Z696,Z696⟩,⟨(R Z1497 u125 125),Z5723,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2428,Z6938,Z2428,Z2428⟩,⟨Z3517,(R Z7798 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5222 u96 96),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1763,Z5844,Z1763,Z1763⟩,⟨Z2608,(R Z7158 u104 104),Z2608,Z2608⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3809,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,Z5283,Z983,Z983⟩,⟨(R u100 Z1853 100),Z5990,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2663,Z7236,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z418 65),Z4554,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R Z5432 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R Z6550 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2930 u104 104) u128 128),Z7459,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4989 u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1372,(R Z5602 u96 96),Z1372,Z1372⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6833,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),Z7606,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨Z788,(R (R Z5121 u84 84) u96 96),Z788,Z788⟩,⟨Z1611,Z5768,Z1611,Z1611⟩,⟨(R u64 Z2464 64),Z6990,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3593,(R Z7851 u119 119),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1050,Z5323,Z1050,Z1050⟩,⟨Z1898,Z6118,Z1898,Z1898⟩,⟨Z2693,Z7270,Z2693,Z2693⟩⟩,⟨⟨(R u76 Z467 76),(R Z4905 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1244 57),Z5476,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2167,(R Z6710 u119 119),Z2167,Z2167⟩,⟨(R u121 Z2962 121),Z7492,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z637,Z5036,Z637,Z637⟩,⟨Z1399,(R Z5620 u96 96),Z1399,Z1399⟩,⟨(R (R Z2320 u46 46) u61 61),Z6888,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3355,(R Z7700 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z856 65),(R Z5163 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),Z5794,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z7044,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩⟩,⟨⟨⟨Z267,(R Z4150 u84 84),Z267,Z267⟩,⟨Z1077,(R Z5350 u96 96),Z1077,Z1077⟩,⟨Z1925,Z6254,Z1925,Z1925⟩,⟨(R (R Z2766 u119 119) u125 125),Z7309,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z4933,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1302,Z5501,Z1302,Z1302⟩,⟨Z2207,Z6737,Z2207,Z2207⟩,⟨(R u121 Z3047 121),Z7519,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5064 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5639 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6918,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3456,(R Z7743 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z910,(R Z5190 u84 84),Z910,Z910⟩,⟨Z1744,Z5820,Z1744,Z1744⟩,⟨(R (R Z2582 u54 54) u58 58),Z7079,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3716⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u69 69) 71) u72 72),Z4354,(R (R u71 (R Z333 u69 69) 71) u72 72),(R (R u71 (R Z333 u69 69) 71) u72 72)⟩,⟨Z1113,Z5399,Z1113,Z1113⟩,⟨Z1975,Z6386,Z1975,Z1975⟩,⟨Z2826,Z7407,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z577 76),(R Z4966 u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1336,Z5549,Z1336,Z1336⟩,⟨Z2245,Z6799,Z2245,Z2245⟩,⟨(R Z3118 u128 128),Z7576,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z702,(R Z5086 u84 84),Z702,Z702⟩,⟨(R u126 Z1535 126),Z5735,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2433 127),Z6948,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3531,(R Z7809 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R Z966 u84 84),(R Z5238 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),Z5850,(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,⟨Z2613,Z7191,Z2613,Z2613⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z987,Z5295,Z987,Z987⟩,⟨(R u100 Z1860 100),(R Z6010 u104 104),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2667,(R Z7243 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z427 65),Z4594,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u8 Z1194 8),(R Z5436 u96 96),(R u8 Z1194 8),(R u8 Z1194 8)⟩,⟨(R u121 Z2125 121),(R Z6566 u119 119),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2945 57),Z7465,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z597 76),Z5012,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1378,(R Z5606 u96 96),Z1378,Z1378⟩,⟨(R u76 Z2281 76),(R Z6838 u119 119),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7637,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z811,(R (R Z5125 u84 84) u96 96),Z811,Z811⟩,⟨Z1623,Z5772,Z1623,Z1623⟩,⟨(R u64 Z2474 64),Z6999,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1056,Z5334,Z1056,Z1056⟩,⟨Z1903,Z6142,Z1903,Z1903⟩,⟨(R u100 Z2698 100),Z7287,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z476,(R Z4911 u84 84),Z476,Z476⟩,⟨(R u121 Z1265 121),Z5481,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2180,Z6718,Z2180,Z2180⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7496 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z647 u69 69),Z5043,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1407,(R Z5625 u96 96),Z1407,Z1407⟩,⟨Z2332,Z6892,Z2332,Z2332⟩,⟨Z3420,Z7715,Z3420,Z3420⟩⟩,⟨⟨Z877,(R Z5170 u84 84),Z877,Z877⟩,⟨(R u65 Z1704 65),Z5800,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z7055,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3665⟩⟩,⟨⟨⟨Z293,(R Z4170 u84 84),Z293,Z293⟩,⟨(R (R Z1098 u30 30) u54 54),Z5373,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6302,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2771 u119 119) u125 125),Z7339,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z520 76),Z4942,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5510 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2228,Z6753,Z2228,Z2228⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7524,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z684,(R Z5070 u84 84),Z684,Z684⟩,⟨Z1475,(R Z5644 u96 96),Z1475,Z1475⟩,⟨(R u126 Z2391 126),Z6923,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,Z7757,Z3498,Z3498⟩⟩,⟨⟨(R Z914 u84 84),Z5201,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z1751 100),Z5826,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2589,Z7097,Z2589,Z2589⟩,Z3732⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),Z4414,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1121,Z5405,Z1121,Z1121⟩,⟨(R u71 Z2021 71),Z6434,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 Z2883 64),Z7421,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4975,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1340,Z5566,Z1340,Z1340⟩,⟨(R (R Z2264 u12 12) u36 36),Z6804,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u126 Z3204 126),(R Z7583 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z5098 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1546 126),Z5744,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2439 127),Z6957,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3566,(R Z7823 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z971,(R Z5242 u96 96),Z971,Z971⟩,⟨(R u100 Z1793 100),Z5860,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2629,Z7200,Z2629,Z2629⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3839,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z992,Z5305,Z992,Z992⟩,⟨(R (R u100 Z1867 100) u104 104),Z6030,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2673,Z7248,Z2673,Z2673⟩⟩,⟨⟨Z436,Z4662,Z436,Z436⟩,⟨Z1212,(R Z5440 u96 96),Z1212,Z1212⟩,⟨Z2136,(R Z6634 u104 104),Z2136,Z2136⟩,⟨(R u121 Z2949 121),(R Z7479 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5016,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1389,(R Z5611 u96 96),Z1389,Z1389⟩,⟨(R u100 Z2285 100),(R Z6858 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3319,Z7665,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z840 65),(R Z5148 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z5779,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7023,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4086,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1064,(R Z5342 u96 96),Z1064,Z1064⟩,⟨Z1911,Z6174,Z1911,Z1911⟩,⟨(R u100 Z2706 100),Z7293,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4919 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1274 121),Z5486,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2187,Z6725,Z2187,Z2187⟩,⟨(R u57 Z3020 57),Z7502,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z652,Z5049,Z652,Z652⟩,⟨(R Z1419 u12 12),(R Z5629 u96 96),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R Z2342 u125 125),(R Z6896 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3427,(R Z7725 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z885,(R Z5176 u84 84),Z885,Z885⟩,⟨(R Z1734 u36 36),Z5808,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2550 121),Z7064,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4246,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1103,Z5384,Z1103,Z1103⟩,⟨Z1957,Z6322,Z1957,Z1957⟩,⟨(R u126 Z2807 126),(R Z7378 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z526 76),Z4948,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1317,(R Z5514 u96 96),Z1317,Z1317⟩,⟨Z2236,Z6780,Z2236,Z2236⟩,⟨Z3071,Z7529,Z3071,Z3071⟩⟩,⟨⟨Z690,(R Z5077 u84 84),Z690,Z690⟩,⟨Z1485,(R Z5650 u96 96),Z1485,Z1485⟩,⟨Z2401,Z6932,Z2401,Z2401⟩,⟨Z3509,(R Z7768 u119 119),Z3509,Z3509⟩⟩,⟨⟨Z926,(R Z5209 u96 96),Z926,Z926⟩,⟨Z1755,Z5835,Z1755,Z1755⟩,⟨Z2599,Z7124,Z2599,Z2599⟩,Z3738⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),(R Z4438 u96 96),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1126,Z5412,Z1126,Z1126⟩,⟨Z2083,Z6494,Z2083,Z2083⟩,⟨Z2888,(R Z7439 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z585 76),(R Z4981 u96 96),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1349,Z5575,Z1349,Z1349⟩,⟨Z2269,Z6812,Z2269,Z2269⟩,⟨(R u126 Z3208 126),Z7590,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5108 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1578 u15 15) u23 23) u63 63),Z5754,(R (R (R Z1578 u15 15) u23 23) u63 63),(R (R (R Z1578 u15 15) u23 23) u63 63)⟩,⟨(R u127 Z2446 127),Z6965,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3572,(R Z7831 u119 119),Z3572,Z3572⟩⟩,⟨⟨Z975,Z5261,Z975,Z975⟩,⟨(R u100 Z1799 100),Z5958,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2643,Z7205,Z2643,Z2643⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3805,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z980,Z5275,Z980,Z980⟩,⟨(R u100 Z1847 100),Z5978,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2660 u119 119),Z7217,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4458 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),Z5427,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2102 57),Z6538,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2926 u119 119) u128 128),(R Z7448 u104 104),(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4986 u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1365,(R Z5599 u96 96),Z1365,Z1365⟩,⟨Z2274,Z6825,Z2274,Z2274⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z7595,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z758,(R (R Z5118 u84 84) u96 96),Z758,Z758⟩,⟨(R u127 Z1597 127),Z5762,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2461,Z6982,Z2461,Z2461⟩,⟨Z3585,(R Z7843 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1044 u5 5) u23 23),Z5318,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1879,Z6106,Z1879,Z1879⟩,⟨Z2684,Z7261,Z2684,Z2684⟩⟩,⟨⟨Z460,Z4702,Z460,Z460⟩,⟨Z1235,Z5469,Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6682 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),(R Z7488 u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z631,Z5027,Z631,Z631⟩,⟨Z1395,(R Z5617 u96 96),Z1395,Z1395⟩,⟨(R (R Z2316 u46 46) u61 61),Z6885,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3341,(R Z7692 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),(R Z5158 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z5786,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z7032,Z2507,Z2507⟩,Z3642⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4130 u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1074 u69 69),(R Z5347 u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1922 u69 69),Z6218,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7302 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z486,Z4927,Z486,Z486⟩,⟨Z1282,Z5496,Z1282,Z1282⟩,⟨Z2196,Z6733,Z2196,Z2196⟩,⟨(R u57 Z3034 57),Z7516,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5058 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1447,(R Z5635 u96 96),Z1447,Z1447⟩,⟨(R u126 Z2377 126),Z6901,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3451,Z7737,Z3451,Z3451⟩⟩,⟨⟨Z907,(R Z5185 u84 84),Z907,Z907⟩,⟨(R u100 Z1740 100),Z5817,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2570,Z7074,Z2570,Z2570⟩,Z3712⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4306,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,Z5394,Z1108,Z1108⟩,⟨(R Z1972 u104 104),Z6362,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2816 126),Z7400,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4959,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1326,Z5540,Z1326,Z1326⟩,⟨Z2241,Z6794,Z2241,Z2241⟩,⟨(R Z3095 u58 58),Z7561,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z699,(R Z5082 u84 84),Z699,Z699⟩,⟨(R Z1498 u125 125),Z5730,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2429,Z6940,Z2429,Z2429⟩,⟨Z3519,Z7804,Z3519,Z3519⟩⟩,⟨⟨Z958,Z5233,Z958,Z958⟩,⟨Z1765,Z5845,Z1765,Z1765⟩,⟨Z2610,(R Z7164 u104 104),Z2610,Z2610⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3822,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,Z5290,Z984,Z984⟩,⟨(R u100 Z1854 100),Z5994,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2664 u119 119),Z7240,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u65 Z421 65),Z4562,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1177 u119 119),(R Z5433 u96 96),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u121 Z2119 121),Z6554,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),Z7462,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z594 76),Z5006,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1373,(R Z5603 u96 96),Z1373,Z1373⟩,⟨(R u76 Z2278 76),(R Z6834 u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7607 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5122 u84 84) u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1612,Z5769,Z1612,Z1612⟩,⟨(R u64 Z2471 64),Z6993,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,Z5324,Z1051,Z1051⟩,⟨Z1899,Z6122,Z1899,Z1899⟩,⟨Z2694,(R Z7271 u119 119),Z2694,Z2694⟩⟩,⟨⟨(R u76 Z469 76),(R Z4906 u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1245 57),Z5477,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2169,Z6713,Z2169,Z2169⟩,⟨(R u121 Z2963 121),Z7493,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z641,Z5037,Z641,Z641⟩,⟨Z1401,(R Z5621 u96 96),Z1401,Z1401⟩,⟨Z2323,Z6889,Z2323,Z2323⟩,⟨Z3412,Z7706,Z3412,Z3412⟩⟩,⟨⟨Z859,(R Z5165 u84 84),Z859,Z859⟩,⟨(R u65 Z1700 65),Z5796,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z7051,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩⟩,⟨⟨⟨Z290,(R Z4154 u84 84),Z290,Z290⟩,⟨Z1079,Z5366,Z1079,Z1079⟩,⟨Z1928,Z6278,Z1928,Z1928⟩,⟨(R (R Z2767 u119 119) u125 125),Z7322,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z4935,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5503,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2210,Z6746,Z2210,Z2210⟩,⟨(R u121 Z3048 121),Z7520,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z679,(R Z5065 u84 84),Z679,Z679⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5640 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6919,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,Z7752,Z3458,Z3458⟩⟩,⟨⟨(R Z911 u84 84),(R Z5195 u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1746,Z5821,Z1746,Z1746⟩,⟨(R Z2584 u58 58),Z7082,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3725⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),Z4358,(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1114,Z5400,Z1114,Z1114⟩,⟨(R Z1976 u104 104),Z6410,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2849 u23 23) u39 39) u63 63),Z7409,(R (R (R Z2849 u23 23) u39 39) u63 63),(R (R (R Z2849 u23 23) u39 39) u63 63)⟩⟩,⟨⟨(R u76 Z578 76),Z4968,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1337,Z5557,Z1337,Z1337⟩,⟨Z2248,Z6800,Z2248,Z2248⟩,⟨(R Z3119 u128 128),Z7578,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z703,(R (R Z5089 u84 84) u96 96),Z703,Z703⟩,⟨(R u126 Z1536 126),Z5736,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2434,Z6949,Z2434,Z2434⟩,⟨Z3534,Z7812,Z3534,Z3534⟩⟩,⟨⟨(R Z967 u84 84),(R Z5239 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1789 u3 3) u36 36),Z5854,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2619,Z7194,Z2619,Z2619⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,Z5296,Z988,Z988⟩,⟨(R u100 Z1864 100),Z6014,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2668,Z7244,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z428 65),Z4614,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1195,(R Z5437 u96 96),Z1195,Z1195⟩,⟨(R u121 Z2126 121),Z6586,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2946 57),(R Z7469 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z598 76),Z5013,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1379,(R Z5608 u96 96),Z1379,Z1379⟩,⟨(R u100 Z2282 100),Z6844,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7638 u104 104),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5141 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1626 64),Z5775,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2484,Z7010,Z2484,Z2484⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1058,Z5336,Z1058,Z1058⟩,⟨Z1905,(R Z6150 u104 104),Z1905,Z1905⟩,⟨(R u100 Z2700 100),Z7288,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4914 u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1268 121),Z5482,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2183,Z6719,Z2183,Z2183⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7497,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z649 u69 69),Z5044,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1409,(R Z5626 u96 96),Z1409,Z1409⟩,⟨Z2334,Z6893,Z2334,Z2334⟩,⟨Z3422,Z7716,Z3422,Z3422⟩⟩,⟨⟨Z878,(R Z5172 u84 84),Z878,Z878⟩,⟨Z1706,Z5802,Z1706,Z1706⟩,⟨(R u121 Z2544 121),Z7058,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3671⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4178 u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5375,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6310,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2800 126),(R Z7348 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4945,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5511 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2230,Z6764,Z2230,Z2230⟩,⟨(R u121 Z3058 121),Z7525,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z685,(R Z5071 u84 84),Z685,Z685⟩,⟨Z1476,(R Z5645 u96 96),Z1476,Z1476⟩,⟨(R u126 Z2393 126),Z6924,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,(R Z7759 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z915,Z5204,Z915,Z915⟩,⟨(R u100 Z1752 100),Z5829,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2592,Z7105,Z2592,Z2592⟩,Z3733⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),(R Z4426 u96 96),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1123,Z5406,Z1123,Z1123⟩,⟨(R (R Z2024 u104 104) u119 119),Z6454,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨Z2884,(R Z7429 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u76 Z582 76),Z4976,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1341,Z5567,Z1341,Z1341⟩,⟨(R (R Z2266 u12 12) u36 36),Z6807,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u126 Z3205 126),Z7584,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z5099 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1547 u96 96),Z5745,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u127 Z2441 127),Z6959,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3568,(R Z7824 u104 104),Z3568,Z3568⟩⟩,⟨⟨Z972,(R Z5243 u96 96),Z972,Z972⟩,⟨(R u100 Z1794 100),Z5864,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2632,(R Z7201 u119 119),Z2632,Z2632⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3840,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z994,Z5308,Z994,Z994⟩,⟨(R u100 Z1868 100),Z6046,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2675,Z7250,Z2675,Z2675⟩⟩,⟨⟨Z440,Z4666,Z440,Z440⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),(R Z5441 u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨Z2145,Z6638,Z2145,Z2145⟩,⟨(R u121 Z2951 121),(R Z7480 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5017,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1390,(R Z5612 u96 96),Z1390,Z1390⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6869 u104 104),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3323,(R Z7668 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z843 65),(R Z5150 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z5780,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2503 u128 128),Z7025,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4102,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1067,(R Z5343 u96 96),Z1067,Z1067⟩,⟨Z1914,Z6178,Z1914,Z1914⟩,⟨(R u100 Z2709 100),Z7294,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u76 Z482 76),Z4921,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1276 121),Z5490,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2188,(R Z6726 u104 104),Z2188,Z2188⟩,⟨(R u57 Z3021 57),Z7510,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z653,Z5051,Z653,Z653⟩,⟨(R u76 Z1423 76),(R Z5630 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2344 u125 125),Z6897,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3428,(R (R Z7726 u104 104) u119 119),Z3428,Z3428⟩⟩,⟨⟨Z887,(R Z5178 u84 84),Z887,Z887⟩,⟨(R Z1735 u36 36),Z5809,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2551 121),Z7068,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3679⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4262 u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1104,Z5385,Z1104,Z1104⟩,⟨Z1959,(R Z6330 u104 104),Z1959,Z1959⟩,⟨(R u126 Z2809 126),(R Z7383 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z529 76),Z4949,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1319,(R Z5515 u96 96),Z1319,Z1319⟩,⟨Z2237,Z6782,Z2237,Z2237⟩,⟨(R u64 Z3077 64),(R Z7530 u119 119),(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨Z692,(R Z5078 u84 84),Z692,Z692⟩,⟨Z1487,Z5713,Z1487,Z1487⟩,⟨Z2402,Z6933,Z2402,Z2402⟩,⟨Z3510,Z7780,Z3510,Z3510⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z5213,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z1756,Z5839,Z1756,Z1756⟩,⟨Z2602,Z7126,Z2602,Z2602⟩,Z3739⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),(R Z4442 u96 96),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1127,Z5413,Z1127,Z1127⟩,⟨(R u57 Z2086 57),(R Z6514 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2895 64),Z7440,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4982 u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1358,Z5579,Z1358,Z1358⟩,⟨(R u100 Z2270 100),(R Z6813 u104 104),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3209 126),Z7591,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5112 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,Z5755,Z1591,Z1591⟩,⟨Z2449,Z6967,Z2449,Z2449⟩,⟨Z3574,(R Z7832 u119 119),Z3574,Z3574⟩⟩,⟨⟨Z976,Z5266,Z976,Z976⟩,⟨Z1803,Z5962,Z1803,Z1803⟩,⟨Z2648,Z7206,Z2648,Z2648⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37738 ok37738)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s36463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954862082686615563) (lf 747687705479266340) (lf 57349)) (node (lf 6644129827) (lf 1035926877187342388) (lf 6644129827) (lf 6644129827)) (node (lf 8486466157489704943750) (lf 9150612001129799385178) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032777) (lf 666609718046916620) (lf 8121032777) (lf 8121032777))) (node (node (lf 1138699) (lf 131950455947336) (lf 7305793455477668479024) (lf 1138699)) (node (lf 102816082665643) (lf 9150503894947532996662) (lf 102816082665643) (lf 102816082665643)) (node (lf 990906280989769868) (lf 1103489670912180246) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712016089) (lf 7969930265536739541004) (lf 16712016089) (lf 16712016089))) (node (node (lf 10805715085) (lf 837755296893321244) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 963882476215304256) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 134704133947472) (lf 119311307415701) (lf 119311307415701)) (node (lf 3408169) (lf 6272586621870053474326) (lf 3408169) (lf 3408169))) (node (node (lf 1319061) (lf 9150422824656682041388) (lf 1319061) (lf 1319061)) (node (lf 851282596235411612) (lf 131948912312392) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 6510288929) (lf 6125057697579801018376) (lf 6510288929) (lf 6510288929)) (node (lf 3359067) (lf 8560036932408750424090) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597573) (lf 100064618610742) (lf 7674737337554715590692) (lf 1597573)) (node (lf 55528894341157) (lf 7896161325630509187124) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 1103458883646619656) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772434634) (lf 7453178237092054122508) (lf 15772434634) (lf 15772434634))) (node (node (lf 81000834017453136398098442) (lf 1035945571099918422) (lf 7969885260326791331908) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 1080963973644025910) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1103496268653133856) (lf 1712209) (lf 1712209)) (node (lf 3285391) (lf 7969687075554907602964) (lf 3285391) (lf 3285391))) (node (node (lf 12013707411) (lf 85768350007324) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 981902372551442496) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134423) (lf 8559919828922833928200) (lf 14430134423) (lf 14430134423)) (node (lf 3473717) (lf 7453232285785140805654) (lf 3473717) (lf 3473717))) (node (node (lf 120409073885339) (lf 1116987273641525292) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235326147) (lf 8486484170782192386124) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 8560036922513145774088) (lf 1876069) (lf 1876069)) (node (lf 3457383) (lf 7674737332057157451802) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630585349) (lf 112159514787904) (lf 7674638259462424887334) (lf 4630585349)) (node (lf 3691372583) (lf 8855464075059188760628) (lf 3691372583) (lf 3691372583)) (node (lf 129206509478091) (lf 1103463281961631756) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175136976) (lf 7453223273088327909388) (lf 16175136976) (lf 16175136976))) (node (node (lf 253969) (lf 136348770959456) (lf 8560226109981379395658) (lf 253969)) (node (lf 846773498580123812) (lf 981886979388538938) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1080978823360118928) (lf 1103490771497566246) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3260685) (lf 738671710131486740) (lf 3260685) (lf 3260685))) (node (node (lf 99516339626131) (lf 8486484144393913319452) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499315) (lf 131948912312384) (lf 1499315) (lf 1499315)) (node (lf 136903762043093) (lf 5903633718300100444168) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162439) (lf 7305793441184017317910) (lf 3162439) (lf 3162439))) (node (node (lf 103914654638235) (lf 963864884700430380) (lf 103914654638235) (lf 103914654638235)) (node (lf 97926681079912863791333380) (lf 981901273442500692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099005867796758692) (lf 7453367386077380771848) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3252619) (lf 7305658338692754096160) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 126453166161984) (lf 7969930279830390702118) (lf 13221798021)) (node (lf 7046750217) (lf 1035927976698970166) (lf 7046750217) (lf 7046750217)) (node (lf 1495239061920104516) (lf 1103466581033435156) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859763) (lf 7305703363693911605260) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 810733699129049116) (lf 1433735) (lf 1433735)) (node (lf 1433771) (lf 1116994970223116346) (lf 1433771) (lf 1433771)) (node (lf 14698569875) (lf 1103509463866605616) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 7305793440084505690132) (lf 3293463) (lf 3293463))) (node (node (lf 47832447049751) (lf 810742495222071340) (lf 47832447049751) (lf 47832447049751)) (node (lf 172627285327898) (lf 1117004865827602504) (lf 172627285327898) (lf 172627285327898)) (node (lf 14698504347) (lf 7231817306008113594376) (lf 14698504347) (lf 14698504347)) (node (lf 3178833) (lf 7231844337501482516506) (lf 3178833) (lf 3178833))) (node (node (lf 8117414157133615890572) (lf 7527091336166825705524) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 47833655337027) (lf 9150566962934502342742) (lf 47833655337027) (lf 47833655337027)) (node (lf 127008761233574) (lf 936823496666382344) (lf 127008761233574) (lf 127008761233574)) (node (lf 1053928084040663068) (lf 7674737335355692335136) (lf 1053928084040663068) (lf 1053928084040663068))))) (node (node (node (node (lf 548869) (lf 98965106982964) (lf 7231916400593078714404) (lf 548869)) (node (lf 15235063971) (lf 918833285130944564) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1053967664244621408) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 6493929530858903093260) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 614411) (lf 1080976070084001868) (lf 8560172052492199690288) (lf 614411)) (node (lf 129205167038635) (lf 8855392018564662329398) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 1103509462121775126) (lf 5436465227) (lf 5436465227)) (node (lf 1810621) (lf 7305586274501646270484) (lf 1810621) (lf 1810621))) (node (node (lf 11879456905) (lf 85766739329052) (lf 11879456905) (lf 11879456905)) (node (lf 12550840499) (lf 1035940071326974016) (lf 12550840499) (lf 12550840499)) (node (lf 9002984002601856041108) (lf 5534653800828964536328) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195179) (lf 7969687076654419230742) (lf 3195179) (lf 3195179))) (node (node (lf 14563942537) (lf 94564442964012) (lf 14563942537) (lf 14563942537)) (node (lf 12483739822) (lf 1117018059967332424) (lf 12483739822) (lf 12483739822)) (node (lf 7181475939) (lf 7305649318299359805448) (lf 7181475939) (lf 7181475939)) (node (lf 3490139) (lf 7305676349792728727578) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597575) (lf 1026920779927552054) (lf 7969903257133114802212) (lf 1597575)) (node (lf 99517413499013) (lf 963869282746941492) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 1103469878763061256) (lf 57730333745161) (lf 57730333745161)) (node (lf 129207784521898) (lf 693631315811188748) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 112710479126669) (lf 119856096346202) (lf 8560199085085080240196) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 9150620988537844842550) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750395977) (lf 1103475378200330276) (lf 53331750395977) (lf 53331750395977)) (node (lf 3449251) (lf 6125039689778361270292) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 8043699236229295472668) (lf 14161207443) (lf 14161207443)) (node (lf 12148170901) (lf 1053959967663112256) (lf 12148170901) (lf 12148170901)) (node (lf 1777753) (lf 5903624711100845686792) (lf 1777753) (lf 1777753)) (node (lf 3408183) (lf 747680008897871894) (lf 3408183) (lf 3408183))) (node (node (lf 981886983818403978) (lf 8412634126500250615852) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 14161633475) (lf 1080976068271931468) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339044) (lf 7453250292487068925960) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3457387) (lf 8560199061995336056858) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483200005) (lf 117656804573248) (lf 7453367402570055188518) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 837769590544482358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 1103472078054785036) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506722107568) (lf 6494001588452941152268) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 385035) (lf 1080990363466727526) (lf 972891876104011856) (lf 385035)) (node (lf 846773498580074636) (lf 9150503897146556252218) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5839167571) (lf 1103509463195516966) (lf 5839167571) (lf 5839167571)) (node (lf 3211535) (lf 7969741118750436147220) (lf 3211535) (lf 3211535))) (node (node (lf 14295474325) (lf 1080949679992864796) (lf 14295474325) (lf 14295474325)) (node (lf 12282388647) (lf 1080989262411497536) (lf 12282388647) (lf 12282388647)) (node (lf 136354006221012) (lf 6493929528659879837704) (lf 136354006221012) (lf 136354006221012)) (node (lf 3293511) (lf 8560172038198548529174) (lf 3293511) (lf 3293511))) (node (node (lf 121506572230805) (lf 8486484153190006341676) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377247941) (lf 1035944469373648980) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273252903) (lf 882780301137838088) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473785) (lf 8560036935707285307424) (lf 3473785) (lf 3473785)))) (node (node (node (lf 319495) (lf 136348502523968) (lf 7305703380186586021930) (lf 319495)) (node (lf 7046832137) (lf 918834384642572342) (lf 7046832137) (lf 7046832137)) (node (lf 114912724082885) (lf 1103475377126588436) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007269) (lf 8560081960708442816524) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 810733701276532764) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 9150666026733141884986) (lf 4362477613) (lf 4362477613)) (node (lf 48933972369429) (lf 1103496271069052996) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244315) (lf 8560172037099036901396) (lf 3244315) (lf 3244315))) (node (node (lf 10256777044239291965446) (lf 810742497369554988) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685107355) (lf 1035944469373550664) (lf 12685107355) (lf 12685107355)) (node (lf 14832853197) (lf 7969687068957837836296) (lf 14832853197) (lf 14832853197)) (node (lf 3342673) (lf 7969714100451206758426) (lf 3342673) (lf 3342673))) (node (node (lf 1318945) (lf 8855256909476329340980) (lf 1318945) (lf 1318945)) (node (lf 47834057990211) (lf 1080981565830070358) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731273498697) (lf 5682263784414951669772) (lf 57731273498697) (lf 57731273498697)) (node (lf 94567328710700) (lf 7969903254934091546656) (lf 94567328710700) (lf 94567328710700))))) (node (node (node (node (lf 286739) (lf 100064618348598) (lf 7969786163542802956324) (lf 286739)) (node (lf 12013887651) (lf 98962489540660) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745223) (lf 1117019159478976608) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355549880550) (lf 7674521151578461880332) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1663115) (lf 981901273039798283) (lf 7674755358550294872112) (lf 1663115)) (node (lf 8633859947400709554314) (lf 8486466144289054965814) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 1103492969715548186) (lf 7449731147) (lf 7449731147)) (node (lf 991297) (lf 6051225691885624573972) (lf 991297) (lf 991297))) (node (node (lf 14027202705) (lf 85768349941788) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 963886874261880896) (lf 12282388643) (lf 12282388643)) (node (lf 48934106587159) (lf 6124949611188743929864) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326251) (lf 6272631657866327261206) (lf 3326251) (lf 3326251))) (node (node (lf 1269787) (lf 1080958476085624876) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 954875277631717452) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 8560027915313891016712) (lf 15369789635) (lf 15369789635)) (node (lf 3375461) (lf 765696606430642202) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335443) (lf 102263910039610) (lf 8560226089090658467876) (lf 1335443)) (node (lf 810742502000967812) (lf 8412697181293080428596) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 50033081294923) (lf 1103478674856214536) (lf 50033081294923) (lf 50033081294923)) (node (lf 110620845065368920025317422) (lf 7231844329804901122060) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552835717) (lf 125351037239307) (lf 8560262135479863541828) (lf 112711552835717)) (node (lf 97318390292621) (lf 918836583665762362) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 1103492970386636836) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178761) (lf 7674566191972782178324) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 8043735265026314502172) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1026940568519524416) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 6493920521460625080328) (lf 53332287348809) (lf 53332287348809)) (node (lf 3391803) (lf 7674611229068567592982) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236565) (lf 9150503889449974857772) (lf 18143888236565) (lf 18143888236565)) (node (lf 42336097181763) (lf 9150611993433217990732) (lf 42336097181763) (lf 42336097181763)) (node (lf 128108474425541) (lf 7231916385199915925512) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309935) (lf 972862189290061850) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000343173) (lf 119856096297024) (lf 7453376409769309945894) (lf 10000343173)) (node (lf 1035927981061849222) (lf 9150422830154240180278) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478226456714) (lf 1103489670241091596) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 811091) (lf 8560036924712169029644) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 6715389547731715719196) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 963872581281824826) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 1103496269324222506) (lf 14430150867) (lf 14430150867)) (node (lf 3326223) (lf 7674611227969055965204) (lf 3326223) (lf 3326223))) (node (node (lf 99516339626117) (lf 9150611967044938924060) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711606453) (lf 1117019159478976576) (lf 16711606453) (lf 16711606453)) (node (lf 190221619118106) (lf 7674521149379438624776) (lf 190221619118106) (lf 190221619118106)) (node (lf 3162443) (lf 7969903249436533407766) (lf 3162443) (lf 3162443))) (node (node (lf 121506840682637) (lf 1035922479141093420) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276964839618) (lf 8855464092651374805076) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108608643271) (lf 8560181037701221892104) (lf 128108608643271) (lf 128108608643271)) (node (lf 3416479) (lf 7674638256163890004000) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 116557292929096) (lf 7969876238833885413418) (lf 1368199)) (node (lf 1400875) (lf 100062001168438) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1103492969312894996) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 7969876222341210996748) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 9150395794262824747036) (lf 5435957261) (lf 5435957261)) (node (lf 7583834161) (lf 119852807815232) (lf 7583834161) (lf 7583834161)) (node (lf 1531272257522515988) (lf 1103496271203270726) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3490077) (lf 7674755343157132083220) (lf 3490077) (lf 3490077))) (node (node (lf 118209782145171) (lf 819749695013699628) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550758555) (lf 1026938369496236104) (lf 12550758555) (lf 12550758555)) (node (lf 14832738461) (lf 6125039683181291503624) (lf 14832738461) (lf 14832738461)) (node (lf 3473749) (lf 7453223280784909303834) (lf 3473749) (lf 3473749))) (node (node (lf 10625756967207516209168) (lf 9150422829054728552500) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 98531217821735768226848774) (lf 8855473100950141190230) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121032807) (lf 6272559594774731063308) (lf 8121032807) (lf 8121032807)) (node (lf 94567328907308) (lf 8560226086891635212320) (lf 94567328907308) (lf 94567328907308))))) (node (node (node (node (lf 1106053) (lf 954863182198259723) (lf 7453367401470543560740) (lf 1106053)) (node (lf 3020202019) (lf 918833286473154612) (lf 3020202019) (lf 3020202019)) (node (lf 57729796874309) (lf 8855473108646722584676) (lf 57729796874309) (lf 57729796874309)) (node (lf 58830516477995) (lf 6272586616372495335436) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 42334217805837) (lf 1035944471588290644) (lf 7969930285327948841008) (lf 42334217805837)) (node (lf 1417261) (lf 8855419040162426601526) (lf 1417261) (lf 1417261)) (node (lf 1712335) (lf 1103478676466827296) (lf 1712335) (lf 1712335)) (node (lf 3162371) (lf 7231817312605183361044) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 1080949679992602652) (lf 1812111379) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 1035944469373550656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748119) (lf 7305541231908302716936) (lf 119311441748119) (lf 119311441748119)) (node (lf 3522861) (lf 7969732112650693017622) (lf 3522861) (lf 3522861))) (node (node (lf 85232590831888008332066826) (lf 94564443029548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644392003) (lf 963882476886474828) (lf 6644392003) (lf 6644392003)) (node (lf 15504007331) (lf 7305658325498614562824) (lf 15504007331) (lf 15504007331)) (node (lf 3506533) (lf 8560081968405024210970) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1089541) (lf 1116994971498381370) (lf 7674611237864660615206) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1035926877187604532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 1103496267042521096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 7969714092754625363980) (lf 1974385) (lf 1974385))) (node (node (lf 7527046280383705464964) (lf 131950455947360) (lf 7969930297422576746566) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 1080966172667019322) (lf 103915728511141) (lf 103915728511141)) (node (lf 132505178595533) (lf 134701181157412) (lf 132505178595533) (lf 132505178595533)) (node (lf 3326217) (lf 6493992585651732906004) (lf 3326217) (lf 3326217))) (node (node (lf 10182981059645083369476) (lf 8412679153700431380508) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1396180759362289702) (lf 1117012562409111616) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 66526963769429) (lf 7674512142180183867400) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 7453277321781414592534) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305635348) (lf 8486457131592242069548) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55530505183301) (lf 963886874932985940) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099005867797004484) (lf 7969786148149640167432) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3391859) (lf 7453223284083444187168) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074117765) (lf 125351036977163) (lf 7674755353052736733222) (lf 11074117765)) (node (lf 2617548809) (lf 963870381587300406) (lf 2617548809) (lf 2617548809)) (node (lf 44535388921925) (lf 1103500665357533196) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 7674611223571009454092) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 8486276978811053899804) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 1026922976333529146) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 1103490772168654896) (lf 14698602707) (lf 14698602707)) (node (lf 3162391) (lf 7674638249566820237332) (lf 3162391) (lf 3162391))) (node (node (lf 7822230220957683957892) (lf 8855491083462813499420) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1531963) (lf 954875276826345544) (lf 1531963) (lf 1531963)) (node (lf 14832853147) (lf 6051225685288554807304) (lf 14832853147) (lf 14832853147)) (node (lf 3375437) (lf 972859990266806294) (lf 3375437) (lf 3375437))) (node (node (lf 8117288054694580748428) (lf 8855464070661142249516) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8412670172895966150788) (lf 9150639019429028773972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127558852821190) (lf 8560199052099731406856) (lf 127558852821190) (lf 127558852821190)) (node (lf 85771235622940) (lf 7453367399271520305184) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 4899086345) (lf 125353386082376) (lf 7969903260431649685546) (lf 4899086345)) (node (lf 90068884478223274941366282) (lf 7822338321638029361206) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301325) (lf 134700107415572) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986667575) (lf 7674755338759085572108) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 819740900531290140) (lf 3288604689) (lf 3288604689)) (node (lf 131953275027628) (lf 128649974579264) (lf 131953275027628) (lf 131953275027628)) (node (lf 121510330785989) (lf 1103496271471706186) (lf 121510330785989) (lf 121510330785989)) (node (lf 3277089) (lf 8560226080294565445652) (lf 3277089) (lf 3277089))) (node (node (lf 1319063) (lf 8412535047308448284716) (lf 1319063) (lf 1319063)) (node (lf 12685107357) (lf 1053962166686400584) (lf 12685107357) (lf 12685107357)) (node (lf 1761487) (lf 7453205256490795139080) (lf 1761487) (lf 1761487)) (node (lf 3408215) (lf 7231871359099246788634) (lf 3408215) (lf 3408215))) (node (node (lf 2617548835) (lf 963869282075672628) (lf 2617548835) (lf 2617548835)) (node (lf 963883583311200390) (lf 1035947767908532314) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032805) (lf 7453151215494289850380) (lf 8121032805) (lf 8121032805)) (node (lf 98960341893131) (lf 7453232293481722200100) (lf 98960341893131) (lf 98960341893131)))))) (node (node (node (node (node (lf 90117) (lf 963869282075574283) (lf 7453250307880231714852) (lf 90117)) (node (lf 11208532131) (lf 1053941275965259828) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 8634112174264247173210) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404901) (lf 6051207673089068548108) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 106507) (lf 131950724382792) (lf 7453367408067613327408) (lf 106507)) (node (lf 129204361732267) (lf 954863183003811894) (lf 129204361732267) (lf 129204361732267)) (node (lf 990904631520952460) (lf 1103490770423824406) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905574121688) (lf 6124994653782087483412) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 11879456909) (lf 837755297430192156) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 981896874993221696) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 1103509466550960216) (lf 121510330671253) (lf 121510330671253)) (node (lf 3457321) (lf 6493947550754970746902) (lf 3457321) (lf 3457321))) (node (node (lf 1220745) (lf 94562832351276) (lf 1220745) (lf 1220745)) (node (lf 1532087) (lf 136347495694408) (lf 1532087) (lf 1532087)) (node (lf 6510223393) (lf 6272631650169745866760) (lf 6510223393) (lf 6510223393)) (node (lf 3391835) (lf 747682207921127450) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138823) (lf 100062001020939) (lf 7969885242734605287460) (lf 1138823)) (node (lf 99517413499043) (lf 954862083492184116) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333810761) (lf 1103463281693196296) (lf 57730333810761) (lf 57730333810761)) (node (lf 15772434602) (lf 7674539165976971395084) (lf 15772434602) (lf 15772434602))) (node (node (lf 81000834017453136196747268) (lf 1117010364392734806) (lf 8560181070686570725444) (lf 81000834017453136196747268)) (node (lf 11068262641749675245580) (lf 1116992771199860790) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535523156041) (lf 1103500666699710496) (lf 44535523156041) (lf 44535523156041)) (node (lf 3293443) (lf 8559982885914686996500) (lf 3293443) (lf 3293443))) (node (node (lf 14161191059) (lf 1026906483658915868) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 117654187327552) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118211661586583) (lf 630578722004631560) (lf 118211661586583) (lf 118211661586583)) (node (lf 3506485) (lf 7674593214670058078230) (lf 3506485) (lf 3506485))) (node (node (lf 120409073868947) (lf 7822338316140471222316) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 1026932871938179148) (lf 13624729795) (lf 13624729795)) (node (lf 55531981545509) (lf 747672312316477448) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359083) (lf 7969885237237047148570) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409392645) (lf 116557292929088) (lf 7969786164642314584102) (lf 1409392645)) (node (lf 6912598055) (lf 9150611980239078457396) (lf 6912598055) (lf 6912598055)) (node (lf 120410282221763) (lf 1103464381473275916) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175136944) (lf 7674584201973245181964) (lf 16175136944) (lf 16175136944))) (node (node (lf 385041) (lf 1035953267681312868) (lf 936859780550099018) (lf 385041)) (node (lf 792728653582860428) (lf 102261024423994) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131955422773392) (lf 1103492970520854566) (lf 131955422773392) (lf 131955422773392)) (node (lf 3293453) (lf 6494001592850987663380) (lf 3293453) (lf 3293453))) (node (node (lf 117110136283283) (lf 8634058096983858167836) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499303) (lf 136347495694400) (lf 1499303) (lf 1499303)) (node (lf 14564384981) (lf 6051207670890045292552) (lf 14564384981) (lf 14564384981)) (node (lf 3211591) (lf 7453367393773962166294) (lf 3211591) (lf 3211591))) (node (node (lf 121506840682651) (lf 8412679162496524402732) (lf 121506840682651) (lf 121506840682651)) (node (lf 117111747289283) (lf 8634058127770183745620) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 7674728314962298044424) (lf 1892455) (lf 1892455)) (node (lf 3375481) (lf 7453232291282698944544) (lf 3375481) (lf 3375481)))) (node (node (node (lf 7231862348606289805445) (lf 128649974513675) (lf 8560226090190170095654) (lf 7231862348606289805445)) (node (lf 3288637449) (lf 1053942375476887606) (lf 3288637449) (lf 3288637449)) (node (lf 1495239061920104460) (lf 1103469879568367636) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1728691) (lf 7453277316283856453644) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 810733699665920028) (lf 1695879) (lf 1695879)) (node (lf 1433767) (lf 9150611983537613340730) (lf 1433767) (lf 1433767)) (node (lf 8043744303020015894674) (lf 134701986463792) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326231) (lf 7453367392674450538516) (lf 3326231) (lf 3326231))) (node (node (lf 10256632915856606773254) (lf 810742495758942252) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414162721943142426) (lf 963886874261880904) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410684874907) (lf 7305604282303086018568) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211601) (lf 7305631313796454940698) (lf 3211601) (lf 3211601))) (node (node (lf 2214846491) (lf 8043600170231632674868) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 1026938369496318038) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 8560262102494514708488) (lf 1908841) (lf 1908841)) (node (lf 1116978478823964700) (lf 7969885240535582031904) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 548871) (lf 98965375418420) (lf 7305703376888051138596) (lf 548871)) (node (lf 11476983971) (lf 954862082686779444) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 1080989262411497568) (lf 48933703852103) (lf 48933703852103)) (node (lf 1117024664621465828) (lf 7231799293808627335180) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1155211) (lf 1117004867103031372) (lf 7453376415266868084784) (lf 1155211)) (node (lf 102816082649251) (lf 9150539923744552026166) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465223) (lf 1103469879971020826) (lf 5436465223) (lf 5436465223)) (node (lf 16376365244) (lf 7453160227091591118868) (lf 16376365244) (lf 16376365244))) (node (node (lf 14026940553) (lf 918820090991345692) (lf 14026940553) (lf 14026940553)) (node (lf 12148170915) (lf 1053954470104891456) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 5682227753418909384712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244331) (lf 693636813369327638) (lf 3244331) (lf 3244331))) (node (node (lf 1777825) (lf 1026915279751872556) (lf 1777825) (lf 1777825)) (node (lf 4362477601) (lf 1117019159478976584) (lf 4362477601) (lf 4362477601)) (node (lf 7181492323) (lf 7453223270889304653832) (lf 7181492323) (lf 7181492323)) (node (lf 3539291) (lf 7453250302382673575962) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1204363) (lf 1080963975187660854) (lf 8560199067492894195748) (lf 1204363)) (node (lf 125906229502117) (lf 8486466143189543338036) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877828) (lf 1103472077786349576) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856929895) (lf 6051252709085342334988) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112711552868493) (lf 1053962168901124186) (lf 7969930296323065118788) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 9150639002936354357302) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62127843418185) (lf 1103478676735262756) (lf 62127843418185) (lf 62127843418185)) (node (lf 3514795) (lf 7231844334202947633172) (lf 3514795) (lf 3514795))) (node (node (lf 12013756563) (lf 918820092333621276) (lf 12013756563) (lf 12013756563)) (node (lf 12685058213) (lf 1080981565829988416) (lf 12685058213) (lf 12685058213)) (node (lf 53332287348821) (lf 6051198663690790535176) (lf 53332287348821) (lf 53332287348821)) (node (lf 3473719) (lf 6494019608349008805910) (lf 3473719) (lf 3473719))) (node (node (lf 8043618171440365453450) (lf 8486421102795223040044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235375299) (lf 1117004865827766348) (lf 15235375299) (lf 15235375299)) (node (lf 13134550210374361710628) (lf 7674611221371986198536) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162479) (lf 909811794506760218) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630683653) (lf 117653516058635) (lf 7674728331454972461094) (lf 4630683653)) (node (lf 127005875298467) (lf 837769591081353270) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 1103473177566429196) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 7453232280287582666764) (lf 974947) (lf 974947))) (node (node (lf 647179) (lf 1117019160754192486) (lf 647179) (lf 647179)) (node (lf 1433647) (lf 8043735281518988918842) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 134701315375142) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 8560036929110215540756) (lf 3244303) (lf 3244303))) (node (node (lf 12147925125) (lf 1116978477548699676) (lf 12147925125) (lf 12147925125)) (node (lf 100617327796375) (lf 1117018059967332416) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 7231799291609604079624) (lf 1794139) (lf 1794139)) (node (lf 3342663) (lf 7674737329858134196246) (lf 3342663) (lf 3342663))) (node (node (lf 103914386186381) (lf 8634058105779951190060) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111747289221) (lf 1053958868151566420) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 7453376393276635529224) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506553) (lf 7453250305681208459296) (lf 3506553) (lf 3506553)))) (node (node (node (lf 581639) (lf 136347495432203) (lf 7453277332776530870314) (lf 581639)) (node (lf 1333122667527847972) (lf 954863182198407222) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 121510062301387) (lf 1103478675661520916) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007253) (lf 792710507613519884) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 8412526031313100505116) (lf 1140957193) (lf 1140957193)) (node (lf 3288702993) (lf 112155286896704) (lf 3288702993) (lf 3288702993)) (node (lf 46734814781461) (lf 1103500669115629636) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277083) (lf 7674737328758622568468) (lf 3277083) (lf 3277083))) (node (node (lf 12282159251) (lf 8855247897879028072492) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648923) (lf 1080980466318344264) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853149) (lf 8559982879317617229832) (lf 14832853149) (lf 14832853149)) (node (lf 3375445) (lf 8560009910810986151962) (lf 3375445) (lf 3375445))) (node (node (lf 53330676293661) (lf 837768491032854580) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687948871) (lf 1117010363385905238) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274597) (lf 5903624713299868942348) (lf 7047274597) (lf 7047274597)) (node (lf 918828891043889196) (lf 8560199065293870940192) (lf 918828891043889196) (lf 918828891043889196))))) (node (node (node (node (lf 548883) (lf 100059853537291) (lf 8560081973902582349860) (lf 548883)) (node (lf 15235113123) (lf 1026919677798449204) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 1080992560946430048) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355549880548) (lf 675616917301673996) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1155085) (lf 116557293027412) (lf 7969903263730184568880) (lf 1155085)) (node (lf 8633913991695816810634) (lf 8855401025763917086774) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 1103496268250480666) (lf 7449731143) (lf 7449731143)) (node (lf 925793) (lf 6125012668180596998164) (lf 925793) (lf 925793))) (node (node (lf 7674638256168252833928) (lf 1026906483658850332) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 981901273039798336) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 6272523563778688778248) (lf 48934106488855) (lf 48934106488855)) (node (lf 3391789) (lf 6493992586751244533782) (lf 3391789) (lf 3391789))) (node (node (lf 50031738724379) (lf 1116987273641459756) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 8486457149184428113996) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 738665113061720072) (lf 15369789603) (lf 15369789603)) (node (lf 3391845) (lf 7453277323980437848090) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597587) (lf 954865381221548043) (lf 8560262117887677497380) (lf 1597587)) (node (lf 1026919682631049378) (lf 8486484157588052852788) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 58829174317131) (lf 1103489669972656136) (lf 58829174317131) (lf 58829174317131)) (node (lf 13503521126143666798638) (lf 7305631306099873546252) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 112711552966797) (lf 126452897726560) (lf 972885279034245188) (lf 112711552966797)) (node (lf 103915460059301) (lf 954865381221597242) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553901283135817486237712) (lf 1103496268921569316) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3211529) (lf 7969714097152671875092) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 954848889352650780) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 1035947767908483136) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 7231790284410349322248) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440955) (lf 7969759134248457289750) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236557) (lf 8043735273822407524396) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734143692867) (lf 8855473095452583051340) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108474425509) (lf 7305703361494888349704) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342703) (lf 6125057710773940551712) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074084997) (lf 9060483136) (lf 7674737338654227218470) (lf 11074084997)) (node (lf 1035927981531652230) (lf 100060390490166) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058123378647646346) (lf 1103490769752735756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 811059) (lf 747674511339733004) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 774704902110019612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 9150548933142830039098) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 1103509463463952426) (lf 14698586323) (lf 14698586323)) (node (lf 3178773) (lf 7969759133148945661972) (lf 3178773) (lf 3178773))) (node (node (lf 117108525670533) (lf 8634112140179386712092) (lf 117108525670533) (lf 117108525670533)) (node (lf 2039991) (lf 1080992560946430016) (lf 2039991) (lf 2039991)) (node (lf 1558295504352788506) (lf 7969669054559328321544) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195211) (lf 909809595483504662) (lf 3195211) (lf 3195211))) (node (node (lf 103914386137229) (lf 1053936877919010860) (lf 103914386137229) (lf 103914386137229)) (node (lf 954875284410613892) (lf 9150611997831264501844) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608643239) (lf 891787500392595464) (lf 128108608643239) (lf 128108608643239)) (node (lf 3383707) (lf 7969786161343779700768) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 117656804573256) (lf 8560172049193664806954) (lf 1630343)) (node (lf 32438613270563) (lf 1026920777310076982) (lf 32438613270563) (lf 32438613270563)) (node (lf 121509793849485) (lf 1103496267847827476) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147447) (lf 7453376395475658784780) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731785) (lf 819740898383806492) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849709) (lf 6443040832) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531270608053633044) (lf 1103500669249847366) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178785) (lf 7969903248337021779988) (lf 3178785) (lf 3178785))) (node (node (lf 963870385950048390) (lf 7527091331768779194412) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 846779546229620890) (lf 1117010363385823304) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 995415378645057692) (lf 6493974564656153624584) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3490133) (lf 7969732114849716273178) (lf 3490133) (lf 3490133))) (node (node (lf 10805813393) (lf 98960878862388) (lf 10805813393) (lf 10805813393)) (node (lf 127007486173379) (lf 9150621006130030886998) (lf 127007486173379) (lf 127007486173379)) (node (lf 7047274569) (lf 6493920523659648335884) (lf 7047274569) (lf 7047274569)) (node (lf 1035922481624170540) (lf 6494001601647080685604) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 1138821) (lf 963870384875814966) (lf 7674728330355460833316) (lf 1138821)) (node (lf 3557138469) (lf 8412634130898297126964) (lf 3557138469) (lf 3557138469)) (node (lf 44535120437257) (lf 9150621013826612281444) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098570) (lf 6493947545257412608012) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 80999653353768227677749252) (lf 1080980466318344203) (lf 936845486898937904) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 1026920777310273590) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 1103489671583268896) (lf 13893198023) (lf 13893198023)) (node (lf 3195139) (lf 7305604288900155785236) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 1116978477548437532) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 1053958868151468096) (lf 1482805) (lf 1482805)) (node (lf 14564384967) (lf 7453115184498247565320) (lf 14564384967) (lf 14564384967)) (node (lf 3375413) (lf 6272640665065582018582) (lf 3375413) (lf 3375413))) (node (node (lf 85232590957989897410068490) (lf 1026915279751938092) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 8855401037858544992332) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 7453232278088559411208) (lf 15772442819) (lf 15772442819)) (node (lf 3539301) (lf 792718204194914330) (lf 3539301) (lf 3539301)))) (node (node (node (lf 872488965) (lf 9060286528) (lf 7969759143044550311974) (lf 872488965)) (node (lf 1026919682631049348) (lf 1053941275965521972) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99740291179273090748661770) (lf 1103500665089097736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856913489) (lf 8560009903114404757516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046286980976582794) (lf 131948912312331) (lf 8560226107782356140102) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 1116994970222854202) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 1103475378334548006) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178765) (lf 7305649324896429572116) (lf 3178765) (lf 3178765))) (node (node (lf 10537312403) (lf 8855401011470265925660) (lf 10537312403) (lf 10537312403)) (node (lf 1396180759362289686) (lf 125351037239360) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 66526426865737) (lf 8559955857719852957704) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440961) (lf 7674638250666331865110) (lf 3440961) (lf 3440961))) (node (node (lf 1279039888305635340) (lf 8855392013067104190508) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55531042054213) (lf 8412679184486756958292) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099005867797004452) (lf 8560081958509419560968) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3424627) (lf 7674584212968361459744) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221601413) (lf 125353654517824) (lf 7969903258232626429990) (lf 13221601413)) (node (lf 7046750245) (lf 981884780365217846) (lf 7046750245) (lf 7046750245)) (node (lf 44535388921869) (lf 1103509461450686476) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 7969759128750899150860) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 8633850931400998748188) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 1035930175722487866) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 1103492971191943216) (lf 14430134467) (lf 14430134467)) (node (lf 3211543) (lf 7969786154746709934100) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 9150638988642703196188) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 112156629106760) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 6125012661583527231496) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440973) (lf 6051252716781923729434) (lf 3440973) (lf 3440973))) (node (node (lf 8117414157133615939732) (lf 9150611975841031946284) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026937276964839556) (lf 9150666041026793046100) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 127558852821158) (lf 909801898902110216) (lf 127558852821158) (lf 127558852821158)) (node (lf 85771235688476) (lf 7674728328156437577760) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 9740205138888510980100) (lf 126452897726536) (lf 8560199070791429079082) (lf 9740205138888510980100)) (node (lf 90068884532267570048622602) (lf 918834385984782390) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 1103472078725873686) (lf 121509793800333) (lf 121509793800333)) (node (lf 2039929) (lf 7969903243938975268876) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 8412535038512355262492) (lf 5436088337) (lf 5436088337)) (node (lf 131953275027600) (lf 131948912115776) (lf 131953275027600) (lf 131953275027600)) (node (lf 121510330785941) (lf 1103509465611436106) (lf 121510330785941) (lf 121510330785941)) (node (lf 3227943) (lf 936830093736149012) (lf 3227943) (lf 3227943))) (node (node (lf 1237129) (lf 8855256905078282829868) (lf 1237129) (lf 1237129)) (node (lf 12685058221) (lf 125351037239368) (lf 12685058221) (lf 12685058221)) (node (lf 14631485646) (lf 7674566185375712411656) (lf 14631485646) (lf 14631485646)) (node (lf 3424599) (lf 7453232287984164061210) (lf 3424599) (lf 3424599))) (node (node (lf 2885984291) (lf 981883680853590068) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 1053962166686449754) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047258185) (lf 7674512144379207122956) (lf 7047258185) (lf 7047258185)) (node (lf 98965375156276) (lf 7674593222366639472676) (lf 98965375156276) (lf 98965375156276)))))) (node (node (node (node (node (lf 155653) (lf 981883680853491723) (lf 7674611236765148987428) (lf 155653)) (node (lf 11476967587) (lf 1080962874132135988) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 9150666044325327929434) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835916005) (lf 6124994649384040972300) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 221195) (lf 136348770959432) (lf 7674728336952530599984) (lf 221195)) (node (lf 102815948431523) (lf 8412670160794827784246) (lf 102815948431523) (lf 102815948431523)) (node (lf 990906280989720716) (lf 1103496267982045206) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007261) (lf 6272568606372032331796) (lf 2007261) (lf 2007261))) (node (node (lf 14026940557) (lf 7822257242551085383708) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 112156629106752) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 134705744560232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3522857) (lf 7453178242589612261398) (lf 3522857) (lf 3522857))) (node (node (lf 1777813) (lf 954857684640202796) (lf 1777813) (lf 1777813)) (node (lf 1532079) (lf 1035953265466703944) (lf 1532079) (lf 1532079)) (node (lf 1859683) (lf 6493992579054663139336) (lf 1859683) (lf 1859683)) (node (lf 3440987) (lf 6494019610548032061466) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204359) (lf 100064887046198) (lf 8560181053094384680996) (lf 1204359)) (node (lf 125905692565667) (lf 8486457135990288580660) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 1103464381204840456) (lf 48933703852041) (lf 48933703852041)) (node (lf 15772237994) (lf 7969687071156861091852) (lf 15772237994) (lf 15772237994))) (node (node (lf 112709673787525) (lf 1117010364661170262) (lf 891820485741428804) (lf 112709673787525)) (node (lf 1351106279510458404) (lf 8855464076158700388406) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53331750412365) (lf 1103509462792863776) (lf 53331750412365) (lf 53331750412365)) (node (lf 3318163) (lf 693635713857699860) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 1035913683047874588) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 1026938369496236096) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430036119) (lf 5534689829625983565832) (lf 14430036119) (lf 14430036119)) (node (lf 3522869) (lf 7969741119849947774998) (lf 3522869) (lf 3522869))) (node (node (lf 837755303000948874) (lf 7896125292435443646508) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14161600707) (lf 1035940071327137868) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 6494019600652427411464) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391851) (lf 7674755346455666966554) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483134469) (lf 116553870213131) (lf 8560081975002093977638) (lf 2483134469)) (node (lf 6912663591) (lf 8855473082258443518004) (lf 6912663591) (lf 6912663591)) (node (lf 129206375243971) (lf 1103466580496564236) (lf 129206375243971) (lf 129206375243971)) (node (lf 16174940336) (lf 7969732107153134878732) (lf 16174940336) (lf 16174940336))) (node (node (lf 647185) (lf 1035953267949748324) (lf 8560262138778398425162) (lf 647185)) (node (lf 846773498580123788) (lf 1035930175722291258) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 131955422757008) (lf 1103496269055787046) (lf 131955422757008) (lf 131955422757008)) (node (lf 3326221) (lf 7453232284685629177876) (lf 3326221) (lf 3326221))) (node (node (lf 10537312389) (lf 1026906483659112476) (lf 10537312389) (lf 10537312389)) (node (lf 1499287) (lf 1035953265466703936) (lf 1499287) (lf 1499287)) (node (lf 16711885015) (lf 6124994647185017716744) (lf 16711885015) (lf 16711885015)) (node (lf 3227975) (lf 7674728322658879438870) (lf 3227975) (lf 3227975))) (node (node (lf 86322065875085) (lf 9150548925446248644652) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 9150566961834990714964) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 7969876220142187741192) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408249) (lf 7674593220167616217120) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 128652189450304) (lf 8560262118987189125158) (lf 73735)) (node (lf 7046832165) (lf 1080963973643763766) (lf 7046832165) (lf 7046832165)) (node (lf 1495237412451287052) (lf 1103472078591655956) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 134155586912434) (lf 7674638245168773726220) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1695919) (lf 7822230220953321111580) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 9150620990736868098106) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1103490773510832196) (lf 1744981) (lf 1744981)) (node (lf 3162395) (lf 7674728321559367811092) (lf 3162395) (lf 3162395))) (node (node (lf 10256777031044682629126) (lf 7527082324569524437036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685107379) (lf 116554675683400) (lf 12685107379) (lf 12685107379)) (node (lf 990912328639266970) (lf 7453178234893030866952) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244369) (lf 7453205266386399789082) (lf 3244369) (lf 3244369))) (node (node (lf 2214846487) (lf 819754094670823476) (lf 2214846487) (lf 2214846487)) (node (lf 56630151028807) (lf 1035945568885276758) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243941) (lf 972852293685411848) (lf 62129454243941) (lf 62129454243941)) (node (lf 94562295316491) (lf 8560181050895361425440) (lf 94562295316491) (lf 94562295316491))))) (node (node (node (node (lf 155659) (lf 1035926879402246196) (lf 7453277329477995986980) (lf 155659)) (node (lf 12013854883) (lf 963869282075738164) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 1117018059967332448) (lf 57729796874311) (lf 57729796874311)) (node (lf 131957033582820) (lf 7305586270103599759372) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1269899) (lf 963886877550231636) (lf 7969885249331675054128) (lf 1269899)) (node (lf 129205167022243) (lf 8043744286519220420662) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 1103472078994309146) (lf 7449747535) (lf 7449747535)) (node (lf 991345) (lf 7674521155976508391444) (lf 991345) (lf 991345))) (node (node (lf 11879587985) (lf 963856087936139292) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 1080976068271767616) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 5903588682303826657288) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260715) (lf 7453205264187376533526) (lf 3260715) (lf 3260715))) (node (node (lf 1777801) (lf 1035922479140831276) (lf 1777801) (lf 1777801)) (node (lf 175926222913568) (lf 1117021358502264904) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504023779) (lf 7674584199774221926408) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 7674611231267590848538) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 102263641604154) (lf 909817292064899108) (lf 1335435)) (node (lf 125905692565637) (lf 9150548929844295155764) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485861384) (lf 1103473177297993736) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 61030076833871) (lf 6125039685380314759180) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 95118293049477) (lf 1117012563684425818) (lf 8560226106682844512324) (lf 95118293049477)) (node (lf 97318390292645) (lf 9150666024534118629430) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 1103489671851704356) (lf 62128917192781) (lf 62128917192781)) (node (lf 3547567) (lf 7305631310497920057364) (lf 3547567) (lf 3547567))) (node (node (lf 14161240211) (lf 8855355975473992138780) (lf 14161240211) (lf 14161240211)) (node (lf 12685058197) (lf 1117010363385823296) (lf 12685058197) (lf 12685058197)) (node (lf 48934106603593) (lf 6124985639985762959368) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522871) (lf 7231889371298733047830) (lf 3522871) (lf 3522871))) (node (node (lf 981886983751221386) (lf 8633995055385167888428) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8338874188302428700867) (lf 8486529206778466173004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603336999258325028) (lf 7969759126551875895304) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211631) (lf 7969930273233320935450) (lf 3211631) (lf 3211631)))) (node (node (node (lf 4630814725) (lf 117657073008704) (lf 7969876236634862157862) (lf 4630814725)) (node (lf 819750800901554310) (lf 837769592691966006) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 1103475376589717516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 7674593209172499939340) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 1117021359777448042) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 954865382027067450) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 1103489672254357546) (lf 5704933443) (lf 5704933443)) (node (lf 3260687) (lf 6494019607249497178132) (lf 3260687) (lf 3260687))) (node (node (lf 14295408773) (lf 8486529180390187106332) (lf 14295408773) (lf 14295408773)) (node (lf 12282290327) (lf 1053968763756265536) (lf 12282290327) (lf 12282290327)) (node (lf 190221619183690) (lf 7305586267904576503816) (lf 190221619183690) (lf 190221619183690)) (node (lf 3408201) (lf 7969885235038023893014) (lf 3408201) (lf 3408201))) (node (node (lf 121506572230797) (lf 9150566939844758159404) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840311429) (lf 1080980466318442580) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798886) (lf 7674737322161552801800) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3187075) (lf 7305703374689027883040) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122439) (lf 136348770959424) (lf 7969786166841337839658) (lf 1122439)) (node (lf 1333122666856742920) (lf 963870381587365942) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 114912724082829) (lf 1103489670777962516) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007221) (lf 7453367388276404027404) (lf 2007221) (lf 2007221))) (node (node (lf 2214731789) (lf 8486313007608072929308) (lf 2214731789) (lf 2214731789)) (node (lf 7583703085) (lf 116553870278720) (lf 7583703085) (lf 7583703085)) (node (lf 48933972254741) (lf 1103509465208782916) (lf 48933972254741) (lf 48933972254741)) (node (lf 3375389) (lf 7969885233938512265236) (lf 3375389) (lf 3375389))) (node (node (lf 14429642899) (lf 9150395803058917769260) (lf 14429642899) (lf 14429642899)) (node (lf 12550824107) (lf 1117009263874179144) (lf 12550824107) (lf 12550824107)) (node (lf 14832804045) (lf 693629116787933192) (lf 14832804045) (lf 14832804045)) (node (lf 3391829) (lf 6493992588950267789338) (lf 3391829) (lf 3391829))) (node (node (lf 10625612834976808796176) (lf 837768491569725492) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98530627489893313900199942) (lf 8855464093750886432854) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 6051198665889813790732) (lf 62129454243913) (lf 62129454243913)) (node (lf 918828891312324652) (lf 909815093041643552) (lf 918828891312324652) (lf 918828891312324652))))) (node (node (node (node (lf 548899) (lf 100064618414134) (lf 792723701753053220) (lf 548899)) (node (lf 8338730055520019054755) (lf 1035926877187407924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 1117021358502264928) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 6051225687487578062860) (lf 1925227) (lf 1925227))) (node (node (lf 42334217707533) (lf 116557561462868) (lf 8560199074089963962416) (lf 42334217707533)) (node (lf 8633913990596238000266) (lf 9150548930943806783542) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448523) (lf 1103472079396962336) (lf 14027448523) (lf 14027448523)) (node (lf 925761) (lf 6272586620770541846548) (lf 925761) (lf 925761))) (node (node (lf 1204243) (lf 1035913683047809052) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 116554675683392) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788998) (lf 6493884492663606050824) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3457325) (lf 7453223278585886048278) (lf 3457325) (lf 3457325))) (node (node (lf 50031738740763) (lf 954857684640268332) (lf 50031738740763) (lf 50031738740763)) (node (lf 6644342851) (lf 8855392030659290234956) (lf 6644342851) (lf 6644342851)) (node (lf 15772475619) (lf 6494001586253917896712) (lf 15772475619) (lf 15772475619)) (node (lf 3424613) (lf 7674638252865355120666) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597603) (lf 102263910301754) (lf 972867686848200740) (lf 1597603)) (node (lf 1026915284114751620) (lf 9150566944242804670516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829040083011) (lf 1103490769484300296) (lf 58829040083011) (lf 58829040083011)) (node (lf 13503521126143398363182) (lf 7453205258689818394636) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 6346382602072256233604) (lf 126450683084811) (lf 7674755370644922777670) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 981886979388473402) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298454544) (lf 1103500666968145956) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3227913) (lf 8560009907512451268628) (lf 3227913) (lf 3227913))) (node (node (lf 10182836931262867980292) (lf 9150539909450900865052) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424633159703) (lf 1053962166686400576) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882121) (lf 7305577260705321746440) (lf 66526426882121) (lf 66526426882121)) (node (lf 3506491) (lf 765694407407386646) (lf 3506491) (lf 3506491))) (node (node (lf 15944730714125) (lf 954857685445673004) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128323) (lf 9150639015030982262860) (lf 46734412128323) (lf 46734412128323)) (node (lf 125909316706469) (lf 7453277314084833198088) (lf 125909316706469) (lf 125909316706469)) (node (lf 3482023) (lf 6493992592248802672672) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 6442975243) (lf 7969885243834116915238) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 918834384642506806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 1103492968776024076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 679987) (lf 6494019602851450667020) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 774704904257503260) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 981886979791339578) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 134701583810602) (lf 14295916739) (lf 14295916739)) (node (lf 3195157) (lf 765693307895758868) (lf 3195157) (lf 3195157))) (node (node (lf 117110136348821) (lf 8855473069064303984668) (lf 117110136348821) (lf 117110136348821)) (node (lf 2039989) (lf 1117021358502264896) (lf 2039989) (lf 2039989)) (node (lf 14832853203) (lf 675614718278418440) (lf 14832853203) (lf 14832853203)) (node (lf 3244363) (lf 7969930271034297679894) (lf 3244363) (lf 3244363))) (node (node (lf 121506572181645) (lf 1080958476085887020) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026932878448541828) (lf 8855473099850629562452) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608413863) (lf 7674755336560062316552) (lf 128108608413863) (lf 128108608413863)) (node (lf 810733698323546123) (lf 8560081971703559094304) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 1122313) (lf 9060483144) (lf 7969885246033140170794) (lf 1122313)) (node (lf 58827831877675) (lf 1035927976699035702) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301381) (lf 1103500665894404116) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798679) (lf 7674737324360576057356) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473609) (lf 819740898920677404) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 125351037042752) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531272257522401300) (lf 1103509465343000646) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211553) (lf 909808495971876884) (lf 3211553) (lf 3211553))) (node (node (lf 1237141) (lf 8043600165833586163756) (lf 1237141) (lf 1237141)) (node (lf 12685107381) (lf 119853210615880) (lf 12685107381) (lf 12685107381)) (node (lf 1794263) (lf 7231844327605877866504) (lf 1794263) (lf 1794263)) (node (lf 3539285) (lf 6272640667264605274138) (lf 3539285) (lf 3539285))) (node (node (lf 10805805200) (lf 918833285130879028) (lf 10805805200) (lf 10805805200)) (node (lf 127008023044291) (lf 9150666042126304673878) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584161893) (lf 7231790286609372577804) (lf 7584161893) (lf 7584161893)) (node (lf 1116987274916986924) (lf 7231871364596804927524) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1204357) (lf 981884780365135883) (lf 7969876235535350530084) (lf 1204357)) (node (lf 6778363941) (lf 8486421107193269551156) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745221) (lf 9150666049822886068324) (lf 57730333745221) (lf 57730333745221)) (node (lf 1630361895557480490) (lf 7231817308207136849932) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000833945388945089052676) (lf 117656804655190) (lf 972874283917967408) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 1035927976699232310) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 1103490771094913056) (lf 1695947) (lf 1695947)) (node (lf 3227907) (lf 7453178241490100633620) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 963856087936204828) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856932) (lf 1080980466318344256) (lf 169328347856932) (lf 169328347856932)) (node (lf 14564384919) (lf 7674476113383164837896) (lf 14564384919) (lf 14564384919)) (node (lf 3391797) (lf 6494001593950499291158) (lf 3391797) (lf 3391797))) (node (node (lf 102814874558611) (lf 1035922479140896812) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 9150548943038434689100) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 7674593206973476683784) (lf 15772442787) (lf 15772442787)) (node (lf 3359079) (lf 7453367395972985421850) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409359877) (lf 9328721984) (lf 7305703377987562766374) (lf 1409359877)) (node (lf 1368103) (lf 1080962874132398132) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 1103509461182251016) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856716849) (lf 6125057699778824273932) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046286980775231620) (lf 136348502524000) (lf 8560262136579375169606) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 954865381221662778) (lf 103915728511117) (lf 103915728511117)) (node (lf 131955422773452) (lf 1103478676869480486) (lf 131955422773452) (lf 131955422773452)) (node (lf 3195149) (lf 7674584206371291693076) (lf 3195149) (lf 3195149))) (node (node (lf 12147925139) (lf 9150548916650155622428) (lf 12147925139) (lf 12147925139)) (node (lf 11437512780695877238806) (lf 126450683084864) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 666607519023661064) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 7969786155846221561878) (lf 3547567) (lf 3547567))) (node (node (lf 1279038238836817932) (lf 9150539918246993887276) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 8855401042256591503444) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003056068993060733092) (lf 792708308590264328) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506547) (lf 7969732118148251156512) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074183301) (lf 126452897726528) (lf 8560199068592405823526) (lf 11074183301)) (node (lf 3288653833) (lf 100062001102902) (lf 3288653833) (lf 3288653833)) (node (lf 42336231399437) (lf 134699570544652) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 765688909849247756) (lf 2007219) (lf 2007219))) (node (node (lf 1433739) (lf 8855211860285916020764) (lf 1433739) (lf 1433739)) (node (lf 1450159) (lf 1053944574500405306) (lf 1450159) (lf 1450159)) (node (lf 14430134419) (lf 1103496269726875696) (lf 14430134419) (lf 14430134419)) (node (lf 3227927) (lf 8560081965106489327636) (lf 3227927) (lf 3227927))) (node (node (lf 30238650327059) (lf 9150666010240467468316) (lf 30238650327059) (lf 30238650327059)) (node (lf 172627285393450) (lf 1035940071326974024) (lf 172627285393450) (lf 172627285393450)) (node (lf 14698569931) (lf 6272586614173472079880) (lf 14698569931) (lf 14698569931)) (node (lf 3457357) (lf 6125039693076896153626) (lf 3457357) (lf 3457357))) (node (node (lf 8117414157133615939724) (lf 9150638997438796218412) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 981902372954128470) (lf 1630279) (lf 1630279)) (node (lf 1044962122311188646) (lf 7969930263337716285448) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 85768349646859) (lf 7969876233336327274528) (lf 85768349646859) (lf 85768349646859)))) (node (node (node (lf 9731907717) (lf 126453166161992) (lf 7969930282029413957674) (lf 9731907717)) (node (lf 90068884532267569981440010) (lf 8412634131997808754742) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990906280989769924) (lf 1103473178237517846) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8121032793) (lf 8560199054298754662412) (lf 8121032793) (lf 8121032793))) (node (node (lf 5436219409) (lf 8486322014807327686684) (lf 5436219409) (lf 5436219409)) (node (lf 131953275011216) (lf 136347495497792) (lf 131953275011216) (lf 131953275011216)) (node (lf 117112149942421) (lf 1103500669920936016) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260711) (lf 972858890755178516) (lf 3260711) (lf 3260711))) (node (node (lf 14563860617) (lf 837764092986343468) (lf 14563860617) (lf 14563860617)) (node (lf 12685058205) (lf 126450683084872) (lf 12685058205) (lf 12685058205)) (node (lf 6510288977) (lf 7969714090555602108424) (lf 6510288977) (lf 6510288977)) (node (lf 3490135) (lf 7674593216869081333786) (lf 3490135) (lf 3490135))) (node (node (lf 2886000675) (lf 98962489475124) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575395639430) (lf 1080983764853325914) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121098345) (lf 7969660049559096819724) (lf 8121098345) (lf 8121098345)) (node (lf 98965106786356) (lf 7969741127546529169444) (lf 98965106786356) (lf 98965106786356)))))) (node (node (node (node (node (lf 286725) (lf 981883684142137396) (lf 7969759141945038684196) (lf 286725)) (node (lf 12013838499) (lf 1116991671687970868) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 1035953265466703968) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803303) (lf 6272568601973985820684) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 352267) (lf 112159514951756) (lf 7969876242132420296752) (lf 352267)) (node (lf 129204227498147) (lf 8486457137089800208438) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 1103500666028621846) (lf 1695823) (lf 1695823)) (node (lf 2007229) (lf 6493929535256949604372) (lf 2007229) (lf 2007229))) (node (node (lf 10805715081) (lf 837755299040804892) (lf 10805715081) (lf 10805715081)) (node (lf 12282405043) (lf 1026932871938015296) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 5460866824533992112136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162411) (lf 7674539171474529533974) (lf 3162411) (lf 3162411))) (node (node (lf 1319049) (lf 981879282807078956) (lf 1319049) (lf 1319049)) (node (lf 1499311) (lf 1080989262411497544) (lf 1499311) (lf 1499311)) (node (lf 6913040483) (lf 7231862342004387381256) (lf 6913040483) (lf 6913040483)) (node (lf 3473755) (lf 7231889373497756303386) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335431) (lf 1026920779659116598) (lf 7674755351953225105444) (lf 1335431)) (node (lf 125906229436579) (lf 9150539922645040398388) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874249) (lf 1103466580228128776) (lf 57729796874249) (lf 57729796874249)) (node (lf 129207784521898) (lf 8559982881516640485388) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 95118293082253) (lf 119853210615819) (lf 7969903274725300846660) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 9150611981338590085174) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53331750412361) (lf 1103473179177041956) (lf 53331750412361) (lf 53331750412361)) (node (lf 3350935) (lf 6051252713483388846100) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 1116978477548503068) (lf 12013723795) (lf 12013723795)) (node (lf 12148170917) (lf 1035945568885194816) (lf 12148170917) (lf 12148170917)) (node (lf 972895731106496662) (lf 5682263782215928414216) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3359031) (lf 8560036930209727168534) (lf 3359031) (lf 3359031))) (node (node (lf 981870491076804746) (lf 918828888426643500) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235342531) (lf 1053954470105055308) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727339076) (lf 7305676339897124077576) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3441003) (lf 7969903251635556663322) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630618117) (lf 116557561364544) (lf 7305793449980110340134) (lf 4630618117)) (node (lf 56628540203047) (lf 9150639001836842729524) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314784459) (lf 1103469879031496716) (lf 129207314784459) (lf 129207314784459)) (node (lf 132506722107568) (lf 6272640659568023879692) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 253963) (lf 1117018061242564708) (lf 8560262142076933308496) (lf 253963)) (node (lf 846771849111306380) (lf 918836585008037946) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 1103500667102363686) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 7674593213570546450452) (lf 3162383) (lf 3162383))) (node (node (lf 12147990677) (lf 1035913683048071196) (lf 12147990677) (lf 12147990677)) (node (lf 12282290327) (lf 1053967664244621376) (lf 12282290327) (lf 12282290327)) (node (lf 16711885013) (lf 6272568599774962565128) (lf 16711885013) (lf 16711885013)) (node (lf 3260743) (lf 7969876227838769135638) (lf 3260743) (lf 3260743))) (node (node (lf 103914386186389) (lf 981879283209945132) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377182403) (lf 1026937269984690260) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 8560172030501967134728) (lf 61029942616103) (lf 61029942616103)) (node (lf 3449251) (lf 7969741125347505913888) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 131948912050187) (lf 972868786359828518) (lf 188423)) (node (lf 7046733833) (lf 1116992771199598646) (lf 7046733833) (lf 7046733833)) (node (lf 1495239061920055308) (lf 1103473178103300116) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2040053) (lf 7969786150348663422988) (lf 2040053) (lf 2040053))) (node (node (lf 927837190414745734) (lf 7896017197248293535772) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 35737416622125) (lf 9150639005135377612858) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972369477) (lf 1103492972534120516) (lf 48933972369477) (lf 48933972369477)) (node (lf 3195163) (lf 7969876226739257507860) (lf 3195163) (lf 3195163))) (node (node (lf 10256777044238822162438) (lf 8043591158634331406380) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685107371) (lf 1026937269984591944) (lf 12685107371) (lf 12685107371)) (node (lf 14832853205) (lf 7674539163777948139528) (lf 14832853205) (lf 14832853205)) (node (lf 3293521) (lf 7674566195271317061658) (lf 3293521) (lf 3293521))) (node (node (lf 2080595991) (lf 8412535051706494795828) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 1053959967663194198) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 5534689831825006821388) (lf 66527500755045) (lf 66527500755045)) (node (lf 94567328645164) (lf 7674755349754201849888) (lf 94567328645164) (lf 94567328645164))))) (node (node (node (node (lf 548875) (lf 1116991672963498036) (lf 7674638258362913259556) (lf 548875)) (node (lf 15235080355) (lf 981883680853655604) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 1080990361923141728) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093924) (lf 7453160222693544607756) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1400971) (lf 963886874261880843) (lf 8560181059691454447664) (lf 1400971)) (node (lf 6862972516324592599178) (lf 963870382258569270) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 1103473178505953306) (lf 5302214727) (lf 5302214727)) (node (lf 991329) (lf 7969669061156398088212) (lf 991329) (lf 991329))) (node (node (lf 14027071633) (lf 981870486714056732) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 1117004865827602496) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 6051162634893771505672) (lf 1761367) (lf 1761367)) (node (lf 3309867) (lf 6125057705276382412822) (lf 3309867) (lf 3309867))) (node (node (lf 972865490509791368) (lf 1053936877918748716) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1597507) (lf 1117024657037197384) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 7969732104954111623176) (lf 15772459235) (lf 15772459235)) (node (lf 3514795) (lf 7969759136447480545306) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 102258876825611) (lf 7969930278730879074340) (lf 1597579)) (node (lf 125906229436549) (lf 981883681256456244) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 1103475376321282056) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 6272613637970259607564) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112710479093893) (lf 125353386082400) (lf 936856482015215684) (lf 112710479093893)) (node (lf 103915728511147) (lf 102259413745722) (lf 103915728511147) (lf 103915728511147)) (node (lf 62128917192777) (lf 1103490771363348516) (lf 62128917192777) (lf 62128917192777)) (node (lf 3383707) (lf 7453205263087864905748) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 9150503880653881835548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148056213) (lf 119853210615872) (lf 12148056213) (lf 12148056213)) (node (lf 66526426882133) (lf 6272559592575707807752) (lf 66526426882133) (lf 66526426882133)) (node (lf 3359035) (lf 7453250300183650320406) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 8855355984270085161004) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 8855464088253328293964) (lf 1613893) (lf 1613893)) (node (lf 1603338648727093284) (lf 765686710825992200) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3285391) (lf 936833392271032346) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 119852807749643) (lf 8560172046994641551398) (lf 9463472261)) (node (lf 1035923583015338118) (lf 8855274924974350483510) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 1103478675124649996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974899) (lf 7969741114352389636108) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 6641602571436743295004) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 9150539925943575281722) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1103492970789290026) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 7453250299084138692628) (lf 3293455) (lf 3293455))) (node (node (lf 14295670933) (lf 8855464061865049227292) (lf 14295670933) (lf 14295670933)) (node (lf 1499317) (lf 1080990361923141696) (lf 1499317) (lf 1499317)) (node (lf 190221619183642) (lf 7453160220494521352200) (lf 190221619183642) (lf 190221619183642)) (node (lf 3490121) (lf 7674755344256643710998) (lf 3490121) (lf 3490121))) (node (node (lf 103914654638221) (lf 1026915279752134700) (lf 103914654638221) (lf 103914654638221)) (node (lf 125908377182341) (lf 1117009263874277460) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214755541699262988326) (lf 7969885227341442498568) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3219847) (lf 7453277327278972731424) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 112155286896647) (lf 7453367404769078444074) (lf 1237127)) (node (lf 1333122667527831560) (lf 981884780365283382) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 121509793849541) (lf 1103490770289606676) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147495) (lf 7674728317161321299980) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 8855247889082935050268) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 117653516124224) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531272257522516036) (lf 134703328641092) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3440925) (lf 8560181044298291658772) (lf 3440925) (lf 3440925))) (node (node (lf 14429905047) (lf 819749694476828716) (lf 14429905047) (lf 14429905047)) (node (lf 12550824091) (lf 117654187327560) (lf 12550824091) (lf 12550824091)) (node (lf 14832803997) (lf 6051252706886319079432) (lf 14832803997) (lf 14832803997)) (node (lf 3424597) (lf 7231862351899992031258) (lf 3424597) (lf 3424597))) (node (node (lf 10625756950164884652048) (lf 837768493180338228) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217785703672605851654) (lf 9150611998930776129622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161895) (lf 6124985642184786214924) (lf 7584161895) (lf 7584161895)) (node (lf 94564442800139) (lf 7969930276531855818784) (lf 94564442800139) (lf 94564442800139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954863185621057590) (lf 7305793448880598712356) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1116991671688036404) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 1117024657037197408) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 6125012663782550487052) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42334217674757) (lf 1026937272333533268) (lf 909823889134665776) (lf 42334217674757)) (node (lf 8633913991695749628042) (lf 981884780768084022) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448519) (lf 1103473178908606496) (lf 14027448519) (lf 14027448519)) (node (lf 794689) (lf 6493947549655459119124) (lf 794689) (lf 794689))) (node (node (lf 1543675923) (lf 1053928081825726492) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 1026937269984591936) (lf 12550824083) (lf 12550824083)) (node (lf 14564384979) (lf 7231754255613330292744) (lf 14564384979) (lf 14564384979)) (node (lf 3506477) (lf 7674584207470803320854) (lf 3506477) (lf 3506477))) (node (node (lf 85231410240267290920763402) (lf 963864884029227052) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 9150539935839179931724) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 7231871349203642138632) (lf 15504007363) (lf 15504007363)) (node (lf 3457381) (lf 7969786158045244817434) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7158066364012550996100) (lf 1053944576715079738) (lf 7453250308979743342630) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 1026919677798645812) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829979623499) (lf 1103492968507588616) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503516619794991923246) (lf 7674566187574735667212) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7526974222789667537028) (lf 128652189450336) (lf 7969903275824812474438) (lf 7526974222789667537028)) (node (lf 103915460059277) (lf 102261024358458) (lf 103915460059277) (lf 103915460059277)) (node (lf 101553901350691461164236816) (lf 1103509463061299236) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3260681) (lf 6125057704176870785044) (lf 3260681) (lf 3260681))) (node (node (lf 10182981046450943836164) (lf 8043744272225569259548) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1396146124410372118) (lf 1080983764853276736) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 53332287332425) (lf 7453151213295266594824) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522875) (lf 7231916392896497319958) (lf 3522875) (lf 3522875))) (node (node (lf 18143888187405) (lf 8412670155297269645356) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412161093) (lf 9150666036628746534988) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474179749) (lf 7674638242969750470664) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359091) (lf 7305649331493499338784) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10000375941) (lf 9328918592) (lf 8560181054193896308774) (lf 10000375941)) (node (lf 3288653861) (lf 954863182198341686) (lf 3288653861) (lf 3288653861)) (node (lf 1679437) (lf 1103496267310956556) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 7453250294686092181516) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187975) (lf 8412490002516081475612) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 9150566947541339553850) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1103489672657010736) (lf 14295916691) (lf 14295916691)) (node (lf 3227925) (lf 7453277320681902964756) (lf 3227925) (lf 3227925))) (node (node (lf 117110136283269) (lf 9150620974244193681436) (lf 117110136283269) (lf 117110136283269)) (node (lf 16644489396) (lf 1117024657037197376) (lf 16644489396) (lf 16644489396)) (node (lf 14832853195) (lf 5903651732698609958920) (lf 14832853195) (lf 14832853195)) (node (lf 3293515) (lf 936831193247776790) (lf 3293515) (lf 3293515))) (node (node (lf 6936696433977169445004) (lf 1116987273641721900) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026937276495052932) (lf 9150621005030519259220) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 127008828350631) (lf 7969903241739952013320) (lf 127008828350631) (lf 127008828350631)) (node (lf 85766202163211) (lf 7305793446681575456800) (lf 85766202163211) (lf 85766202163211)))) (node (node (node (lf 4899020805) (lf 9328918600) (lf 7674755355251759988778) (lf 4899020805)) (node (lf 90067113590792198824411146) (lf 1116992771199664182) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 1103509461987557396) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 7969885229540465754124) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957257) (lf 7896026204447548293148) (lf 5435957257) (lf 5435957257)) (node (lf 97318457409680) (lf 126450682888256) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307530437) (lf 134703462858822) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244321) (lf 7969930269934786052116) (lf 3244321) (lf 3244321))) (node (node (lf 14563860629) (lf 819749696624312364) (lf 14563860629) (lf 14563860629)) (node (lf 12685107373) (lf 1035947767908483144) (lf 12685107373) (lf 12685107373)) (node (lf 1794255) (lf 7305631303900850290696) (lf 1794255) (lf 1794255)) (node (lf 3359063) (lf 6494001596149522546714) (lf 3359063) (lf 3359063))) (node (node (lf 1335331) (lf 954862082686713908) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 1026940568519573594) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738633) (lf 7305577262904345001996) (lf 66527500738633) (lf 66527500738633)) (node (lf 819754097288069172) (lf 7305658340891777351716) (lf 819754097288069172) (lf 819754097288069172))))) (node (node (node (node (lf 1335429) (lf 981884783653765174) (lf 8560172045895129923620) (lf 1335429)) (node (lf 6778429477) (lf 9150503893848021368884) (lf 6778429477) (lf 6778429477)) (node (lf 48933166948361) (lf 9150666050922397696102) (lf 48933166948361) (lf 48933166948361)) (node (lf 129207851638955) (lf 7305604284502109274124) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000834017446539126980612) (lf 117654187327499) (lf 7674737355146901635140) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 1053942375477149750) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695943) (lf 1103492970118201376) (lf 1695943) (lf 1695943)) (node (lf 3260675) (lf 7674539170375017906196) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 981870486714122268) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856916) (lf 1117009263874179136) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430134471) (lf 7969624018563054534664) (lf 14430134471) (lf 14430134471)) (node (lf 3424565) (lf 7305658333195195957270) (lf 3424565) (lf 3424565))) (node (node (lf 120407060603027) (lf 1080958476085690412) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 981896875395989580) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 7969741112153366380552) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408231) (lf 7453376403172240179226) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483101701) (lf 112155286831115) (lf 7453277330577507614758) (lf 2483101701)) (node (lf 3691307043) (lf 1116991671688233012) (lf 3691307043) (lf 3691307043)) (node (lf 120410416455883) (lf 134699302109192) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789224625) (lf 6493992581253686394892) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 139275) (lf 136347495694347) (lf 972886378545872966) (lf 139275)) (node (lf 103915460010125) (lf 963872580610621498) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912791199888) (lf 1103489671985922086) (lf 114912791199888) (lf 114912791199888)) (node (lf 3244301) (lf 7969732111551181389844) (lf 3244301) (lf 3244301))) (node (node (lf 14295408787) (lf 981870487116922908) (lf 14295408787) (lf 14295408787)) (node (lf 1396180759362191382) (lf 128649974775872) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 12691792317210438565960) (lf 5682272789415183171592) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227973) (lf 792716005171658774) (lf 3227973) (lf 3227973))) (node (node (lf 88521223397517) (lf 8043744281021662281772) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412128261) (lf 9150548947436481200212) (lf 46734412128261) (lf 46734412128261)) (node (lf 1099004218327990436) (lf 7305793433487435923464) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539315) (lf 6494001599448057430048) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13221666949) (lf 126450682822667) (lf 909818391576526886) (lf 13221666949)) (node (lf 7046832167) (lf 1026920777310011446) (lf 7046832167) (lf 7046832167)) (node (lf 44535388872717) (lf 1103464382010146836) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 7231916387398939181068) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 9150359765465805717532) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 1080966172667281466) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1103500667773452336) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 792714905660030996) (lf 3277079) (lf 3277079))) (node (node (lf 47830836371475) (lf 6715425585324827770924) (lf 47830836371475) (lf 47830836371475)) (node (lf 172627285393434) (lf 1080976068271767624) (lf 172627285393434) (lf 172627285393434)) (node (lf 14698569883) (lf 6493947543058389352456) (lf 14698569883) (lf 14698569883)) (node (lf 3490125) (lf 6272613645666841002010) (lf 3490125) (lf 3490125))) (node (node (lf 8117414155484147122316) (lf 819754093060210740) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 43435608825923) (lf 8855419057754612645974) (lf 43435608825923) (lf 43435608825923)) (node (lf 127558852591782) (lf 8560226073697495678984) (lf 127558852591782) (lf 127558852591782)) (node (lf 1035913685531148316) (lf 8560172043696106668064) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 79174032212100) (lf 128652189450312) (lf 1044928579421143082) (lf 79174032212100)) (node (lf 96218878664867) (lf 8855355989767643299894) (lf 96218878664867) (lf 96218878664867)) (node (lf 936861435992506508) (lf 1103478675795738646) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1693419988264484952) (lf 909804097925365772) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 9731940489) (lf 8855256896282189807644) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 954875276826345536) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 1103509466014089296) (lf 121510599237829) (lf 121510599237829)) (node (lf 3309863) (lf 6125012669280108625942) (lf 3309863) (lf 3309863))) (node (node (lf 1777815) (lf 837764095133827116) (lf 1777815) (lf 1777815)) (node (lf 12684992669) (lf 128649974775880) (lf 12684992669) (lf 12684992669)) (node (lf 53332287299617) (lf 8560009900915381501960) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178841) (lf 7969741122048971030554) (lf 3178841) (lf 3178841))) (node (node (lf 3422871587) (lf 1026919677798383668) (lf 3422871587) (lf 3422871587)) (node (lf 1035945575865442438) (lf 1117012562409160794) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7584161865) (lf 8559955859918876213260) (lf 7584161865) (lf 7584161865)) (node (lf 954862086109429812) (lf 8560036937906308562980) (lf 954862086109429812) (lf 954862086109429812)))))))
set_option maxRecDepth 524288 in
private def p36463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16e22e0c6690b8116f633485bc8b7f19a42df450d8cd61432284c66b0a11141633585048a1719ac28550db811a436a0d3c08d034d069604681a4835702340d543fd80e60ff21ffc07307fd0fe603983f8a2130e8c88450fd80a643f2915c10b2329435603890d4a4530afc34552278b220eb2912cd37036a346a911c0871c963b1414e8119036a09ec3758196a443021408c81b1032d487e9099036a43b166c01b521b8552486639087158f6a1c52373c1b10dcd076612e8d6483af076434481d6a3ef47dc0d981b11bf147de71a81b51d5d1b9e0f680870df21bd43d787cf0e1a1b9c8fb5217809e03fc87d521583063a72200c0730801484e12e8da8a37709747c946eba3761baa908c6bb0dcb1f343724163822e058a907c03307b148360469204a41705ac09746cd809e01fa069c6cd01a54826013801f00fd481e088849701cd481608892038932039a900d19d013d47fe0738103021a07828fec7410d611a9e03280890d4e47b2364c0d30d921d4e3e78752a3f7023c16c80e688a30244228518d85ea039a3a2c06523f51b2e069918d02c91b1e06986c70d961f343e086b10e8a47ee03d800907d911560488454a3f301c416d80e6a3cb01948f251f784fa00440cb51f581b60bea8f9c03b013d47c635a870aa3db1224032839723d947be03291ed881e0fba8f5c761096547a625d80e6a3cf041416451e5801201ea368c6d101a5478e0328164a3c31ad43b251df8d8e034a3dcc7d10f72195a8eec63f05f5476e29581eea3b31a5c0f751d785320bda8eac6dd0dd1460600b80d323021a6a387c78d0e1d474e07284c28e7f1f0439f51d1846e473e10282c48e971ce43a55167a2ce46b28ced19d01a547361028230a3971b24069518381a6460c0cb50f781a612c487b86c6a39300f403280f3036201ec36a8134a38f040c17b51c58406462a8e1c06501d6026c03d91c18d6a1afa8b8c07122e109de04382768e3b1f4438e51bf85d20bb45a947318fa21cc28dec06501e607940f681630dba1bda8ddc7af0e191b163b487390d8946e6387878d0d8546de08182bb05ed46860458103057646828dac2db049946ce39087038f6a1c0a3d6c7ad0c6d45d6069917500f51aae3558772a2e30b6c8b847838fa21e0a367c6cf01a51db63e8876ca3630c0c18f51af86060d7a8d6c30306391b5636a87cf0d65466e07f919aa357064c8d151a9865e08c28d1c30323451c2613c80d323021c22383c7cd0e0d469e0fe85cb04911bee3e086fa8d6b1f0435a51a5836207b28d1c31d22ae0d7a397c7d30e5d1c7638e831c8d7b1f3c35e51778cae45dc3c851a180b202d28cfc7cf0e11467636387cd0d75466e045804f01691a9e3a580d30d4e1b428ccc6cb01a5465e3e087448dff1bfc3c687488d43019c350519580a643ea8c9c11b0d4146460338162a31f463406946a18d42034a36ec7c10db9463636e87c10d951a8635086cc8db31f3436c5175a2ea1ac28c5c2e3231301c41a1824c8dbf1ebc37546a18d421b7c0b1518783ce058a8c2c7cf0dcd1d063e68740a3071b9c8c0c7cf0d9145fe37981ee835302340d4517d8dbe1ebc37e517b8dea45e63e786d4a2ef1f4c3db423b811e08ea883c091220d1a9635286fe8f4b1f443d2423b85c20a4a119c233003e08ea0d6c08d024a06b28bac7cd0d8d45ce03882e322e3080c126516f804245b601a8230a2d70154876472d811a06b2356c6ad0e59455e8ab872e841f083410786648d571aac3e55169815212128b3c7c522cb1f4438e5163821e07d28b0c67507ce14528afd10b006d457617889d88e4f1f4c393515b848a41828acc66b09a2150c2b781490a0d455e3e9871aa2ab132c27851538ad21a2a8a8c301229f091419c47bb8f76195a8a6c4bb0c891dbe3e3876e8f031e043e986ec8d5f1abc3c0854ca297153c1af91498f121e3c39a51478ed645163e98780a287199c3038682a283043417b513f886e064c7cf46a98a2a10dc3bd854d0d521e1289ec54f2277195c3c287c70f751dde28a876b0fa61dda89cd1330cc944de377871f8f8e1c7a89ac4cf0a9d44ce01880330b3d44c6170828e898b15b41e4847c897b12f406d84c4a25f14b4896c4c909dd44ae00e803307a544a6103820506e5449e1b99125811e08141708290a2470814159828ea1eb0e8c87a51218122126c1d18454a23f447c6ee840d1b9d447e88c8ddf0822373288ec37706e5445e06d9116a237127c292857aa233108c2058dd0a22f149c2bd400180120014000848b0816144c1f681650e8e44563d786dea22701cc24d911187f6443e2e88664a21b037c0718036a217081c1048664a21301cc24d83f8a20f127422a51058246138a881c4990af544064c98377157543fe24c84c2a1fb01b4084807ea1f701b403f50f9821a0bea87bc7cd0ec143d6048849b089943ae048839d21d543ce24b90f180e60e6c1fd50ef892e130a876c06d021601fa875c469092a1132874c49707f1439e1178227006d43962b8837f0d15438e2b8868aa1c3082c14750df8f8a1e4e3e88792a1bb10dc2a950db825a069a5decbbd179a14bc5f44bbd8a6614e45de50d989aa135c01b50d7860a0d7286ac20b05be0952869c4cf0a99432e29884a92195434686885330a6a2bca868caef0a7a2c8a867cb2d168614c457e50cd848a09aa865c3e70855) (ReplayFast.packedGroup 6 0x21c92a827905d207b437982730f1d499e1998356a4cb0e6c1e951a58e7218ca889c03507a9375e92f81fd00d20b34043921704ae09746c58d651baa016482d81e301fa09cc889878f0d9e375c379870f030a09e469b82e92349431621384252189498e8858234a4c3199c345525f84023dea8f5c78f23d5497639b8656872b0e54266525b89da04da92cc49f21e1495e8948230a227021c139857f0d9e1e3c38786f304f207bc14c91129bb7078c385870d233e1b7436f91cb0332121c2a5857b1bb6143c24981651b9614946a75255a33e09cc8e5505b840207f4166825d24aa416c71a8d79053a03bc13c870f0d86060c373505b84ba095c0fe8181059a496413c870f0d86416c07e80ef24ae346c9158e40a0b7061c82d5259853a061c68d5257830e375292ac25d24a6485c6bc525384ba095c0c38d8b020230dc928c2bf23c607d2375c1970dd609f2923c56d0d15490e7f3848d1fd9472607a84252391133609a84cd026d488e2db847c899b46b426691df8d461c6a8edc0e507111b9e71a91f70dce3aba82dcd1b244a34dc373c0430135144611882090c4d0afe02c8101057e073c05a4273891a376a100d1df1f86476c6cd80f9059a08047259223053a06cc01d817501363c8435d851120b508068ed8d9b04d241741318ff901f2330c166805904020a6417482731d8a0cbc3d8823300620f8c0e981d50d150f8e05a8159017a0414262427380ca078c04381b1023200f437381ed04e61bdc37986990d6a1b5c1c7807b026e0ecc27290490b6e0f5a100cff924a2080476281751e420f8c82dc18520b50f8e0f185110d621bcc0f7857f20b2041424c87cf00f601041f147cf820a107c1f1c4bf08ee4122100cff924a201940f180870232490c82d817f0d023c843e792470db21b94383878f230e1eec910819904f219e41f184cf06b6080428a877d8efa1eda923c03d0232078c3698137026a0c6c1ab92010db6461492392208f9f00f403d87cf0d620c6c36c920106ad490e08c805903c6494c383827903ee495420f8413084a490c8245255807a046403d87cf0d660c6c8bc8237026e16dc2769048a4a700f435886d30de601ec09b853703dd494602c806503c6330c04381af03623b140ba832f1e42046c0c2905b0a221ac49288007008209e4824870b233e16dc36e91cb046e1eec2438031006a081c289815920a213f48675251a4a201ec21290588a231b642889186a4a301646618105016a02dc15f924f88f21a2a926c09b000e09e28edd1db0306488a925c11b03c61afc35d86dd0dca46440cb833324930d641c45223859a03e4725829d036648d40f18ec524460464021809b0d7e1aec36b86e5026e04d4923c199099646b4357871aa3b703fc8ed52458b6e08ca921d05920a249062db847707360f52288c11b0db21c1c3dd827b04f219e4288835b040248fe19c923d8d5a195a91dc10508ee02e291cc5b7246f0e6c1eb5235808a07ec919c09b246346e413c51db83c605ec0c1818d1e423b1482d811b0362476c8ca8ff8a3b703e4166829b03f6012413c870b0e1a1b5c36e86f9026e476c0b251dfa3be392c14e80ef030e366c01d81790302062c7908ec520b6079c08d81b501361f3435f86d70dba481e09b852d02c948061998345230e3c828f9c0dd07110e861d0839f0cc9477e66191df23df073c8f1c1d10d15477e08081f4a39318f424684b2a38706bc0fa51a98e4e1c6a8d3c17b1e5d447e08784bea23306049125113835e02d237fc6ff07dd1b9e0f186e6a223020c90050cf80e64442353c48f0d4d1f4e1d191128fa301ac8d347cf823247223e6c08323851f1e2f1911e8f8304340fa47bfa1a2433a0b1c1e502c51b3603686cc80ff01cc03f47bd80e6481a3ddc1e523c51ed624591ee8f67020c8f947b180ba46a23d7c425223101ee032807a832f02140cb409f8106027a051c083014509e60438278833302140cc419b810a066a1f7c06b07dd026e041809a8877022421d43ed80d60fb21f8c06b07e10926034824882cb019c0b2416780ce059a0b4c06702d110e60448438887b022421e409d81060272050c083014109f6043827c84f7021c13d47ab8f8e1eea3bdc7c70ef51e563e387948e271f44389469d8f821a7236bc7c10dad1e3e3e691de8d331f3434c47518f9a1eaa39ec7cd0ea11cde39e87368e4b1cf439247198e7a1c62382c73d0e091e263c787888efb1e3c3be47738f1e1dca3afc78f0ebd1d3e3c7874e8de31e3c37847a98f6a1ea23d0c7b50f411d763da875c8f2f1ed43cb46a38fa61a8a3d1c7d30f451e763e9879c8e731ce43d947698e721da23c6c78d0f611be63d786f88d371f3c34d46578f7e195a3dbc7bd0cad1a8e3db8656802f1a8c00b469f8d3e005a34ec69d002d1a6e34d80168d331a6400b51878236019c8c3522183c648828dac071236944c60479130a247023c891522f80c243ea874c07321d148b608790fe889b024422640bd811602f205cc08b017116ee33485ba866319b4198424d80e20932227c091089d114e048845284ab01c412a425180e20942127c071049d094e0388252852f023c14b428f811e0a3a148c08f05210a4e0478292a1c3023c8704295811e0a52341c6670d05141e335850687f701cc1fd417380de05ca05bc08b016d02d604580b48177022c05d45b98cd2)) (q (ReplayFast.packedGroup 6 0x461c199818323ee4924375505183c6079c786504985ba0b4c0fe81e702361bac1ac83890666461c36d82f7233e40de14c82789f87014487d4ec585a607f403481630092045c36d9179233e04d410d82789b3705ec7824709835e466c05a8d7900ae06c469b4011a06e494400846f38de601ea008c0011ef640dc7628d9b0e12392c9008fc303c648d4075803b00ca021484b8ff90022044482c904900f61ac435986b70f1e1af437c809d094a07ba824c0eb00760194213841b081e4174824905100c216dc1cd924107aa1aec82fc4570139004681b80011ef63b146cd87091c9648047e181e3246a0b74075803b00ca021482f82f70532076404d80110d761b943c781990926152c828911b24963c82900c001206e3b143848e4b2402494616a905ea4033dec9008d9aa48302143c7848d20bd480691a80eb021a0b7401d82f70532026c35f86bb0dba1c1c13d835924020e2291ac1af03661f047e1522f81ca12fa661c10d097d1c267628d9b1ef6021481b80010206330c7e181e301e60b7438491b71ff11c2616e806503f6099c82e82f705f60a643844cc3998647bc91747098c7e417c82c82d5091a1c22917c001020607d2909c48d0f1d0afe8d082bf23c53b1600092131ef6061c7e18e4b01da06cc08482dd05ee0a640c1817b1d8a3c84021921fa496026a90ac37f058d484e8d38000a40f0b7490251d98afe12c28d3c1090d99425608e8172a12701841e9508b83de0274835c6bd0de940fe1d083d69f9f1d7423043df893e0f7a76bc58f0c4d375e36b86be99b745e409b43df8a4a0ffa1adc49f07f100061ad8001207e3e4c8358e6305a607f46eb8fcf03c606cc0769097201a469c6da803b03b20a641ef8ed7065e098411990950b6e06148419093083e481c03d43df85a607f40d981d9053200ec0769097201a078c042806919b60464130909524be1b6434c878f071e121c8ec8f3902fe424c903807b07be107c845908307f201842db852324c5481e07686f38de61ada8ecc487071e49443dd51a78306398c7c98fcf036603b476b8043207e0b4c0f181fd02320214034925f0db21a643c7926902ca05ec79c5097853e48d26ebd06b1f26398c0c38db51bae060476b4dd785a606d408c803b01d60214034817903163ce484981e70402375c35f919921220274243810f20b7115c25f4e7b8b6619926ebc425243d080635a86d70dba481c03d41d9807603ac919400186b608046eb800103b20b3c7c58e2103fa485407c81b70086416a000c25d000139ce181835c9cdb18e43064001800236a48d380011cae36a4736804303063b3a736c11b0002395c0d98da903c603e40348257200648ac83b8183031a3b3c83c857f03de1bdc37a86d70dba461409a8163032e0c048d6915706b90fa61998388800307f40f1808501f20b3c034825707d200e4000925324820a740d9804304f21c348cf870f0df2472c36181ef014212940c190ed1de1000603482cf03fa095c12f83e903c603e49098001053a06cc13c870d0de71be48ec40019cfa39040c1922b1cf200e40f18df9009639b491785b701b6063473d80011ce60e6c1fc923707aa147c34ec56d0a0d0fa607c90971a363904920922b1cf2078c04281e90236465406d818d1cf615fc1f4818323ee07ba1f4c6f70de61b7434e878f02ca0e3c1f4850f07f239ca929cd1b1a9e010c0ba8d36a48305ec70752138236021407c8d1b053a06cc6ed8278a12f03e40d9905b853a48ca6ebc2011bae3d940c381d89baf080482d8fcb030e484a100cf7b040240da1add21706b640fc7c9906b1b6a01a40fe82d3010a375c7e781e301e6494c848825904c2403484a926b24823ce40ba8ed7023206c492f878f0d32121c1c790970926422c29283f8a4d70164020803d21063b5c23b85b7065e0f5401a8236a483046c07981e3010a490403d86b10db21e3c34c816524d3121c1c792518a1e0fa49285241810a078c08d900d01e6490484981851dae06c492f86d90f1e1a640b2838f0a1e43a41ef908aa4bf1bcc8ecd1d903d9490620f84132106422c02c9240a4a703cc0f192531e7205d476b803d03620964130900d212a01648df807b0d6e05fc37c909324ab15fc0f75253810a0b4c0fe806902360964130900d212a01648df921f008200f48418ed70b6e0cbc1198237053200d413c870b233e1b748e58165090e122c287925187f2422a90fc07b0d621e3c2469096a37f336c20d840f084a420c84590930b6e1a0430792370ba213dc885866522fb0c9c11b4dd799b6040412c9251201914468be824887c7125c25f435ba42e487c90b8087059a497c03481fd07c6041412b825d04be362c61b8d651bb2016482d925301f20d6c1ca8dd70a2209e26ebc059072a041414c80b503a61a2a288cd6502ea353c08d8059186e48a405a81af1bb50e5608281d508f202da1adc2cd1aca34dc0d8811901f2362c02c8105010e0d6c6a783451bb609e414c80b5017211e40ed837d06ae08cc2888609237d0d6e16681b103c60464375835b01f2362c02c8105010e376c13c829905d202e40f684770dee370436b86dd009605948c3869d0cf20e521f1d25f03fa01a490b8dd701d2040412b825d1b1635946ea8d7903c649ac69b832f00b20b34043925504f20a643d8823324d200c40d783e2a4d7078c0d89269859a) (q (ReplayFast.packedGroup 6 0x1ec3e784bf20be392a7dcc32f00ba08da7d4c18b00f610947844f9f81ee03ac07a8e649f3b043c9014f538086019c0768ecf02c63c5636c86ba9d9f06dc04d4ec58cda19a411b4eaf8b2a188273fc0ef08ba011c8884e79808210241f78e35a3fa01ea6edcddb211a107c8404ddb8812104c8434dd9a18a43026bcc2dd0f61333e02780b6992304940d247e18abe436a386c1090e13015487d46f3883646fc03090828dd70e6c292835a8d9b0b4c0fe9232898303c4023845f013d129e35e919f24990fa607284c0876b167490e43958c7218ca15fc59f0cc902862b7868a802f0af43454011874e0e943324001800200440508017072a36a407980eb1f96395c6678259057e400a1cac017014203a40c38fcb01da1b3472b4273a4ba0d7200bc0a1002e03ac07b8011000209cc73c82dd04c21ec473e42738142005c07b80f30022000412c8261072a327c7dc82731fd50e5616e870d236e1ec4815413587420f4a060c49707f5005e05080171aca129c71080ed0729005e05080e90022000400b80c10306346c0768d7902ea376c6a740c1802e129c16e91b71b1606046bc80fb1baa096c09a401783fa030c07480c1002e48948249036826b1ec46ec401785ba07f406280c301d201a40bd818705f60bdc8fb86f30c720a6408c82790e161c4438786d70dba1ce400b80ed1c1e461c12286311cfd005e36180bf1c6a03c402180a31fce04dc00b83b522d63f62060c0e9094e34dc3f0813501d2030c06087e11af204640fe86eb06b20b7438491b71a9e362c1f48ec48fc305e482c8d4e8deb1eac3c2854c8de73abc0768df8894f03a436641359a6e06c46bc40a1814200040088135094d1b0616e82f689470b748a0413585ba3e2c12c8261200641ec8db87b11cae41dc01d81351d9e0cbc02e86f31e1a41bc2db8233046e0a6401a87cd084a0f5c2809078826b0b7412c9003236e395c01d826120f61ec483b8f8b036a3c3483780610b6e04d479783450fc2324437491850dbe3f2c35a86f50d82078c03d81ef0952027209ac2592006098483d82dd236e395c3d890771f1606d4786906f0b6e018408c8135010a01a40f39187066609046488fcb09460a641198235065644a41c44c9185ba043417b8389057244748948309046d1f860bc92011f960d6491046f3836606047e544a380761f3404d84a3233904d601d86db222a1af48bc86b70136027409a813700f60a6418d83b7046616dc8374273820609ca253c0a11f1600046d482dd021205ec0c191a705ee3cbc7678e57030e0a6402181b5243e3f2a0ecc0430d7a45e404d821b0269028600880690002021c0fe82d301420b740ec84a71c4200ec12c82611ee23ea43798f650f623e947ce807b0d621c1c13e835924023c147d581e524251ec608891dc8de7388401d810d21f20bdc31f82991f3a09e48f8807a894f32440ecc4a703c6079c12c86f3019e0b7416981fd0f62414471a87e1240207641ac829904fa0be47f687110c7246923d8c4a703c6079c12c86f305ba043417b829902f207f41698e0f030207640da8e8a8e1b409c67c82be8de70b748db8f1502f23ee2253c2d303fa01a4386825904c240b408887b11f3e446401d81b3094e1bca3d8c2dd010e1b3c8cc870f0f1a1b7413e827906b20a64900838905f20ccc31c91870c663d4a253d02d0222036c16e8f9f223206cc0ec829905f2128c3d884a7023248d47a744a782361bac1ac838924be0ccc36c81628947129c251908a8f6343048138ef10f620cbc86180350466124c30183fb21694466088810d248540b616e808705ee0bec14c82790e16467c38786b523961b0c243902d00761ecc0ec807b08ae128c0da911903663f9c31f8feaa23306046618ef0a05b39f431f8f9f9cf2123473f470d85ba096408182d303fa021c0348261236e0bdc17d902b053218fc13c90270e1a40b27cecfa5084a103c20d8fa71f3e3e741cd80610b6e0f5c1ea84ff090132460818c9104b209847b882731f513c3601d841b08be366e03d91c101391f868fb81751c1e06cc7864273a3420aec02c80b90ae21a2c2b8837d05fa08cc31f92228143004400080a11aca366c13981e5072b061c7b24273821201b416e82d303fa021c03482f7053209e4385919f0dba472c243818703063d9474e82730666058a139ce9d1eca039c1c4808b223a38840eb8661036e189c3f040a185a607f40508109020604340888d1b1af237540d981e304e6353c0ba92011a6e0d6408c86ea84e7078c16e82d303fa021c034811b0dd60d641c48333230e445413980d281430b4c0fe80a1072a40de3848d4e8e1b467c24691ca8e1305d49008d3706b209f438686df244205e46bc439582360b7416981fd010e01a41ca8d1b1bb635e40d987089bb74464824439582360b7416981fd010e01a482c8d79072a1c266ed9036872b41646bc81e7186e0b4c0fe808700d21c240d88299057a34dc13c8057233e472c1398dd5072a1a2a82cd1c3209140de81b82f6814341640bd818705a607f4034905101411b9e36c917e894b006c87d40a181260b74043818305ee47dc14c82790e1a467c38786f923961b0c373809b014207bc0218047094a3b8c8b58ef0a0b3061c0bd9058a46b1bac1ac920185ba41761a28388a0b30b4c0fe90510d9a383c08d82dd05ee0a6413c870b0dba) (ReplayFast.packedGroup 6 0x46c0f381650db646140cc854b0dba021407a86cb0f9e010401e8e011bea12448758df88f9f03d40f3849f04ba394c72784910f9e38fe31191209c370594370878d0db645e40338e491be6399c72a8d151cd600f40fe81370d3613b41c78e5f1c3603147cf90f3245a170c31c86349c371b2c12c848d092238fc7328e6300c211a41e948b782ca445435b88b71a46347407e8e58916f3e7c84e803d04ba01ec72784251c991b563878663031605e4100852700e6127c0c081870daa0b8c81588b68dab1b547098073093e3b3470d82dd116d3b36039849f070a40aa36ac3331c2619741c482e305ba07d470d81d1039f073c345415d81ea019c36a8e991d423a9474a8e9d1d26010420f8393010e07f403d86b1205a057434c46d581ea045c12e803d1efe3de420f84ed0daa01ea74bc61704ba3dea70dce1b1a16097470b4e1382560dbc684c5750e5922de19986610a1e0e24073835906da0dbc04881f50c5206bc45b8117023637a245bc091032e3864714870b1c411c3e1998663031605e4100852700e6127c33088b71a12384c70482dd0712039c1b6870e9a130804331818b02f2149c039849f030e40ac17182dd1e3a35240e88d088dab1b5409b4d098cba198c12c8f13221601641939229046107460e881f4916f0ccc0bc86630316149c24f8073040222dc17181871a1207d2702c12b0e59342668481cf1d2d3426684825d1c093a5e32e91e2916f19841c4836d116d36f612e807b1e46109479248b7a056039c709870f9c0e02443148e0f0e17185c361c8650d2e22da100c663031605e42938181030e143c19980d501b203a40878101021a0e242ba835906da0c241b78317062a36f410086c31bce381c6848e111c260b348c1863d091a1ac43a886330c2a185c8908e0e8d870f740398ed100861b0c7988d511eaa3c1c166829d036a1f3404d841f0d763d14383839b1d9a00dc0308f168d87010c039827b1e66351c7808425036a3c343e68f2d05420e6c76f8f1084f7010c166829d1daa09ec385870f0d6a1b0c74b809b036a34fa76ac29d0c2a448476a8d550c2e353a76ac0431d2e1acc35e87b30136116c0da8f049da349d47428e8d1a4a1094166829d007601ec358870704ee07f41268e828403143c1998201213a020c76a8ed11d3e3bec166829d03ce046c0b286cb0db612448cf91d51de13b560418ef51d2a3b540f3811b05a2396277ac083059a0a7477a8d2704ba09347494ef583ce046c0b286cb0db61234244919f1dea475613d8615224142766f88e011bd237ec04382cd03ce046c72cc48d0d9508062878333022e080484e8e5d1cb23864168848d010a079c365509d822e021c166909d03ce059436591150d6e460c68e848d1a45460e01e825d1d2e0934726509d859a342c7118e29007a3a5c31e848d0d621d4431986150c2e448471042018a1e0ccc100909d22ea35746b682cd053a18f424691830e221ce431a85c3048a093c6ad518384ee07f41268d5a8d97019c3655175822e06d40cbc1e7032e47540b2509d8086045c6d5909d1acd080602181170a1e3cdc1008fad20fa42760da81e7053a065c908809a8403080412e909c8403010c100509d849a3df279bc043022e3a5c35886b90e0e1b643b48165019a079c79b825d049a3e0c8e4845708b643d47bd4f379f1e3b347b9825d238a3dfa74bc25d00f6109420d842704c609347fe904d20ca01842db82369b7b3a5c6de80651e6e427479e906d1cce42647cb848d05aa045c04381b503ce460a6decd5f1a2a36dc6a48dbd1b4a02140da811903ce019c24682d523053cde01e9175084a01ec35886e51e6e39547c28f2b036a04640f38196a2eb00f47328f3b1f2a080608b81b503ce080437481969e6f01cc38382551e7e0b547048ecd1e763cdc789839b1dbf018401b42558ea21b64383811702ca033406781e71f363b7c13e863703fa170c12a8f769dbf185430b91211f253b360fd829f04ed3a5e6988edb1d0e3b646f98edf1d9a3a5c0328425010600ec24682d503ce45d293fc5970cc93cde7048e871e6e3c0c0da8f0ca4fb124c2e283eea413039406d9209049d49ee0928172a4f3146c93bc49f07fd0f6e24d83daa4eb3a3c28d8e88a31f07948c78168a4e70dc4938c2e107110bf608180b885f30bf406c82f88e771c7c39d526f8ae202cc0f0526d8b0e16a2935c4c90a5613c2934c11f0349497e269850487b70e8c1fd43d187a200841ed5253820a02e2928c05b08e20e741e9524d8c1241ea924c30124871c9418e52418cc216fa91ac7870eba1192919c56709a6141a911c30906e5487e3b687930b4e1944277521d89a6142a909c22b066147de2688508a3e3197c2dd85b900c20e7c1e951dd89a2141a8dfc3c90b7d469e8ab91b0a34b0a2488e519d8b1e18828c6c593006d45fe0a9850aa233164c2c88036a18b0bcc8c650c386ee1a2a860c155066122d60a4850690bf217c45a50b5826606f2845c72f0dd9420e1448622a0f7163c2dd50798eba1e1a42fc69710bd41de1818362a0df081414844638112020c2568462a0b30214041905183d606ea824c5890c3940de2658552a05b0224248878ea057022c08080e6a04f0c9c18c8fed803a08c27f5c68908f93f9e2b485649fb30e6c1fc4fcb80b602da3e7c6e90d7e046c0cc854b0af6143c0b291150d6e)))) (q (q (ReplayFast.packedGroup 6 0x73e3e780e7011a0dca0aec45b08b237d2051ce3507d9025e19b864f067d025620783f080170a7400540158e721c42005c09b237209da000c6610cc60ccc0c3818b030205e4293849f00e6080470987cf039e024c2ba8e3f02ba00046b28d271aba35b402182d50c2e002c12a82e305ba356c6af81fd01de0a74918809e8017127c22b845b097e359a000c187031606040bc86630a4e08041998e13039e15d4330849f00e61f3c71f815d00160bfc28781e70236059436d919f230a348c0008007008634bc69e8d3705aa185c00a809704f100060f3811b02ca1b6c35e8093093e01cc3e78333012a074469b8da9244a45d4051835904ea0e24171800083a3079c08d81650db645e435e8753066600548ba81b506b202740518389018a03bc17182dd1b4a365414f8275066a10ec1cc84cc802b079c08d81650db61d4c8cf80831a5e34f416a8617092210ec365801501de09f46988359032b0b741c44095893e01cc3e78457012a34dc22d84bf1a71025608d81e7010645d40da835907120b2c17182dd012a36946d480ef08621b2a04ac1650db61af48cf8083012a026c365829d086236d204ac09501de36d46ca843703fa09e2005c49f00e61f3c6a78d531a4a35546a38d3f008604640da82d50c2e12440058d51032a416c04e80a301de0a643608d48832b1afc35d86d70ea204dc31b84ed0b8643cc6a5400b8922185c16a80f108b6027435d87070e7a10ec21e800b002a40b40ca827c82bb1984331818b02f2149c199849f00e608043e78181039e15d471f8187007603ac0ae81d103b209ec17784a708b612241ca807b084a3a3c7ac8f3d036a0b5430b82dd05f6027431c86bb0ea218ca253c03b1e723a2c7a882dd036a109437943958d661af4075803b0f590bbe075803b1e663a147978425036a116c6cd427b81d600ec33086630a4e38fc13d8f331e6a3cbc212848d0c7a116c03d91e1096509ee25080eb06660bbc171820d04f50bbe14e82ef04ba3a0a177c0eb007606d43858dbc84f712843318e130a4e0f741c48359061209ec76841d9866608040e7815d03a2198c0c581790a4e127c03987cf0302384c049857503b20e24073836503ea077c2b882ef05ca0b141ca829d0fce1a5c3f84395893e12fc79842ef8402198c0c581790666149c70981cf0302024c2ba815d03a207640fa838906ca077c2b88073093e1f3c1778f2b19863cc2177c2010cc6062c0bc83330a4e384c0e78181012615d40ae81d103b207d41c4836503be15c4039849f01ce1f3c3308e3f0c521b0c3318527093e0bbc79c8cc31e9d0bbe30b8f3f19863d5a0ecc0eb00761984199849f00e61f3c71f81790302197433182cb05c60b740ec8e871e7e3ce478e8f2b036a185c1c290970d9a129c78941d985de458c1ca81d904ba3c821cac25d1e510bbe12e8f2283b312440d781d90d761d4412e8f1b1e4648b430b839483b303ac01d849f01360a7436a8f3083a3198c0c581790a4e384c2ba81d103ea0bbc1c482e305ba3bfc12e8f0283a305e4331818b1c263c2478586610a4e127c03987cf012615d471f8f0501d600ec7d4845b0d7209543b482dd23923c0a0aec1cf01d600ec0498663031605e429382010666384c0c081d902ba074422d825505c60b7438786b30d7a1eb68e1809c8e1f01ec2128f9704ba3dfa12ac1810cc6062c0bc8e130a4e01cc24f838901ce0d940fa81df0ae2221c34b884083a30764075803b0cc2127c03987cf1c2615d471f850f1d3a3e2c7d3842500f61ac40e8838906b20c2418a81f51e6e09540d786f385ee0a643e641d185c60b748dd8f7a82bb0ccc0c581810cc605e42938201039e0764330849f00e61f3c70985751c7e143c0e880cd019e07d40d782ef07120b8c16e86f302ba3eac0008e971f251bce7c2825d1ee90576379815d1f3609747c1470ba382026a0aec0eb0076197433183330c2e425c0ae8f771eda1b34253d10b0532409a0aec0eb02ba0a7487984a70b861eb2379cf7d04ba3e52177c365093e01cc3e786611c7e18a4049818103be15c41c280e7097e3e947c6870b1f5d074607580650106074417786bf0d761b740b281171d4a3a5474e82d520590bbe24f86d483a33a7c7d28f8d1f5e045c16a81d083b303ac0328083093e01cc3e786610a1e079c08d81650db644548c286bd1a46152c71f86d50e1e0764177838906b207d40d7819685df0b2c16e80d32122124484d41d98e1e00ec075811b03ce059488a86b700f61b6c35e8083084a109c1779175036a07641ac809d0712116c16e8dd90de64032387c0eb0076046c0f38165222a1adc03d80830e1e109470d82ef9de63b4c77e82d505dd386e01d80eb0236079c0b2825d0db61af48ba81b506b2026c1c4829d05c640ea387c03b01d6046c0f3816504c6097436d86bd0e1e45d40da835901360e2414e82e320711c3e76391c51d791b56075803b22c612fc0d7905e85df03dc24486ca83a3124436541cf8666198c0c581790a4e127c03982010f9e198436a870f0302061c70982ef03a219740e781f49a47470c0cc404b8096496a45bc6170c651f3e04782e101cd0bbe287811b03ce0594370878d0db646148cf86dd010a019c0fa81af22b2065c0cc83590a960e2416582e305ba386c45b87cf1a46344468981fd1c7e346c30b849104f218cc17791988f9f) (ReplayFast.packedGroup 6 0x161c2d347ff899245823fec40f08363b823fbcd35080634ca071c7ff01c60d541a9868300e601c400c80270ffa1fdc20790551022096411b90228fef038406b807100da00640138d9f102208dc6c782571b720bec8a187f68ffb038406b807100da00640138815046e1ff46cf8d8f04ae36e417d9143227a21ea40ac0e101ae01c44088609110220ec17d82f120851ff60388019004e08dc40a8ffd0ffa087c43c481581c2035c12c825d20223cdc17d47ff86aa0d4c3ff80e30cce038406b807300da00a400c8027102a08dc40b840b084a105c6df8d8907ae0f5412b856d1b660bdc345837707112056039806d10221ebc40a82451ea221ea408c6050c12204481384af1056091446447ff8ffe038a410c5131e1d1ffe3ff88178afa21d2406c3911cf120267fb826320791ffe039807100da102c2128d9881c701cc038806d10921a0c1a98355212e203441388091042038c6ce90530826217482f887081c740e426380e320be205c44c87ff112e19dc2c38301247d038e071857b09a6223443885311125208600c80270d06209c11b866701c6038406b807300de00a4293857b1042450c42e84bf1f5e0e241b283690cca3f9c223859e90bb01cc038806f00da367479188a120a5208607180e101ae0bec261807100da36747fd826320812026039806f1012149c410852b0a6e21ca410c8750a5a2272404c85d0d06203441388af228622e44108809116522e642e88af22861a0c40688270a6e2054404887a915f220429b88b890bb1a0c40680e101ae18e417d885d05e2214c29b883a90bb038c06b807109864102413c0e101ae01cc038806d20b618246ce905305f6104c820888105e220ea404c4c70032009c11b84e500e200a400c83d7104e14dc40488af043e0eec7fa48278cee1ff443c8301043e161c40dd1df06392036413885d101a409c29885371036417c44c480da2861814406485d8b86091481385310a6e206c82f8816904f204479b880d8032009c11b80e101ae0bec406825904ba403c81c9027104e1a4c4644827848a3db2408c6051e71203606b80e105f601b400c8027046e20346c28d8d2072204412288c905e22172408c81105e220aa406c06d04ae36dc81c87f78fee087c413824511851fde3fb82451019425e1aa8849212d426e12b82591b713a0e741926ca12f1a0c070807100da006401390e30c1208dc84b8d9f20c23ff43d882632085425e00c80270d06438c304823700da425c12c909b1bb9425e0368d8f205e097484b513d80e601b46f285cb1b9d438e07180e101ae01c403682fb098642766ee906104ba426284dc07100da367c0708019004e1ec482d8db9046e095c6c7509781c2006401387b120b608dc808505b81c6035c82d50918602087c2c3926d0cee45da82fc07300de1344293505b8c12130a81cc0e301ae450c2614f37902a450c79b5027904209144594fd586aa08da450c4130a2621ca40dc8a1048a206a7d7c0e301ae454c25f4fab84ae36ea7d4c37f24dd3e9e2b581a103b53e961be90e29f3f35c412f8d729f3709841348fbe9f2b0ab417b4f838ad61a2a76ecedd1a6209847614f779a9e46c279cc8151e6f091443d48498a8a01cc038868106a63ddc2ef8f371e72227434b88489e733ce403980710be63df61f390569eef3d5c79b824510423db634b88109eaf01cc03885de9ea301cc0388f3f8b1a177279cc8750d2e20ea79bc8b30d2e21723bec6750efa4582692c6871a491d1635b8747081e1d1279ac65f0cc608523aac56f0a091cfe39f87549e6744341fd4f318baa0cda797cfd504ba3f22796c5950bb13ca62388f25873a11322afc55f0e593c86107824c8eaf10ec318878d0ead0b361bc90e280170b340054f1b89b63c5e1d586649e1b158487a4f0b80be0f52784c3cf00ba16fa783c1c724d13c16347868d0d222d02781c305032644f2780c78103753bfe26886649dfb18343414ef587763bce2c485a68c9b19343278d549dab0ee42fb85a69da7087c19087210e461e5c3b985a90ca213c2768c75f0f313b362c78ea58506188a74ec30d02860cc230dc62b0b16186a74bc37f01660b12747c01d241d3a2e02d80bc9d0f1624742c5a91d07490c3cd4e6b8116023c11582c69ccb1e543994e63843a16ba705ce631c2211647054e6388b611747a24e5f872e460272cc02d049939561de87b78f6e394e3b984ee9c9b1dcc3db4e398ae2120270dc5a91bb31e5c3904dbd86020c7a6dac4910c6a1e343674da99d4e06cc6f64d9b8cd21a2a6b6d165235935962c485a89abf10dc2a64d5d8a82199c2688527219e1a0a6a3c091011a159c6a34d5b84ea0d726aac4f11aa70c7c6a7c7250ee9351e26985649a7b022c04782c69a6f18243414d2f811602347ae8e93036e385a692cec5058d348e3cb85a69987087493648878122023c31247f18e621ca23d6c68f10ad1cf6048808d09b21592388c03b00f647043d9470f90da1a5c460470b836e06c471146f390721a3c41a46d5836a38e2366c0d503e91b0e16f820b049d133616d8336894f016c05c443d8c96194428a443182de13442828399a4b2149a1cac72f06b9084610882130cc90cfe332821306e50cde101824e866b172c1f842ef82361b2a13ec371034909ee08680e684ab0b641568201840a0a3a0ecc4db074e19920e8c5890b59)) (q (ReplayFast.packedGroup 6 0x16ec1e6918ca6bf3764192535d8cc2449a9adc5450d05158e2b18664a6b32a8c9a989d6a5d34ba419153578bee3bd29aac29f20914d4e180822106394d468f1933ca69f1a5c474534d93fe1a5c51b533da67a113a9a5c05901794d26180831c9e2f0ea478b53478c1219029a2c6031bad478e01a802123c54cf607280db26794d0e08882f6a683196c345533f86020c8a99ec2f72641478e1d5839d23c54cee1e985bea673016405b5337a6524cd63478691122146a619c91a91b794cce3cc879b0e4a1dcc191865509e54cc608280b6a65f1dcc27a532d944e1a3c511532b8e3e36f2982d30525731a3c95c532992964c9e34b891aa64b2c3c34b8baaa647163430185baa6431254322531f843e49b298ec495089d4c6e606852b17dd4c662548460a62f0ef48965315861e49fa989c3a30936113a845d0b5211641da96dd2db206d4c461578644a61f115424a8484a61b00cc22a517f8ada0f2c8bf530ba6161a4c3468bcea6172f343478bdaa6134abc95e5307a60e1a543488697182d4c1e983868f0d1a2d02983cb570d262d0a982cb550d2e3052980d30126071a3c34889fca60328fc34b8a06a5ff0b6414b52fd804208da97dcd4f09dd4be6098831ea5ef136c01b52f5821e0772979c58d0bc14bc63b98798a5df084c10285baa5db04940d352eb8f8a45943b6831f25d3195427852e7875e16fa972cf1b08a94b8e3028dd6a04f409c278505b8c0a416a970c11105f52d8e299853d16c5256e0f5895a941b28342968a28a5bf00dc18b87c789ba19923d7c7c70f5d451e2659037228e13ba96ec71f0f094b6e3c090b4a5b3017416452d78606393296ac7ab0f4e1872969c2050b7d4b461dd912ea59f4b2c966c6950d2e28f2965c9fd25931a4c50252c787f21782962c4a10c8903860708036a5874b0c34b869518254b0e59f869316a509ce18186750b0e09ca960c3cd257f08b42df52bd979e1a4458a52bb97061a4457952b98d222cfa8c7c067231d4ade29b8539124d4ad629b853917114ace1dd81d0a563409c27a52af8d2e1a3c58f52ad8a6e14ac5774a0d8a6e14ac50652ab84160b7c14b529581b20a5c01881a496e714dc29c852b16e5472629b8539142d1d5e24887569f3703e48e4474581ee1d12005c0ef00153cbe7cd8f2e8863150c21846a781ee1a9a82fc4a125293eae022905e9a4f10546934fa79f4e3eaa77fc66b1dfd0cd62498334a5530b7413d41978236065a767c0431d9d1f4616a87d08f9b00ec3e6528d80c24a3221cc48908711ba602186e8910315c444045e58bca49b20b1c06702c54a9e084807e8f6703ac3d952858ba64a12735c37b1cd5438616f90e0a54b114422784d3073a142a70fd2a51c3d41de042808720ed4a962e585e110bd4a8e30286830bb617641718343093e146c7ec85bd2543080c1264cc38bd6330a94fc2db04a54a76018801d046d1b1e3638003001e028a94dc20304a14a6633085dca52f041405d4f6980ba0562712c3bd03a11b5671286d51ed14a5620791c29baf16342ec47c79bae1f1a949c10905f54a461b982ad224d1ebe6eb8ddf0f5e378a7d2ca1316ce04cc4914dd79f4a375a947c5ff0bfa2e222afc12d0abd333e07f8ccea51b0ab42db928b840a08d2888c0f1091a44428c1c665074243a62cc8036a0bb0e6c87444398726116421c48eb86e20b8482e4809901209748c148d78b36111431048cf91d6233c10f88d691d7086c10e88eaa5134a2458a852f16854a262958533163d4a1e14482c0a50b196432f820f05b6093a941c05b01694a06042811b03ce460293ac57103c147260db91c8a4df15b4285525b837e02da921c4cb09dd48fe2a5857aa46307840d352258ac2069a908c46b0d15483e0f280f90d95478e11885bea3c3138c3324e25836e06c4712487390e6038c42951d584ba415a8e4c2a10135470e8e1841b084242ea8e1d09f084e428a8e0c42119c939e62b4848090a739e442951bb9a9e44ba8dcc0730032009c7628caea3070964805517584ae36ca374c1b701da027236bc1370dae1ba28b0c04301da20ea89ec65f0a15438e6ba8d7b080635da84bc2cf212d435e2018d509a4f1034693509785a6369282fc2a1013d416e2c685b8a083062c0f0503984ea435a813c7750e4a0c927d7c411083a36fa7d5cfab214210a48514fab883e108485e4fa78812105420990b09f4b104c2078415218d3db611083251ec737642d74f519ba210146e3402980520064335866907ad3ce66ea845d1a393cde7eb840f1fb539e634888bc9c6745946de4dd79bae109421390bc9baf42e421490ba9a6713fc34546ab8d5619fa694c747232e44548cc800d02c9349e2038dc29a1b1e3431a4d0b8b1a16ea464c65f0a4d230e7d58da0917319b47d248b38b1a16fa457c8af04b2098c830863f208522be7fe902f04ba18fc80848a1a2ca0c9244ec56d23b9226612c8ebc907706dc41d4897912e3d8c0da8e32912f06dc0d88e1e802f11ec00b488d888e1882440c0b3090921ee269857a90f3128432046c9872e1b2421c487589a6159c0c2850a85df079c177487381c61a3c34b886890e3087c8d6485d90ba34a468381b31a4d217642e8d0d036a355a42ec1b70362342a424c2210b5d20ee04e8dd7026d038e42480e290570bc484448278e3e0c7240bc3791f4d205622b83d89023) (q (ReplayFast.packedGroup 6 0x5014267867906020ba418e87210e361c548a286a3054a186481b5235a46a495c1db9147248610dc3ba8a3b13a62a7c97dc72526d5495e5bf899914e228449fe882784360c044135235952e28bc5ee8b75060213241db92fb27e1355618084cb1aa9291e1aa932d10864edc96193e327ee4b3c52383b7086e48d40c893fd0f0a1e1c38f875d27f548d64218355265a4f8c9db93f7148e4b0c21b83b709964b3c9e5837927d616f43029413225e13cc27781310a525074a118663062a0c5c91a9257004215e41fd5257a4ae3ccc1cd85bea46b149c0bc81d70a9a024c91a542386f22aaaa0ecb230d2a2fa2a09c7710eea1d7439293fb88c212ac9fd45bd86f24fac34185bd0316061418a81d70b76016411853f797521a5458253e3965e3f3e34a8bfc960300d49f14a6386f23e0a523caf30d2a2e02421ca6310861f2c1a986970d264edc9e5837913ee2c7457f8b1b14ae4cb4304830116261a0c57684a9148e15145884a47886e133c33c90d3148e1e1c1d78fce94c7210c3e5941d0c121a0c294932d06a61a5c9db93cb06f22c045018af9131e298c59a8b0b076e0c04a099242960315148f893c10a522c0433085bb275b16e49b6c06104612c0634b86690b7a19940c885850b1a4fdc265942126da2c045758a55275a2c229b6c69727fa50243c2898326da294aa10c9f3281227d29fbca5b166627ec59093f7060219d4a0fc4c90f6d507699693b70d2e1a4c5a98b0d283a2cda421c6970d261a3c9db93cb283e2c7c58e88432821507e1aa941b0d2e1a3c9db930527524c94a048afca83b502457d541b86f20c240d091272833051c19854118c120de41848aab033a4f94a0852a38b1a4a8aa0bc4db0cc950560a8822f066150463349261039247c419886650b22439aa05c7850ede490a256c4ad09522bea0edc1db00b6077aa03c4370aa116f69f593a5224e007c01a83d30b79501610d89a6a7f7275410d934907062a829aec2ed05e226223e5c7cb265b15ac1bc8d9a971b12742274aab86e60b849fd4827904e1e12523d35d0b7206442c2913b21b927762c685bc8f974edc9e587cb23924cb4523868f143e277450b4a47943228445178a3b076e132c21b940c93bb28d452384cb280d1f2e1c193b728161f2c34793a90d2e1a3ca088aab13ba14dc57e49dd89961a5c34789dd086e501457e49dd86022e344ee83b709de504e3ba872527792aae2658aab14ee4fbca0354118d1e4c923e5d40b276e0e0c9e587cb13ae4f9c5ff8bab182a10dc55183010a9a1e1410d88268eb31a8c3d5871b0eb21e9c18e940f88ca0a7c30e47cb8d222cbc34893cb160a503c18086730f9614ec57947cb89961a3498284370f960ebc1db8b810dea4e6c2c58b7c8f970de492191470eea1dcc0c887250f964fac18e867f042e178c2dd540f89962dcc54f8a71086e0edca06c4ef0d5e1daaa05d3cb255e502a37ac4370de9502e9e592bca813132c21b8537280b0edc2549404a80f0edc2548437280b13bc23094038eba1dc2a00c4cb0a9d4ffe5d593e717fe437460a41db83b6077c08080b8a7fb132c86e53fba5a60a449fcc01f006a0f4a9fbcaf1076e2c0a9fac6690b1a19929eec5930b224f729f9c3c50b7d4fc69de89c6a7df2a8c29b8a76a7db0c043398338a7d719842c993a4a7034e0458a53e9843626d29f3cbff09962f3a9f0c4f3179d47268e48a17147e14dc51351c9a7c2472429e8a0aa7c3284429d8a22a70314f45764b73950614ec5384b63a7022dcc5b193e0a7c700c427193c0a7034f9c9c093e2a7cf2ee45e7853516c94f96046802d27494f8e5c1852d17d54f865df853116d9282625684af14114f7e24e8450a7bb0de49ec8037033a4e929edc0db0af54f6618a8317006d4f5e046808b03bd4f560f981e101fe063a9e9c59304294c3e9878482a7a3120c9e7c10509854f3616c8290a7970de49e4c56f1b354f1e3388673151d4f16072857aa7870e7422753c18cd20c542c98664a63310dc98c53b18ade4ec28c9c06723254be6263865525f2142a9dfc4f70d054ef610d831ca777064486e535d8b724d742e053b989a2150428253b78cd20b329dad10b04614ec62a393b08a2b14543bd8784a767015c05a53b1829214329d7cdd924d94eb6180877ca7570b6c32153a997fe1a5c59c53a78b3219929d0c65f27414e961b982e105214e8e2b781490a154e8612585e0a72f087c38f879506464e5c2d650dfa1be19fa785c56709a61414919839d1e154e7e0988dbca73b1a5c4a5539b8b1a180c2dc5399a6be07429bacb3d26ea29729cbc3af0262142a9cace1b06494e4e33590c2a723159c269938f80c20174285538d861e1992969d2d305214e2e34b8bcea7131a5c501481b8602206a729ce531de54e1e2648ef587763bd4729ce530f312f862648be0a70b303434b8b4aa2d315c48b453838d1e4e06348852f16454dfe347869116754d563ae87a91c4a4d54232537d849a1782969c59325a54dee2658537077613ba9bcc06107ad487e1de921e9d83036c07282f69d773adc76085cb1d754dde32c85d8a6eb08842f383011d054dce6ec9348a6e31a443478988a09309c48244d539aa613d29b7c4c90d454cbe9978798a6db1c7c9b5c21b26914da63cb8cc2a6cf14a434153658cee0c048ef8dbca6c71c6c2c59361860219dc351518d8b82) (ReplayFast.packedGroup 6 0x1624597822109960e0c40dca5d0ce6206a460c691131122f63d3876f131e15d42be83090cda0f741bc93050d2216241668b2f148e50ac26583bd0cfa4cb42d381310f220cc48a293bb224d1e9e2be83dd25791dbe2be83dd182a275c46088bd07062a8c3b78a3f04424fac2f18b35260d1dbe2be83dd182a16245e7898f0aea2ffc4eb83790cda0b345238437077a1dbc0c890370f0a1e1c3ca93548edf0c249f38c1506e6449c13883310c3a04c43d3876f27c115f6347857c94071a4c602457d87ba1ea41ee898f140615f434986970706281c5aa8a6716ae08841808e870bc621a44368b358c86481c3204b03a28a50022bec68f0af91ea634b89928afb0c24336857507ba0de4982869727520b342658b0f0f5210dc1de857d155615324c7c3dd131e2c0c98292bd260216241c18b350d224f1c4c48b2314ba0884264881a966b2fac2648b0b954650b49ac4b03931e0f7450193050d1e1a5c9808589165a264c26482210706299c180943094070f74957498f87ba0de433683092836263c98282cd148e4af4501869113ae051c198821d224e38940c88791228a4ffa501cb3f16464a24a1549c78f261db46b293fd09e1263ea0d83090cda0f741bc92af0d1e1a5c1668b39165a2d5458792890f5126166a784f28ef70ef41dd8b5e8b7b10dc50143dd8b7a45644c283dd03860de4a058ba3181216f42ba8bf7086e2dec9ef89cf178e0f441db8355146e08cc10d90188b7b26141ee81c306f22cec34a8c0b28162e8c1a98a9b139e30245f186790ef60d5451b8301131e2fdc21b84cf0a8e4ec48a183af0b7a301a4c7c98f0ef726141ee81c317c60de4a058ba306a62a6c4e78bc706aa28dc5bd83b7225e10f697d877487bb070c4c283790d2e502c1ee857522b2271a1eec1c3130a0d4c34b8a5f06aa27fc18083790d262d24a058b07168e2c9457a853116062cc421b90d314061e142c2858b0ef62d1421e860707ba1762581c697130a070c592898f03861a5c4c2837928162c5c581923516612c0e0e189850d2e2c5c1bc940b160e06842b59425214e2bd404983b7225e500c23349c7966248d458b4985960615d41aa93f1130a070c1a993df22b2271c4e98b0b1795271e8ac8b9f166a25a44e389b507a2087c5d34b35a2b22e7c5ee822107a22cd45f3879b0e4a2e9ca134be79c4a50da59acb35152d2f768ac8b9f145e288c1e8821d174f0ef421b823320312e7e4d3943517222864110872116421e5c0e84b998a8e1a0a581c66716060de40504b35945e50cc1109349165337640e84b0386aa4fc44c283531606274c5e58be716172e9c51d8a9f17f60ef411093490e421c8c3cb877310924d9c9214b0386f250e41aa81c3130a4fc41a993df0b1250bc11983d116522c0c4b489c112ee087c5854b039642162458185290d06178c77987910f321e8c3af8b35086e503c80c4b3597ba14b45ba4b039642162458187a9086e0bfc80c822128292ca653d8b5b1432087c2fd93ea96430ef45904b0397ba2e7c26483bd16052c861dd8b5a96371a0c2f18e8496170c042c484c928612c0e10e84ef25e207424c2c66706f202844c24aaba0f21182501c679099e44ea4c7c56f09a64fea4c2c355287226149f8869703860d4c4c785450d06178c5018b0b15562cd2501c6971406132c4218aeb0d5f0ef421b8ef30d5e1e42501cb0314b627ec10f93731c49263e9ef86971636263c5858a03166a2ca4110852b17321f2a58dc6970b122c8426583d1255a2c6ca108233043e50ec1de843720312c8634b8b0314b62c844fd83bd060214aca1ec679283d50ee2fd8aeaa873199c5314b1b8d2e210c30c8aea930b4fc434b8b1b15fe26141a98a5706aa27dc1108301063a1c843cb81d107722bb25f3c9d3147608841a98a9f26921c8c3b98ba70aea2f9c5e583bd225e2dfaa1bc1d107722d92a1aca1926a629eaa13d427144550ce5cf83b916e950c633c91df269150be5e08a2317722a0ca1384cf285b19e418091dea8572cbc3d48b04a85302bc93a5427936a4d4c541542583be508e0c081dca82b28bc4f28a291446284426786790a5a0eec3db53678bc64d9a769c5f51da5504e3a78798a82315048ee513ba276434aa05c57124c1501611082e905494ff6098821706614fee0a485470a0d0cfe19f93a4a7ef1c643cd53f18cce0b3297cd2f90f714fae9a48dd91ac94fa61108e86a7cb0eec96e53e38b1619dc31593dd848a17329e5c03509c54cb627992f11de54b76a059400a57717a493652578a82450a91acb0715ea50245a350a7960e12a457a50498f321d3c2164b998bf62be2555caf9131e14dc10e87ca8f5310dc1de9243228e1dc40c887a920920dca429c3a107a9210e29b8ef48f970ef49218759a5e216ba30cc3bd1ca516f62c5875883870de42de87cb061250549f28843276e4f2c33493071b362aac2b581c9038607340ce83830662089c42993dd006e4aeca0b927b0a922d8c0c790fd232a036c08584510c9216dc52386192579291e99288938d222c1230cc3b72156429c22d8e708b7b4f2c42183530c322a0c9db8b911796224c1bc8b150d2a2f346cd94110c1215ac511868317820c042de854503222ee49f484cf063a4b7486e461986a6210c9db93cb265a0d5452386090d0614a42de8545032248d45cc8a19173e2e9c4d38b0514f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4a40b94495892a4f0aa4ec01d2939528e182835ea943021c0428e18a93f06dc4aa549d80660f52a4dc03500660c641d0525581f64952a4cc8f9048a251aa4bc58d0c0a16eaa4ac20b05be0932200c49b074610028ecc40b23b1524e1ce8b8ca923111c7f349af826636f24d3c48909651fb62a086828fd71fac4d3424b849608c23f5c7eb0d2626ba3f5c5e30fd61fb459a548f86ea0cc21d5c65f0aca0eac5c6548d8ad64982a45c5752913127422654878b2a176aa42d3210c41414626e85268ddb0c1482886ed0e5e0d7aa41c06120d91a7e8a4854e809b0e4c026869ea903147c108547f8baa43c2a25c03d023206c40798199289601ea901c10b00da480aa3ec48f072e0fb2149c293051e084c310547b824a4892a3cc6e91e2a058aa3bc58f0c451d363b6874ca8eb36f46a7926a8afb087c2be45cd8b2a420a123c2470b9922d62b788b4a26b064c89a5473881242b2a38c3030d4551be1828338a81744f42df53fb8d6a01ea7cdc0431f3540a6059902897bb15ac5ee52878ade4fea92fc377250d3eae0778faa9d9f03b47674db58ace497a694c0891b6920ee0338d288f77010c41d474583ca502a051c41b008201ea009c745081e44543dd8013000a028a177c08505dd51b6029915ea8d7165c1fc54698f2616baa33c60328cb481c3215463826646c2a30c37b0d15517e02f83d2a8bb11647f7545b80b6017c0eb54598c4643842f05457811602442415455811a02442b253e79f4e37149f38de2a8a705c4a28d3f70a4d1f1e97d87c6a87f4f6401b813b033a1374a1f544f81fe02e2a26c5c10b7616441e940e181ba0382a25d1850d6543a626584f294d729ac874544989a6135c39654478b2608942dd52efa5de0a5aa22c37f288715c46cd541b8b26506aa20c4db075950fe0b6812ea06740cc6f1825920c950ee16382c905e60a5aa19d4330c890a9613a82a4a84f17c457b4b11962214bc29d8aee94ef11447608a76a84327d41db89f2a6770f1c26a850aa007023404783729c833904806829d2005401e2df805f200d41b60489426a00f508499d4e5b9cb641b4733829f2021396e803829b0542396a803ce45053a401aa1bc0d501ba0bdaa1ac2d90525136626c8664a8670b6431154318b1e4c8c12a8622a85f01842dc542d8c06190a8b6d16d07a54eb69218b2e840f198410393aca85712fc3224fed80623fb2a13c39d006d2af655e8ac30a762b3255ec5391579114e229859128430e742df541b803e00d499d5415848a2f22a07c165001a1e3aa05c11702c9500e1708296a7ff185c13c4b7387521132535cb730a7a29aa5d3c6630cc22e9a9fec2e3049d4fde24f83faa7df110c23e53e7880e373a9f0c56b09c2067c5f0cb8d0ac915462a88be117894f1e2e5880c94ef4c842284a6b94d629c429c8a76a777040c3245381a5f619923abc6170ead4dce10d826a957b14f455e536f843646b20a0c141006d4d664cc853913294d56185830d006d4bee18892faa477016c91d49a19342275c29b89bca37b045c8de52fb862600da95ec499097d4a9674e8331061600da944c4dd0626199291ac72d03bd44ee0598e38a1d34fbc54550dda14e2bf458f85371685429e9c0853b0a722bca363c06b0d8d048609081230cc941062b790410a0d41e60f980e6a05315c4241501986060c045264ed58b1e420a742d1b32199352e05382c4981307343454c058d1a2ef2588caed0a6a2c425fdd27b031d2f9e7b1831c97c73d146a5840f1e812f7e2c48ed497bb06842b24bcba00e40a430b9034974f0eb49ec4b4787360ff2594c7c50cfd2c2e26584c917bd206e18093e88cfb0ef433e476fa7ee0aaa2f2d1770bc919f61dd8b608b7b0ee42fd8e628aa3132c2678bbe87bb15bc28341c38aa2070c2de83dd26fe30322dec68f0ede15461ee8551260915f6594831c8aa32c2c34885510cfa15f42c485bd103515462a88309168d2c2e2de83dd0cfa15441848a3f161615f233ec67d0af916f62de83dd2609230624682d501a516f6347857d22b215f42c48551061e197417f83dd0d2e2cb453382cd264a19f42de93a88cfb1544331856f06f206842b28577029215bc28581df08e24a922a8c3dd260a15f4460867d0aa216245d386911037262411091590d222cbc1c18b23099e206a5d3c57d118219f42a883dd161745645ff858917d60e0c2678b0a973f19944c7c59721d119f61ee93050afa263c1ee8b9f260219f429485890ade19ac348855106f2055419892330a0e085c26385a90f2245141bc912703220f7459782cd21ba291a5cfc5890afa263c1ee93010aa20de40aa8331042e1a441c18a5d0ce617e486f85a896bf0f0c285498f8aa20f744c78a3e96af00d411a498f8aa20f741bc857d02aa0cc489381a117fe064410b866b182a45645f584cf131e1e448a290dd059a2eaa4c7cd650bf62e0a2a8c68f0afa45641c183dd0aa2263c9828b470afa19ac1ee85890d2e0b345968a67264a0c042de4b4787ba4c024c7c57d07ba4ea4460c1a106f219ac269833e8aa315f434783dd260a0f741bc81550662449c0d08191042e19b42c4869727520b345878437118216a43c891450aa123062fd8afc917b4dbc3c847a789b649fa2bec57d03864dfc2be876f83860f749c2457d8ede15f4460857d117a1e9c3b7898f0aea0f7498286912602) (ReplayFast.packedGroup 6 0x1bf40ff8c3c8dfb199c33486130c8a14a4335866716c61cf45df866d070e0d5a288c6850d0e1f049eb92a883ff00f445180492a2621cc336866703fe322408b851119fe03dc03d86b10db2499c0b345118a52196c335866716c6149c24f810f0e7a130c954864283ff544c02488a30a521964333866b0cb62d8c293849f030e07fc61e8425083e33fc676810f0e7a130c879864323f2176a0ffc0492a2621cc33686670cd647242948b630cb6149c24f86690d0e183c30985d5246a144421281ff198a32fc08784bf0c7e48dc23b80610592329c19d85370e3907fea89804910e619b4333866b239248d428884250cd2183c2e1861303d243741ab833319c607fc37e911504ba0e3408b8166871b321431f8c7e83ff096412481ff04ba0c7439d838c99c70b5c6718d791a015456659863f19551446294865b0cd6199c5b185270cd2183c2ea85c30092061c3368c25185a30fc619811705ae48dc1ab8061066630ac0b381f90a2148d6294865b0cd6199c5b185270cd2183c2ea8613030e127c098866d075e107c20b8c2d1872043c39e84bf1f3a18fc6188257185608cc94e9163205202cc91a551382f20122a88c6690cce184aa87c21f17a5543651b821d12d101260248bbaa70719a433583d08677087c10d89ce809304c42948049031e05bc19d8667270614e4a82c69716594e0e09885290092063c0b79383067553ee2338ed10b5d4e0e333938317d54ade329831ca55f087c8d1433b8a5204c4024818f0676199c33592ae99330ccc5ddc6670cda0d5a38ec21b0cd219aca82433b82b6199c335866d179e2ee4511950302de2a0c180867306761c743944b598cce19ac5b147bb81e601ea024c7bb0091288636e81330dee49523ddc1310d0a1a1c90b81e10cce19ac33691c902664adc4a5853b29f1012645185290d0a19a4333866b0cb653ec5108049194a05ec29392170c26183c62385d5192e1eec386863f19363284242841708be2d623ddc25719310126a7d817b2a0615fc45192170092316c67f8c8901da042c95e811708ae1eea510c6690cd619b45dd821f1441012634381310d0a485c0f086690cce184ca81857f042e19b40248c43190a06dc31f82c9119d0126a8180490cce19ac08b87450db645e409b81eb21b953eea7d950b02f631ec08b87450db645e490b8c49008606dc09b550b8cda19a40298237040a08cc343921721fa0b12a7dc5290cd2199c335866d0cb632540bd823300a608dc10294fb2a131a1c95392170589541e31f8612aa0b087c4db55038cd219ac3368bc7043e288aa80c061046e53fe01a83d6a3fb47f4a3e54fd8b0e45de8bb85a6a9f7149c5b14ce385ae0b3c67154f996ca04cc49054f781560b22a7ac47707a153ce23883d8a9e311dc7e554ef8b0e4d8291ac6870d0a077c2b08385246953b6333866b0cda2db450b8133124d2c463488b10a9d3252c0998bce977f2efc7ce52b597a64ad4606530f8a7653a25b3cb7b256a2d9a39ec6850cd21964335808f003600bc045809101aa037c39e862707ae4c3c25f54e98a7a2f1aa73c6690cd648daa72c6971821538e5518bef8d2e299a5dfc65b00de01cc2934b718d2e2faa451d4e5177e178c334866716e222945f788a30bea2cd45fa4b718cd214ec2fc8b70977f199c33594e3177d539629494e70bc653942f585f90bf617d4a7451ff8d0a1a1c8ff54eb85ba190aa74c1310cb2199c3368a17110a2e2c5c78133124e53a40f985d90c86176c1fb91f8a9d31a1434386670cda078490b818f02de0d5aa73d4e50cd2199ca73853b0a6e3032a73c6690cce2e24a7285390cd22deaa72c6690cce19aca728bd30c022d9aa72c6670cd617e42fd8b6ca9c719a433585f917755156a2a857aa9c30a241468234a7bb19dc9ee54658c1251949a35373a53e190a8d9d1b326e5537e05382c8a9bb44242f054db8cd60dfc05053eb843e4faa1a4c5e129ae0d2433254d98a364422a6bc2e31e410ea61d4855d08a95356142911ca9a736342099020a227007c88954d180ae02f2a67c2e306863c82a66c56d079214123e3c7c7006d519e30194670c813ffe24e8eae91873ffc4618d909fff3ffc12e825920253ffe7ff82632089532e032806700d635326a0c1e703c63502a64c4d1298f05bc29354c58cd6159c345473f8d120b121e0c39308761cfc1e0544f809e513aa61c05924a553060ba91dc8d5f132c35754bf80be14123bbd12d09921dda6afc4cf1abd158e2b18372a97716543114f6b8ade142a7b0c1b70362385a3f5c29f08ba1faa759c677048a51ba718c49707fd322e1dc85a6988b38c464581b7188938c60da81b1188d387670e81b5036238c270ece1d036e3d82754cea91bed3a4e7498dee9d4337f475081b31d653ad674c81b31d553aa675681b31d353a4e74981b31d513a8e75a8dff03663a8a60ccc192975290e00e90fa93cf06dc0da8f6a92f3086c10e8a4292bf257c4f3821b12f1257e10f821d12bd30662f885f90bfa3062a5ec053276952eea5d8c1d0bde306aa5dc5eb0bea307a835c5fb183921fe30b887e83e303b40db86e920d607c272cce5901cd52e612e8e50a96f00fc03d54b58826402aa59c20f049d52c601783d482cb046c0b254afa2163ee2a56c211051d52ae24e8f24a953152c0d354a7842244c22e9c5d30cc9529601d807aa787)) (q (ReplayFast.packedGroup 6 0x203424f8cf0984f03dc079818b19411cee012802b240916962d2811d0cda19a494e8cb51776172612c8343198d1696012802b0cb614a45ac816d0e764312299c4b70091047600e82f521f6047225bc6670cd619b425b85a50a5614cc51345a5896e199c3368ca52a0512de3348667096e540c297821f181912de33486670cd614ac299950e837f06fc2e385c919ed06fe66585c51981047608e8c390c7e00a431f8c3d0cda19a494e8c2b003a00cc333866b07ae30cc2d28af50d222e2208ec01d006619a433583d7096e047425082f5053219046198c3f091a2eec0b58c25066619a4333860f0b8630dc61a839107de1d0c3a386bd222a13048c38c21184e06fc0fa4c37804a00ac333866b2552062c1fb887996c630ea25bc11d003a00cc334866b07ae30cc20b818b1875047600e8bbb02d63094199866d0cd24a7461581150066199c3358c29023a21e41eb860f03ca464461985c3187e1b8420186a5186a175461682d703f2092208ecc2917760ccc17a81150c7230dc08e811f184a309c0f391910dc61da409d8ecf01f612dc2bf818518753b3e019801d0cd219ac22b83d9016e30cc22f8c20986f30a407d866d0cd24a7461582f5003a00cc012802b0cd60bcc31c8c3f091a3b3c3b184b308ae0f646198459186d3b3e61f8c23004a00ac14c919f0d7a3b3c61082b1185e0b540fd82790c2e30de61b849d01cd32962978a3e8d8b1b142594c9f88b606dc64f404da9da17e47d2402985ea21e40268ca5005233fc6748cf1082a1c2461c4029809a32940148ced19ca104420a8f2e805319a433582f500520f4425c847723f63e7e33486870cd60b1c69293789eb71b0c26682c6994b3294011807316693296026887905e633b467f8f9f29cd013643c865905323d6c03a8065083e10242108d0319ea33fc5dd833302fe06140c591c318ee329408b81631ea6445462d82b10576188c6698cb7242a021c0fd804d19f53d6e9118c3d1eb64a6667a8405031a340a911c41d080e488c61a818d19e5488e011887905e63d6c3de8c38a42b11b49894d25806a008469251c3984a10846444fd59e2a05a27adc87905ea0bcc87d801b00aa3d6c3de8ce89eb70bcc43c82f521f6006c7ad841d1faa063467e4fd5a1f63e7e00d87bc9eb71ef467f4f3f80b6539a797cc33031a33aa76ec6850cd219ac1e8806109020e741eb4e69894212146288ce526261ecc22d8ce6916f0b5445b4d21a53e5254a5d4b6996d224940998a149a2b2dcc22695170cc934466908e691a2a097c6884e6984c209a47244d219cd252e46904ea98ab206a2753cf2f1f3e35fa750c18d1105386608284792579375e6eb8fb304c235ba6ebc26704b635c26cac66506da189a461cedd118634ec12e8eca9a5f04ac0d248c39bae097c6964883918636546978883118636546978d849b2b230c132826704b63652441c25f1b01219620784031b8d216e237855729551f9e00f94fe81c7221c0718b348047178c01187e710b621943488e2b10c121962f8802290b7008c2fc885b00451f9e01187e70bfa220a3f3c60100451f663ec87e69083197c2ec47ad8d221eb23ecc7d910ca21444208831106f09d4048808b011e023404c8e571c3210dc0c988368dab1b547504e918ada0f24a2b4e5f8116023c90a4e59803600b411b485b8d22216a716c09101161202715c58d0bb6471499140238e1e037c017802307f2178c9ad4dd784c209a47614dcb811600ac00d808d284605622eec5e3082a470a011c5dd00461c3a6d4c08b011e0b126d1cda91d21225e7158f5b036a3a9a011c353004647ca3edc0df1a8e15042bd40238bc61a0c130802301be035406e8e590116023c0468da5030a062c0eb8da3223a4a6444b87da9b47037406a801b005a0bdc1188d2f84c209a41338ff29197123c72f48c59f72075a3f9d36f24320a922eec5dd06a61fcc46585f31109225e6978e93036220a60da8e2c8fe720a42f18dd68bbb20a42f18da30bba50dc4148e6b094a0d5c045808d0bc61a0c0c2818b03ae21743ed45dd894a17723f4c8971d5117762ee91f30fe636943f447f38116023c46347e9803600b411888c50fe617cc3f445dd9052037401685e30bb92316045808f0fbf23143ef8d0f053634523efc29d053e36122eec58d0bb91f6e3ef85f30fb5368e06a802301be037472c8f3e918f0ddc16248299052129606a84a490fb06343414829918e20a443e85c50b920374016824f1b45369e0d981ee9b4b023c04683752445344e1a185de918f178c06e802d2312177a462cd131b060a846d248298bc620a446288c68bbb09342ee48c7811e369c0488dcb1ba6176430b8595119923161a980dd005a09346cc801b04b62312414c87d118e17ac06e801b005a093c6cc825b048a36244148351046d231e2f588c6918b3f546c4487d918a17ec43e5311a622188aa8bc03500660c6289ec56d079244f48df55138066137c0d28fe69daf023c0488ed6a57f0f3c95f525f85120ddc92f9505858e4f5e08180b6a4cf164c11291bea46b1a3c5914ce38d1e1a345504c7f8d1e29725dfc6690cd6335c91b8cd89147103c657473d8882188239dc49f0a4d1c7633386fd8cd615221c6c38d1906320407b880c8a2354145f541ff8ac215ea024d5130092228c29481310cce19ac32d887316c6149c24f81870a22) (q (ReplayFast.packedGroup 6 0x13425080c50052106c37c860e818b013407b80c3023a0ab469286690cda396408d82f30c7203140bb86b518a2028c35c87690966121c24591b904f51ad6061811d055a349402680c502ee03dc334866b0cda18e403082370406312c62e848d246e12cc62987650b96465c35a91e50f6905de334866b08ae05dc266c06107b105de22b80f70c72314461b80a2818b013425080c3023a0ab469286850cb20a64062848502ee116c22f8ce70c462e320bbc0f70e21031607b86690cd60184372404d818604741568f9f0cd219b408e8e590186046c17984cd009a031462b8c5d092646e47ce40c5899a0134062811b023a030c1568d25053205dc38887cd08ae06bc5c6916319d2117467c44cd823a0ab406186850cd2199c31c80290c1e18fc2e194bb0df2315c66884851a02102416a875719e10136061811d009a315c32c863f18b619a43368e5905e61ef42ec84cd037d013614c80eb0e22030c08e82ad1a4a19a43368e590cb20bcc22b804d18ae314431f804118b6188c62e931d18aa0e4c03d86b10e8249f43de8c52809b115c061811d055a349406682990c7205dc5c6804d08ba3334677803b00f61ac43a888b6809b19ac3368cf90c7e33ec3e681af1ed201346384177855a1964311411d8186046c14c8c49023a1f340d7817722c632ca0bbc0c31892047407582990e22117c656811d0186312407586690cd60a6431c83d108ae32e43d9848d0d8904760618687058e1a14334866b05ea0b94014863f2a2a106c2078cad195e46e41e88481093647ea061c2bb023a05dc061841b1e7e32b2061c177023a030c15d82b10cd219ac31c8707015a02cc91b88148e0f05dc08e80c305760ac431c87070162016c40accad195219643118cb92626123465883930df51c1e0bb8073023a128408d86850cd219ac17a82f3016e48dc23e849b20551bfe2f18640871b015c0ac404d8cd219ac336804c82ef047415d8caf081e122c06182b1195218e465c86ff02ee32c430b83972706115c1c684b282ef016c334866b02ed1bfe15d82b1195232e408e8caf081e122c061808b02360bcc31c8cad07221bec65886ff00e24f1c65346ff893a09ea37dc459134e185c1c6c7630ea610ea08ec0c305760ac465482f305ca32cca8a838d005232e416a811d195e124c37d411d81161ef2061c2bb01160bcc17280c3018a03dc6599515005204743de86fb995a32e465b8639195e0e4493e85c51a1a1d2208ec6690cd653d208dc2f3023603cc0758c95236e311a08dc6690cce1bfc08d811d0052183c37d82bb195a32cc79f88a28df71a14334866b0df232b465983d1084a103c2408cb529b232ba37cc6850cb20a641568edd0c4633a42428ccd19de103c16a8ce51cd2175498986bb197e339c38381fd27fd047608d86ff0cd219ac1798299023a32cc67491b7055a018462b8d250dcb2054388411d82360334335866d0532047437286f9193631443e681af036e3da463646f98cd219b403082370406009c33582ad1a4a0f6422b80cd05321bec7b48711188200f403d86b90ed21be237dc6690cd634941ec84570cce19b414c81af0f9a313462586f90eca1bec91b835718ba314c19987d08df318e425984870e751b96335866d192a32b462487cd035e06dc632819980be056208ec11b0cd219ac15d8cad00b604740bbc39d29e5047608d82bb195a016c06686690cd619b431c8cb1023a01ec01e8c6502b202cc1e8411d891219a433586b90ed212cc22b83d082371bfc17982990c720104613811d057632cc20d807b0d6a1ae43b2811b134e32c208dc2bb19660ac406686390ed2127408d817708ae12cc2468cb882ef196431184508237152c2b08c8d03c619ac336807b28961ac435b8c650dca1be402b8159035e49540cc8cb5023605dc63d411d85320bcc37f8c2700820ebc3428639090a047462b8c4908360ab4692807b186f1ae43b48c36934f11644d34c378cb23174311848d171a12cc22c8c54823b03343348667053218e408e8029083610243078cb31a0233c42e182ad19a252ec16a8757a6261d5c67c411d808230dc08e8cb2986f0104335866d00f61f3435981af036e1af47b484c118e5309e0208c95194246dc20d8c47023b047426046ff8c7e196437f85db0bb201c424b873a8dff18fc01486690cce0bcc37f84cd049e32dc65c8035018232bc2e28c368dff0e3431f802905e6309c8db82ad1a4a03040df8ced177634146648cd319ea0ccc1c884930fa2172c37f41bf8cd2199c0df8c37971617e45c24757872611743ab4c27996e0984653438d8cd219ac1c683d08e7719a4343866d05ea43148fd85a581163964163438d8c7e00a414c845708ee3e7c1568711189104769fd86be819b16940bf866d0cd24a7408e85a505e6009401590c50e76309c019801d0c72033465984870cd219ac1eb8cad0836028c35c87690966116424e8cb0819b0454334811d0b4a0bcc012802b218a1cec6138033003a00c43358c3707ae190424386690cce0b94307838d019a1ac4a5b82590146103c65f85d519c9033633386690c1e121c36c875104b2329424f85c30cb218e49be83332322033431a4ca58b8633bc665880d0baa33da1c6c5c3071a175412c8c7c986f04742d282f3004a00ac862873b184e00cc00e84870cd2199c33583d719d2099c67f860f0b86) (ReplayFast.packedGroup 6 0x3802383c25d1bdd1b9612e8df288770e8476f417d8e0e03ec0358489011205f46f987110e3a1d948cc81e51bce10ec08d86e4887718f4700417d81f60e5c244870d02ba10ec0f281e31bce37a40be8dfd23b238043b2919728fa0fbc28785cb24f60d361a68dee88771c340ae80fb072e122421d83ef232e1d948ec86f888771c340ae86f901f60e5c0358489011247643b187610ea61e3c21d862f1c011cee2e58e008e3b465ca3e818d1bfa144c0bd8de68e230b44700470788161be60c68dfc8dcb05f46fe46c59bda09946f9427981b604246f9803507f617541328dfe8313103c2058d07031237f200ac2d504f20054318438f893a0ea20f4c3331be249cc6f440fd84ae09746f68d07001f003c9158dfa801f0b5c2e5849301fa18f412e8d07031a061c6fe8deb0236102c3b28767232e1e341f78631071e0e5c00786151bf212740f4844e892b11a424a41e983d207940f18de71bd204942b0947b0e5a0de493a400f801e0b4431e80fd091601ac36891eb0e721b1431946e384c637b2362c457072e37e41c7861517191ae612f82650d6b37bc359d1c51bd903ce0bd817f1a0e104c6fe406f8d66078c6f4927b0a42310403794d71bdd01be93d852511d637c46fb817b1a0e05fc6fe84130a1e38040378335001238d2037c4930b96021c16b806f00d231041f782590e92465c3a58ded0d4a1ae43e8833301e646640bc880d00f637ac6fa803903c637a4046812524f614848858e13074200da079c0f30d6705e46f545c9a34e46ba299c37f014e0782260c507116a49a225bc0e7071b1264322429b8536371420790aa8537100c2048ddc84fb4dfc9c241c58f52275a0dfccb3195a117c624417782ee0a7c14d8e0882ef380c14e8f1282d315c423e40c382ba3b92014c0291de211746fd402988be11646fc4019803200a40618c290302062c0bc8c23187630940248513186a01cc0b440c3818600a40c3818d18c6013c6514169893e1cea014cc990051030e02882f521f500a601486670cda0d0c1ab404f8092143c5ac404d8cd219b410182368053006414c8029185a060c0bd8c6718fa3d4c90b8c4a805300a40268bbb02de1c7400c8bbb02de199c3358878809b05ec014c029031a00a40268299009e060c061404f809e196c2938b588053013c0268019053218e46128c35184207940768f531846061461d851302d21b8c3a58769023630e431f8029066a30fa08dc48b0afe102c25a404f809a006434286870cce19ac3368299009e3094610808301da3d4c6118dcb030a30ec08d8c39187e0b5c246918f0a1e2d8a08dc073240d013e026865905ea060c0c6804f0c7e125c2ed90fb019b00841fd404f8532030c0f486850d0e0784333866b009e15fc0668c4318be06dc02489330a5e252a066c069053207940668c410e1a4a9c63c8c6d00720b5c22f9110819b0bd414c85331ea6465462440c398b2321c7a98c74809f315c6398f531909013602680190576013c90b825b1879013e90b8c2a809b0aec1588019009a013c615404d809a0ac40bb863f0032030c027c04f0199030e6128c2f1872030c04380fb091a06148c784b71875013e0279508819b19a432c8667018b178430740c3984a30bc61c8c2303ca021c07d848d022e1a82026c019242e30fa00cc0cd0cce19b4026801905620d5c1998343068a030c08d863f04b203120bbc2d305ae3352062c0f300ca32ec63e80c5198a332c04381e5222a230208dc0c301e619b43338357068a0d0c1998019009a033401494b70d621b6412c80c58cd619b463e8163230e319c64781c50719030e336866706ae0d0c061804d04b2325a061c66d0cce06041ab804d01860d0c12c8c66818719b4333818b06ae013429985c88033013401f80c3003203dc03d86b10db20314333866d06ae046c1998c4102ee062c0bf8c4702c6310a0bbc11b188214cc62c411b8cda199c1ab8333030a05d40c08c59188605dc62340c585ea030c14c87cd035e006407b804d007e01ec35986bd09821c4435886d9019a199c335866d06ae0ccc062811b02b206140ba818100be326c6758c8102ef12dc08ec1e502d1046e0618299003203dc3888457009a00fc03d86b30d7a1304334866b07a231b2062c1af03ea327c9128c448033030c343804d042e0b1c04780cd0cd619b414c80c5030204740ac801902361f3413e9207194206cc649411d835e1f3408dcc570c7e099c62d40c581861a1c0268217058e033414c80c518e631043e681af0236458c631411b835e06cc13e8c60818b030c343804d042e0b1c34282f50532031408d81e10c7e030c343804d042e0b1c047865905e61ef42ec8f5b0cb21764335866d037e2da46828cf50b96332208dc63f011e196434382f3031605e43de85d91eb606fc6448d0319ea144c02440c598ae1f340d781b703ea3282061c687009a085c16380cd0d0a19a4333866b005218fc30780c318ae096466280710baa082ca4a8cf1066610242098ce919fa0f4422b848120da017c639834703163214a3c8ca08187199c33480290c1e1a1c0268217058e0a6420d8425081e030c33386690c1e19ac12c80c50baa52546798ce506660f441a381850316115c6418c6f28f23272062c6670cda331c1ab818502fe062c1998c6718fa3d4c64b40c398a6175412c8c4a809b19a433380c3023a)))) (q (q (ReplayFast.packedGroup 6 0xbec19a82591bf218e43a48ded0f1a0ab425a863081f7000c6fb812901fa37ba07ac1291bde000c0968df681e703ec07b80f51bf603cc6f940fb800637dc03f8de70a1e04a46f780071bd20454012802b01f607940b08deb030e341c0078e011bf2172c1cb816b1f3a37ec3da8747222a2da20b5c0d901ca15ec0cf81f481f704a46f780031bee03ec096c2dd1be603f470040fb81f604b470040fb80fe379c0948def02d60ccc0018df70a2637f40038de900ce1f4436891cb0e72467c39d823f01f637cc7009273071237c41ac82770c6a0a643a840fb84ba03ea0b5ce0100fe379c3e881150d4204b60018df7025237bc2e580071bd200cc043808910be37c46fc849d0ac2115430f85e082530b8c0189188801f12740ff40079c02001c6f780031bee04b40b58df3001e04a4683416b85ba04b606980031bee001c6f7843900fe379c0038def000637dc24981e70fa2021403386d10e961b3c3c691cb230a04b42e5811500660e241ac86350c6e066c31c86150a964a4c68382fb25c2036c6fd845523da37e2096c0031bee124c03f8de703ce02143e881150666034c35041258e3a37da003c0031bee00c417180d3049a0ccc38e800681a7009401580e901ee039c24c8dfa800f01fc6f3808503ce04543e886a08007057c683807f1bce009401581251bde000c0f28deb093e4aa4372400380fe379c00181251bde057c68380d3000e170c19980670fa200cc00e802500563104094816b1be61ef46fd838901ee4f6413082591bfe37b42e886651c0204b46f480850d9e1e3431a86370c72185417c8377252105ae0af876282530b74372412582be341c0038003066600c42ea91b51bfe09a46f940d381a6057c68340d3890e001c0018333005600c406980d9024a37fc13482611be647e46f741258baa37bc700825d091a37cc3e68dfa81a709346f7825d01a637ca079c0250056481a003c03327ed000e24f801d000e37ec00190ed1a0d000e0018df300660fec12e8def0baa09a46ff4003800e37ec01983fb07f20094001811123f62302003c03307f6170c1fc87d101ee146c6fe815f1a0e04a407984251be61b8488a81250d4a1adc6f7807b000e0922094c03307f203cc88a86b70e0e03d405182691bea51fc6ff412580060b6c06940f380fe379c08a850f02cd000e16e807f1bce1f4408a8033004a00ac62080e70f7a1d5c074810d1bf6341c6f581e523221a8488a808500061adc6f4807b025604b421390cf1bfd034e2448e0080ff3804069807f05ba37ca03fc07f1bde03cc6838031024e04a462082691bfe0d1c2e9825081e7034c06c8a4280ff034c06c801d04ba03f4683807f1bed003e12b800f1bd9034e01580f302d637bc09481270066310441d8dff01a6433c6fb40d38056009407980e701d205ac6f78069024a37a404287d1022a00cc70085cb01fa124c6f98757255204446838deb1bf6078c06986cf0d4e480436f878d1bf20d640cd854b0c6e185422a40f390de03ca451c49d1bf121be0b58def01ee37ec70084971bee03f46f987cd02f6341a3e6c2610f9903ce079806f868a01ba079c49d024a37a404287d1090e05ac6f780691c0246648cb8df9093e37dc2e5839701e60fba41dc25f04c237cc3ab8d068ec70974683416b82d61d8a3e8c7d106861d4a3e8c75305961d8e018824c8ec309646f647539bde0b5c70044b58c2e37c2258c31127424e9a244c48d092612446fd8df71bf202443de443981fa37ca1f6c6170c6d0b5616a93fe81f31be403680f91be6129490340f9a2d6057c6fb8df50722101438881871bd603e40bd8de703ca144c38e825b90760fb20afc15f004243b401092a71be61c440c38deb01f20e8c6fc8089073637d41d28033188237ec23f8029091206346fe857f082e12c443787630ec21d4c3c7843903ca078c2a58de71bd20f7c2928173262a1cb20afc49f030e37ac9fb83f90a1e146c2928dfd1bce057c6f785d51c0237fc01186c504b612d46fd425b891a096a362c2cb05a2228a25acdff0046042c8ca91f90d89096e0f2806701ee15fc31d84230f6612d20afc49f07f214946f3851f0a1e31043e88dfb04b603dc0af8dff219e380416b82ef1c2637a2451c7571be5096e3e888a282bf096c12f8ded21fa37ca07dc18d1a0d03de07b80fb02bd309e108829681eb03e407a815f9bd6061c6834027841637c404382031bda379c61382e303ee170c6208027185e37e40af8dfb0222098c6f94c2f81b6082c1068599274e0ea631183a8804f37b46f381f7005a009c00f80e7093212746fd8df902be43ec683415f872e01ac01f91ed0d4e1d0c0af869a984f082c6f882d51c012da628991911bfa07940c58dea80e3042416d8dff004601c459a82fa96b300441fd48eb820e1c22460ce01092612446fb8df9297615d489048b78222228e6fd8879891a380240ac5d70cc91f4608591951bda095c12d8df30f9b35e46ff47a980a637b412b8df302f604240c38deb031a096c6ff806900aa37d470082d70f5235e46fd47a99bce07946fe80fb0f52105c2bf848d1bf2442428782ef1bd21ecc25884571e191ece3b287610dba503a3d4c489011203ec38490fb1bea05740108e010ece37bc03482d7031a05ec6fe8de70afe105c0f290f68ecf175490483fa8eaf01b408480e68ea318e417c471d8926) (q (ReplayFast.packedGroup 6 0x3eca19ac3710abd08d6018801d04690b563b785a884f30a241bb82c684ef15b4930425b8d1e067a124c681215504960a88124847f28c44b38cc31465083e1de857c83ff0dec9aa833083f70ef42d341e9879649ba0cfc691165d066e138835c831337642d5417d89b60fd4293416b843e3a1a0b0c37b2425057e242848102bb0e7422a41258452001a08dc29b0836373a07ec4371556357a07bc11121fd03d626894cc81e7150c8ee40d7878e0f3c28192a481a715a406740d18546486418e40cf8cda5182051c37d218102862979316812b0a2431340718452055c198406f806e43641e18f6a8083041405a402786f219ac05040159ac23de412c8f6e802711b49298021263900262208eae800b0d5c340818e800700143a9800501a2000a002c0091be601c4683825d1bde00246f9800500e2341c00986e2801300240024013802a03640388d07001237cc1348dff1e620492004c8b7002900160028def00070d0c0018de7002a03a406c80711a0e093412991731bda098c1338df31bfe044408685d51bf637ac6fb80270025001e184948e800b000c6f3801501d2036c06c80d500e2341c032825d107609646f98dff1bda04440868dfb1bd60794003878f23321ac48cb80a3008237d400480050d421b2c122850f0f6a3f646fb40078006379c00a810d1bd60794043808503d2001a020c01501d2036c0388d07014601ec6fa8425081e16dc0308dfd1bee48dc2a18fd8807f03641264007802a04446fd80031bce03a40388d07010e00346f89191251a44546fa86b70145000e020816f000600fc6f740038082000c2928df68007000c3a08015000e04446fd80410a1e01c4683840f066a380201fc0030e82005400381111bf6010428780d900e2341c62080d30b863c842918df7116e0252001c007008231040378def000637f428c820f236a01bc1a64003802a01c4683800700de37bc35881111bf603a406b80d500063104212803f014637b46fa917104060d2c21d406f8efe1ac400a8007021a37ac0888dfb0082143c07480711a0e098412c8dff1bda05fc6fe84250afe1eec051853f007237d4272928d0b6e37c491b82d31bee122c03786c6800f01c46838df30e0e01040b78df3002a036403880071a0d0106001834502e5005600a80411bde01c43b1407380c216dc8be843a808300540388d0704c61aca00acdf301e637fc07a80151bde1754069401581fa37ec43c8e011be6057407a8073002a37e404882dd01cd00566f98041023637c416980fd1bf603dc0388d0700ca005404386d10e720fb200ac15d023637c40fe8df301ea01cc02080cf05ba039c17d82f70122380431c82991bf2185c00a415d9be6127c07a411b9be603d4039849f23f503f66f980f31bfe18fc87780f581e603f46ff863f01ea130a07ec0f51bee01040798dff00e2341c6fd80f7081e122c07e8df923da465c3b2815f1be2023c8fc8def023618e4259815d251a1d820afc27101fa37e46fb80711a0e37ec20780f501e637fc0af8def250a47e4314887f1c01057e02080711a0e47b43a1919f03fa380416a82dd23ad04b616e82fa82370b6417d40fd81ea02448fc8def1bee01c468380f31bfe37ec12c8ded188203ec07e868b05720cac119916f28ee16dc2428b8c81fb01c4683848b01ee010442d880d1be903ee16c8f9481eb37dc02080f31bfe039424380fb0d123b043d882fb1c0237ec31c80f51bde3d6c30188a300e2341c20780f723da465c3b289a7096637d422b83d109fe15bc6fe81f5023637aa07ac299090e01c468382591bda0ab46f881fd01e903ee76082990082121c0728c4105f6380431c868b055e0ae46f88ded03f603d600a86171145010607a8def01e637fc70085cb1bee01046fd863f21dd010607a8def00e2341c02082d905ee0ab43b0404181ee03cc6ff8e0101ea37bc2e58df70b860f6c6fc80711a0e37c402092591be9010630b84a10922010420d802907260f0437d85a11cd903e603980e7005e0fea07ac5c301a503ce0388d0704c2099c35a40719c0203d46ff80710b86171c2e28def1bee03cc6f6833701b20332079c0f51bfe01c42e28df70b8e37bc2e180f301b209e412740f381ea37fc03885c30b8a37dc2e38def019b43ec90480cc80e301c407c8dfa80e31be4038885f02be37dc07a8dff081a18ec07b849300d6008c0c38deb02361d943b4919707de0fc41cb850f1bf203cc24e86c50da101c60af80f50bbe03d46ff86b900e237ca07ace0101ea37cc38880f91bf603dc0c38deb02f6379c0f28067091a18f40af8df7031a37f408d85130f6503d6700870d1bea042425290fb031a03f401080fb01ea37da07dc0f91bf637f420b850f091a03dc0c38deb02f6379c0f2817d072203ec12d40fd8e1a37d40bd8de7031a37f407e851302be37da07ec0f91bf637f420b81871bd615fc5b740fb9bf2127436240f58ece1ea46f740f39bd6078c0078de881a70d0c94f403f807e1eec6f58263021a37ca03fc3db01820e9c31040258b1e16fa003d2a10dc5000e0018df70e3a380407a80d301e6001c6f480031bee01fc6f387d1022a009401580fb1be648346fd80fd1bd607940098d070eae12746fc80890d9503f607a8025000e37a407d8df3241a37ec07981291bde1f440018df70b9600ac0c3827b021a0624683849d1d82) (ReplayFast.packedGroup 6 0xf0c9fb46519446132c2a7878b0e6e528c2e8c35313c90d7e2a080f482bf1a240af41ab86f606ac9808c790aea06ac64782990ba2440459c83030326194458f835f0e6a1e24a00465198f206ac14c85d12202323c2ba8b3903260c0c434886d0d1213449839467169646bc8a587330ca24e5a416cdbd22ae528a2e8c5d118f215d40d58c8f06ee20b45e7c69715c120b68d8871b0e5e46bc0c993a88ba331e40d58c8f0d1204c409986970b9303cc5e741ab991e1a2465285d1105a06ac29491430b92332c09881332822314434a8bcc98a31a246478ca50ba220b40d586970b9314a48a181930b9204c409994111063333458a41ab905a17446478ca50aea0dfc1bb86890d0e20c40d581310266504458a935b0c0e33320d5c1ab06064d6c2f186070c0a2d0459d821f1da618ec58a83af277106ae0c9935b0c0e31440d58ccd8d262c720d5c54526b61814268941103561d92418cca5191e20b42e8883119971a5c9ad81930c0e0d4c8d8871b0e5e528c34a8aa090633294647882d0326174434481310266504434b935b0c0a4abc5e3482d86ee20b434b8873106a1a541a58ade905b2adc41688310d260d2c55c4cc78d2a2b7a2e8c37b06ee17444f7869713d517461bd85d1197728443fdc69713e517466528c8f0aea0dfc1bd83770ba232ec3fd89fe99770ddc1bd837f0aea323c65285d10d2e28dc3fdc60526b517462e8852922864b3429491432595174643985d113fa1fec1a592c88ba316840c986890d0e32ec268854128221d943f681aba9821744a5785d503563dcc7bf8259030635a265dc5fb03261a5c51184cb07763bd48a387b3085e3aba65cc695147932c634b8b7497ef1a5c5fb4ca58aea3294597935b0c0e32a63498b36994b15d49ad86070d2e3f3a651c697145d32760c790fb0212042c84c4c8f86fe31e46478c9d12964d6c3038ca18d2a252264ec37f18f21a5c647c91b12224d6c3038693123131e61bf93350d1e1a4464e8c8f18f215d45978c9f8326172264ec37719331a3c64bc691156d324e10882c2991f19ec646c37b26013226049848293cf279c71d81b11c4d321e00d94b082bb12140ae8480990b163c3324c838b164f7263ec131120227ac09980f3156531e61bf837b18f24cd433d8133260131e634481310cf603cc9844c7386a6183a631c08b05853186019802102b105c60b8812e98bf17e43008af491934fdc4644c5d8736269a0dcd463226e06e234fc19309961a7a62bcc570ded1a7e34f94a2949329244d789ea98b743d45b9852698b3018491c4c578dba059262ad12b033117462688eff0ba2149a629c5d121e131467bb9154989b2c141db8af29897242429b8910988f34bc89c81a498870c0c0b54c418d1216fc01283aa986f1a5c5a24c2fa93a2da25cac4f51a9e1c1a191cd4f06452dae32e8663184d2da60d28564835704ac0d54b5f8d262eda354c4cf0d511f4609f814d006d078e0f187d0966b180c7154865881a2192555c4432a25179e32c85e68a3301b428c407186f601c2521c607290d28ee2b68b5e946303aca5249a78a8653224cfc0832941265e08294f092c701b4a3648cb80ce4a02460c149208122de7ab8b34914715a49f7487fa21241742404879846608dc102873e90df04047e5483b8202496a406c05d22bd1f460768da682cb079c0b2476380b60e7423883d485371584883411b82360a6c209840b080a370a08dc11b0ec6107c20b8dcc8ec7427c2128dbe8237046c85045e78cc20f02297c5870bce14bc3b147cd829e03ca358c6b105911ef6a0990ca8f77150436847b58bf619e41f38587048a173a3d9d38914751ea62548c8b077241223b1c76322591dfe38a82aa8ef70dfc930476f85fe1ee23b4d3c3212a141a3b2d4c10a4d1d8e69187708ec317cc12290568237046c85c475389a64e449314209841216cc7dc4751826613d20dcc13303711d2e2d48dd90e0d1d262bb80e68e8f086c10e8a408c6315b428241778c6205dc70347419fda3da238ed51700211b3e1aa896306a625c4180871d0e361c9c36787410c0e267412286c68e831c7439187730e811d0e17182528e8304c4341935b132e151c4cc926b13291cee2f793e28e730a3410a46cf8d9e267a38ec35512c60d4c9cf89708e2318242dd470786060c8a37dc37903424e9237cc21f275e0c92372c6ad0d411b8e4c1869713311b7e2c381fa8da313448ee850500be0f541cd81750a4d1b3e34a89828d8f19dc19c46c58e0209b20cdc19b0c451ae618287b88d6b08843c99165256e16a2359c52b262d1ac68e882328d4f4d6c1ab46a58ef62dac1dc8b9483df07940f746a18b0e19d432b463b86062f9a31bc5e71d05057624e815c88b7370c22d8dc08c6b382c7a14631812605dc78882a11e55174e00883f88b8f0b8c1c445c5806200d49fc918d07ad15f602f903e8a7f04cc9584523890a15a422a847e81f7042407d4519820e1f3a025d25522f6012a0efc05d00b2077a25ac089119512ce0fa848d81b20e22091c12325ed122688c822b0b7d10e608f81a687e3015c99843ef80ae02da1f6c09904ea091472343c180220ff21cbc21f0bf24e521c9c22b01af1a2406b924106610e4627084df21cd0d7601a88d705290d3622386248697181c59a4347868e0d2c6b982591f7d0d2e13182571ae10d1e7da8d6f04ba))) (q (ReplayFast.packedGroup 6 0x3806757860e9bff1654a2c4da39b46249a6fed10928b1372e6e58b8195f61a5c5c04dcb8d26372a6fdc51b0bbd37ce6f98dfa8417330c10e82e904161e6a6fdcaeb0d2e2d6a6fcc2e105262dcca534df39be62bb26fbd4cf0bbd2bb6576869716c937ce6f38df11be637dc658ccb115e137de3578df715f1077617b810303b937de34b8b7e9beb161c18286770f6e4d9c8bb4df39a7e0b841a983889be32bd434b8b7a9a7f189469f86229bdf21cc2ca8eaf29763ffc87a8b73089a1f3c2f094590692008417a804d0d0e479c3224ded8c86373c32047ab860a19cc3d54deb8b2a3abc7ff90f5089a00d49be4de79bce2bf43478af29bd321cc3208643110e481a6f3c6970d222e0a6e7c873240d22de2f188b68d5f10dc1de84cb0d5e178c34185292819372e34a8af29b8300c49e54da7a6d21dc2139caaf13e62bdc1398aee9b471a444844d798cc2188a6b9c3cf1e12142a6b8c0bd1d1601640124b89869a0dc4a48467d96da19f45c44d618b6219926abc8730a8e159c269814d1a8e19ac5898d570cca0dbc2b24d5790e6159c26985051a8e19ac1ce844727b2321478543b590e60ed26a7c5432465350600786209a7f166ca44413b833a04ea68bc3c30c6105461b881a8828321cc0a8814088b7116c68b4d318812412a697c6630a4d349626486b898e331c419840a382aa028c3318f6a9a47055405186630a0d345612b8c2c9a1b36746c682571b6d341e1828241067134167618d3104b23ae2680c4091fc133ee2c3941e99f302641554cf78bd64242408c5eb102133562b3921c99a7096478e4cd19d4e06dc6884c718cc6142a634c37f01660b22622c5950bc12e3e1318d9e97172e3c60d85fb17152e3e2f985eb171121964328ddf28e642ea5c3c2e116d5219682f88651ba12ba63498ae8912f1a0480848158bd643323f5c66927824b7a2fac6091731175e2c982030b750cee1c28641240a190a152c33b2a1908361068da2836b0a940da81b31d610a9600181b11c6d083644b81b703623852105c719054901b6036801f231504a609485f9251e18045c34129825241ac5c741298bea4a3a036c129195206340c190fb01b60fe4287810b019a042406a9217030e47140368037041a082c66685750586175c4ee8e3f08fe205434386852462075c33687eb188a01244678cb48fd731a463b8c71000631b43f58c64999b147c1fc4ccb83ae070c3964ca9819a471402a839b21f6036c0c1818d07f60fe4654889d1a160f52654cd0b07ad0c8e3a881330645329604180891c41328e042919296e7157424e8b72993f1a3c6054c8f976e17d45d84c8d810e020c0448e568f8f505c3e34c7d8fa21422270c66509bf138426f80368c6b382c31a8e0f08be3d3a63cd1430da1316e27e910498a33da40cc85be989b24643498910982f11ec7e54bbd977a305c5fa852b17b5312e6a08d5703ca34fa5fcc59d050e188a5e0c37705120b123b3c4e1025d03363b385d5006a033406c824e97272d745c983bb17592c765388a9d07ce2a3a14ed0051c860a7480745ab8b0e087c2d54b138b3616743e84b0398b652240b7859b1e36188c1b68d1495ab459c33f4acd8cd6491a29cc53b0a72266201fc03f21f504ee09d81d6956b075c0f0856b0e590b56174821d05a907ee1de932f03f527ae33085da928b1204941847c92673ffc2bd490f8a5a44bc3a6842a9203087c2fa863a8fe317a42c38c8a8efb174c2f045ab8bd616aa3b2d4cd0cbe46fa3a5c531099e1df22e4c313241510c61bf932883570dfc63c8431035617249ce46518c2241ea2e4cc790aea06ac32883770e962b8434487650fe204c42e447f1993e2ffa3b2ca4917fd1d2e34b8430835710c434b857506fe1a1c344837706f606ac3b284310ca21d2c5fc8ad5127e2f04a31871b0e4e3acc1a98a968e971a1c34487650e96241c5668adb02660d4c80c8a4d063e19dc38d8727229d1d2e3a58933128e132c181835311f219dc759872922ca1ee49a485850b0e085c4a2871119411d2e0c98a4917920d4c54187f1235d10c632881ab18f215d41bf837b06ee1a243438431156e2cbc4888b4303261d9458a94630266132c38d8723228a1bc43b99037216a13cc2178093075e120c62644318aea0dfc32881ab18f20dec1bb86890d0e10c459c890f16662ad43b28b13026624045988587043e17ac3a54901886215d463c8b3926b61824654443198f227ac4808b1f0d120dec0d5843106ad27ae34986870d120ddc1bd81ab12021d9458e86870d120ddc1bd81ab0eca19445598b1906064d6c2a2860918962c5a480c651035631e41bf837b06ee0a643498b0313d6245448d890112320c0c9ad85450c12244c625c587043e2c6a4f5c689026645543b59145189627ac8804c4b83265002581c65106fe0ddc29b8c4b155e29260c9946316061c6a4f5c353120231f45248d4f22a919461bd865125960dec32892cc8ecb15141a984d127721d94a4d93f68ca315d41bd837f06ee19444f5934f06f60dfc1bb85750ca227ac628869713dd31461bd837f06ee15d432889eb0326328a368c5411a6e1b424f5c9fb11c2064c4f5486d86a62794434d4a30fe31fc47594651991a15d41bd81ab06ee1a243c486d1269a21a44f78651145d21a634b89fb13e627dc29b93e48f1318249ad46d189a215049dc87650da2) (q (ReplayFast.packedGroup 6 0x249670a8af6923f0e241708d3e923b38ec4844903941e310c5bc48e392062494471891d123e0c0c2678e0e93db2afc56089ed158a2e162678cf696fb133c7814b7b8b2a37f47574b7584ea4b522f8c5f117092bd624f85d295db018450a4aeb9e02154a53acdf91a7d284e50a850693074f141c4450b86f6142c63884d709aa08a4111803690e703640fa483d8af2039a3bec21b043a284a22dcfdd28ba3fa222cc45b1e72116422f8d1a8ea30bec16146cf8a0e141409886cf075e3db237cd49b07a91a8653a86a114d901be8bf806e89d3040c17d44e7aa2e174a1a8c65f0cc61df2191c1a7087208d400341b983722bb205dc10301750b5604c82d48373372c0dc835115ea20f46f3866709ce2c844f9832315d60b341a5890915ee04cc10f85eb24da1e643cd87730e4a4ba2191c3bd0df224243a887710f2e087c2d686530645139e294914306a62bdc1aa8a5313e633dc10f84e709d24cfc6ec85aa8df3199c166943915d60ef457886af24862be43b880e313321e5c2f18e6313050d466e581b91bce199c1a885290d06450c2f18873059a2c8434b8b7b16fa248450881330df123d610e8cc305d221de3cd8705102921ce6f38dcb06a214a48a1869716f621cc3cd872506aa284410f934906a629c21a8cde70cce372c0dc8b2106a20b3434b8b7b10ee28441a594f916fa3ae42ba8587142253e45ba84cb26ca23d275ccb6f0992087c8134b5b870a221c3d28eb886a32c846f38dcb03721a5c5bd8a1116b63b0c2ba8b5b16f60d445ba80e31332178c15287ca9d872dbc98b821f0eea1c949a488f49d7315ec06d8ea79d8212da590c3551bcd21ce590881116f90d461a88b5a89c321cc27044df90e6137a19dc87306751f1e43987c698fb21cc63e4b1390e62c4a3f5c8730fd52036439880c8fa321cc3e8439390e60e4a0ffc87303fd0e464398390891321cc24445c590e61712091c8730245263e439898e973f21cc5cf40d790e6035a1a5c873069510ee439843a80e721cc0394e8790e6520a037c87300dd12de43984b69d0721cc9c04e6d90e64462734c87323fd394e43994669c9b21cca324e4790e650fa721c87320f12e9e4398ba69c7f21cc8364e2790e64d52712c87325f537d643993d89b4f21cc8c64d1390e6460a13dc87304f51f3e43987ce839f21cc0e74c8990e64aa25cac87321892bce4398f9c949321cc87340e790e6039a01bc873006d285643990d893330a2469f48f5870629c23d2d08305121984312800f22391e8e2ad86248d671e943cf461d8b36505a1a8cb7f0d5e2dd2139c3b5210507ee2f593ea83732bb40dc8575037218742b483d11be22abc1398de71b962bcc0fd88f5142a06e45578dcb1bce09cc6f8861d0ad20f4457981fb149223d20fdc8730ad215dc333888701c6178c2aa85590aae0d443128621294e1f3c2c290c50c8a447c0828a150a561a5c5758909077a38740fd461d837215d46f88aaf04e6372c0dc8de70aee1acc47a8b9515560fe43d1861d14291e8e3038d131c55187629584c90d2e2be457b85890cea17ac72983af1332260c13a821d19861e443cd87a30e321874154842f19112666069899925ae27ca5cac1b9155e372c6f38df10d6623d45798a4914292bce30383530712171c06c82dd0bbe0f8c3234a498a56132434b8aeb15f22bdc30cc5eb0c3123d64398af310ee2dfc5b784c914920d2c5be8e27041623d2524c87310ee0d2c1a846b390e637c455782731b9606e46f388870e920d2c1a886b3142b1a5c57746b3942a1b8c34b8aeb15ee369c3594a158a56033c34b8aeb121227cc1de8133043e2e521a8cb6f16422df42648df51c4e29c41a88a1084e72bb46e58de7037215ac3bd8aaf1be2292450a8e25117215d443986e30d2e20f45778af90696132413a82729c4b29242b5877b0aea1b8c34b8aeb15de2be435987710f2e3894110835513e5285643981b9155e372c6f3856b1be229243bd88870aea285471a834b0d2e2bac4f98aef15ee4ab41de8303099219d42c387b6949321cc43b856b0aea28541a58b6f14221324713474990e6221c1a68a491c6a0a0c862914d0e9138d6223834d05270b841494cbba52e02ec594c1030c8929ce757859529b9292643980e501b61d2250ac66d06fa1a2a4ccc90901a627cc2ba813324d62bba2f2c5870cea179247ac99901a62842416d21f165106e65768de706a6372c6f38cbb11ea2abc7158cb1037227cc52489088373132c4168e3b032606e4a5187330e3e29cc4d78a1494e7161c71a41b9832629c44ef81eb037120b64918a131f4a29cc0c9882c91eb32ec6f38dcb155e0d4447a4e3b8d2e248247ace2b1962132c6f888f515ee294c48485870cee3c0a47ac8f51c2938ae4398e2a9c2b1a5c5be48f58996161c47a81931c2a38d6182867724ba528a47ac8f5060a19dc91e8eb29be7064c4344cbb9bce199c6f98dcb117243946f88cb106a632ea713c30316fa383c5b74cbb90e632ec3718e271c5747cc1a54e27899638847138cf715ed389e9a9871b0d2e53bc5be4e2194a6385634b8a709c1f21c439286a0955f2abc34b8ac28f571eac39983629c17198418591310c4538262c58e4c9c0721cc44386590032188ca42864505c247a2634d0e5003231a474b8205280636a6439837f21ca00646d48e970cb2521414191e90c89) (ReplayFast.packedGroup 6 0x45640d58f090ce617f433d868f260e4c049848b351b3619fc59e856b0f86162c9b08f3189962cba797c1ab1e5719a47c14f1d9cbe2e54a6f80e69e133c2425a86730bfa19ec347937f160a3c7441693089e3b19cc2a184d1029e14241d790df1de5206e33d868f26fe4c0440d89889e131a3c78444b58d2212d21c9c14f07253b0e6d280070262052c09e84f51cda4b9a244c22b1cd60dec7078007027a12241e2803701a63c42719c58d09c1349e344940a994b485c38682c8923b3a44933891d29991f666d287d88f730ddc78844b58bfa12d43dc4bdf875e122225ac67321a219fc3e487a10cf61a3c719930682af0f240ab84b51a4e49ba1c9c3931cd608ac652816126760f3c71347b98bfa19cc868867f0f8a1e4c33d87b926fe06e49ab93088f7317f433990d10cfe1f143c987b9029e1a3c9bf81b91d863bcc5ef84c7075e49bc5824f0b86ea2ada761c5890ce61e4c35c8d65156e085c6ae47b98cf61ee49834e63a6124cd44d793008f731ee42fe867321a219fc3e487a10cf61a3c719cde716462cd459e858b1d851ee62fe867321a219fc3e2867b0f7219ec98085fd0ce64344719856d0cfe1f143c9937f0b123bcc1d78e629c6719fc3e287930d1e4dfc0dc8bdf16091ee671993010ce60c0463887930cf6162477987b909d64c22719c76d1c663c2c4fe4f11862a0a14786c43906e514d629a93869e1727dc93589f897c3134c5f04f098bfa27f49f58b3a9e03017494548a3878a228a76fc21f26913b7618e864f0cfd3b4e16392ff05913b3e1e38e269d8709141f385ce9d73265c3224e9d8cfe1f148b2867b0d1e4c044c4936f156d3a4e4408e3f2275398e8b2830125f1369e10f821d12c1348e26586b88c5f19ec98442478b1618bc1234157a37e3a440ab913c994b0dec74e84890b7e19840384b8b87fa0e942824af18b1a2bc22f8c5f11715171601685c4875312741d44c5b9476369a5c3c56f1a452dde1cf8c5a955f00cc9f04a3b8b222dda4dac085194926861b68b86896b135451d406b80d612d23a9c66b0ea5171600f85c48983512426045398a7226821c9ce6b0725122673584888a734d6429c853d136929be5378aaf089d38ee02f83d890a719b403888529c5719941d084fd28bd29e61dd8a7894db263c53641cf870a073a710c6b90f890bf615d82fc949f0c0452749eb8cc63c844f54e15972a190a707c2290296001a414ce931ec220a47ae4a918cde2a420a0c141066137f634788f89bf31a4463f4b75860a2dd2548c6710ce62a426f8c68f128d2be657c82c09b2b04cc6a94d5d829e001a6abc1010589349e26b8a489a3729bc9194c9f820a0b122eec5dd1a4e36fc20c8dcc99271a5c54d4c718d1e2cea62fc4dd14912e16a4d83d2916f008c45b4b7f86fe366a515c6710cde28aa5bcc6710cde1a445934b77878a16e25adc05900ba0782300c58d0bb517f630086910bf91d8e6e786428c03008c3b18e530c012c86736941695f71374a2946018d221804a134925878e24922fec6010bf9055e2c8859302ad0fa606c83e88bfb17f457d49258b1a0f3c4924b13838607d2581d3ab049d2be699c82c4840f198410385ba81eb150c07a4af18b222322562c4bb0972039a560c0db03e92afe8998120955f127453745f18bf218042f84a6f89a6159c5b4811f0ac929b650a866494971a3c1524a0f8cd619924f6c66b09a619924efc345031d266e3ed8036924b19ac50a8e8292470e1c073491f803e0dec114833100ae50ea3b1c69118bd055e0ab8762878715b448e85070a0a0f0c3e8491d8ada135450a87d1079614322ccc5990cbe165c3e885068bbf177c2ed849f28d5240e16081fb0589238e32f851f0bb11f6ea5f850680df0524037477d8d1e303a3b1c143006d1b8e3468c9e8da3132c4c291b08d9f112c310449b9e5a126c75741fb80b208da0dccde706a6379c0dc86d10cd607ec2b390c31642134c2a386832466178c6ab8df10d9e1fec3b146d19bce06e42a383550d06178c3688df10ec61a5c48146d183721f6c8ac88e303f6379c6e5854722860d54368856d09a215e434185e30cd6221c69f8b0304e20dc4108836d1b2a18742c28b1318fa35741d78e8b02f21df42d3879b0e321c94371891d13e64dac529491d8d2e5014508477d8466266c491877d0419238e0fd87db0372379c6e5854722860d54368856d0d06178c4cc8df111c6240e4f98a5327d62be23edcde70372151c34185e31b96450c1aa81fb16b637c43b1869715de2bc44f987db14a5238e2f186970ec729c45bf93eb142107ee6f3835303f606e46e58de71642238c2bb87630ace134c3358547250e36d426083812936159413b844e8ec738d43b148e3964237c40fd81b91b96379c557898324ae1fb426885e3250e0e0413b891f123a240a3edcb8515ed1d8e1c480d905ba1a8695e864483f7379c1a981b91b96379c6f881fb1a8e15dc5ca856729b61a84269866b0fb61d245558c470aca151c6da92330ec604fc3e8880d19251f6e6e581b91bce37c40fd8567019e19ac2a38db52466526c0a683d483f70d4c0fd46a1a2861f6c1a541fb86aa536c71581fb0ada1b444f688e30d4232c46f989248d43277c5378a6d060621c426787250d4127b64f68a4a83f738ac1aa94db123e24745378b77141e07ec5bc491d955e24744928df31c41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x524c6174ead9c6219025ecc52d12692d6e1e78ece938f2f644e38ace888b198c5ad435d86ba1112755c4c929f92d9e5b3930f25692ec6a8282c0972f2e5c5e983b707762ec25cbc3b907762e5a225c0330ace112c5b445e58d262fac5708aa3181a2ffc6088305099e179274ec69f17fd243e4878bd2888b11143134bdb877a2f6a74cc0110a4d2e8e5e383b717452e461dc83bb1721382625d810108fd367e2db860e94d31024810499d931e1782169c2d705a641fa4b8cf4f1b3d1f2616d8f208e271f143e487130e0609ac4b88cf914d125c64ce824512e137566ea885c9bc709648304c5f8cda1994a0b8c5e88473a746f18429083a108c6e14b5da7ce3e9c7d78e0894d32d745344cd199a2230a3fec7e910ba102470e80031d5606cc74c47f78ffa3b942048eea81871fdc69c40298052030c7714eab9d5610247564d2d8b2a3bfa695cd2b04ae34b274ecde31d3a107c20b8dde9d3b371c21290ac970f18442dd4aed80660f5a0aacf6107a2321c8898155170e2bb42834de39d3a3dbc20c841b1bc53dbe6ee8421218d3d862b7857107a13d762c985be9bab083412c8828955b2a8c3498aac9a9b5254a3b4be397c6375486b8d4c9eb7046c0dc4f578c623a4450a4f538ada120a7a8cd99080a365a7a7cf4f1b3a107c8254f4f884a105c6cb4f39a0aa413420190609e6352eca3b860e9e5f44248ce4a7994f229f2785c6230c4a02441da4ec3848a20a274ed0b12156109c6e24b8f971e426c6c7825d20212e3e8218b8f1ff91d2e2c583050e953a5e6c7902f081e408a6d6ce9704b2347c14f8dac9d2f3ff4727829f207522be45782591d27106c80e4e7d80be0f5a731c3d1023538862db811a9b3f367c826841b20c12d5e2db8b569b5f0b4c16b8dae9bc337846ce840b1b313786209842520a52d761228b5c9b07360c6cf48659b3e41542079060807b00f44324b5796ae0f5a6edcddb04ba360e826840920a9185e6c58d930c2e360a698cd891b1a100c6c348659b3a365c2018d98807b00f420d840f208d00f66989052807700f401d80028bbb17744324dd5883610247a54dab9bc2375430b8daa9c133e9c7a84d4f8a52107c2098ddb04c6405a638c49f1fb12f7e1e484bc96b719841d649c784ea26f2487c95115c62a9c34f8c0090af49ac2648679060a382240dc49f07f22aac2bd475987761d6496847d98e0209ba3e6c3b7121d1f0e6bf86811af91eae7368e251dfd1dbe1e7815319a91d6e1878aab1c491aae93f898f1d0513d658283bd162904fe748913d237e04fc0a68e6c81af035c6fc41579d22053c0ab44b5811e022c06a80dd05f60b12232c56d2725035e95c869101ad0cfe0d58d3d035615e41c28b9529ee039a06bcf05096a035c23284f5067e169c2fe862f0d1e2cd459e858b156e19cc33d857521ba2cbc33f84cb1c4113d67828465067e1dbc27a84b501ae169c18483751b4a19b433985fd0c5e366c2bc8569070a2b1407386ab224e436c0d38665006616d42d993bb0a451aae33d90dd0d563b0a19fc76f09ea12d406b84650b4e0cfc63885750cf6162434793352612262455b8b2f060a09d426581930f550cfe232876f09ea12d406b830906ea169c33685fd0d1615a4191833f098e0dd4339867b0c5e1d6c9bf476f88ca22e406b44f5896a035c23285a70bfa06ac3b781ff0ce619ec86e867f0f8a1db427a862e83ff08ac19881ff0cc24fca27ac131029604f45ef84f483ff08ac735833103fe1984960476f896a035c23285a7035619cc2fe867b0d1e4c249bf80d3165e132c3add0dd0cfe1f142c4876f138d169e2b687cc88cb119478245a58a861344318446581ae12d42fe85a501ea119433d90dd0ce619ec33f87c522ca398a232c4b501ae169407a84650cf6070c86e86730bfa3a722d2c4650bfa206a232c465096a035c2d280f50356510c59a867b0c5e1a3c99a9301165e2cf44d784cb26c5169623284b50356035c2b48d9a88cb169425a80d708ca19cc33d85a70d1e4cd4984930126fe2cbc09983011b7a162426591de8b4f15d425a45a5896a035c0d58acc88cb06ac23080b30ae206ac63482cd0af20e1400c8f1d1c862b1474b8b5b027608147494461811e169206bc6910f8619ec86e84610fb217f425a87c30a521a3c488898910ae2c1404c85750af22cbc22884371a46053c3e691f7075e3a2c2328e7d0eb61e54779937f0b6e035a230c6911a4612d43e190a70a52053c1c98d4f23ee0ebc2fe867b0d1e215c5828b3b165e16242d38437260e1e642bc875f172a4b142304f098e762cf2437c86f0591348e33d83568fb31a443e184b522b2429a3e1c691096a19cc2fe867b1e12348c79c87d90d1e4c1c59a8b3d0cfe1f0c39385750ae63acc7858d9a8fb33ce46918f2f1e1219a425a854309a2053c3e6856723ee1f641e383cf01ae389c2da86649a473cbc78484b50ce617f433d81c322b23cc41be867f0f8a1a3c9839309156e2cd46cd8b3d0ad6162c6918b2e9e6312d48ac8f090ce617f433d868f260e4c049848b350cfe2cf43e1858b26c215d47984f2f9e1212d40d58f2f1e720e4c7a1cd9b0aea15ca79ccf090ce617f433d868f260e4c0459a867f167a1f0c122872727d93cbe25a81ab1e1219cc2fe867b22b23ce411581470662198433f85bf0f8a0ebc3b68f2f0d1e4eb49844f39896a) (ReplayFast.packedGroup 6 0xca4a71839384fa30bc1c98449077a20dc40887910e4e3aca224cb9d17550e4e1c984338bd63c2a1c9cc2f264a487c3948eb31e150cae05d80a108e20a543a484f5043308ac2c7919d200e0e4c0b040a1817611c414a84331832028410c84490aa2155c2ad832b1515156e0698305177a4c2c3498b5f18222fac1de8eaa8aaf4c6c5e945518892028410c80bb08e20a542198aad01a60c1498585510aae307c5fa892b19f5155e3498b5f182239545f54551981a1a4c60e44498ab6028614a8c0519c6112454880bb052a11c42198c192616034c33f87c50eda1a34371921f01422e6c2c38d2488e30a5405d84710866155c2ad890f0ca2168c2a88f7f12951546328832b177a08642a886570d261ab2195c32b1529168e2ad86510aa2257455682190cae064c78192dd0b0e168c2f28c1e8d5b3f3c608465794062ffa328c2190aa22f5c49a8a8b1f9e2f122adcae915c1155e2388295180a02ec14a84710866306422486e3152219fc3e2930b0aae37c42c3855b0d7237f22adc4cb099224da2abca910cfe1f143c1868d1616155c35c8a99226a2a4a2abc5870ef911c614a80bb019e15cc6f4860f04564674237802488931a343478ade886708ac32843938cc23a941c4430ba752112410c830a867b1a5c55d4327867a2b8214ac0bb06f6531405d8393052a0c9c194833d17de0c149d48433089324f44ab84cf0dca3aca219c219067a4ea4185c69716a20c2c596433d97fe252c0c9886886532f3c55d432798022b8c4a88c1b1be62a9a14ac295033f067c6fc430d8d2229720cfc68f1522325c0cf8691167a2444591830b8b0e2df214ac0bb072609f210cc219152a19d455442198cee19e45f940bb867a02ec10c8327061a0c2c33086630b7e0f341e28e3f1c4e44340468fe70af5086605d832701760c3418586611c160a5422485bf16c615247458329043210cc72d870d1f39112606b86610b7e2d6c6a387e287db2d2c1f68b1e886b035c5a18a6716a22cb455d8b1f10ae2d52219c0d7038902ee05d833d9f4e4c1a196cc0d12a207ac5a540bb81760cbc196814f1b360cf406b84330ad21d2a219c0bb029e2d8c05d832f029e0cb46cd941b04a215cc09e814b030606143368b8f286e39b4270433d8b1e0cf4012846f200d0fb62198992865714ac55140bb9f3e4c1c05d832b1c6a0fb2219ca6716a22cb455d83050cee161c45e8cc28433062c10c43ed81ae19b479b81b90c1e4dcc5288fbf077f1a5c4eb8fb318290cae7cf930701760caa1b1c5570d150cf693886248657183c2bb82a98c86055e3208111097d02ee7cf866d0176055c2b48e350d16035c2a48b6306560864154842f067a2c7c4c98a6716a22cb455d8b550cee162c2648b74867b2d8c2a48aab07fa035c9ce833d2336158436a433d831e0cf464886d4867b11b423882eb8236379a154c5690552063c8cd848322d61202154cc912786159210cc18710e645041298b8e81773e7c9838d7126523e7c9838d7107da112410c80bb267a00842c8839d017a16fc2a48b630656366c2ad84b30da9086658f899314ce2d445968abb161e2d0c5aa8275060a19dc122858b099214ac04c8b750cae1edc21a84330e321ab439b83bf05520a9c683833d06c6086417588ca81773e7c9838d7107da2d8c05d47678d2e3de21d6d1630c8102ee7cf93071ae20fb42a480bb26963fa47cf93071ae20fb42a480bb26962fec983832b1b363e7c6b883ed0d9a05e443991411d520e4411787671cda292493b9163075a2d5c32440bba836094405d8ccf1fd3061c7f486d481772e3c3e080bb17f72fec36a4fe9832240aa224c58f28ee46747f4844920090fb62b3923319aa4ceca62818b031a3a2c195902717c2064499e93290ace134c5b48031052a0944815899314ce2d4455d8b0f07da2d52815c69710d32a8c608886915c1409e8ce800f1a9a37549938f789ae3035c2c79477233a112481380d728ee52548ce8d71246653140c5818d0656003c6ea9334a04f3fa4802c0d9097e50ca7f4c20128360a3a5cec52b173939264eb8aa3182239245d54f9fa60e3e7c7d34fcf8b0e3c0a7dfca6716a23ebc5964fb39822082c6064a5195ca29445698faf87ce1d827d3c60f1f4b190c32081110d813e7e7cf80d70e973e9459c8a6716a22cb455d8b4315fa1d2c5aa4fa5a73a2f3c34b8bff154637cc6084f9fa4e251da7cec173031d3e560c5818d19a13dfe295893c9c93091404c8e4892b7256c60a495d92ba1a4c4a54b5f96be2eaa7bccaa318223b0c4a54f7795a650f45284eb586ea2b32617d38b163d19f65cb867c97b71a5434b8948976f31042df808d1cd924ae5ed8bb6907320e434a8697181523362698567185e3352456c4af095624aa445cac10af520e659d8693169120de5f98bd70a5630423f1c8cd0fc620e43fa888b106e22b270ece1d1d6a000a7b7c56b03420dcc1d5828509c139562c384c91ca93c2ea728b509cd739ac7364bf18c4618942cd844c84f3497c02b827897ab0e848f0452f80362eca27ac67b0d1e1a44984827d164613d42978b3c976700bc1eb945686bb0ed41ae80368d9f3c2c04783b50d9e00da050cbb317e202845ea482d808211f2339c67310593d3e3478ab69e6f4fdc0ec9276887310e49d24d01a1c63cdc20d8d009dc70f6c3104ecf9fba3fbc20d8d7c985f)) (q (ReplayFast.packedGroup 6 0x6040c18d5d06ea4c1c7298d9b0ad22d8c05e941b200e094436780d7171e4f340e28dad17963ef44ad8b5480e30284184837500e250641139307057e01c4113930729b6033c33680a1059a0dd4184941900fe0254111812522e636941b9819d039a00dc1628b950516263c1f985e08517035c14542bf855a0e342bd428b8be23d845b185490c1e19f485840958446028409283091b4a19b48d2819d006e0ed478b8094844f01fc0508071260e070c7d289330c1d02de2ca9487221e178203fc0a106ea0c2403894190cda08ac98382cd0386163ca3b838506e2051c0e18375061250646d2807f05fa45040eb407fa90a191472194c303ad01c6050830906ea3694336807100fe3c349838acd016e089c140857d158a15ec322849d056211fa120c60f16c640ca113c07101420dd4566807f06123c3405b8227292a0c8c01a828b040a06140c182411d820bdc08881031cfa148a120cb63171d089e0508da5051a235c0a1c13d029600da05bc07101421224050837500e22b34184807f1e1a525405b843916c615241028183086a2e3a09cc6971bce2a8c1c98c10816f02841ba866d00e21a2c03f919d08de0cbc012407f80e202841ba8da5000e45cc03f9307166a2b341c2857b093e2b1406d85e1037215248ca859726f2046a03fc0a1000e0c241ba866d00fe02dc3d2813906e6069c86d803302a904e60508007016e0ab41408071260e369407dcac50c8902de983807f1f4d028e34b82be80ff02841ba866d00e24c1c3458acd000e0c246d28489044e01fc9d280a325da15241c28ac507da450405ad0fd031d01fe5668fa50b1e188c8ce838506e216dc235840108e62d8c2a4864501f6450408d86d51b4501c6050837500fe02d405b8f1108f20c246d2866d00e2050c53640b7814201fc05a85cd01ae0c246d2866d0636001c0b0821722e6088c1149307019e0e1445b93df037215ec2b980db090e2b0424f849909ca29b450a8853016e43ec25b8d0126fa00f408a850905ca0ab4196858500d205fc64685a917c61e6c0f2870504de00ec03c87f702721b4c36c878f0482058a182c30906ea36943368e8f060a0e7c68940b580fe02841848375091e3c3405a8f0101420c241ba8f0d292a36943368d5d027a052c4c78665220a00442f040b581420c241ba8da50cda394c2c680b50cca35745bb8b01004a10e2247c07f0142001c2478b35070a0cac6f59124891f02848b980b5065608141918613290d0c8e184837506464e9205ac0a122e60c241ba866d0b1a089c33280a3016a521a051d0db274901fe03f80a3029e11e62b980ce88930f9c85b4331845639ac5c340a3814201fc70783091b4a001c0b08223260e033c2b98a1501460cc4284818d03723ab42ee864309322e52198c30902c2033c2b9830910a5028e050830902c2183a03fc0a106ea19b403f814f0ae61a2a03fd3070142001c94d934b00fe11c41988a770ae6112448d8b0f16a2299c4c980a30132091472543318142001c238807f26964a6c198857308920dc448d8b5114ce0914445882888e30dd4336868a889301fc050800725360c241ba8da508921f04760847106e60cac97681a7070a1b046cd80330eae04441fe818f09fe1a5c6f38aa31822091401e4471814211243e0807f000e4d2c94d83710ecd1126050807f000e4a6c9a5869713ae252c17486971c9101fe05080d7260e0cc40038fa506e21a4403f8645086b3b042bd407f8bc62a4406b934b2536085c915807f22c6183c86885b70cfe4cd43fe882910ba097438943ed9cf61922198d47706570c241ba832306e50afe48d8b511d86299a10cca65048a2d3a051cb0f16aa10dc59c40a1814222e40514155a2160afa051c4490aea0284224856b019e028421a80a306620cac93885c70a92177c06b85e304322d8c0aa867d138e41c2195c0d706550cc622480a106fa3caa051c44901420df426988c1091a028a195c32b07d902e662f8330814702e425380a285fb016417e40a380b2028a224c0a1260e22e44c18579077f0e2406c82dd28550cf6179838886570efc19540a1814215d4983843501ae02841c480d905ba11c49848449067a2a8c74e8ae088e315e42d3942a88d32e54164433d867a2fbc34f93a88893035c9944435871210d417094ba886b4c1c1c482dd05c251dc193c60f0c850c2e1089402860b38ec2668330817710dc05d40a181420dec98380cf052b0e240ffc0d905e60b8457c82c508f2191205ac1ff1a9a4bca050c0b501424c1c93891f30b8e52ec72993090bbe178c10cc0d704fa2d8c0dc83bb260a3bcc2c48ef50f221954264872f1eee2a5481c89c483ff3cbc30940b583fe086498380a123e6394c11d85c70712036407282cb05ba15ec259854b09a61d4c0a788cd03723354919845703d2206c3848645016a11a40bf8c8d068e532c19681c502ee1f7c10e81e500f22024720848f0d91086606b81ff814249c4a5d40bb8c361acc39d40a1814202ec06b94e2817702ec0508295260e035c10c80d3064e07fc4878329060a0c2a0ffc0bb01420a5498380d70432034c193837b03fe04c434b843487270914432421981ae08641c9832b95ca2b4c5738ae315c22b3c56484c90a56186210cc37b0456506ca1d8251199e2d8c2a48b8f05ea4f5c7e59241123d028605d829508e202843a482190656) (q (ReplayFast.packedGroup 6 0x15e43968663050e04d2191c67b0d1e1a449809371167a2adc10d866f15a90a1e00d8e4328b501f60a38387051609e43348aaf0aee3e0c1438bb71882006c0a281cb01ce01f403142878bfa19ec2ba8b63050e1f143b683af0cf61a3c9848691225a2c8a145c279028e00942c78669070e51dc310838310b62dcc5bf94ac850f2de433f4279850e09e40b042878cf64c1c1968323050e051c33d827907061eb41458f5d0b7e16442f3832b08a606a499a86910d1e4c146f38b23167a2cbc55b83e7227d0a2e1918139028e09e41c187ad168e0cec1978323050e09e433d828b08a61a4434793051bce2c8c59e8331165d0cee5a3867b07023a2c6cd84ff266a1a3c3488de726e202645918b3d07ce39da198c43708910cbe1e783c709ee14043348e250cca16c4736920b035215dc70a4287828e0c8c3348ed7004a163c1e783c71c4a19944f68a1528ee0a341438a748287015c0a14279828e09e4191432d8d1e224a195c7d119a909e62a18278864f13442a18c7c864718bc1938b1102720c9c2fe832b0ce2132433f87c50eda1a44191432b8d2227e4117890c864f0c9c0d58f42864f04e42fe867b06562d8c193432b8272051c2ba85731b360e0c1c04327a6024cd41179308864713bc2789421026624241db890a86131994182cb730c410bf6404807f1b110b4e26883c728a60afe1e783c70f550a2e68d92331b6a0e745374279934e05bc9fb8af1078e16fa090c12118a109061bf8f2a846b04e4981422f82661934975867e845304cc4c289ae84471dfc39042138732028a0fec7270671077e90b870d0585067634482c882c31a44868414ba6463c120a3c1391a45050e5d883ef01b20a5a0a0c37d0cc216442c98140827b3b0432241398cf601aa092c579107a2e546a54123814e4bd2035c34f00d503ae3d6870e819f2e5419340b9811e022c06a80dd0ea102869ed857b05ee037c25b409587d24b82038c7af1bcd01ae33680a11b4a0dd41848071000e051c8ac941922e602541b9819d070a02e40928161044610ec72387a709b6187478d801101ae40a40358e9902f205ec41e80a70a661cfc17a92e11eb501ae0c5817f031a06e42f8860f0cfa177482790731e923ba46e38fdf2152428c41e8111020a344416981fd022e00ec07581e500d502e60508095000e19b40e180b90cbe0b345b986268173048c0508da506ea0c240388007028e070c336861d012a0e141b9819d283215d43328963076a02e402c817924ea033a091c0a11b4a0dd41848071000e051c0e1866d012a062c28b861d06e606742ba8665076a50a4067c579089a189204ac071000e02841848375283245cc8ac81471b4a19b41028095024a058414482ad056a391c06b87a709b63c6c1d09029019e3a640bc80b4819f063433e85f10c1e413c844825d1b8d02e60c781f3107902d61b881d6800f01c42ba80b500e2028418483751b4a001c1b98f0d25da0e140d3801d260e15e40678b9501ce0b1405582410a8615ca003c0b500e202841848da50cda0a140038e0f0286048c0c281751d31001e05080b505020a2403883091b4a19b4003816104520ad49838579019e4b9409c83a101720f5a09cc0a30ae62b1423f40b982c2169c42980a2816b01c42ba80a106ea0c2404a80711b4a3c341958007017216cc19d93068147150c8fb409580e202843369495070a025414880a3042652042f040a3814201c49838385012a41bc003866d0522060c0c28d5d2902028c05083090cda06e4307857d16b9028e83780d705223574a4a8da528362b140518a6b21ba1a5c6f38c11048a3782051c0d702722bf4533839316a102560508071260e3694a4a830906ea19b4146861d0676050c04a860f0b2a02dc28f85e0812b163c05c407f901245d46cc407181420c241ba8da50cda01c403f9419034215ac1b9912903be138426f8bdd0c3e0b347b786fa80ff01c409e80d300fe025406b80a3029602846d2813d045201c411184df22e60c24336832f260e02d45cf83050aee06e45b185490cfa174c0d1812f172a376c0bd8dc4816b028409e80a3065e08a41848375045e08d41b9927b04820b143e080b48483333c41d818e846b01fc09e930701460ab4193422f8a92052e0508eb5027a01c42b380a11b4a028c111807f061219b4197850b293a10ea09ec0950146028403883750612449c33685590d15028e03880a106120dd46d2866d000e052c09e80a3131e15dc33287e106e652541a840a38e86025406b807f0142001c0c081830146375c219832c814701fc05080071aba06140c18240812b01fc03880a106120dd43368095234a068c8a980a3045208ba051c279000d025603880a106ea19b48a980a100e201fc04a8235269645cc18483750cda0a2c117805d260e1a2c1c28a73064e450427a80a30f460dca051c37101463de2117c0a106120dd46d2866d29c20ed4117428b86ea531204ac0a11b4a001c0a5813d076a01c418483750cda0254117c5630c4d02560508007029604f414686ce80ff19b405083091b4a01c403f8391045e0dd41158095224e068c7368664844f1d5c0c7409581420c243368da500e201fc1c88c8480ff0284038830906ea369433680071aba06140c1813d029601fc2448bb1292a0a14719833116c62e3c2bb8b9480ff02846d28007029604f47368071030a) (ReplayFast.packedGroup 6 0x215c51f49518c2630f465b826319c1252e5258892927b06ac164437186e2500a36bc54b08a9046608c81b10dae48820f1cc5703c524d60d981968dd71bac6da911a9267104c8fe8a308883396422046e7836e1b9c3a2492b891a1f3a492cc770d1524865628e78923f08842d48dd92359243e1389404921b1a04846433b8676070a3ffc52d0ffd24267f384df9e6a137a46fc4cb1085235e1808338919b183c6f4422385da4dac10d82229197398c0dc407f80fe2e3a464ca1f043626c2460c49901cd04be32f8661025d22f627b83d6917322e445e8d7b081635f245ec40f08263fba45ccfe11aee10947f148659bc22192326c64d12d9224e4498979043e25b2449c97913b5223634a89f29117163430285db254203941fc92e290ff0914437d36b05d246ca434c35500d5216e42d8aee8bdf17bc176824523664daa42dc69716dd215e17487f290771f1410b8d6c906f19a4492830f02691fce10d87f2891320dc26a84d10cbe0d4c1c482e3091120de1a9883a87ff0ffc41b483b8a8e450c26884d30cc6197c335838515ea43e441d45e58bca1f8a429ce971093534c212840b1b1120ee2f0949522e64f6c16194bb162520de5a482ed131520b66c2900b08264042414c22d044a00da03dc03b00f5206e40d88211ba2097c6cc482184d2475240dd08f1b66098481e48118fee16fc8b587fd8e1a19123fbd22b21fa19123f5d39b07b51f8e6d389ff0436262a3f0c689058e0b2416c92928f7b181434147b780c2016c76947ad8a3e433a060c42301822d723d3c2550c851e8e26883c7079e1faa273c4e707f101ce643949d222601ca3c7c10b01fe11fa3c1c36f06311c4e1b78e0480ff1c4c3c1878f04ae01fc2898d448f1f36242898d428f072024131825d10411c4e38985131e26334c6a4477f91ba0bc4469477d9a9e1c4c2028db08edf03948fa47679e2e4c723a9d3db25791d4612288d88e97007457647499e2e113239dc0d9245d1ce62058db68e2701fc805470f90ba06d420787e887ff0ba48ae413d9c6204f41ff46e58b261b92385ce1d0fd2100c0dac1b51ece06d43858e9e8df7387436a84050fd11b960128ed28dc71f0443746d9924222b44a445938b2608942df46d38cbe4afc50a46cf9aae2be2266d10b0999195e33485b10cad1b2633390e482e30c4c0b84169880238c45a381688c0319a4a3b919d0706529c24e855d0af5092e9cd860326461804030824a8d732b1424046b38402188a356c66928ee145ca56469f89a619ac9c893b48bcf179c5a385b8876b134c2b3858f13da0ed46b98e248d1b16e42dd80610f8d19be1278dc129650f161e283cd1c49195e1e784f7078e3a0a32ad3330b5d19462d085fb037119364de813311bd18be34b8a008c371a5458a46198d2a2752145c21d051517e610f821d12cd179634b82a48b4f064c51a45a3832646ba061c7f70185165e34a8a008ac71a544fe455b8f264aea2acc0a9070114ce1dd85328aaf0ee43de87f087ab1a741ea85088aa313242968ef48a670f9c33a877680830164020452ba21221fc241450b8b36232227ad0172036103c69844cd84222ec2253c56d105a3d4a0b8c4dd02e1123e1dd83b915fd122607292c6890f023c63141dd81ae001c2b88f0503ba02cc2438bc10032430a243c1dd1e0a31a400341dd83ba3c1406b867b000e12e425d84871f4a49c4798448786f20b3432e81ce819f197c06741dd800e035c78285710c8a06541bc82cd0cb2128c311838524e6077223cc05507ad114e0a28036867715c41bc934106751126986872c8883067c406428d91ae188c14680368677111c5ee4323867633ca0cfc03525f9033e9388622800f19ec00384531e0a112406b867b0b420c8c443819f051217343128441019d067e22480d708d60c8c70182951266067a14ac1ab052a1a2a239c0b107ad0c8e9b880d7089211ac1918acd070211cc49983751a5911ce33d93010d221a3c9ba43238b4206e433d9301266a0c8c984446b8e92223432f8b8888a717dc2d081b88893168433d806b0d221122225c3af0145112606b8279042e4c0c347823314ba0c0431b8bf9167a08dc75784330042522a21cc303149d0fa61f785ae84f309e403e937e862b0c541f443058cbe0c1221bc1ab0701050e0a18ed284f30cb433d806b086e0e0c34885fd00fa19ec7a79301043e09e431d4437865a1a4463f85f900fa08d410f8edf0e421e5c13c85ae886752eca4a8a7287e70ee431d43ef8b4209e21f6c667282d0fa62ce8738876b134c22543a987923d5a1cac56717c1091e33b8246872700cc57d43918cbe0ea21c6c4d51a2d0df62a08c7886eb0db46bc41e783ce328a0a5c68f02950cee2048cea86630914607432f84ea0e520cdc59503350c8e29d822e8517087c4b542879bb2212213cc3b9037107568b581830a19052e5c88ba2828f545c78b407d82963c14145814704f201f4a6d8b7f28360a1c2df865f0cc2164472f837f070650ec05681cd03aa482c01b4287a9b6506c1bf8669070650ec05680a1868204d203ec07d04f20a2c0a393c9050e45641c380a0850f2abc6a3876f1cda2edc4f683c71c4901f61458279038604e40a385fd0cf601f42df8591050e2d8c191428782de2324294832280fb01f414582790386051c09c85fd0cd219ec92c832322560e1c2948b63298e)))) (q (q (ReplayFast.packedGroup 6 0x28dc2c38c8b0f221cbc1238a29035615e42ba9261172a28bc5f88305133219141388139223e38641b082c903264a742208ab511d1091e2c38c8b0f221e743da85d0812f284423789e50f66162c50c880b093628dc6458791228a1c9c3ce824719061ed41228eb30c5a28a409c8575070a20f4517809701d20bbca03449b8b86158c51e930104161824a23825113ca1a9c1228a2924ee3df2237c35326010c26334858f0611082e2379303147e082c3048a37093628e44fe87110ba1082e9818a3f01c6082a24dc20b260628fc237860701c511be2b18a3c843b1a0424d8894841727f465c820b147208743598a36843b4c0c51f820b1472181c8a18969043a4d6c2a38a111452186c2fd87588417082c51b9303147e202c726420b88de28641058139038623a43d9858b12d227f42f582d48e2325a4174871084171ecc105896888df1ecc4b4846f0272082e10589fc88df0e0c4f2838508de0b94388c5a112d20a9443b8cc288df202c07d42558cd251dc6cd919d242211bc322825500491ace4058e52889b1acc1a9844c8d670d4c405834b1472279412286771422182451b8041027251bc39587a10aea1ed4514444d901625741a58a390aee01044f2866714224d6c51484e71f5d0ce62c7919d23c6113407286b28403163c01083cf257e51dc01282010c420394226432f84420cba0a0cb2306be2c1209cca3113e6288c304813915b60d4c3c44139958617cc2e189f31446182409c83390c362b0c9ad835315a23ab429683e7217a06346e8937310420d541a989ef149a3a149a441399446085c09c89ef120e25fc4f98339288a0dfc03e941b15c2182492685c1289a016ca1d4139920e085c4f988350272050457087111445241e52189ef120e292c4c04a43920e292c57089f3149e14a45214a518d023bda4bfc21b12fd293e19c861b120e04cc10b8a4b15c229445278ab694a327cc52883af0b81294619c861b1aa60d4c80c4a4f93e618246634a4b8672186c55e81390bfa08bc4f74a498d0236ea19ccc9715c20d4c64b8ae113e6292419c4a439a6e288a4ffc03302da4fdc828414f8632053c5ad850893e728c456c89f306a627fa3ecc21f05d21ad43ec49ff956e27fc66349f3992e2b841a98ac315b22b1c4f989ef149a179e1dc85fb043e3d8c76f43399446179c56c8adb06720d544f745e795b6293430487ed1586179c56883e726e61d824ffca4313fe27ba521ca430bf62b0a521ca4d27d62b744f989ef03ba2b84521833915b5290e3038a431a42190a524cab70c0a1e246634a31956e1a445704a23998e2ada3c4d39b25c60e6c3c48a039116342a4f9c9f3156d27fe0ee898093e71a444c0c35515c10ce65618a4d0cee091480c855b0e520ce22adc21f0ab525ee4bd869512dd25b661e8cf5081233b2035c06b06ad25164b691a313011fc602091068f4f4b4497887f088cf12a42338ed10fe11d06a1785ba888b16dc222882888e343f4710446ba686190221fd1e3220d0eb65438a2526d626e219dc3811b35073e2c885be83471b540da84171c39034e3d39476814b50c4a1640418ad202940698471067608cc6cd81a3008216dc0e78649234212020e7c0a501a615a4238833b0466366c0d180410b6e0184118802d075a0f243a08fed22d615d45628e4d070e15247ce404180823faa0d1c569014a034c23882330cd211ac048838f1bda16cc304938d06ad01060208482814b11ac2b480a508e20e0c0e781a3011a316c1b9c60906ad073e2b480a5070611c41ab86090e22170432f8fe7092a4d1a052c56908e2034c2f2838313e6073c2b489ff090a02941a6894508e2110c14d83730d160e3c21f86450c821c341b2866518a60d5c3408853037127fe06989ff02061b024ffc94508da1912031c18d030a018a4a2c94513e715a44904945839e25124f4c8cf13370a940f587e2928b02941a680d3038615a42408b291289248600d8d4717650e361c6899a8cbb396c0e243738d0e19741b940a592421a1c0528447071e034c1c28211052124862b4847124c20a061c18356814b15a405283670d15029604780a5039e39e2052c08f014a073e1c28ac4814b196c5ee80d30ad2199c4a2847d01b2040c05286491c0219aca7f829081a715a41bb8d9b01a61a2c2308019039e0b0414080fa839f27a42b483770d16366c0698461039e0a0415a8920839f006432e8377058a02ac32284b9039d27a61bb85690ac210fc4f9868b06ee197400c83730f9e02ac25d89e893e710fc2b0809106ee0c5c1b987cf172a02ac16485691b36034c94e49e986ee0b141648485050a3a1a4ebc1a10ad6430c32e80190aee073c0918644938f036c072864105f5261612289e892f30e1c07d48958b1a16e47ec92e28c4f023c04886268c374c241a9861a8d8f416ca4b92e300c2499230dc8950c362f34984834b12f22f1c54186c70e52459476f89848d8f2a0c363898590d2288a363c3010d8d25e64e3821712f2186c4c28bcc8d8f2f24a0a86c6938f186c5e693090c122a0ca4b85c117924dcc4e386a716ca2d1c7d78bb8938f0d549844985a61222541a5497997924c245418677282a0d545118301269207f60fe871a865f0c0c8d6832f0e35258e1a9930892bb0d2c3a1495b8a424f0a4abc41f084a4024879900e8a27402c2898f1290af2d0c60a89d715c2) (q (ReplayFast.packedGroup 6 0xc4c0f4828b190d0afe1698313035612d415f42d380c60c44048830f035650ec1838171046d0a2e0d584d10ada0e347488e591da507a633581ab1a6505c6188830f012206ac3db409182e20c4418981e90516024401b83a3134d0a2e0b886610c4107a60a681ab298a269c0b8866109a20a2c0f490f50c410a2e0b88311062606ac1458d3d006e3174051428b82e2198431380a302e20c44189834f057e08da0b8ceff02de150c28541539d9e109448740a185162762019c033005600c43e8818509ba0c4c3a593f5072501ee04b91ad0271018e2ba80ab0022018c52688350cd201ec0888105021e05c416985b125120e0c68482bf02a6516c05042d3949a20d403d81110c8505c633481ab127a366c112873f0b6e16d4346830f280501ee00880ab149a394c1c3857900f605c40d58b951b36126c32485730cae0b4a0b8c64501562934008857900c620d43348c89020619042d8928907060afc0a98ccb02cf0d04715415390d215cc19d407b8af221a433480610b6e16d43249289172a0afc8b640638af215d4792919c802305c45268e4d070600442ba857901562934031807b067211440b3883510d219a41e68fed02a610dc6448103199620348f8818508e2379a21bc0630c890f362bc81ab172a164c0538a3e867321a42c783830c461914156833882a713447b581530f55059e2c8944080f705bc5268835070e394c09280630156004401285bf0b8218241c181710c8a040c2bc8c890eae01f4434849b10ae16442278575035e03a4287833315e206146658115065a116431a80290076059c36d911522f21adc09b807b076e00f4254830984b2406a0b8c0ab00220e0c43484371b3615d44d38572824b093c19b8f5c80c70e0c52680ab061251dc334883502220e1c43480631a124a2426e811f0aea06a47268643024a3dac2d9807d10ae4c246f39305065a50249d4406382de29347298063072606140b84063949a20d408281111c9a190c1e685b31cda018c57843cd90d200444d38a4d01560c241a09477106a043c0858669282e16fc3328829042e131c28b818f02620f341929300879b1c8c3b983cd21ba1a4434b8856879b13c49844309870e0f341a08308879b4b4c2c983832805004652688351ca60e1c2bc88690cd249641fd87eb006a00842c880110b7216fc11881ab079a292c21fc62113410f364348a4d1ca615e41fd8035004249642c885bf0462096e5ca86448157293441a8e53070e15e44348ac504b649641fd83db006a00842c8847f0b7e02ac118425b949a20d412d810312f1096e5278609149a0e1c56288350af221a433483cd059a31a4a2191691c720ebc1e485b70b620f14217928909b219940af872d098e191435684a30eae075c098825b087e13cc5138b6d137a086c429443f8ed61dd48a287250a9a2b5c51a936f1399096e98484f30ed645142a6825a879b0f341c18a6c879b0e0c5278a4d070e2b142bc88690cd229ac5ca94350aea10fc23f83cd0b6e16c41e28a6f0f8d29ae5278a4d070e2b142bc866914d60f342db85b1078a24f43e3823b14df0d0c9e94a6d90d210dc12a4a6b870e21a43348523090a11fc3448f1723c60c3c5b582c4949f29341c38ac50c8129361a980ea94971ec464f41fb840607ea521c1a72251283e2d88a0e947f500c1624a3da92a4a7c1604a398cce0f0251bc0d923a50a1e14393529463408c80e8403205d28be10f821b135126164c28a44842713441094a29897a0f4485547af8f5e2d1c2114a23883e109480d4a198592014c43c43c387865272508d0b92192172c8304a0d9b063d4420f8413208d27f64fe90bf216610246f249fd93fa42942098dc893fb101420f8dd28b571e5c2d549f381ce0b7432249ef929e0bc448949e59a0a34ac131825d1d6d26064c4897f85e20ba44ea49698d2e2d3a4aec693167e3c2452e49178d2e2a82487cecf1af6107c7ed490b917243c4767490784ae361a474c47b0d1522f634b8916915f1a5c48547a794f20fbc1db8a848d43036417986a0861b0c345514759917a1d64457861b0f4e2a748a18aa10d2a29723d3ca7b077a16bc3cd87190c7604e452e8a710f4e2a3c2ba8579152e1abc54f899912ee243c5f848af915e009c09c48bd8cce0b3409c88af94e218ec1d783bb2762186a3acca710a8e151430d8759151d0f0e018802b07861d2a43bc301235121b6016801b046120d62bc89229043161c76f821f0bd6386a18dc5a10636087c1199024901704cc32ac21f0ca91fc6349861a8f6b087ca34479d8ada0df2299c52d0a651e262d887a28f07085c03e43518cb60d42395c7f117191c461cf88bc8d6704ac3c1450b8b2a142a2abc5e90aad048e1bf81228c5b010471a432d865a4c922e8c10f257904961bf81248b9b08f44574563830a3e5229ac4db1d3107560c681d489370dfc78e446f80c22d5a226c5f70a690d862a3923281a7034c83d4277a6e636820c9d4bb0b9a0a0c1c4409793fa025c65c40a58b9a029204bd301012e28e4405834a812f025c2f98a10812f2844980820b012e1b244748563147a11345178361145211bc51b849b0c3609dc1bb8139032621b224dca0d0a6511be980835309350d869808563147a025c10581ab0d92202c93081ff8af206ac0ff8247972a03ea04bd3010cce158c51e820b1016286404b8e4d1422) (ReplayFast.packedGroup 6 0x41dc39a86f1216a06f442280a982620d82006c00d010321ac34b88be809736a44cc400d810202a405f800d06a60d5404081cd0d2e021404487ef1046025c013804b0c3502fe34b88a6815350e40064081801a199c0408a63109d02061a98813039a1f940068869010a02243fc8027108a012e4139036801b02fc0e682930192267c24e88690cce0204006804b0aea4f7c97291070152248ca8b404b810a021c05f81cd052603244cf800d00263e347c8849d10d2199c040857b0ad6012c1d580a901ce47bc4f982dd1ebe3e1431e85831175012e1c886670cca0d0404380851f22545c2e38f75258e217c20085cb1f11003614981cd017e032404380851f2200343118085010e16542ce885f08023e242e593fd1ee90036064899f093a199c0d7800d018e020404280870aea3ca47c391ef0c462fc47af859d0ae21a2c057846d06ba074c7c6812f1d2a012c28e8f8e8193127433380850106438411d861f294e1f3c5b9855d015215ec70b8e290a3e387a05fc1cd0cce0a241498371093a199c0d780bf0196032404180870ac2003c0d6872d1c0a11243a4850f1c0e047c30a85710d16000c0e08e5d1c5e1d1437086dd0f1a1bdc319869303dd0a4e0e68667056a0c5c0e680850112021c1498f8a86e3199c18bc1cb18110ad60418089010e395c4da866705130cd4a5341cd862e0ad49f881cd010602241cb80871cae0a14144837113690e5e1cb8289062e4f7a1cbc317039a267c389849d0cce1d2218bc37f291907361bf86671f06073415ac86929b6021404482b5114e04e430d8097206e452483b42b5862e0ad41c5c697109d0ad60428089056a40da18bc69710890ad615a86970ff10ad63c5873720ee09ce34b882e839b073405680b30cce02040428089010e0e0c1398a6327be3e2c15a82b1062e3dc4a4b8f9321aa095c7bd43178cce073453183971072020405682730166199ca6d91ef071509ce8d2831704e50e2e0428089010e4f7c7c58f6505623e4c1c5883f109e21143578862872f029c059837f01020214044808713ae1a844cc93df1f160ac425b41cd839a1dea1c9d1a720ed0cee0428089206e434c44743398d2e2e92193c19b000e0c9c197c1dd0b4219ec348868f26120cb40dc90dd14ba17dc3394327a9b64dc2183c5790aea2fc44cc892a852b4dc40cdc68f02c321a404b867b0b4205840ee830d26a60cb439087970b7a06e20b0c869012e08840b08691266a0a541c18139235a0c0c38d86370e5e066c59e429590d2025c14c81c3167e0cbc09c41618532168433d81af000e17f4348868f10d2025c15282330d6a09e43e282090a524c1c14a8b3f02c216241cb81310266227430d429590d2025c1c1862d027246ac59742098bfa19fc76e864b1c3508064348096828324bc58781eb175500cea6d814f006605043358295260d05060d58acd0aea0504144857917e1053e0a081ab159a15e4a62814f05122fc20a7c1ab02822b34a628bf929b619ac019854103260a5425a8209040227fc0a742098a823bf20a0c033035613443358307159a08240a0856f03560c2c1c480d9032a2be20a9c1531d9e105c487421990a6219412b8259171e1ce417e4141860e150434181ab043234dc25a87890281086610c81418282028a10cc3070a821a0c0d58acd004e0e142bc866b190e01cc073821905a60bd475c4219860e082433585410d0606ac56680730066009c65285790aea0e142688c8701ce52740d385031e4206e42f18869097a18341938219222e2194429899d04b205e402d885d129e256447f93eb11dd0c9e0d58307159a12f42bc85410d0615d4013838509a2321c073949d034e19ac03982090a0606e4019835909ca3c84652860d0432445c4328853133a05e401c805b11721c3c45682591a7204646b3421990d206ac292910f000a0db487c86ce841306ac5668d9b0f750506019866b09a20c1c2a086830aea06ac5668027070a05d42938f21030605343dc8131064e085c7dc82091dfe0bfc1b681ab060e2b342a08d37097a00cc95186830aea4f7c2f188690a1e0ce4190872125861c0c3d08dcb12e205046d5833b04ba0e4c34b82188727303c8668aa086771a544ae414192e2050419d834f981e0914550433b8d2e12a45864339897a025c3d9833914122e044c28970867336ac19c888d17010ce64b88985067218ac2cb4339a15e107c8644141895e12ac34a8140864f06ac69e8bb1064e26841d383ec82a7054c6ba4307806601aa0a7c54309a219ac01b814f16410b4e0d5857908d10afe2d389f08517473c164417197623b4c14b80d9182d024601b8df529a900ce019817101220d3c14589a707ea1344335910b1cb24a7421d83268517269c24f866b16b100ce14580330a8645640b780910356134433591f7029a34f45d8853504221f42145c033134e127c2a1816f02e206ac889949d190e0e6c3e8803700b601541648c89031d00ce2a1816f09a2169434e83cb035634f404884d10a02149c1cd93f709a219ac01986aa83d313d4698841b14d105c60488eff02de150c578409186a619840b880910b724afc4d38063035618441fa84b51c4902468ac817106260c441878307012206ac268866b0b4a028c220814282e30c4c188817103d2022c14541e982e20c4418981e90517317401b41e9857e0244183830f0622))) (q (ReplayFast.packedGroup 6 0xc6e347869100c62cec0b089890066429a18bc68f0bfa1a44591867121a219fa090c669024100360069180861f003490742f3801a1b2a173c00d0d350a9e006869884eb2ed44d8827515910a4e1e58a1481c30384127428986fe3e0c32c8d4084df091443b423f90d20a020f7d29b147905462c980252805039658c8537167902d62d08869035a02d4072823303da17e40a841ed8cce181c8a182dd037a533c1a18b990a2e370412641bda286181c6fd829282a303940d680b5286e3b0465885fb03de06f46e781510d0227cc084885282a31a0c0a8831a837b039405a8ec1196217ec0f781ed05ca06b4434927724b20fec170803500424ff411f80e30d4e1fb480f830f077606f211fc681254e3ff42e68d8e83df03941728cb110d228cc2f4926d0f361c14866835313c507b607282e5016a32c40d688690b4214a434191430c7e08cca1b8ec113e632240818109109249dc92c83fb07b6149417083a708fe0d043108289000a1e6c09887050e4a0c94519881513c5039605a8cb110d216840f682a70bd203944fd8967046617e411f879b05d21c14809826f112e047e4ab94b481cb0a9c2c380b510d217e41a980e50a8a2c6c1808a970d2e296a072c35310d202d42fc82a7196217a4072926d0f361c942d0823303da49dc9a98a5b151a0ba41f3900a81cb0d4c07280b510d217e42d08233054e161c65885e903da1d0c4ba855b0cee047c122879f0d02173c2098ffc81cb06b40718cb1054e17a40f680b510d217e4072879b0e4a0b9c4c3936b03dd0b9e43480b50bf232c415385e903da06b407180e50f361c942d0823320260c7417f82e1204a0f9c9ad82e9137d0b863338f36854f07b443482a7146507b60d6860703d90a9e15380b5196221a42d08b331392088411987d905d201d48098681112e255c41642a78bf632c20f6c683035a199c323910311c6146c6fb4151a06206342078d9081cb35946018cc3139502d60f681ad016a1b2465885a10cce0d2c12380e501b612e42bc849d093e2b0425b82a70c4a1cf4157815105621984566847f0afa1c243878937126214cc4a042a7835a02d465882470972190407280db096e1b24560849f093a15e4153847f0e120b84344848085c306b437f80b50d9232c443485a1159a1d2c0cc81a70e1e24dc498855112850a9e3339217002e1a0408d4247848e2e5433380d913e615ec17081ab249e0b12149c6070bbd02d60d6829310d21bfc1a980b5110e201c40f93eb115502d665882a7035a0d2c93b82930b42199c17380e501b619041c490c306ee1a0405a94db03ea0bcc19d8317242e305c08d433b8306140c08d4317862e0f0c0398ca51f390c5e38590db0a110bce49b8941127e155c49440b586ee232c2b992170306061c3fb80b5058d0b9e153857a856b485c50c42a7835a0a4c43485a10af200cc0d5846124c21a842b98e4313e62e540538a1902250a4e0d685a105260a8a14bcc271b820a5a151c73b257a1d4c082810f022203549ad835303560b4c5259261051649cc4628572852700cc3a94289a5760a241dc8ba08513074495d8c0284f7035406e82fa84e72434847420b8d02415a100c5f310fd07be1a98a5a835b07bc34a81ad03df2cdc34b8bfc83db214434b88a8839b4bbc1798642837b26cc5e187f3159506ee34b8138835b1a4c597411f848a17cc2ad821f0d8903465248db8813700340f281170e8a1b2c36d86dd0d7a1bdc04d82e703d9032e793817f20c903261b1919c818f15dc13d40a9980e091454d40878d1e082a042c5eb263d02061f283eb10b5003600686910101020e8f1872a81032154347800d90d202143fc8081102600343f28083010e4dac10d921a810b021400686970fdd0216041808705d202a404282a6815302a410d80c903d60802054c2e901020324041808705461c5c3789059018e02a4411408581921c5c3788085010606ea063c0c905d2020c04382a30e2e1bc482c820081030d4c04040a98602020c04382e904360342044d0d3099e19d41f385310a29003600680cb015206f405488690102031c0a781ad0112073442a884b21a61e143c3878b0e3e1d7439b811f0a8e0d4c1bb868310262b3441f8edf08c621643048866839b21a40548081018e053c0d6808501121a5c44f84cf0aa61e1438f854706a61a0c4118edf11621a5430488ba835b02140448083100a1fe404b880303d6133c57540c790d202a400680850112020c0d688050ff21f5404b80c7099607ac57541bd8716229a0d6c08106a6032405481bd035a224430d884506761e0482c41bd819202040548667001a021404181ab0d1615cc0d6861b108a20640de86ed106506b60428083216a06b4377881d0e3e26ba0dec61b108a206482c86ef0e3e4d2434a8217067e226a0d6c0850112020c96d40cb81961f5a08fc7f920ee20ba054c0a910d21fe405fc697012d02a605f80850106032408f80a9105e0ddca628845216a04cc99586ee81531a5c040811f0192021404181ad0e461bc485a861b015206f20d6cdbd135e02a430d411f8102047c1a98822823f02fc13983830d2e204a064c00d0fba003434b87d6817f003405f80c901971a5c3ee40c9810203240658869012e02a41c940cb819202140418869012e422c30d40c98d2e02fa063c869100102fe040800d010a020c3eb88690ff2) (q (ReplayFast.packedGroup 6 0x3b5c8ce83b52955009600a85b103a60e0c1238669004a059c301860900fa3c2c10384310a220f9c3448015048e023c1fe81d30072030c046803c81870f3c32b8a12807b022c36687e88073180c304807d1e16081c218851107ce00542d881d30706091c04783fd005a00c41888657034a27b43a980390686085201cc6c3056e0abc3f4821915821462012c3cf0cd2366c0b88bb109f2084200ac1d3070e0e0c1038603048e023c1fe84e500fa18241998593004a16fc0a8812501c2197c3a981a90286062c0c28d27058e2ec490b803902fe532c6f3803d03d22f8c68080c303f2058c08b81410db645e41738137076206c400a41438a0a14243448142848f081c0e986030c1201f4a0d8b630a924ff41c19277048e00942df81510b22093c90b943b058610c417a87c1030643ec36a801d0349093e5c7863f0f82046c5c68b6115fa2e0c49381eb08b5091e0e983830c06506c9fe82070c1215245b1886918aa091ca0181df171e1f044ef42478b620e1c76b919d073a2044a448b8f018e277a103c06303a71824035413d964e1a5c5f240f59062020e07a8b1701064c2207ac86913ee087c07a8b190bd6258c52b80f51632161c2d488690f3649244fb40f590d2211c4fb8e53162e03d41c18ab3027a2c7c0e3c1610f8a4594438413d908e0d2a07ac8471ca62c5c193834b163d032e33b855b0e524542043c5790cce06ac8a982468107211c72640818b1e420c766838880b3182403880f500e2071c043808110d201641d7820703a604f40388083019645943b6912d0c36093c34b8a56849f21a41ab8a391f5e282c9b5899481970204043867500e221a410381d3027a020c39487790196093c8a8835714723ebc3fd424f8d2e294c3ff8a5681971ca404080870cea0c5c03880d710d2025c8a88aa3104a3932043c081062e01c406b886900b20ebc09e80831e161a0c29480870e52032c53086971539032e33c80cb0d2e186c04b89d1087a44b2065ca01049e235a043d1650eda44b41d6408180e204f413a80810d2e2c9a040c07110d204f40e983570d06081c51c827500b2021c040869714b1020642d85f3031614a40c282450ec209dc0658ecb1f92020403b840f00f2045c0f282f320c60b2c91d93431ca2158c04d904484eb21a404b8a8f16462f944e0820110b5093e122830115ee2c9c4c68b1923764ef20e3c8690a521a0c1ab40598b8221a443685b91fda39b402c836122de0c5c0e385230976092e1b094eb01cd08be1b0857a838f0d841544087810e45ac3868648810f21a433485c10b72197ca5e407186a6071c1c3806301060c5c434866916c6092c1c1823b04ea0d0419b824f053e036c11785b30b6e3fb48b7866509c6021c32291c70722148c038408781b60c5c25d931d010d08be18b8383047609d41a08063070e020c5b1886904960cdc127833f045e04945c7422f80c60e1c0418b6310d2092c19b824f053e036c13a822f070619a4195855911d10cae031838701062d8c434824b06820cdc127829f01b609d411785b1158a0c5c1c1823b067e19a4195866f171d0cae18b86690656199219fc29f01b60e1c03183170cd218fc8e3822f0af6228c73c852307223582127c869005a21b41279437171d0cde252829f02160424322432b871e39e214fc3871d4e039a13ac387048507169b881c4848711ac32141e78d1e01ea0e9c5d7027a2c0a0e3c0630106152209ec8691ca621b49914071810e020c09e8e5324ee15240e380d90c864d0c3ab8070838f1b043214087810e12fc4f94087810604f430485491ca649dc18b866901b203a411782170b6616dc3fb80870522123414f8f8306663c2c837833716c6152493b8e4313be071c0e9834504ea02041958fb120ce3d6412181e684eb428473b907504ea42da195cf0b0a92172c5068de6853f21a4041812113be447c17542918c1208fa043c0830c122d8c43485e3062e035c0b087c522ca0a441c180868523193c18e8a2a845f0364041860916c615247299277062e506c03e824f05223c2c117944f0eae1972117cb630a9221a45c787b106ae28441c188571bce214c25488c8827b21a4031837301eb21a4353408f878e073a041c083011e150469b408f845e020e07a864301ea020c434808f0d3e055a047c603027a21a418b808326a2023c19f80f51eba03840abc7530c8903866a3832a811f21a40418603027a17d407a83cf078e367c03e808f02ae0384929864481c3180c09e8d9f0b62204403e8f0b01c21b0c6f381c51cb61f7c3df841305d23984834829f2015038603e8de701c228b44e28b2d04360ba441640e187ce0bf2047cf0b1b3e00b4047802b0116035444287f5114a038438483e710121f7a0abc5f510d2195c1ab40f581060c5c43480f526a250dc760857b05ba159c26994c50aca0da41c08f0707124e8c32b83dc81eb020c1b08156810703d41e4856d010611f47a984bb06e249bc9d193b286e312e443d408390d22b341e4831701060e041c793a286c71efc58786a916710d8624c864086bb0c6477f433f89aa489a13ac45d04e90cee0c2811a863721a49da4087810e2b5464c43179dae393411788690c023b5c7268356845f21a40318356841314f430d41618bfa1a443478f0510d20e1c04b831700c615e459d8161131200cc30d831b041208bc10b849b2669) (ReplayFast.packedGroup 6 0x66c022810921f6008476083f882c719a403686670c26006416d816302120bda0b1c6690cda08cc04e86670cd6066a036c09d0cd21964333866d0bb64ddc0368c3d025217f400c8233112630aa036c10921f60084036409d82de01140b1809d0cce19ac0a0905d03a615240e64163808a05bc884868502c606a4295416382c6011403a81410cd2199c33583d10a92108a0b1c04502de442434286690cce19ac33686130c1e0064757823302ce14ac1e88163028e06fa0b1c1630282011433486670cd6268c4d889a9135a11344d2416f82820114333866b03be079c678842502dd079e0ef81410cd2199c335866d081e105467f8613003208cc0a38cb283bf050402286670cd602740ef8cf50826152468141df813a19a433393770be1058e334866d053208cc0b141d38852107c67641cd99d6108468141b992da06e48e08c348373101c20a8c3283533cfc23e419b828e30aa0b8ca2f1435059e33486670c1e059c65981710baa096466241718cb2178416d91c682cf050402286670cd6103c20d842502ce05be2a48cf282cf0114333866b1e7e1524675416382c60a6402286690cce19ac3368b63129632d20b1c667008a1bf208ec6690cce19ac069867c81c719a43338c8e813b19a43339506808b2eec16e83330a1e19a4336816300323b049a191c70466450417b94370eae03a40b7814101c630846158c29184a30e402282a5133607942548fd50139038e0b18019228205bc334866d04660ccc33380e312963252071c1410cd219b411991c72686143c33580e31966312463d84250836047465a8cad0db606141e886bd18ca115c37440e38cb605049a194371d8219a4333866b0cda224c4cd80e3119e39a40a2818519fa149c20d923719d5058e333930682bb19ac069415180be48da0a3c0d31125050e2c683c70f46222a0a0cde70372005c6e541378132088a092cec1228250dc11340d784164152069c67b01a64c14069812501ae05843e287930bfa19ec4348d65043e4c02092d37f01a6048e33d930701ae21a4070c03900e1034e070937f046a21a4069800702c21f148b283830d1e087c03d40e18cf6032498340d38cf64c1c069832f01ae03249bf40d38cf621a40b087c50e620384782838301a631a40918d3f04e24c0434781248247221c1c385750ad615dc14480e70246096a092ce730271034e78280e10706030c06940e38a760822070c0e102c21f143c9867b26124c14071937f26ae379a071c68f02c21f148b28869070651143c1807a81c319ec983807101a74dc40cd937e81930c5c76a80c3862e004406940ab8d021772047c693054902264348b848107045c187407d90d2051c22a406390d2473202cc61b007b1a5c07a401780b2005c2c783550071005e01e80110b7608ac0718016807b0d4c031866922a601f401e80110b7608ac2dc87410cd22e12031c07d00c600442dc8d9b0ae611d49a3407d80222e62031c03d288a00442dd822b0e8216e43348353170a4efc943403d86aa005201cc0110072018c3534039802a00440e68017007234f41608361172900e600b8d9b002200e400a8011039a005c16282f50cd20d842bd9153257a190201cc2bb1c32192200bc01500221a240d5837f039a005c2dd85c10cbe00f44cb82c305ea00e201ec0110c8100e61b094550495005e00882b90c8500561c180110d4e0054008822e802b005400883770cc2400c6f64015802216e43a083830cd2430c2b48377298a0d5c1e9802f1c990046304801504560a0400a822b042e004401c80d702c21f148b281e6802300e430486031e16005c00a822b0b6e085c2f1835700224c04982858b0a2219d403e813900f60c0c38d86a30992133c30d803d17fd01f66f383e70cea0cb434b84a906c61f34041803d90ea36d201cced50072005c00a85b70cd251dc8ce82ad05064c8432284bf0712004406493da807300541599476802f005c01e83771d9a00e201ec017002a19a401e82ad233a4844322403d802e00542d986228073005400b85b32246188a012c63f12f1005e00b80150456085c0e981610f8a459414881e6802f074c1c180250c1200541158a07142e511404b880f0c063c2c0e985b70b660894116801124ee2dc41f3801706261d6c2228a35085e022200bc017288a23c4407866909c219940d482bf0da615247d140258c120ca430481d3288a00542db85b3044a08b410b91ad0e36451401c891b0cd200442889135004a2ce201cc609002a085c8d6871b0c063c2c0e994450b6e16cc112822d0cd21a5c60a858b00222dc433a802528e2133c5ff40258ad22aaca2b8e2509c1005e29483a916c50056148860900d6005430480ab002e04fc2a44017802a00f40558869288a1824334876516c6005c3448e2d004a485c24283af078a16c438488eb03be19940909311252a09c426386d5086205843e287310eda13bc4728e731209009600b8689004a005401c803d8c7e121c4bc40398aee38b412d40258d12182400a80ab0eca2d8c1c386030cd219bc5c7863f055e0af4a3b815c802f182400a80ab0eca180c93b83870cd2454c12a8025052e0b04163863f002e0baa00ac6090c06074c103801506fe4f241208549070649dc3a980251bce19a408d85b122560d045ea4025994a485c3724015848e18240e98383002a00e40128de68073))))) (q (q (q (ReplayFast.packedGroup 6 0xb9e2ff814085bf26249b58a5c85b70edc0a042cd8a5a0502165c81701650b162ba80b2858310c411142bf89fa39f215dcd6f1f6e1a042098fbc855f0abc6c3412f825e39b2159c96b026626ea157d01708264072156cd89080a363a154c02d23160a0a14fc69511a50a5e51882972036101481042978816105c80b429185220ba4176891885231d44468411b82360502144cf390512412c20290528513102c20b9046850728345c782fd0efa353c202890682871634302949720b6511c3a088370286499497142818696208409e407d90d227e41418b2505022cac03e8291027a2084144429180fa21341a5428986a62962141c07d002e2cac140c693164501f691a8b2c8033006403e427780320c6a044c019011109d600c915284cf006455f426580321be2130c0190999096e00c871c84ab00643e9424f80321eb2039c01900e5092e00c84e6848f00643b3424180321102117c019061502de00c80b682ab00640aa422d80322f52115c01914e9089e00c83c0844b0064887422380323e0a10cc0190f91084600c89ea8417006430e42098032311a103c0190ba5080e00c84b083f700641a441f9803252ba0f4c0192935079e00c94bc83c30064a5641df8032533a0ecc019207d04d600c813483a7006479041cd803207620d6c0192451066e00c83a082df00648854167803219920b1c0190d15057600c90c282b7007c010859e82a314ac24b93ce82530f242d28141098a442419d411d8ad202ca08ac01921c9038e2f68140818b006416640b589560502059c0c5035a02cc00b8bf7016a02ca062c1ad0166005c05a8b30816702cc597868f167102ce34b869117fd020e1dd814080db04cca3a40498706001c9bf40258b3a00c400f8bf9051a0e0200cc02500321a1c0368049242e0b22036d50b004901260129217004a060c0bd818d00da05040ae86850d0e199c33581e1010602cc0718c95189232d40db8bd9009102ce00c8c6518d60a8400140838282009433486670cd619b432d89db137a19341dd8c7518da14b402a92370a4e2712036c1870049013e3a28f150dd1013620b8140808b102c0a04025809a006432280250a5219ac3338b630cb605040228413022a149c027866916ce19b48e48429083e02cc1e883e318da04147b6853900da020a059c0250282011421485290cd6199c5b1865b0826045429381670932013c20f8019016631b46358c5928fe05bc0e940b3804a050402284290826045420f85290cd6199c5b1865b0a4e143c027866916ce19b48e480191eda14e40368bbf29ce320467782d10302020c64d846d016603146734115809e19ac3338b630a4a05d46374045804a0114612804f02ea308a022c0250cce19ac5b1850f004a0124611814102b6011461986690cce19ac5b38181077630a42c0861a818b05642488115061d020e00c86690d0e19b4358406d80321a1c02b92d8808b009429486690cce19ac32d8b63009e149c0a88c22804b009461d866b0cce01b461a85490a3a309461f8493003230c4168850f0316061461480831845009600c86690cd6011424f802500da337c675839b025243c2012c0450282058c08e806d0842340c026866b0cd21a14297802480db199c335851b0a9101160a086690cce19ac022814b028219a433583d103be0064333819b19ae33942e88c9b0a9233bc287851d05a2124c640830f022e0732022c14100321a14334866b0a5e0114062840919b201b41318cae80db1024026841b19e22b1400c8cd904ba01b466040c5828219ac33486850a5e013400c819b19ae12ec460826304ba32b465f806d85be01b2022c0c502c6006466c8263008a32ba062c1630282105400c80c519c2098c0228cb6818b013425d86670cd619a4342852f0282103c20a81e70a92196441e82e30189079e67e8d03009a00960128bba83bf0c8c20f841319c904a69bc812883a732d40278c64825309a413181290baa32da0a5c14b172d07360c28c6c837f104c0a041b9883e05020cdcce519d2103c6194163809a00643224147884a0502026c04d0cd2199c0b1819b0cd2199c134825d028d058e00c8669009a199c65e81630c2633820cdcc2d02c6066a0a3c613199104a6094814718560974653414784c63452094c019186232ac12c8cbc81c719a4333866b0cda051a026c0190cd21a1c333866b0cda01343058c190d8601b465b82c1028d01b600c86690d0e19b41018128809b038c036804d0baa30f413191c5196d038e33486590cce184c2ec406d8032013467085d5003230c40368cdd19b202762078140809b01b400c86850cd219b40718cdd037201340fd8cd7090a027462741b98032038c6188267195506a620a8140809b018402640e384d201b461c86850cd219b41328c2b009a07ec0308485184230cc04ec45f0bfa038a036c06d013a0064334866712a1066e3098c3c82df095c6334167892e1a14343814103a63f64a73850f00be0124492409d808a02720b1c01904c2097c6184129920608ca04ec1412a2206e4a8881410cd219b424b806d187a074c0e6819f0a360fe2036c6690cce04a2022c061003219a4343866b0cda08cc0cf8ec507b211dc1454019813a050402286690cce006430785f1187a042438690fb19da00841fe9298803301b404e86690cb2199c335866d0c26006411981630bc2) (ReplayFast.packedGroup 6 0x8cc34082828027072c00980af121101960ca8644809302dc19e8065097601ac2b481150aea001c046806f002e1d0c321838922c6037402482c3016211b426f8209121101264349195253a05cc06184d302de0122061c8691ed20012032c065016f0cf432240ab8156046a046c06f0476500c13f838880df15dc4958195069a1914032c48d2579002633b936b0e361c9c8a840078012001c3218607047e019475785951bde15d45b9910903f501960038009285a019432186070c8a4af408280d5028208fc434827d093222dc037821705860b4c11792ab06a101be196930107e606ea032c00900ca01bc323860701d501be03280df01aa001c25f406580121914434800700de181c4a5806b06860d141a08387046600242e18639257a174490180e9068e02346c28ff31e26405403282d703ca34a48068b73016e091a046c007001221a4119806f0c0e252c0358333068a0d0c2e883872406023495e810501d212841a08383028209f42f185c30c72030c1d7949d2226066c2d7828f0fa21e64a5d89df0e9e091c294854309fe13dc21687530aca2da40c881af05c6279417491bd02ed030e0a085e310d2030c6c383b903fa08443ec81dc8187030c12e8f0e818701940a081e504ba40047fa82d11a5210247fc82fd16e60952046c14107a2052c8048ff504ba361a037c17104fa01ac1a180c30bbd002616e82e502820024729806f0aea031c2bb8b9502e202345bd838308650236003886904fa252c982832d077207443cd87190e4a4c040e29399235a33e409881bb102e4cda037c0b30012373c7298141000e19041a585e304fa01bc2bc8fff260a023477987910f3245143af826f2632001c196408d84fa050400383b9065901be0048e53069609c413e40098012001c06f80d5097e190400380df01aa12fc017857507f24d140468887072a006c30390fb0a92232a004c1ed01d5001e10782dd04160504434817100de045445b82f502be2b3413a80b3166a09f423080e70012001c982415f8d120ae40d5932302be037c24e86b882bf2e54490857a80df083c16e820b057a3b049a1806f0aea057ca5d836703c2147c6ff406f82e221a410782dd057a090c301894b04661a24105934309020bdc08494371d8205042bd852b001e01042ae885307120e040c285490b92080c03742bd82e209d410782dd04860bdc30193db018609f2107c6450c8612e4303860304fa083c13a8270841f190c303860304fa191425c8689041e2b142978d4704e3030c2bd420f8c86181c1c3806a8417022c1a5820b12f201aa105c08b242e0d2c6e782dd020620f4073849f04162b340b1854908f6046a105c2dd057a471a0b0c3e70281030e9838869260203ac0618217044207140d581630af22e541698e190c89030e98385790b42030c0b08de906ea0e0c105824f1e62183ca4a8c4482c34c140618869260205040b086970bf64fac1c1830c82c321a40619301028217ec9f5838302c1001e4348006818721a498093070376030c9828de9041e1ccc73982711e61083e38f91ac818706ec2ba80b310d24c040a0858901861ccc38f87950e0e4acc2d6813108964c22061c869260206ec18185a31ab64cdc0e28039822a06bc0dd832d10d24c0498394db05824c240619305041e00e413e420f90d24c2498081bb0606083c19640c39bde030c6f4829504fa34fc2f182710dbe399473941bb837609b2187c4a902810c2e18387a485e70ddc00a846100824a740cf8a430e5600dc058806108fd001e02c84cb0776237c9968007260109be1378d5f148d001e00394e88583001c16042e3800e251214ac0071e1509e6003880e84df001c5f5426d800e2aea11ac0071501084600389b083fb001c50f41dd800e2c3a0e3c007140d05860038a668247001c4c940d38cee09ba064c4d30165001e00380d30cf64c1c06488cc814b485c87e805323a1018e1748a64800f001c9bf8f0501a61654991860329761d040528062818303040a040d382464dfc003c327038e09e400385fd02c21f143c9821707d101269c78236800f1a4406981c7052a21a44fa94db0092001c5584049852a1684a6d8048800f071c0038279107605820e3c0d3052a119464c8235038e07720efc48108e611f205cce59017106f67c08f9904ba35aa0b8d1430c0e06f4171834303be084428b8841093e081a054c0170c7221a4294914305e6025c05482eb139e2cec1008353153502a600b852922860bcc1a985290d06178c43480970c360eec3da8701061e08cc054874304d609b47fa82e500ea104c92c82fc8153186c05483bb101652643ac8245050e0c2a072c8690af20d4c2a2935b2286178c87883db07f60b84017825b05fe0e142ba80e701ca05c4062878f1c12318488d800482e3178c8a18869046605c40fe830f05e6025c5f380a8861f21a417982a483fb173480e8dc504ae1d5c84341718f4e09145c983b700b103968a1874310d208cc072904d1ffa01641dd83b702e22b143c7897081cb1d0c434823301ca257c7fa84170f4e2b147fd40e590d207f4072830b10de025c29b8a248617274429b89b883fb07f418580cb26d626dc29b89ce861721a404b82f38a6e016215ac5450aea15e44348033035611840b18b95010e0ad415188ca83fb19dc0fe40d78a1e0f9c298927701ad0bae6038017181d)) (q (ReplayFast.packedGroup 6 0x29845008b090bce2d12008c00710d2004400a8013005601040a0803b00ea01ac00b8743015208cc5a287e31676244c52f898b095202641228ffb252e38f2054c03b028200ac00880150046001c31c80170e8602a464980b10d2e0baa058c5e3048a08044e7857501ae270a054c869017d01d601d8141002a004c01580410022001c434806500ea07f400b8a1a80eb01d400b82950422080411a4075975a26a41008a7c80cb077400b8b068077050400a801300560104008800710d200ec03280a900ea2c240658a54815326ac065897280eb21a40038011002a004c01580410076019410f80230bc61ad4174870104d601d4122833880eb1a5c53d406593ea28744f088f512c900ee0a08015002221a401185e3000e00ec04b807511c225840328a0080eb050443480070046178c0088015017e00ee1dc821f0bce16bc3cd8725063a194c01d869712ee0b5447c403b94c20b7c4b7806511e500ae03580230d0200ac0358017000e18e401d8c3705d500ee4348007005600ec31780968077001c01185e3002200ac01d807501521f6434b89d08153004400a8007005600ec0bd8013070a060c092814114c221842f380fb161100ee035801510d200ac0a08011002e08cc0038743007649dc09e80a900fe0a0c1e181728153004421a403b807601ac00a88690056008c0a08011002e08cc003874300260e141ac85e30a1e15e405780a924b20f6c07c82e101460bfc1b7836d06ea05d405880b71336054c31f8346816f03a406a80dd01c102c646c894d11da4fa44a940a9807621a4035800700460054057879d09a200ac008801704661d0c2f1852702ea4bb465d80a31baa0ebc46c88fd129a0a1c476403b80d6005443480230282004400b8233000e1d0c0098385015202dc31f91410d823b0448593db007649644f480b08077008c008801710d208cc0a08007002a1d0c05b863f01ca046a015c06b0282004400b88690466001c01d802d003600ac01780d501be50dc79990fb0af615141548c870f3a0f5a01dc06b002e004443485e500d60504008801710d208cc00380150e86004c1c28359007649641ed9277093e4fdc07c927907be0b84287803501d21acc1b680dd01c2060c05180e481c325c40708a231b1635646a18daf1b26124417740e1a05e3a4c6c740dd8046001c31f9203021e041406e811901c23dcc7de8f19126a391208cc0690fbe312c6c58d871a1e425c6c98d85092239fa070c25d023d03767fa8d81083e3ff201dc06b00460504008801710d208cc00380150e86004c1c28681010e02c456288c124060414875803b0ea638f46c08ff71ff23ff42878932816305043fe885280770054009806b002e21a401180070e8600441198681070a050404383c3034e0d6456288c12406043c08283d10ea60aec272837d0a063aec10694990b023dcc6c7803b0231021e340808724060a5a043c68113fa0abc1568a0d0b96107c811406b802a01aa032c3b90132119a00ac007002201c463980228023008c00880070c1e0d4c00a8887002605743d281ff060d00560a58013070a00540ae837700460044003886901ba0104566823f158a019432282f3010e21a493b857b093a02c488e82b108fe1d2c0ec815b045902c61bb836d01c20b1c0588ba681bb052c009815d01ba15cc2bb8015172a19142bb8015172a0e14073815d06ee008c008800710d2041446382c90aaa0db40cf815481bb008c0a5801306ee5314019812b0ea605040039277070a094c0ae80150022178c434814f05ea07d4032815702be01d466790fb0a8e014414481a301ba5264298817102d222f20b8c8fb048a25320b4c5890f5222ba0afc5470235055ea4e85030e1205cc002414f8296004c1bb94c50066055a0a5c3530257008c00880070c1d0386344847b2a020b1a046c6811fc5008e046801310d237a4070808d002637a44348ded06a6008c379930504fa310c13c40eb86a6004a06ec8691272239c14088f6819f1ebc0a040c397320f42046c64107060234003838504a502361c2808d0ec501960d390db02560192046c015011a21f4075401590d200541bb8460811b4d0c00d802d10d2220c11c801701d5004e009808c80df21a403740198d2e01f2009c06b0282030c00b800710d215143a18195018e0ad4009852702f6005c4348233016d004e06e806b002e21a400385450282031c15a8233032a15e4061801309b6157c06780190476052c0c3921703ae11e437d88cf01522f2c72d88da829701ac00385450282005c43480c7056a08cc0ca8743018602da06ec06b000e151400b8869018e0ad40ca87430af2030c0c181751a5e149c0678267028221a411980dd028a076428f828281bb08cc0a08c6103320fec14140c3802601ac00b800710d202340a7854109a21e7411580c323ee05d429380c784b64fda061c86907860994889815b06b902be0c0817904250236009898280df07a41eb4065a266059a009c0130aee0efa024c14121f602aa009c06b002e15a4490806b00ca12ec6e7886904ea01241c08007028215a4046806f002e37b42e38233002602bc269838f09be157c241805528b6062c05bc0a9171d02be43483810aea05a42b480b70382159424a8187015e050205bc869070215a405b927b001e3c1c2418709000902de0a081d70aca12547e180af90d2) (q (ReplayFast.packedGroup 6 0x18a035c0c50979005600880150d05006e8ed923e802b001c008801b06aa0d4c2b7856d00661a2425e801509aa13e427d806b012a333c05287e0812b046c1fc8ac12786063a035c689003612d42b780150cbe135c26a84f9105216fa00dc5e3003600441aa8353000e01ac04a80970d2a03060088c0b13aa2a843de833110dd025634b806b802215b400384bd06aa15bc1a9803300fa01840358693161901ae00880b1000e0be4187909907fe1a4c3de8a650e86456c5a740619312025c5a08911160a04dc52e401b80220d541a985e30ada00cc2d08233000e12f400d807d1b4e015c4c48097160a03c452e4057816240bc028c30f01962c3200dc0070d2e025c34a8ba913aa03c455040158022005400d856d0d120d5402880610dc6015a030c16f046d015e0088033003615b4281835300a20184667805680c3004400d83530ada00cc28180510fc2015e0c7949d02e50146008835506a61a2400a801b096a140c2b683c700a237d41308683063216dc0938ca50dc6063a028c0110036283c341401b8a0a1a2431885090eaa006c1f8801d000e02541458fb90591007600880170979006e008801b0a1200cc0c1811b03f21ef493b401b80221a0c28480330306046c00d8225044d006e01985090a0a060c08d9109002a1d5431886891762198421f401580221f6c344801f0036007400a802100660184284805100ba015c060819d058e0fe41fe82d901b6450c17d406180221f6c030805b033a01ac019817122861dbc91f4177994224420b8c16d079e012a0b6c68300210306008802100be017402b811b033a12f431f91430181057e10f891282470e3c25340cf819e16dc08d40bd80d6032405e40e3a25a1d3407140bda4d202f2071c16101c6048a0adc1bf1fc105463e18d7b008a35da089d10908fa054425e40bd971a02a2059cd391dee02cc77c40af9a723be40d48eea806700cc00840a3806252a489440338fda028c019804b800e1832019c0a30a8202f444e91f7293a1fb4a08804b00d613441ee8355228612f40af852702f605e4a5480330af23a2c17c815b0226233c3e780af053e23720afc54122861fb4268815f044905a60a38d8482bf150405e91f709a2028c1cd83d500b601541aa889d293a053c88983190fda12f4025803305f21bac1b680050002257c057897a82ab39dc04e8d1e828b051468c81471ce9051602281bf1a3903ce0798fa1028e358a079c045028902be0578e5a817b0534268928706aa028c2a0800700661a0c13b81750302060c17c860d0a4e05f41fb85d5044a02f45c7834713d2058c5668503097a5344a4581131d5e1f3c05780f3203606e46c640f3828e15fc30b89d2815f02bc3ef40bd86ca0e02057c1470539028e2a087bd09a2150405193b901e60f1c0ba945081471344943801706be1504344806b0fda12f405780a3079e0f1c2db8503042605b40bd94a902aa02f40ab815b8daa21740a381b482af2f6c62641559a7a098401b40a38a8213441aa80a302ea149c57893f70b7e00cc8b74153800e20e20a7c3530021052e166941e828b06fc6b341418a3e145c08d40f187de0a1a077c0f101de3b6206ac0d5054e1aea09ec13d1fc23fc40d48d7a827b04f404e80fb1afd04f66bb80eb1fc904ee42e81a90fd104ae064806b0a0d049624c923e824710ac0a0411f87c2050208cc403028103ee206814081f310240a040ed8836050203bc077028101e603c814081d7109c0a040e588220502070c5f30281037e20c814081bb101c0a040d78842050206ac3b30281032e2578140817f10140a040b7883a0502059c429028102c62988140815b14dc0a040ab8a96138a054c5650165029e22380b2813315740594087888602ca03ac577016501ce0d080b280e315ac059406b8ace02ca032c1cd049d012e2db8072809303b4373404185d60a5201dc67722a100e61cf82be8057181450140278d022252011d29d048100562b6838c8027189c1464011a60e001e00880230026009c00a8017028200ac1bc89d7018a0a8c185886908c20f441c28007007600e40f98e43107a127c024801d0042056c271816706da0b1c05280aa8077004c00883790056031400a8869002e118401383d1070a001c05680a7107a49dc02440398022008c0098027002a005c015837913ae0314151830b000e04ec01c8021028a056c9fb81d7056a138c1b7816680730044011801306f221a400a80170056118401380c507a20e1400381410d620bd441e90fb24ee02aa015c01500260e140088379018a001c3a1801710d208cc0e1888706ea058c18a9439060a059c69f859b24e600ac32291c7228204ec22981d680570e1400880c51c321d4c5798e47028a075a011c353002b005401185e3000e21a414a823f002604ac038827d2602071434b8221275e01ea00ac015047e005400880390046004c00a826d10d2071c00382950bc6048c038827d0b0e247a00ac01500220dfc11180b329b6045401181410bc6001c07a802b091e00ec02580ea8077132c434803b00822c143578b3e8083132c9bd88430ee216ac5a6403b812e210c3d9402b80220054a6d80f506fe088c01180170ef63d8408a81411676019429b83b709520a8c124401586a6005c011886904660504008800700261d0c06283790386009c1c2837520061f8c1e882e1010e) (ReplayFast.packedGroup 6 0x2a406d803507f6046c018801f005a39b425e80130152036c01a800507f6046c044806b097a028c0788593003e1b5c04c827681471a24051811c815300c400f808910d24fe40628159013e4f040a7818f0a4205ca044c14f091900e607c81e0804b046c04480150982052436c80a9020601da002c14f015600d406d8ccd015605b4066809f004a1f9c01c8033002a1da44348004804b02ac0b6809f0062007c08d8111020a009414581ab06fe0ddc1bd93c3000a056406bc01b0191009608d80ab02da035c04f80d9005a007c43484bd071203140798acd004a048a079c8690062007c0ac895b000903760be8156818f1a5c48c40bd817e06e46d940b79b6242040df9086815705b4018801f005a02344c780d903a61782008c5e302a2051c04e8010815302a40aa81b31f4602746b440a9828a06cc079409f8202043c083816d013e0334046811b0fce00540e281810a0d023606d80d9006a00b400f83f9011a0e246fa8064813f053c04f407780ee06645c7409f821e041c06d803507f6046c1d7816d000e18342db88690202043406c802d0e8605e47218181013e4fe405580a9073224f426380b70e8607fc5c740b7812e186c05b82291292251c2f788d4816f23e409989e48157043c08080d9023a12040538389071e4f02054c0350062006c05593c0813f036c05b4077a13a0bf40df8d0c80bf01dc02f408d86b60fdc1a0806480ff35ec0ad8fee80ef0374054405f9b8642b40d4909e807b005408d808d0a09008e014802300be00f40c2816d029e21a403b80cd01ae027c1e18033002a05240b1809102ba01fa048c2a500d225fc9ae8b4080ff035c06683810b8e07a405c835b133901de014802310d200f40c1818502da05d40a78077000e1d0c30685b10b6e024403f8171002a13f409483c702c6059c1b28381010202f203fc00700e22dfc17c82c500fe5072048c029030a05b4003860d0046017c1d78869007a025c0a780c70c3605c436890e902721dd40628725026a0bfc04840c782da16c4019801509fa058c0b38365003501de92c802390d200f404b8029030606140b68175029e046c00380790c36008c0f392770c1a0bfc9fb850f058a04840e780c7099606bc10b835906421c6c39191450ee6153c874819703f1008e0c1811b00f2186c06685d5011a008c0f6805d8106054a01ec05d00ee00f204fc029030a05b40a78869019a07f2046c49f0cc60504103407780ee02c4019801880ef00a40c1818502da053c4348ddd00ee42ac02a84fd011a40bc131825921320864830408d8b6e008a03bc029030606141d7811b00ee01e601980150a0a13541ad4077807a01760148183030a05b40ba814f10d213940568ddd00aa42ac16d81831bba015408d805d213a17543a1405d800e060c6ee80552156046c03b80791eaa0b7417c84e905323a0404f86bf0dba01740f3927703e6384c0b28fac80bb001c17c82dd04f6178c06685d507120174046405580aa40bc1318259213241848da929f019a1f9a0b8cc6102e239f20ffc0ad007907f602f874b02b20f44062806e83f721a40ce41f99aa206e47aa41f38a1e49da090cc6102422bc41fe408d8372378c04641c9839203d20f6cdc30612412a0e4c08305b62c1a048c31f012d01761bb805d033e4a747b480910392058a046d031015e40ba008c08d002105460a880108187030c00841438286004200bc0170021079e170801081a3034400841e184e600420eec21d002100ae015801083a31d6400841cd97320042013c0270021072e3638010838f1ef400841c5891200420e0c6af002106d644b801081df092400840e5a762004206bd1430021033630280108167181c00840af8d020042034c2f90466403a014c011015e3be43408a51005201a477581bf1a721c2406d80b3016f00cc91f812a816700440578ef914a201a477581bf1a7200a41a9870d1db221a401f8ec7016e01562db9500807f004438480d900aa00fc12986050fcd01a6014925900520e6c034803306b501a600880af1df217547638605005201a469c839b26f22262034c01107361c2406d90f11fb218140198478805300440578ef914a23b9405f8eeb037234e40668ec701663b641679217000603bc034886901ae061c0bd8eb11d1a079407283a507463bc40148efb205a124435d8e7f1f560a640f38ebc81cb00440578ef914a23b940dc8d3921f6036c05f8eeb019a3b1c0598ed9242e21a41fc83fb0c0a095c75e823310f206ac0b140d7802202cc76c80af1df2294477281b91a7202fc77580cd1d8e014c05bc2571d7902ce0088ee5015e3be452881b91a7202fc7758109254e00849fb8607025902be06b80110bc602bc05b8ed90e1a02cc2a289c71fb102be2f18eeb015e03940da40b7816e3b94134825f1a7232a476341bba6b6004206bcee5016f035c05b8d39036b063477b41a7802a05720d1c5470021068600a8033168e2e2a0cec007259d066e3f88a888333011417e4195810619520c8c9e71d4505f670e87e901f221720b8c5b1024105be041890080eb01d4078413781c219444ee8a4081c303841738a44824f025c5508287181503c69e884bc81bf40c46c680d72035037606b80dd1b99029605280eb01be03ec6df40a5814a371c08c8dd0815342ec07c8dde814b03b404e90a2812b0474054406385da)))) (q (q (ReplayFast.packedGroup 6 0x56434814f009207a402280070066068c00c85c7002a02e41ad85990bc101260a780330346005406b8504808b012c0e6402d829e2992001c189269100060c08049019a000c0169113190e02bc00080150a0e0114509402d809202bc000801503021432000c003009e01240c380cd016602bc1e8811b0baa01340298057000200b46d881472109015e82581471b2d00060268049015e061c02780cd00060f4408d825d1b86372431e82571b0e127c02480cd00060f440c3804d009e370c0598001029e29fc1878aa0800301240c380cd00060f4402780af023621a40cf83f900020192029c04d009202bc0c3804f019a000c1e8811b0baa3714826805304ba421a029c049016600b2026c049015e061c06680030166014c026805701da00b46dc4057809a012405980cd0006014c057804f005a4262026c049016603340018053009e061c02681b91b6e00b616e90f8800700b4001814f0965000e02b8049019a02cc2f18869029e0604001815d023a016402f80610d26025c099819502a50186349817680bf4b3c02f80c71291017e0998195154a302c0568d5480070124059804f030e03342f1800300b201a402f82b300c2276202fc0cd011e0334059805f0d264d72034c8cf0efe017a001c049019a08cc43980b30f82013c0c380af0bc607d4001824d00d21fc406680b3046602bc1768b8f00be02b4152406980b227945c784ed015a049a02fc23305f2017c0344061832a25aa016c0c5005a012408a805708de053c030839b019a1d2c3f388690632089428f835a80c3013c02481870166031405782f90b8e01da02fc169036900b60a78049009e015c066811510d200b405781870236017c1fb85d50166178c032800112be018403380ad0335019e04b81d11535018617c80af171d017e02480af030e013c08d8869029e031412d835a80af053c4348049015e005406680b303020064283850d02ba2b3405c81c5052606b415b85c71e69014e0e482f10d4a2ebc16d8bd0809f0124059922c8093062c0b640298052012407d80eb1a69012669d809d1ddd011e0e58a3b0055011602d81c4807b043c08281d680330be40d180150032011c0e685e3009200f4286818326ba004a01ec04710d200640e69245008a04fc0a7803d0d2a0182022c04710d20a940e68869248a011c00c935d0092068c00a886905f240448058045037e01a40ea8d84809300cc63881a300f1011e3498018807b068c45a80c90cc6197c0a480e5002a00cc0a7801b0ed203140e1837920060e140ed93d501ce127419a8628803321a40ce80390346053c0e685e300322d0455080c110de0c040b58287047a0d3c60983af00f2311200cc0190306053c0198131039a00e40d1869714ca0c0401e804700f900f62f18033169205ac7b68b53075e00f40928030808f053c53281a3038e02c40d08b4f0e8609140b09054803300e40198869033a006410d8869029e07340d180150a1a491428384d5075e178c01982f9008e018c174828707fe0f245ef8056808f06d44ad835b0a25010e08d80af014a017a01fc697175100e64ea8697132100de09d81908063001c25e811d014e01d2016c2332a022202006c7470141002e8ca886d22de3fb40298003006d001634a8b3c8007001c0a7816d00720014084810b013e00d4001806700163fbc7f08fd1017e3f6c23c85b7007e3eec12b8fc480170014085848d00d6000c014800d0086007c06c809f02f60d640fb81b7005a32747aa800b20fa0814939902f1f5a492c7cd402d801a00140858039091a01ac0018029036e019c021816d02f60424051802d0132079408b874500921b6c0568cda805b06dc01a801f005a37d4018847927f216dc01f8e6d019a115c9db8215009e0a1479182911e75003601a816d01b6003404683fa801b0014085800301fe027c71b848d06b200e40358029006200d400f802d1bea3a04051817b1c221d1436d91852442388c0b68e75017e39bc23c85b7007e39b493982148007001407f803900d605ec4348067008e003400180a9008a15fc0518e0d012e186c0f28a210e89019e2468035003e00b46fa816d01b601941fc4047801a00c4002848d006a007c0168df5007202a42bf80a3008a01340b6804708f24fe42db8e6d019a115c01f8215276e019c7448f1f036e5262033c1e3009e49cc74d40479e823b840f28048801b02a400280ff021203a40fb80ab0306003408c8f4d1cee3bb4033804708be045c37480d522c100367a38e712142421c03381e509163b9c08b8043036e026c08f800d05a242ca055c0a9006200142468035003e00b46fa816d007203fc084886901b211e49fc85b71cda033422b803f062a085414281c302b202f405b8e770156408a05ecedb1cce3cf40db86e924e6492c7cb40b7816e391412b8e4e816f02ac81a8ffd1d7e172c31e949e81570a844c082570efe032c1598ec8815305b401c80050212027c01a80a91fc63f4c08c8fdd08f216dc01f8fbd04ae3f1a054c035009a01147eb8fcd08f216dc7db803f04ae3f02051c2cd0162186a04ccf551e9602fc7a24039800a00e40c1812a81131b6418780cb125901ae0c180048073036c019923e802702dc05e803901a100160b68005000e183400980890066036c43d93c08027001c0b680050c1a00c4016801f1cda02a42df8089000a) (q (ReplayFast.packedGroup 6 0x34a2280af0026053c0f78a65048a012425e80271681004e0a7801b0012000c0258011002e0034057944506fe03d42e18333048a07bc5bf8049097a01c4011906109da02b48258b050b6e16c465280bb1b3a2cfc0df8ee320a5000e0018021002e067400981568043170c00e40038036000c010801b002e053c0264025829e23ca00dc01b0016009400b8156804b00440ce80090016053c1bf80251b3601c400b8677060200a434b861b099600ac04092c28057162c37a40298012002ca228695002e00fa013c0ad20c1009634a80110012002ca22837f029e005c00680af151229fc16d8aa1097a02b418790ab0b6e01546528ddc8037001c0ce814f00261a5448b40138022016409980d28017000c0a94009801206740038013029e006c00588f30bde2462005c013000e00342f1819d10fe004c0a780070015006e008819d0026086c02c8133064a1c6c393814f000e00ec00540138026001c4c886931311004e00386970c3100260a7819d000e0094004800b8022067410d800d015e178c17c80030b86018c00d8a89154a2a8405681b50b6e002c8b793f700250096003897b000e00e40088245000e1a5407a89890b861d0c00680af015a032c8308a37097a03141c44021829e297a001c015033a008409985eb0006001c0a7819d043e055c0e8800700361a5c0164021833a02140ce821f26bd000e0ce85870bd6087c0018cf7043e13ac45087290075007e003800c803b001c00cc60d0019003e1de94fb0382024c0388073284900360b68529001a003c00c81fb0d2a004417380f50d262cec10f816f0106202c3e5813912220314582401b829e1a540254019829e006448b8a64803321a40ce801100b2003c02e800d02da14a400792430eea1c9476f8152801f006c43481bb0032007400786970022016403e8a05005a01b448c401d8022006400681bb02da14a400f807d01ea00b458680490cf2007407e877716a605840ee8b4e803f1a5c00d401d897a00640b6818d0376053c43483af05b6010c4449277093e0fe412580350042007200dc011003200340dd816d0a52053c434861b012e2fa45508679060235540998949001e2ea416d814b248616143ba87252692085c2dd4019801a05b40c681bb0a52053c434801505ce006425e8693012e006c93b874300860ebc92187750e4a007c6ef90bb20c62c7412c9348803f1a54024401b802206ec0a7804680330054006816d0a52053c434800f0d2a1a4c04b891114ba04cc6aa400f801a06ec0a793b70035003600a800f003204740b6818b031a06140dd814f001a0ebc0898163008628dc1c490ff06d2041406e400d801e05b42948869003e009401482f90466009c0158137001a1944804853f13dd00a600f800f003204740b6818b031a06140dd815d0226011402184c301e200c40828087005100ae173802790d208cc0b6818b1fbe27a480f4025803e003c00c811d02da062c0c68185037614a40a78a3b0056044c0b18043014a03dc51b838921fe0da40828037005e0094173882a803f003c00c811d02da062c0c681850376053c00f815d05f2009c0198a3b00561d0c66881568067004443495010fce006408e801f02ba0be40b6818d2316220a017c00f003204740b6818b031a06140dd814f147600ac295874319a200ca013c0110032047400f815d05f2003c0b6818b031a06140dd814f10d2024c0459251132e016c94180db02c63f6409e803d004e00bc3a1803306d2230c0d8813301c206f201ec01103b21c441b58094805f006408e8163001e21a40ae816d030a05fc294814f06d2025409784c70b7613bc10b87710eea1c543928693012e4d7429f93490556234200fc869001e006408e816d031a06ec0a78045003e00bc01381630e860e041c48a3705ba00f424081ad110500f6008814f10d206ec022824b03d205b40c5818d030a4944014c29b005100ce49d895502c2206a017c01110d2053c0dd80450496003c0b6818b031a06143a5806f00b60694014c03702ad007e0088869029e06ec022824b03d2003c00c811d02da3cb405381630e860e048ce950103be03dc750400f801e00541d7800f02da062c0c282cb0032045400f400f90d2053c0b6818b030a0b2c0dd80450496006408e818d0086130c082803d001e120a00fc01110d2053c17c816d0a5200a400f85c5042e09dc26384ef0eea1c9403d8693033a10e418e402982da0634434802926da220a014c14f0b8d0066008816d031606340c281bb029e21a425e80190086030c9fc802900e20b2c5bf804503d20be4849802704a2220a014c16d031a12f40c28869002a055c01481330339009603e80e3122900660b6818b030a06ec0a7886924ee127c1258fd907f2081c1658035005e008417f8019003b22cc0a18230803321a40b68529046e005400c8153010636540ce4019897a05b40c681770112037c434819d0d2e057a00ac0590023073400380af0032069c0198869000e053c02280150496013c0e680af019a014c2e38131030606040a68019123a00740088023019e00940968076809f07340278869029e00cc02280150496001c0578019123a00740298131030606040118011011207ac0284053829e02bc019801b0255013e00394db00310136532804b8d262972024c051160a02d45a04011802201fa022c14f23b5) (ReplayFast.packedGroup 3 0x202c48c80c50c762ae2005c0030002001c5a740018022054c07a8083033a054c0048639001a178c10f85af0f361c9400c80010016004410f80f51dbe0c9409881331f520092005c0110c7200640008153001a178c0ce821f0b5e1e6c39287191202002422b80f505f208cc1928133001625f406288d28017004431c800d01ea0bb415581b51f6a02b40f840098022054c07a8007001a02bc0048b0d16820ef425680ad145100260088007001a178c07a814f02a6000c0ce808307a2012425e80ef015a0b3459e8b0500fa087c0b7880b012205dc09c81930356003c59f400380160044004800306fe006c07a85c3002e))) (q (ReplayFast.packedGroup 2 0x2e00086970022186a004c0070022002402c819d0016053c552800f015a302a007c011129e01644d787230ee604cc6aa84f109920b145f6400b8d2a0002004c007001a178c0ce80010032053c00a808310161a5447f828727d623740c98958800306740a980090002002c00f8011043e03d42f180b30106) (q (ReplayFast.packedGroup 1 0x334001869312d10006003801d001600240a781530106003c0ce821f001a178c000869725864fac033400f801a000434a814f0bc6064c34b812713a9) (ReplayFast.packedGroup 0 0x8690002005c00680cd0b42000c00380050081001e0008017001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36463 : (runProg 6 (evenMask 217) (s36463,get4 s36463 0) p36463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h92 h96 h100 h112 h118 h119 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u28 := (R u92 Z1394 92)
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
  have u111 := (R (R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127) u128 128)
  have u79 := (R u111 (R u95 (R u71 Z751 71) 95) 111)
  have u31 := (R u95 Z1553 95)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s36463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4275,(R Z7500 u119 119),(R u1 Z3 1)⟩,⟨(R u1 Z830 1),(R Z5347 u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1817,Z5826,Z1817,Z1817⟩,⟨(R u20 Z2686 20),(R Z6900 u119 119),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z194,(R Z4502 u100 100),Z7705,Z194⟩,⟨Z1051,Z5462,Z1051,Z1051⟩,⟨(R Z1974 u118 118),Z6202,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u92 Z3117 92),Z7027,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4966 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z5599 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,(R Z6686 u119 119),Z2177,Z2177⟩,⟨Z3509,Z7176,Z3509,Z3509⟩⟩,⟨⟨(R u92 (R u76 Z584 76) 92),Z5233,(R u92 (R u76 Z584 76) 92),(R u92 (R u76 Z584 76) 92)⟩,⟨(R Z1547 u96 96),(R (R Z5690 u100 100) u112 112),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u64 Z2473 64),Z6793,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3733,Z7330,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4342 u112 112),Z7547,(R u65 Z23 65)⟩,⟨Z882,Z5373,Z882,Z882⟩,⟨Z1834,Z5954,Z1834,Z1834⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z6926,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z271,Z4602,Z7799,Z271⟩,⟨Z1088,(R Z5491 u112 112),Z1088,Z1088⟩,⟨Z2030,Z6330,Z2030,Z2030⟩,⟨Z3324,Z7064,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4995 u100 100) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5617 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u111 Z2228 111),Z6729,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3568,Z7221,Z3568,Z3568⟩⟩,⟨⟨Z635,(R Z5256 u100 100),Z635,Z635⟩,⟨(R u65 Z1695 65),Z5727,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6816,Z2560,Z2560⟩,⟨Z3789,Z7378,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4428 u96 96),Z7583,(R u1 Z39 1)⟩,⟨(R u20 Z922 20),Z5405,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1900,Z6030,Z1900,Z1900⟩,⟨(R (R (R Z2925 u118 118) u119 119) u128 128),Z6953,(R (R (R Z2925 u118 118) u119 119) u128 128),(R (R (R Z2925 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4668 u112 112),Z7835,(R u7 Z304 7)⟩,⟨(R Z1124 u118 118),(R Z5524 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2079 u100 100),Z6422,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3376,(R Z7094 u119 119),Z3376,Z3376⟩⟩,⟨⟨Z472,Z5031,Z472,Z472⟩,⟨(R u95 (R u92 Z1368 92) 95),(R (R Z5635 u96 96) u112 112),(R u95 (R u92 Z1368 92) 95),(R u95 (R u92 Z1368 92) 95)⟩,⟨Z2271,Z6749,Z2271,Z2271⟩,⟨Z3642,Z7265,Z3642,Z3642⟩⟩,⟨⟨Z681,(R Z5278 u112 112),Z681,Z681⟩,⟨Z1735,(R Z5761 u112 112),Z1735,Z1735⟩,⟨(R Z2612 u118 118),Z6857,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3854,Z7416,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4452 u96 96),Z7623,(R u65 Z71 65)⟩,⟨(R u20 Z980 20),(R Z5438 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6106,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z6985,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4939 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5570 u112 112),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u121 Z2128 121),Z6526,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,Z7145,Z3428,Z3428⟩⟩,⟨⟨Z512,(R Z5195 u96 96),Z512,Z512⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5661 u100 100),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u111 Z2336 111),Z6771,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3689,Z7299,Z3689,Z3689⟩⟩,⟨⟨Z704,Z5316,Z704,Z704⟩,⟨Z1767,Z5794,Z1767,Z1767⟩,⟨(R (R Z2665 u119 119) u123 123),(R Z6877 u119 119),(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,⟨Z4108,Z7469,Z4108,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4286 u112 112),Z7514,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R Z5352 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z5839 u112 112),Z1822,Z1822⟩,⟨Z2703,Z6906,Z2703,Z2703⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4544,Z7710,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,Z5470,Z1058,Z1058⟩,⟨(R u7 Z1981 7),Z6226,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3209 126),Z7046,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4979 u96 96) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1268 121),(R Z5603 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2186,Z6714,Z2186,Z2186⟩,⟨Z3519,Z7184,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5240 u96 96) u112 112),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R u95 (R Z1600 u79 79) 95) u96 96),(R Z5696 u100 100),(R (R u95 (R Z1600 u79 79) 95) u96 96),(R (R u95 (R Z1600 u79 79) 95) u96 96)⟩,⟨(R u57 Z2512 57),Z6799,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3739,Z7336,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4348,Z7553,(R u65 Z27 65)⟩,⟨Z907,(R Z5383 u112 112),Z907,Z907⟩,⟨Z1838,Z5970,Z1838,Z1838⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z6931 u119 119),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨Z288,(R Z4624 u112 112),Z7806,Z288⟩,⟨(R (R Z1101 u30 30) u54 54),Z5501,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2041,Z6354,Z2041,Z2041⟩,⟨Z3333,Z7069,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),Z5004,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1317 92),(R Z5621 u96 96),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2242,Z6733,Z2242,Z2242⟩,⟨Z3574,(R Z7226 u119 119),Z3574,Z3574⟩⟩,⟨⟨(R Z649 u79 79),Z5262,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u65 Z1703 65),(R Z5735 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6823,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3806,Z7386,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4434 u96 96),Z7606,(R u1 Z43 1)⟩,⟨Z943,(R Z5418 u96 96),Z943,Z943⟩,⟨Z1911,Z6046,Z1911,Z1911⟩,⟨(R (R Z2930 u118 118) u128 128),Z6960,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),Z4698,(R Z7845 u119 119),(R u7 Z309 7)⟩,⟨(R Z1128 u118 118),Z5540,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2086 57),Z6442,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3384,Z7103,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z479 76),(R Z5039 u112 112),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u95 Z1378 95),(R Z5640 u96 96),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6753,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3649,Z7270,Z3649,Z3649⟩⟩,⟨⟨Z685,Z5287,Z685,Z685⟩,⟨Z1755,(R Z5769 u112 112),Z1755,Z1755⟩,⟨Z2623,(R Z6862 u119 119),Z2623,Z2623⟩,⟨Z3862,Z7421,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4462 u96 96),Z7636,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z989 20),(R Z5443 u100 100),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1951,Z6122,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6990,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z334,(R Z4945 u112 112),Z334,Z334⟩,⟨(R u20 Z1193 20),Z5584,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2140,Z6610,Z2140,Z2140⟩,⟨Z3445,Z7150,Z3445,Z3445⟩⟩,⟨⟨(R Z518 u12 12),(R Z5201 u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u95 Z1476 95),(R Z5667 u100 100),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u126 Z2382 126),Z6775,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3696,Z7303,Z3696,Z3696⟩⟩,⟨⟨Z758,Z5324,Z758,Z758⟩,⟨Z1776,(R Z5799 u112 112),Z1776,Z1776⟩,⟨Z2669,Z6885,Z2669,Z2669⟩,⟨(R Z4208 u100 100),Z7475,(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4318 u96 96),Z7518,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z5356 u100 100) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1826,(R Z5845 u112 112),Z1826,Z1826⟩,⟨(R (R Z2717 u84 84) u100 100),Z6912,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4559,Z7718,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,Z5476,Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z6270,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7054,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4984 u96 96) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R Z5608 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2193,Z6718,Z2193,Z2193⟩,⟨Z3525,Z7203,Z3525,Z3525⟩⟩,⟨⟨Z599,(R Z5244 u96 96),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5710 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6804,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3775,(R Z7342 u119 119),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4372 u96 96),Z7559,(R u65 Z31 65)⟩,⟨(R Z911 u84 84),Z5391,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1873,Z5986,Z1873,Z1873⟩,⟨Z2848,Z6938,Z2848,Z2848⟩⟩,⟨⟨Z292,(R Z4651 u112 112),Z7813,Z292⟩,⟨Z1105,(R Z5510 u96 96),Z1105,Z1105⟩,⟨Z2052,Z6378,Z2052,Z2052⟩,⟨Z3351,Z7077,Z3351,Z3351⟩⟩,⟨⟨Z440,Z5013,Z440,Z440⟩,⟨Z1339,(R Z5626 u96 96),Z1339,Z1339⟩,⟨Z2247,Z6737,Z2247,Z2247⟩,⟨Z3591,Z7233,Z3591,Z3591⟩⟩,⟨⟨Z653,Z5266,Z653,Z653⟩,⟨Z1713,Z5741,Z1713,Z1713⟩,⟨Z2589,Z6831,Z2589,Z2589⟩,⟨Z3824,(R Z7394 u119 119),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4440 u96 96),Z7612,(R u65 Z63 65)⟩,⟨(R Z967 u84 84),Z5429,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1921,Z6070,Z1921,Z1921⟩,⟨(R u57 Z2945 57),Z6969,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4922,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z5552 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z6474,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3390,Z7113,Z3390,Z3390⟩⟩,⟨⟨Z483,Z5045,Z483,Z483⟩,⟨(R u92 Z1424 92),(R Z5645 u96 96),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6759,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3661,Z7279,Z3661,Z3661⟩⟩,⟨⟨Z693,(R Z5293 u112 112),Z693,Z693⟩,⟨(R Z1759 u100 100),Z5776,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2642,Z6867,Z2642,Z2642⟩,⟨Z3875,Z7439,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4474 u100 100),Z7663,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R (R Z5447 u100 100) u112 112),Z1023,Z1023⟩,⟨Z1957,Z6146,Z1957,Z1957⟩,⟨(R u57 Z3021 57),Z7012,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4950,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z1200 20),(R (R Z5590 u96 96) u100 100),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6634,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3456,Z7158,Z3456,Z3456⟩⟩,⟨⟨Z535,(R Z5210 u100 100),Z535,Z535⟩,⟨(R u95 Z1487 95),(R Z5674 u100 100),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 Z2394 126),Z6780,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3712,Z7314,Z3712,Z3712⟩⟩,⟨⟨(R Z784 u12 12),Z5338,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1790,Z5808,Z1790,Z1790⟩,⟨(R u20 Z2675 20),Z6889,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨(R Z4228 u112 112),Z7481,(R Z4228 u112 112),(R Z4228 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4331,Z7540,(R u65 Z19 65)⟩,⟨(R u20 Z865 20),(R Z5366 u112 112),(R u20 Z865 20),(R u20 Z865 20)⟩,⟨Z1830,Z5854,Z1830,Z1830⟩,⟨Z2738,Z6920,Z2738,Z2738⟩⟩,⟨⟨Z267,Z4570,Z7723,Z267⟩,⟨Z1076,Z5485,Z1076,Z1076⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6306,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z3317,Z7060,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R Z4988 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1282,(R Z5612 u96 96),Z1282,Z1282⟩,⟨Z2219,Z6724,Z2219,Z2219⟩,⟨Z3534,Z7211,Z3534,Z3534⟩⟩,⟨⟨Z621,(R (R Z5251 u100 100) u112 112),Z621,Z621⟩,⟨(R u1 Z1678 1),(R Z5718 u112 112),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2548 121),Z6811,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3782,Z7351,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z35,Z4416,Z7573,Z35⟩,⟨Z915,(R Z5398 u112 112),Z915,Z915⟩,⟨Z1893,Z6010,Z1893,Z1893⟩,⟨Z2878,Z6942,Z2878,Z2878⟩⟩,⟨⟨Z296,(R Z4662 u112 112),Z7823,Z296⟩,⟨Z1113,(R Z5518 u96 96),Z1113,Z1113⟩,⟨Z2059,(R Z6398 u119 119),Z2059,Z2059⟩,⟨Z3359,Z7084,Z3359,Z3359⟩⟩,⟨⟨(R Z464 u12 12),Z5023,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5630 u96 96),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2254,Z6743,Z2254,Z2254⟩,⟨Z3613,Z7242,Z3613,Z3613⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5272,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1724,(R Z5754 u112 112),Z1724,Z1724⟩,⟨(R Z2607 u118 118),Z6835,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3835,Z7405,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4447 u96 96),Z7618,(R u65 Z67 65)⟩,⟨(R u20 Z973 20),(R Z5434 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1925,Z6086,Z1925,Z1925⟩,⟨(R u121 Z2951 121),Z6977,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4932,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5566 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),Z6506,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3422,Z7123,Z3422,Z3422⟩⟩,⟨⟨Z491,Z5051,Z491,Z491⟩,⟨Z1447,(R Z5653 u100 100),Z1447,Z1447⟩,⟨(R u111 Z2325 111),Z6765,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3671,(R Z7289 u119 119),Z3671,Z3671⟩⟩,⟨⟨Z700,Z5300,Z700,Z700⟩,⟨Z1763,Z5784,Z1763,Z1763⟩,⟨(R (R Z2660 u119 119) u123 123),Z6872,(R (R Z2660 u119 119) u123 123),(R (R Z2660 u119 119) u123 123)⟩,⟨(R Z4072 u96 96),Z7462,(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4490 u100 100),Z7674,(R u20 Z160 20)⟩,⟨Z1046,Z5454,Z1046,Z1046⟩,⟨Z1965,(R Z6166 u119 119),Z1965,Z1965⟩,⟨(R u57 Z3034 57),Z7022,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4959 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5594 u96 96) u100 100),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2167,Z6654,Z2167,Z2167⟩,⟨Z3472,Z7165,Z3472,Z3472⟩⟩,⟨⟨(R u92 (R u76 Z578 76) 92),Z5216,(R u92 (R u76 Z578 76) 92),(R u92 (R u76 Z578 76) 92)⟩,⟨(R u126 Z1536 126),(R Z5683 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6787,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,⟨Z3718,Z7324,Z3718,Z3718⟩⟩,⟨⟨(R u1 Z814 1),(R Z5343 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u100 100),(R Z5818 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u20 Z2681 20),Z6895,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨(R Z4263 u96 96),Z7495,(R Z4263 u96 96),(R Z4263 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4279,Z7506,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z5348 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,Z5828,Z1819,Z1819⟩,⟨Z2693,Z6903,Z2693,Z2693⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4504 u100 100),Z7706,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,(R Z5466 u112 112),Z1053,Z1053⟩,⟨(R Z1975 u118 118),Z6206,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z3118 u123 123) u128 128),Z7040,(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4967 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5600 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2180,Z6694,Z2180,Z2180⟩,⟨Z3512,Z7177,Z3512,Z3512⟩⟩,⟨⟨(R u92 (R u76 Z586 76) 92),(R (R Z5235 u96 96) u100 100),(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R (R Z5691 u100 100) u112 112),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u64 Z2474 64),Z6794,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3735,(R Z7331 u119 119),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4343 u112 112),Z7548,(R u65 Z24 65)⟩,⟨Z895,(R Z5375 u112 112),Z895,Z895⟩,⟨Z1835,Z5958,Z1835,Z1835⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z6927,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z272,Z4614,Z7801,Z272⟩,⟨(R Z1097 u30 30),(R Z5492 u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2031,Z6334,Z2031,Z2031⟩,⟨Z3325,Z7066,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z422 65),(R Z4996 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5618 u96 96) u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2230,(R Z6730 u119 119),Z2230,Z2230⟩,⟨Z3569,Z7222,Z3569,Z3569⟩⟩,⟨⟨Z644,Z5258,Z644,Z644⟩,⟨(R u65 Z1698 65),(R Z5732 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2570,(R Z6817 u119 119),Z2570,Z2570⟩,⟨Z3801,Z7379,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4430 u96 96),Z7584,(R u1 Z40 1)⟩,⟨(R u20 Z924 20),Z5406,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1902,Z6034,Z1902,Z1902⟩,⟨(R (R (R Z2926 u118 118) u119 119) u128 128),Z6954,(R (R (R Z2926 u118 118) u119 119) u128 128),(R (R (R Z2926 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4674,(R Z7836 u119 119),(R u7 Z305 7)⟩,⟨(R Z1125 u118 118),(R (R Z5525 u100 100) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6426,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3378,Z7096,Z3378,Z3378⟩⟩,⟨⟨Z476,Z5032,Z476,Z476⟩,⟨(R u95 (R u92 Z1372 92) 95),(R (R Z5636 u96 96) u112 112),(R u95 (R u92 Z1372 92) 95),(R u95 (R u92 Z1372 92) 95)⟩,⟨(R u76 Z2272 76),Z6750,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3644,Z7266,Z3644,Z3644⟩⟩,⟨⟨Z682,Z5279,Z682,Z682⟩,⟨Z1743,Z5764,Z1743,Z1743⟩,⟨Z2613,Z6858,Z2613,Z2613⟩,⟨Z3858,Z7417,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z87,(R Z4455 u96 96),Z7625,Z87⟩,⟨(R u20 Z982 20),(R Z5439 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6110,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6986,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4940 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5575,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2131,(R Z6530 u119 119),Z2131,Z2131⟩,⟨Z3430,Z7146,Z3430,Z3430⟩⟩,⟨⟨(R Z514 u12 12),(R Z5196 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5663 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2339,Z6772,Z2339,Z2339⟩,⟨Z3690,Z7300,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z707 7),Z5319,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,(R Z5796 u112 112),Z1770,Z1770⟩,⟨Z2666,Z6879,Z2666,Z2666⟩,⟨Z4116,Z7470,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4288 u112 112),Z7515,(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R Z5353 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,(R Z5840 u112 112),Z1823,Z1823⟩,⟨(R Z2714 u84 84),Z6909,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4548,Z7712,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,Z5471,Z1060,Z1060⟩,⟨(R u7 Z1984 7),Z6234,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7047,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4980 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1270 121),(R Z5604 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,Z6715,Z2187,Z2187⟩,⟨Z3521,(R Z7187 u119 119),Z3521,Z3521⟩⟩,⟨⟨(R u92 (R u76 Z591 76) 92),(R Z5241 u96 96),(R u92 (R u76 Z591 76) 92),(R u92 (R u76 Z591 76) 92)⟩,⟨(R u64 Z1626 64),(R Z5700 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 Z2518 57),Z6800,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3741,Z7337,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4358,Z7555,(R u65 Z28 65)⟩,⟨Z908,Z5385,Z908,Z908⟩,⟨Z1839,Z5974,Z1839,Z1839⟩,⟨Z2826,Z6932,Z2826,Z2826⟩⟩,⟨⟨Z289,Z4636,Z7808,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),Z5504,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2042,Z6358,Z2042,Z2042⟩,⟨Z3337,Z7074,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z430 65),(R Z5005 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1325 92),(R Z5622 u96 96),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2243,Z6734,Z2243,Z2243⟩,⟨Z3577,Z7227,Z3577,Z3577⟩⟩,⟨⟨Z650,Z5263,Z650,Z650⟩,⟨(R u65 Z1704 65),(R Z5736 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u58 58),Z6824,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3818,(R Z7387 u119 119),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4435 u96 96),Z7607,(R u1 Z44 1)⟩,⟨Z958,(R Z5419 u100 100),Z958,Z958⟩,⟨Z1914,Z6050,Z1914,Z1914⟩,⟨(R u57 Z2939 57),Z6965,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4704,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1129,Z5543,Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z6446 u119 119),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,Z7105,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z480 76),(R Z5040 u112 112),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1381,(R Z5641 u96 96),Z1381,Z1381⟩,⟨Z2295,Z6756,Z2295,Z2295⟩,⟨Z3651,Z7273,Z3651,Z3651⟩⟩,⟨⟨Z686,Z5288,Z686,Z686⟩,⟨Z1756,(R Z5770 u112 112),Z1756,Z1756⟩,⟨Z2632,Z6863,Z2632,Z2632⟩,⟨Z3863,Z7428,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4463 u96 96),Z7637,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5444 u100 100),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1952,Z6126,Z1952,Z1952⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6991 u119 119),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4946,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u20 Z1194 20),(R (R Z5587 u96 96) u100 100),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2145,Z6614,Z2145,Z2145⟩,⟨Z3446,Z7153,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z522 76),Z5205,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1479,(R Z5669 u100 100),Z1479,Z1479⟩,⟨(R u126 Z2384 126),Z6777,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3707,Z7305,Z3707,Z3707⟩⟩,⟨⟨Z774,(R Z5327 u96 96),Z774,Z774⟩,⟨Z1782,(R Z5800 u112 112),Z1782,Z1782⟩,⟨(R u20 Z2670 20),Z6886,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z4210,Z7477,Z4210,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4319 u96 96),Z7520,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z5357 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,(R Z5847 u112 112),Z1827,Z1827⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6916 u119 119),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨Z247,(R Z4562 u112 112),Z7719,Z247⟩,⟨Z1073,Z5478,Z1073,Z1073⟩,⟨(R u7 Z1996 7),Z6274,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7055,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z386,(R Z4985 u96 96),Z386,Z386⟩,⟨(R u121 Z1277 121),(R Z5609 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z6719,Z2198,Z2198⟩,⟨Z3528,Z7204,Z3528,Z3528⟩⟩,⟨⟨Z609,(R Z5245 u96 96),Z609,Z609⟩,⟨(R u1 Z1666 1),Z5712,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),(R Z6805 u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3776,Z7347,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4383,Z7562,(R u65 Z32 65)⟩,⟨(R Z912 u84 84),Z5392,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1874,Z5998,Z1874,Z1874⟩,⟨(R Z2849 u63 63),Z6939,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z293,(R Z4654 u112 112),(R Z7814 u119 119),Z293⟩,⟨Z1107,(R Z5511 u96 96),Z1107,Z1107⟩,⟨Z2053,Z6382,Z2053,Z2053⟩,⟨Z3352,Z7078,Z3352,Z3352⟩⟩,⟨⟨Z459,(R Z5014 u112 112),Z459,Z459⟩,⟨Z1341,(R Z5627 u96 96),Z1341,Z1341⟩,⟨Z2248,Z6740,Z2248,Z2248⟩,⟨Z3593,Z7234,Z3593,Z3593⟩⟩,⟨⟨Z654,Z5269,Z654,Z654⟩,⟨Z1714,Z5744,Z1714,Z1714⟩,⟨Z2590,Z6832,Z2590,Z2590⟩,⟨Z3825,Z7398,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4442 u96 96) u112 112),Z7613,(R u65 Z64 65)⟩,⟨(R Z968 u84 84),(R (R Z5431 u96 96) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1922,Z6074,Z1922,Z1922⟩,⟨(R u57 Z2946 57),(R Z6970 u119 119),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4924 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z5557,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z6486,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3412,Z7114,Z3412,Z3412⟩⟩,⟨⟨Z484,Z5047,Z484,Z484⟩,⟨(R u92 (R u76 Z1430 76) 92),(R Z5647 u96 96),(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6760,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3663,(R Z7282 u119 119),Z3663,Z3663⟩⟩,⟨⟨Z695,(R Z5294 u112 112),Z695,Z695⟩,⟨(R Z1760 u100 100),Z5777,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2643,(R Z6868 u119 119),Z2643,Z2643⟩,⟨Z3881,Z7440,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4478 u100 100),Z7665,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1028,(R Z5448 u100 100),Z1028,Z1028⟩,⟨Z1959,Z6150,Z1959,Z1959⟩,⟨(R u57 Z3022 57),Z7016,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4953 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1212,(R (R (R Z5591 u96 96) u100 100) u112 112),Z1212,Z1212⟩,⟨(R (R Z2161 u46 46) u58 58),Z6638,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3469,Z7159,Z3469,Z3469⟩⟩,⟨⟨(R Z545 u79 79),Z5211,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1498 u125 125),(R Z5678 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2396 u112 112),Z6782,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3713,Z7316,Z3713,Z3713⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5340 u96 96) u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1803,Z5809,Z1803,Z1803⟩,⟨(R u20 Z2676 20),Z6890,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z4236,Z7490,Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4334,Z7541,(R u65 Z20 65)⟩,⟨(R u20 Z875 20),Z5367,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1831,Z5855,Z1831,Z1831⟩,⟨(R (R Z2740 u54 54) u61 61),Z6921,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z268,Z4579,(R Z7726 u119 119),Z268⟩,⟨Z1077,(R Z5488 u112 112),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z6318,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3319,Z7061,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R Z4989 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R Z5613 u96 96),Z1288,Z1288⟩,⟨(R u111 Z2220 111),Z6725,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3563,Z7215,Z3563,Z3563⟩⟩,⟨⟨Z625,(R Z5252 u100 100),Z625,Z625⟩,⟨(R u65 Z1689 65),Z5722,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),Z6812,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3783,(R Z7352 u119 119),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4422 u96 96) u100 100),Z7574,(R u1 Z36 1)⟩,⟨(R Z916 u84 84),(R Z5399 u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1894,Z6014,Z1894,Z1894⟩,⟨Z2884,Z6944,Z2884,Z2884⟩⟩,⟨⟨Z297,(R Z4663 u112 112),Z7825,Z297⟩,⟨Z1114,(R Z5519 u96 96),Z1114,Z1114⟩,⟨Z2072,Z6402,Z2072,Z2072⟩,⟨Z3372,Z7088,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z467 76),Z5026,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5632 u96 96) u112 112),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2256,Z6746,Z2256,Z2256⟩,⟨Z3616,Z7243,Z3616,Z3616⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5274,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1726,Z5755,Z1726,Z1726⟩,⟨(R Z2608 u118 118),Z6837,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3837,Z7406,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4448 u96 96),Z7619,(R u65 Z68 65)⟩,⟨(R u20 Z974 20),(R Z5435 u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1928,Z6094,Z1928,Z1928⟩,⟨(R u121 Z2952 121),Z6978,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4933,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z5567 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),Z6510,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3424,Z7124,Z3424,Z3424⟩⟩,⟨⟨Z493,Z5052,Z493,Z493⟩,⟨Z1464,(R (R Z5656 u100 100) u112 112),Z1464,Z1464⟩,⟨Z2330,Z6766,Z2330,Z2330⟩,⟨Z3674,Z7293,Z3674,Z3674⟩⟩,⟨⟨Z701,Z5301,Z701,Z701⟩,⟨(R Z1764 u100 100),Z5786,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2661 u119 119) u123 123),(R Z6873 u119 119),(R (R Z2661 u119 119) u123 123),(R (R Z2661 u119 119) u123 123)⟩,⟨(R Z4076 u100 100),Z7463,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4494 u100 100),Z7676,(R Z163 u12 12)⟩,⟨Z1047,(R Z5457 u112 112),Z1047,Z1047⟩,⟨Z1968,Z6178,Z1968,Z1968⟩,⟨Z3071,Z7023,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),Z4960,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5595 u96 96) u100 100),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2169,Z6666,Z2169,Z2169⟩,⟨Z3501,(R Z7166 u119 119),Z3501,Z3501⟩⟩,⟨⟨(R u92 (R u76 Z580 76) 92),Z5219,(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,⟨(R u126 Z1544 126),(R (R Z5687 u100 100) u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R u111 (R Z2449 u79 79) 111) u112 112),Z6788,(R (R u111 (R Z2449 u79 79) 111) u112 112),(R (R u111 (R Z2449 u79 79) 111) u112 112)⟩,⟨Z3719,Z7326,Z3719,Z3719⟩⟩,⟨⟨(R u1 Z817 1),(R Z5344 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u100 100),(R Z5819 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u20 Z2682 20),Z6896,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨(R Z4264 u96 96),Z7496,(R Z4264 u96 96),(R Z4264 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4283,Z7507,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z5349 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,Z5835,Z1820,Z1820⟩,⟨Z2694,Z6904,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4508 u100 100),Z7707,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,Z5467,Z1054,Z1054⟩,⟨(R Z1976 u118 118),Z6214,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 Z3205 126),Z7041,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4969,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R (R Z5601 u96 96) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,(R Z6710 u119 119),Z2183,Z2183⟩,⟨Z3515,Z7182,Z3515,Z3515⟩⟩,⟨⟨(R u92 (R u76 Z588 76) 92),(R Z5237 u96 96),(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5693 u100 100),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2507,Z6795,Z2507,Z2507⟩,⟨Z3737,Z7332,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4344 u112 112),Z7550,(R u65 Z25 65)⟩,⟨Z897,Z5377,Z897,Z897⟩,⟨Z1836,Z5962,Z1836,Z1836⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z6928,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z286,Z4616,(R Z7802 u119 119),Z286⟩,⟨(R (R Z1098 u30 30) u54 54),Z5496,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2032,Z6342,Z2032,Z2032⟩,⟨Z3326,(R Z7067 u119 119),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),(R Z4997 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5619 u96 96),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u111 Z2233 111),Z6731,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3570,Z7223,Z3570,Z3570⟩⟩,⟨⟨(R Z646 u79 79),Z5259,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u65 Z1700 65),(R Z5733 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z6818,Z2576,Z2576⟩,⟨Z3803,Z7383,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4431 u96 96),Z7586,(R u1 Z41 1)⟩,⟨(R u20 Z926 20),Z5409,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1903,Z6038,Z1903,Z1903⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),Z6955,(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4676,Z7838,(R u7 Z306 7)⟩,⟨(R Z1126 u118 118),(R Z5527 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2082 u100 100) u112 112),Z6430,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨Z3380,Z7101,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z477 76),(R Z5036 u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u95 (R u92 Z1373 92) 95),(R Z5638 u96 96),(R u95 (R u92 Z1373 92) 95),(R u95 (R u92 Z1373 92) 95)⟩,⟨(R u76 Z2278 76),Z6751,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3645,Z7267,Z3645,Z3645⟩⟩,⟨⟨Z683,Z5283,Z683,Z683⟩,⟨Z1744,Z5766,Z1744,Z1744⟩,⟨Z2619,Z6859,Z2619,Z2619⟩,⟨Z3859,Z7418,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4456 u96 96),Z7628,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z983 20),(R Z5440 u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6114,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6987,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4942,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,Z5579,Z1182,Z1182⟩,⟨Z2136,Z6602,Z2136,Z2136⟩,⟨Z3441,Z7147,Z3441,Z3441⟩⟩,⟨⟨(R Z515 u12 12),Z5197,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u95 Z1474 95),(R (R Z5665 u100 100) u112 112),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R Z2346 u125 125),Z6773,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3691,Z7301,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z710 7),(R Z5320 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1771,(R Z5797 u112 112),Z1771,Z1771⟩,⟨Z2667,(R Z6880 u119 119),Z2667,Z2667⟩,⟨(R Z4203 u96 96),Z7472,(R Z4203 u96 96),(R Z4203 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4294,Z7516,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z5354 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,(R Z5841 u112 112),Z1824,Z1824⟩,⟨(R (R Z2715 u84 84) u100 100),Z6910,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4554,Z7714,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1067,Z5473,Z1067,Z1067⟩,⟨(R u7 Z1987 7),Z6238,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7048,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4982 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1271 121),(R Z5605 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2188,Z6716,Z2188,Z2188⟩,⟨Z3522,Z7196,Z3522,Z3522⟩⟩,⟨⟨(R u92 (R u76 Z592 76) 92),(R Z5242 u96 96),(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),(R Z5703 u100 100),(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨(R u121 Z2535 121),Z6801,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,Z7338,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4370 u96 96),(R Z7556 u119 119),(R u65 Z29 65)⟩,⟨Z909,Z5388,Z909,Z909⟩,⟨Z1844,Z5978,Z1844,Z1844⟩,⟨Z2837,Z6933,Z2837,Z2837⟩⟩,⟨⟨Z290,Z4644,Z7810,Z290⟩,⟨Z1103,Z5506,Z1103,Z1103⟩,⟨Z2044,Z6370,Z2044,Z2044⟩,⟨Z3339,Z7075,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z431 65),Z5009,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1326 92),(R Z5623 u96 96),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2244,Z6735,Z2244,Z2244⟩,⟨Z3579,Z7230,Z3579,Z3579⟩⟩,⟨⟨(R Z651 u79 79),Z5264,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1706,Z5738,Z1706,Z1706⟩,⟨(R (R Z2585 u54 54) u58 58),Z6825,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3820,Z7388,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4436 u96 96),Z7608,(R u1 Z45 1)⟩,⟨(R Z964 u84 84),(R Z5424 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,Z6054,Z1919,Z1919⟩,⟨(R u57 Z2940 57),Z6966,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4716,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5544 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),Z6462,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3386,Z7107,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z481 76),Z5042,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u95 Z1384 95),(R Z5643 u96 96),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6757,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3653,Z7274,Z3653,Z3653⟩⟩,⟨⟨Z687,Z5290,Z687,Z687⟩,⟨Z1757,(R Z5771 u112 112),Z1757,Z1757⟩,⟨Z2635,Z6864,Z2635,Z2635⟩,⟨Z3866,Z7437,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4464 u96 96),Z7639,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5445 u100 100),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1954,Z6138,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7010,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4947,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u20 Z1195 20),(R (R Z5588 u96 96) u100 100),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2151,Z6622,Z2151,Z2151⟩,⟨Z3451,Z7154,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z523 76),Z5206,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u95 Z1484 95),(R Z5670 u100 100),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 Z2391 126),(R Z6778 u119 119),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3708,Z7309,Z3708,Z3708⟩⟩,⟨⟨(R Z779 u12 12),(R Z5328 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1787,Z5804,Z1787,Z1787⟩,⟨Z2672,Z6887,Z2672,Z2672⟩,⟨Z4212,(R Z7478 u119 119),Z4212,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4322 u100 100),(R Z7521 u119 119),(R u1 Z17 1)⟩,⟨Z859,(R Z5358 u100 100),Z859,Z859⟩,⟨Z1828,(R Z5848 u112 112),Z1828,Z1828⟩,⟨Z2719,Z6918,Z2719,Z2719⟩⟩,⟨⟨Z263,(R Z4564 u112 112),Z7721,Z263⟩,⟨Z1074,Z5479,Z1074,Z1074⟩,⟨(R u71 Z2007 71),Z6294,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7056,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z387,(R Z4986 u96 96),Z387,Z387⟩,⟨(R u121 Z1279 121),(R (R Z5610 u96 96) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u47 47),Z6720,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3531,Z7209,Z3531,Z3531⟩⟩,⟨⟨Z615,(R Z5248 u100 100),Z615,Z615⟩,⟨(R u1 Z1669 1),Z5714,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2544 121),Z6807,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3778,Z7348,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4396 u112 112),(R Z7563 u119 119),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),Z5395,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1877,Z6002,Z1877,Z1877⟩,⟨(R Z2850 u63 63),Z6940,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z294,(R Z4655 u112 112),Z7818,Z294⟩,⟨Z1108,(R Z5513 u96 96),Z1108,Z1108⟩,⟨Z2055,Z6386,Z2055,Z2055⟩,⟨Z3353,Z7080,Z3353,Z3353⟩⟩,⟨⟨(R Z461 u12 12),Z5019,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1361,(R Z5628 u96 96),Z1361,Z1361⟩,⟨Z2250,Z6741,Z2250,Z2250⟩,⟨Z3595,(R Z7237 u119 119),Z3595,Z3595⟩⟩,⟨⟨Z657,(R Z5270 u112 112),Z657,Z657⟩,⟨Z1717,Z5748,Z1717,Z1717⟩,⟨Z2596,Z6833,Z2596,Z2596⟩,⟨Z3830,Z7400,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4443 u96 96) u112 112),Z7614,(R u65 Z65 65)⟩,⟨Z969,(R Z5432 u96 96),Z969,Z969⟩,⟨Z1923,Z6078,Z1923,Z1923⟩,⟨(R u57 Z2947 57),Z6971,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4930 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z5559 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R Z6490 u119 119),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3413,(R Z7117 u119 119),Z3413,Z3413⟩⟩,⟨⟨Z485,Z5048,Z485,Z485⟩,⟨(R u92 (R u76 Z1436 76) 92),(R Z5648 u96 96),(R u92 (R u76 Z1436 76) 92),(R u92 (R u76 Z1436 76) 92)⟩,⟨(R u111 Z2322 111),(R Z6763 u119 119),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3665,Z7283,Z3665,Z3665⟩⟩,⟨⟨Z696,(R Z5295 u112 112),Z696,Z696⟩,⟨(R Z1761 u100 100),Z5780,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2649,Z6869,Z2649,Z2649⟩,⟨Z4059,Z7442,Z4059,Z4059⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4486 u100 100) u112 112),Z7669,Z141⟩,⟨Z1032,(R Z5449 u100 100),Z1032,Z1032⟩,⟨Z1961,Z6154,Z1961,Z1961⟩,⟨(R u57 Z3032 57),Z7017,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4954 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,(R (R Z5592 u96 96) u100 100),Z1224,Z1224⟩,⟨(R (R Z2162 u46 46) u58 58),Z6646,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3470,(R Z7162 u119 119),Z3470,Z3470⟩⟩,⟨⟨(R u92 (R u76 Z575 76) 92),Z5214,(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,⟨(R u126 Z1533 126),(R (R Z5680 u100 100) u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6785,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3715,Z7320,Z3715,Z3715⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R Z5341 u96 96),(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1805,Z5814,Z1805,Z1805⟩,⟨(R u20 Z2679 20),Z6893,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z4248,Z7493,Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4339,Z7542,(R u65 Z21 65)⟩,⟨(R u20 Z877 20),Z5368,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1832,Z5860,Z1832,Z1832⟩,⟨(R (R Z2744 u54 54) u61 61),Z6924,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R Z4594 u112 112),(R Z7729 u119 119),Z269⟩,⟨Z1079,(R Z5489 u112 112),Z1079,Z1079⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6322,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3321,Z7062,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R Z4993 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5614 u96 96),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u111 Z2222 111),Z6726,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3564,Z7216,Z3564,Z3564⟩⟩,⟨⟨Z631,(R Z5253 u100 100),Z631,Z631⟩,⟨(R u65 Z1692 65),Z5723,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),Z6813,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3784,Z7371,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4424 u96 96) u100 100),Z7581,(R u1 Z37 1)⟩,⟨Z917,(R Z5400 u112 112),Z917,Z917⟩,⟨Z1895,Z6022,Z1895,Z1895⟩,⟨Z2888,Z6946,Z2888,Z2888⟩⟩,⟨⟨Z298,(R Z4666 u112 112),Z7828,Z298⟩,⟨Z1116,(R Z5522 u100 100),Z1116,Z1116⟩,⟨(R (R Z2077 u100 100) u112 112),Z6406,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨Z3373,Z7090,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z469 76),Z5027,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1365 u28 28),(R (R Z5633 u96 96) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2259,(R Z6747 u119 119),Z2259,Z2259⟩,⟨Z3620,Z7244,Z3620,Z3620⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5275,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1729,Z5758,Z1729,Z1729⟩,⟨Z2610,(R Z6838 u119 119),Z2610,Z2610⟩,⟨Z3840,Z7407,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4450 u96 96),Z7621,(R u65 Z69 65)⟩,⟨(R u20 Z976 20),(R (R Z5436 u96 96) u112 112),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1931,(R Z6098 u119 119),Z1931,Z1931⟩,⟨(R u121 Z2953 121),(R Z6981 u119 119),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4934,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5568 u112 112),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u121 Z2125 121),Z6514,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3425,Z7126,Z3425,Z3425⟩⟩,⟨⟨Z505,Z5054,Z505,Z505⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5658 u100 100),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u111 Z2332 111),Z6767,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3675,Z7294,Z3675,Z3675⟩⟩,⟨⟨Z702,Z5308,Z702,Z702⟩,⟨Z1765,(R Z5789 u112 112),Z1765,Z1765⟩,⟨(R Z2663 u123 123),Z6874,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨(R Z4095 u112 112),Z7464,(R Z4095 u112 112),(R Z4095 u112 112)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4496 u100 100),Z7678,(R u76 Z178 76)⟩,⟨Z1049,Z5458,Z1049,Z1049⟩,⟨(R Z1971 u118 118),Z6182,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u64 Z3088 64),Z7025,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4961,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5596 u96 96) u100 100),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2171,Z6674,Z2171,Z2171⟩,⟨Z3503,(R Z7169 u119 119),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z581 76),(R Z5222 u96 96),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1545 126),(R (R Z5688 u100 100) u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u64 Z2471 64),Z6789,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3722,Z7327,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5345 u96 96) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u100 100),(R Z5820 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u20 Z2684 20),Z6897,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨(R Z4266 u100 100),Z7497,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4284,Z7508,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z5350 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,(R Z5838 u112 112),Z1821,Z1821⟩,⟨Z2697,Z6905,Z2697,Z2697⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4528 u112 112),Z7708,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,Z5468,Z1056,Z1056⟩,⟨Z1977,Z6218,Z1977,Z1977⟩,⟨(R u126 Z3206 126),Z7042,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4972 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1265 121),(R Z5602 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2185,Z6713,Z2185,Z2185⟩,⟨Z3517,Z7183,Z3517,Z3517⟩⟩,⟨⟨(R u92 (R u76 Z589 76) 92),(R Z5239 u96 96),(R u92 (R u76 Z589 76) 92),(R u92 (R u76 Z589 76) 92)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5695 u100 100),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u57 Z2509 57),Z6798,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3738,Z7335,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4346,Z7552,(R u65 Z26 65)⟩,⟨Z899,Z5380,Z899,Z899⟩,⟨Z1837,Z5966,Z1837,Z1837⟩,⟨(R (R Z2770 u118 118) u125 125),Z6930,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z287,(R Z4623 u112 112),Z7804,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),Z5497,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2035,Z6350,Z2035,Z2035⟩,⟨Z3328,Z7068,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z427 65),(R Z5000 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1316 92),(R Z5620 u96 96),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R Z2239 u123 123),Z6732,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3572,Z7225,Z3572,Z3572⟩⟩,⟨⟨(R Z647 u79 79),(R Z5261 u112 112),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1701 65),(R Z5734 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6822,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3805,Z7384,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4432 u96 96),Z7605,(R u1 Z42 1)⟩,⟨Z935,Z5413,Z935,Z935⟩,⟨Z1905,Z6042,Z1905,Z1905⟩,⟨(R (R Z2929 u119 119) u128 128),Z6959,(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),Z4688,Z7844,(R u7 Z308 7)⟩,⟨(R Z1127 u118 118),(R Z5535 u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2083,Z6434,Z2083,Z2083⟩,⟨Z3382,Z7102,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z478 76),(R Z5037 u112 112),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u92 Z1375 92),(R Z5639 u96 96),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u76 Z2284 76),Z6752,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3647,Z7268,Z3647,Z3647⟩⟩,⟨⟨Z684,(R Z5285 u112 112),Z684,Z684⟩,⟨Z1746,(R Z5768 u112 112),Z1746,Z1746⟩,⟨Z2620,Z6861,Z2620,Z2620⟩,⟨Z3861,Z7419,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4459 u96 96),(R Z7629 u119 119),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z986 20),(R Z5441 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6118,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6988,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4943,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1184,Z5582,Z1184,Z1184⟩,⟨Z2138,Z6606,Z2138,Z2138⟩,⟨Z3443,Z7148,Z3443,Z3443⟩⟩,⟨⟨(R Z517 u12 12),Z5200,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u95 Z1475 95),(R Z5666 u100 100),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u126 Z2380 126),Z6774,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3694,Z7302,Z3694,Z3694⟩⟩,⟨⟨(R u7 Z716 7),Z5321,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R Z5798 u112 112),Z1773,Z1773⟩,⟨Z2668,Z6884,Z2668,Z2668⟩,⟨(R Z4204 u96 96),Z7474,(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4308,Z7517,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z5355 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,(R Z5844 u112 112),Z1825,Z1825⟩,⟨(R (R Z2716 u84 84) u100 100),Z6911,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4555,Z7716,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R Z5474 u112 112),Z1070,Z1070⟩,⟨(R u7 Z1990 7),Z6242,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7049,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4983 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1274 121),(R Z5606 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z6717,Z2189,Z2189⟩,⟨Z3524,Z7202,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z594 76),(R Z5243 u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1659,(R Z5705 u100 100),Z1659,Z1659⟩,⟨(R u121 Z2538 121),Z6802,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3763,Z7339,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4371 u96 96),Z7557,(R u65 Z30 65)⟩,⟨Z910,(R Z5390 u112 112),Z910,Z910⟩,⟨Z1871,Z5982,Z1871,Z1871⟩,⟨Z2838,Z6934,Z2838,Z2838⟩⟩,⟨⟨Z291,(R Z4650 u112 112),(R Z7811 u119 119),Z291⟩,⟨Z1104,(R (R Z5509 u96 96) u100 100),Z1104,Z1104⟩,⟨Z2047,Z6374,Z2047,Z2047⟩,⟨Z3341,Z7076,Z3341,Z3341⟩⟩,⟨⟨Z436,Z5010,Z436,Z436⟩,⟨(R u92 Z1328 92),(R (R Z5625 u96 96) u112 112),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2245,Z6736,Z2245,Z2245⟩,⟨Z3589,Z7232,Z3589,Z3589⟩⟩,⟨⟨Z652,Z5265,Z652,Z652⟩,⟨Z1712,Z5740,Z1712,Z1712⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6828 u119 119),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3823,(R Z7391 u119 119),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4439 u96 96),Z7610,(R u65 Z62 65)⟩,⟨(R Z966 u84 84),Z5428,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1920,Z6058,Z1920,Z1920⟩,⟨(R u57 Z2941 57),Z6967,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4921,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z5549,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6470,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,Z7112,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z482 76),Z5044,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u92 (R u76 Z1423 76) 92),(R Z5644 u96 96),(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6758,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3658,Z7278,Z3658,Z3658⟩⟩,⟨⟨Z692,(R Z5292 u112 112),Z692,Z692⟩,⟨Z1758,(R Z5772 u112 112),Z1758,Z1758⟩,⟨Z2637,Z6865,Z2637,Z2637⟩,⟨Z3868,Z7438,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4469 u100 100),Z7661,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5446 u100 100),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1955,Z6142,Z1955,Z1955⟩,⟨(R u57 Z3020 57),Z7011,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4949,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1198,(R (R Z5589 u96 96) u100 100),Z1198,Z1198⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6626 u119 119),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3454,Z7156,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z529 76),(R Z5209 u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u95 Z1485 95),(R (R Z5673 u100 100) u112 112),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2393 126),Z6779,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3710,Z7312,Z3710,Z3710⟩⟩,⟨⟨(R Z780 u12 12),(R Z5333 u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1788,Z5805,Z1788,Z1788⟩,⟨(R u20 Z2673 20),Z6888,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨(R Z4227 u112 112),Z7479,(R Z4227 u112 112),(R Z4227 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4330,Z7539,(R u1 Z18 1)⟩,⟨Z864,(R Z5361 u100 100),Z864,Z864⟩,⟨Z1829,(R Z5850 u112 112),Z1829,Z1829⟩,⟨Z2735,Z6919,Z2735,Z2735⟩⟩,⟨⟨Z266,Z4566,(R Z7722 u119 119),Z266⟩,⟨Z1075,(R Z5481 u112 112),Z1075,Z1075⟩,⟨(R u71 Z2010 71),Z6298,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7057,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4987 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5611 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2216 111),Z6723,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3533,Z7210,Z3533,Z3533⟩⟩,⟨⟨Z620,(R Z5249 u100 100),Z620,Z620⟩,⟨(R u1 Z1672 1),Z5715,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6810,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3780,Z7349,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4408,Z7572,(R u65 Z34 65)⟩,⟨(R Z914 u84 84),(R Z5397 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1879,Z6006,Z1879,Z1879⟩,⟨(R Z2851 u63 63),Z6941,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z295,(R Z4660 u112 112),Z7819,Z295⟩,⟨Z1110,(R (R Z5514 u96 96) u112 112),Z1110,Z1110⟩,⟨Z2056,Z6394,Z2056,Z2056⟩,⟨Z3355,Z7082,Z3355,Z3355⟩⟩,⟨⟨(R Z462 u12 12),Z5021,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5629 u96 96),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2253,Z6742,Z2253,Z2253⟩,⟨Z3596,Z7240,Z3596,Z3596⟩⟩,⟨⟨Z663,Z5271,Z663,Z663⟩,⟨Z1723,Z5750,Z1723,Z1723⟩,⟨Z2602,Z6834,Z2602,Z2602⟩,⟨Z3833,Z7404,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4444 u96 96) u112 112),Z7616,(R u65 Z66 65)⟩,⟨(R u20 Z971 20),(R Z5433 u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1924,Z6082,Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6976,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4931,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z5564,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z6502,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3415,Z7122,Z3415,Z3415⟩⟩,⟨⟨Z486,Z5049,Z486,Z486⟩,⟨(R (R u92 (R Z1442 u84 84) 92) u96 96),(R Z5650 u96 96),(R (R u92 (R Z1442 u84 84) 92) u96 96),(R (R u92 (R Z1442 u84 84) 92) u96 96)⟩,⟨(R u111 Z2323 111),Z6764,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3668,(R Z7286 u119 119),Z3668,Z3668⟩⟩,⟨⟨Z699,(R Z5296 u112 112),Z699,Z699⟩,⟨(R Z1762 u100 100),Z5781,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2655,Z6870,Z2655,Z2655⟩,⟨(R Z4071 u96 96),Z7461,(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4488 u100 100) u112 112),Z7673,(R u20 Z157 20)⟩,⟨Z1044,(R Z5452 u100 100),Z1044,Z1044⟩,⟨Z1963,Z6162,Z1963,Z1963⟩,⟨(R u57 Z3033 57),Z7018,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4957,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5593 u96 96) u100 100),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2164,(R Z6650 u119 119),Z2164,Z2164⟩,⟨Z3471,Z7163,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z576 76),(R Z5215 u112 112),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1535 126),(R Z5682 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6786,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3716,Z7321,Z3716,Z3716⟩⟩,⟨⟨Z811,(R Z5342 u96 96),Z811,Z811⟩,⟨Z1808,(R Z5817 u112 112),Z1808,Z1808⟩,⟨Z2680,Z6894,Z2680,Z2680⟩,⟨Z4254,Z7494,Z4254,Z4254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4340,Z7544,(R u65 Z22 65)⟩,⟨(R u20 Z879 20),Z5371,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1833,Z5866,Z1833,Z1833⟩,⟨Z2764,Z6925,Z2764,Z2764⟩⟩,⟨⟨Z270,(R Z4595 u112 112),Z7798,Z270⟩,⟨Z1082,(R Z5490 u112 112),Z1082,Z1082⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6326,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3323,Z7063,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),(R Z4994 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5615 u96 96),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u111 Z2226 111),Z6727,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3566,Z7220,Z3566,Z3566⟩⟩,⟨⟨Z632,(R Z5255 u100 100),Z632,Z632⟩,⟨(R u65 Z1694 65),(R Z5725 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,Z6814,Z2556,Z2556⟩,⟨Z3786,Z7377,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4427 u96 96),Z7582,(R u1 Z38 1)⟩,⟨(R u20 Z919 20),(R Z5401 u112 112),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1899,(R Z6026 u119 119),Z1899,Z1899⟩,⟨Z2923,Z6948,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z302 7),(R Z4667 u112 112),(R Z7829 u119 119),(R u7 Z302 7)⟩,⟨Z1119,(R Z5523 u100 100),Z1119,Z1119⟩,⟨(R (R Z2078 u100 100) u112 112),Z6418,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3375,Z7091,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z470 76),(R Z5029 u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5634 u96 96) u112 112),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2264 u12 12),Z6748,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3635,(R Z7247 u119 119),Z3635,Z3635⟩⟩,⟨⟨Z680,Z5277,Z680,Z680⟩,⟨Z1730,Z5759,Z1730,Z1730⟩,⟨(R Z2611 u118 118),Z6856,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3841,Z7412,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4451 u96 96),(R Z7622 u119 119),(R u65 Z70 65)⟩,⟨(R u20 Z977 20),(R Z5437 u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1937,Z6102,Z1937,Z1937⟩,⟨(R u121 Z2961 121),Z6984,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4935,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z5569 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6518,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,(R Z7127 u119 119),Z3427,Z3427⟩⟩,⟨⟨Z506,Z5193,Z506,Z506⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5660 u100 100),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u111 Z2334 111),Z6768,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3677,Z7295,Z3677,Z3677⟩⟩,⟨⟨Z703,(R Z5315 u100 100),Z703,Z703⟩,⟨Z1766,Z5793,Z1766,Z1766⟩,⟨(R (R Z2664 u119 119) u123 123),Z6876,(R (R Z2664 u119 119) u123 123),(R (R Z2664 u119 119) u123 123)⟩,⟨Z4104,Z7466,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4500 u100 100),(R Z7687 u119 119),(R (R Z190 u84 84) u100 100)⟩,⟨Z1050,Z5461,Z1050,Z1050⟩,⟨(R Z1973 u118 118),Z6190,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z3095 u28 28) u58 58),(R Z7026 u119 119),(R (R Z3095 u28 28) u58 58),(R (R Z3095 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z4963,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R Z5598 u96 96),Z1235,Z1235⟩,⟨Z2173,Z6682,Z2173,Z2173⟩,⟨Z3505,Z7175,Z3505,Z3505⟩⟩,⟨⟨(R u92 (R u76 Z582 76) 92),(R Z5228 u112 112),(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,⟨(R u126 Z1546 126),(R (R Z5689 u100 100) u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2472,Z6791,Z2472,Z2472⟩,⟨Z3725,Z7328,Z3725,Z3725⟩⟩,⟨⟨(R u1 Z825 1),(R Z5346 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1816 u100 100),(R Z5821 u112 112),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u20 Z2685 20),Z6899,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z4274,Z7499,Z4274,Z4274⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36463 ok36463)

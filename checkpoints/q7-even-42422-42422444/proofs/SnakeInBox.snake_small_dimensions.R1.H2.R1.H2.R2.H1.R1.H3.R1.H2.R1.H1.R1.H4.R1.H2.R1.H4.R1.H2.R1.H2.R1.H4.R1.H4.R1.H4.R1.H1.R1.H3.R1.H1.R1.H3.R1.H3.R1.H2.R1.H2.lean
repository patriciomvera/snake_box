import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s31079 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 972874283515314224) (lf 57349)) (node (lf 6644097059) (lf 1053936877918584856) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 8855464075059188760628) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 1071931485487693832) (lf 14967070879) (lf 14967070879))) (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 1080990361923141656) (lf 57727649128457) (lf 57727649128457)) (node (lf 118761216090248) (lf 1035953265466703936) (lf 118761216090248) (lf 118761216090248)) (node (lf 62129454227529) (lf 972854491232124940) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5436219409) (lf 131950724382760) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 1080958476085461032) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 1035947769519194202) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 7674593214670058078230) (lf 1974385) (lf 1974385))) (node (node (lf 31337759301641) (lf 1035940073810214988) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669463) (lf 810742499382820908) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 7453223270889304653832) (lf 135804653068439) (lf 135804653068439)) (node (lf 3449251) (lf 828752498369429540) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335429) (lf 3195205) (lf 104460584534078) (lf 1335429)) (node (lf 55528894341157) (lf 1026920777309929496) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 7527172402059630149686) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 8781316788803793485836) (lf 7181492323) (lf 7181492323))) (node (node (lf 1155085) (lf 3506539) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 7379472334386467536924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 918844283602698312) (lf 1679437) (lf 1679437)) (node (lf 130307900334283) (lf 7010501419716539875348) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 10403094675) (lf 918833285130780683) (lf 10403094675) (lf 10403094675)) (node (lf 131953275027628) (lf 112155286831144) (lf 131953275027628) (lf 131953275027628)) (node (lf 8855378520966094717072) (lf 7010393326728413020168) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811091) (lf 7453367393773962166294) (lf 811091) (lf 811091))) (node (node (lf 120407060603027) (lf 117656200593419) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772813353) (lf 8486421102795223040044) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549287205720621080) (lf 8781397851398063046664) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3293455) (lf 765703200816054310) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 972891874627551302) (lf 2483101701)) (node (lf 1368103) (lf 963880277192015896) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 981894675969933376) (lf 1646665) (lf 1646665)) (node (lf 1603336999258325028) (lf 6125057699778824273932) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 139275) (lf 9059893259) (lf 139275) (lf 139275)) (node (lf 103915460059277) (lf 963856087936139292) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 1053952272424058952) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177933) (lf 792714905257377812) (lf 16175177933) (lf 16175177933))) (node (node (lf 83418980732527781374738436) (lf 109955995140107) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 1080973869248479272) (lf 1466515) (lf 1466515)) (node (lf 48933972369477) (lf 8191020976244990836744) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798647) (lf 6789149501329412243482) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914386186381) (lf 126453166358630) (lf 103914386186381) (lf 103914386186381)) (node (lf 12013887643) (lf 819754092523339828) (lf 12013887643) (lf 12013887643)) (node (lf 1558295504352788506) (lf 8191183105831576469512) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 855775193363628070) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 1026937269984591896) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 1026937269984591936) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118798886) (lf 8191102043237306908684) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302667) (lf 85770362912779) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 8412697168098940895260) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 8634112170965712289876) (lf 5436465227) (lf 5436465227)) (node (lf 110621361578709332567638062) (lf 936830093333495828) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 30238650343447) (lf 8456241163) (lf 30238650343447) (lf 30238650343447)) (node (lf 846776247694688404) (lf 1053967664244621352) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 990910679573217428) (lf 6125012661583527231496) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 15839494332) (lf 7231871364596804927524) (lf 15839494332) (lf 15839494332))) (node (node (lf 1564831) (lf 98959536488472) (lf 1564831) (lf 1564831)) (node (lf 11732417495893667069982) (lf 8633995059783214399540) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1810645) (lf 972852292208869384) (lf 1810645) (lf 1810645)) (node (lf 3326247) (lf 792726999885283370) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548869) (lf 3473717) (lf 855785091249979448) (lf 548869)) (node (lf 15235063971) (lf 98960341893144) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 1053941277307781172) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967087313) (lf 6124985642184786214924) (lf 14967087313) (lf 14967087313))) (node (node (lf 900799099506311300) (lf 3457381) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 89464347826477860678565896) (lf 774704900767809564) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99740291179273090748661770) (lf 1080990361923141696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282160193960349040712) (lf 909804097522712588) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14026940557) (lf 810742494416699403) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 900818886352863272) (lf 1450033) (lf 1450033)) (node (lf 12396716465226540187664) (lf 1035953267077333092) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584161873) (lf 7674638250666331865110) (lf 7584161873) (lf 7584161873))) (node (node (lf 48929945329673) (lf 963886877550231636) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642742935) (lf 963864884029161516) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004270019068054) (lf 738665112659066888) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260681) (lf 7674728330355460833316) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3211591) (lf 972885277557702724) (lf 1335431)) (node (lf 125905692565667) (lf 109955995140120) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 7896161326730020814902) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 6493929530858903093260) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 8486276978811053899804) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 8412679177889687191624) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411765419) (lf 7969732111551181389844) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013723795) (lf 1035926879670681652) (lf 12013723795) (lf 12013723795)) (node (lf 131953275011216) (lf 125351036977192) (lf 131953275011216) (lf 131953275011216)) (node (lf 6107619411) (lf 7674476113383164837896) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 936831191234428950) (lf 2023651) (lf 2023651))) (node (node (lf 8043492070650799079562) (lf 1080983764853276683) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 31339772715033) (lf 8412679162496524402732) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564384969) (lf 8191120055436793167880) (lf 14564384969) (lf 14564384969)) (node (lf 3227925) (lf 7674638259462424887334) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 118754235842630) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1053952271081603096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 1080973869248479296) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497435301) (lf 7231862344203410636812) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385035) (lf 4295163915) (lf 385035) (lf 385035)) (node (lf 130304007577765) (lf 1053928081825726492) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 963882478899740748) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 882786895523250196) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136283283) (lf 117656804573248) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363446580124630417428) (lf 1026932871938015272) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531272257522515988) (lf 6272568599774962565128) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023607) (lf 7453250302382673575962) (lf 2023607) (lf 2023607))) (node (node (lf 12684861581) (lf 85766202163224) (lf 12684861581) (lf 12684861581)) (node (lf 103366039781530) (lf 954862082686713908) (lf 103366039781530) (lf 103366039781530)) (node (lf 122610245066955) (lf 7453340364479616499720) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 909818389160575014) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3227993) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 116556688949272) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745161) (lf 116556688949312) (lf 57730333745161) (lf 57730333745161)) (node (lf 135255904018658) (lf 7674611223571009454092) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 1433735) (lf 98965375057960) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 1026906485403975708) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 1053958869493825620) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090831) (lf 1071938082557460500) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84023517438318590189256710) (lf 963880280480464968) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638441930775) (lf 131949851967528) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 693629114103578632) (lf 1761367) (lf 1761367)) (node (lf 69826438225983) (lf 8781397866791225835556) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966579355) (lf 117653515862040) (lf 14966579355) (lf 14966579355)) (node (lf 105015575691422) (lf 8412670159695316156468) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832803997) (lf 7674755336560062316552) (lf 14832803997) (lf 14832803997)) (node (lf 3522857) (lf 7969822198936891752496) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 548875) (lf 3424567) (lf 936849882932101176) (lf 548875)) (node (lf 12013887651) (lf 1053941275965161496) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853827) (lf 954863182198341686) (lf 117111478853827) (lf 117111478853827)) (node (lf 1827025) (lf 7010429357724455305228) (lf 1827025) (lf 1827025))) (node (node (lf 106507) (lf 3408231) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 900805692213231644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 131949851967552) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 1071933684510949388) (lf 1925227) (lf 1925227))) (node (node (lf 1450129) (lf 1026915279751708683) (lf 1450129) (lf 1450129)) (node (lf 62126769446957) (lf 100059853537320) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027432137) (lf 1080992561886003306) (lf 14027432137) (lf 14027432137)) (node (lf 132507191877809) (lf 828744799506333718) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330573028832560971784) (lf 1080980466318344203) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 7010591510958326464662) (lf 1053936877918748716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 6789149491433807593480) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 972867685371658276) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3342663) (lf 8191291225207982391364) (lf 1597579)) (node (lf 125905692565637) (lf 119852807749656) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 981884782781349942) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 6125012663782550487052) (lf 15772442819) (lf 15772442819))) (node (node (lf 112709673787525) (lf 3359091) (lf 112709673787525) (lf 112709673787525)) (node (lf 1351104630041640972) (lf 8043591149838238384156) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495239061920055308) (lf 981894678385999944) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1071986469458493610) (lf 7674593213570546450452) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7748434236364146507923) (lf 100064618348598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 8456241192) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 6051198663690790535176) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 7674755344256643710998) (lf 1859763) (lf 1859763))) (node (node (lf 156132597514252) (lf 1053967664244621323) (lf 156132597514252) (lf 156132597514252)) (node (lf 35737953443865) (lf 8855419034664868462636) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777877) (lf 7674638242969750470664) (lf 1777877) (lf 1777877)) (node (lf 3227927) (lf 7231952430489609371686) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 972891875701358672) (lf 9463472261)) (node (lf 127005875364007) (lf 963882476215304216) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 981896874993221696) (lf 57730333745223) (lf 57730333745223)) (node (lf 1062975421309026468) (lf 8191093036038052151308) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 647199) (lf 117656804573208) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 918820094346887196) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1053954471447314508) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574827) (lf 8191237155624174780436) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117110136283269) (lf 125351036977163) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 1053958868151468072) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530437) (lf 7231799291609604079624) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577667257) (lf 8191210137324945391642) (lf 16577667257) (lf 16577667257))) (node (node (lf 2080595991) (lf 963856087935844376) (lf 2080595991) (lf 2080595991)) (node (lf 1548445) (lf 1035926877187342388) (lf 1548445) (lf 1548445)) (node (lf 999920078253867162) (lf 882780298453483528) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522845) (lf 1071947978161831974) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1237127) (lf 3440987) (lf 1237127) (lf 1237127)) (node (lf 31339370061861) (lf 117656200593432) (lf 31339370061861) (lf 31339370061861)) (node (lf 119311039013061) (lf 1053959967663112256) (lf 119311039013061) (lf 119311039013061)) (node (lf 135255904018598) (lf 7453277316283856453644) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 1695919) (lf 9328656424) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 94562295316520) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 981902374967394390) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994831) (lf 6125057705276382412822) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 118209782145171) (lf 1035937874786959432) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 7527082324569524437036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641372183) (lf 8191047997842755108872) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 765702103586127908) (lf 3162371) (lf 3162371))) (node (node (lf 1302685) (lf 94562295316504) (lf 1302685) (lf 1302685)) (node (lf 4765294659) (lf 8043744285419708792884) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451415) (lf 7969930263337716285448) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 7969876242132420296752) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 7969930289725995352120) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 918834384642424856) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747322053) (lf 1035927976698970166) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777873) (lf 7674512144379207122956) (lf 1777873) (lf 1777873))) (node (node (lf 1155211) (lf 3342697) (lf 1155211) (lf 1155211)) (node (lf 129204361732267) (lf 1080949679992406044) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634004080183119200394) (lf 8412634141893413404744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545428901930) (lf 6272586620770541846548) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1543675923) (lf 1080958476085461003) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645491159056) (lf 981884780365135912) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132505178579089) (lf 6051162634893771505672) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919390896) (lf 855766397270605846) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10404368998033204142090) (lf 1026938369496236043) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9076653869361651826838) (lf 8412616112101741101100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549287205854937160) (lf 7674593206973476683784) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3162383) (lf 936838889426518052) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 999906876395864132) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 131948912050200) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 1080963974583681078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 693631313126834188) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7526974222789667537028) (lf 3187075) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577771) (lf 819740898383806492) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 8634112164368642523208) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726117) (lf 7010555462912068419604) (lf 15906726117) (lf 15906726117))) (node (node (lf 46731190542357) (lf 1026920779927552054) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499315) (lf 981894675969933352) (lf 1499315) (lf 1499315)) (node (lf 14698569923) (lf 666607516339306504) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 8781650060673777647638) (lf 8523800679) (lf 8523800679))) (node (node (lf 10537361549) (lf 1053968765970890854) (lf 10537361549) (lf 10537361549)) (node (lf 12819341483) (lf 1026915281496997932) (lf 12819341483) (lf 12819341483)) (node (lf 52232909840411) (lf 7231952413996934955016) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 7969822193439333613606) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 1071975465952804952) (lf 10000375941)) (node (lf 1035927981531652230) (lf 1080976068271767576) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874309) (lf 1080976068271767616) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616103) (lf 7231871351402665394188) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187975) (lf 131950455947288) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 8634031075386093895708) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 8855419056655101018196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076833839) (lf 999880487445512212) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 954862087049461892) (lf 128649974513675) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 1026940568519524392) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 7969669054559328321544) (lf 121510599237781) (lf 121510599237781)) (node (lf 1769656) (lf 7969903251635556663322) (lf 1769656) (lf 1769656))) (node (node (lf 6375596055) (lf 1053928081825431576) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 7822320306140008218676) (lf 1564735) (lf 1564735)) (node (lf 1810651) (lf 8191237149027105013768) (lf 1810651) (lf 1810651)) (node (lf 3211559) (lf 972868785957175334) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134926082057) (lf 3162463) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999397) (lf 119855223881752) (lf 57728185999397) (lf 57728185999397)) (node (lf 118761216090308) (lf 1035947767908483136) (lf 118761216090308) (lf 118761216090308)) (node (lf 57731273498665) (lf 7453340366678639755276) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288473613) (lf 125351036780555) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 963864884028997672) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 1053959969005453398) (lf 16040730831) (lf 16040730831)) (node (lf 8855513644349823500462) (lf 7674584207470803320854) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 963870386419851398) (lf 109960223506504) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015777091751) (lf 8412526040109193527340) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 6493992579054663139336) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3252619) (lf 7453277329477995986980) (lf 3252619) (lf 3252619))) (node (node (lf 2617548835) (lf 963864884028997656) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 8634058110177997701172) (lf 14161584323) (lf 14161584323)) (node (lf 12913288357382577569822) (lf 972852293282758664) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522861) (lf 96764003139632) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 8781623053369664536624) (lf 90117)) (node (lf 11208532131) (lf 1080958476085461016) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 1026919679543509044) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 5534689831825006821388) (lf 14967038111) (lf 14967038111))) (node (node (lf 79791760605869320014209030) (lf 3375461) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999369) (lf 126452293746712) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 1053967664244621376) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 76972793839628) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9731940489) (lf 9060728872) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 94566456066088) (lf 12819226791) (lf 12819226791)) (node (lf 62127843418185) (lf 1053962168028708954) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 7969741119849947774998) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48929945346057) (lf 1053954470104891403) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841255) (lf 900814488306450476) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568621101266) (lf 7674584199774221926408) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3178761) (lf 7453340379872779288612) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597573) (lf 3227973) (lf 7969930293024530235454) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 1035927976698888216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 8412616117599299239990) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 5682272791614206427148) (lf 15504023779) (lf 15504023779))) (node (node (lf 24740957921293) (lf 3539307) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 7527046286976412385308) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 8634031099575349706824) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307900137643) (lf 7231862348601457147924) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12013707411) (lf 1026919677798285323) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 116553870213160) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728595) (lf 7231754255613330292744) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 7674728322658879438870) (lf 811059) (lf 811059))) (node (node (lf 14698127515) (lf 117657073336406) (lf 14698127515) (lf 14698127515)) (node (lf 31339772813337) (lf 918828890439909420) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384981) (lf 6494019600652427411464) (lf 14564384981) (lf 14564384981)) (node (lf 3326223) (lf 8781415882289246978086) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 999913472794427462) (lf 4630585349)) (node (lf 56628540153895) (lf 981894675969933336) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453701) (lf 1026930672914726976) (lf 44535120453701) (lf 44535120453701)) (node (lf 1603338648727093284) (lf 6272631652368769122316) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 253969) (lf 2684551179) (lf 253969) (lf 253969)) (node (lf 130303739125901) (lf 981870486714056732) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 1080973870188331080) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177901) (lf 7231979442191768993812) (lf 16175177901) (lf 16175177901))) (node (node (lf 83418980840614172431630340) (lf 112155286831115) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 109959619084328) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 666607518621007880) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 7453232287984164061210) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312397) (lf 1080992560946429963) (lf 10537312397) (lf 10537312397)) (node (lf 104466222563498) (lf 8043600170231632674868) (lf 104466222563498) (lf 104466222563498)) (node (lf 12765570287405265141786) (lf 828737105206640648) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 855775195645329446) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 1035944469373550616) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333810761) (lf 1035944469373550656) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214755541699262988326) (lf 7231889365801174908940) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1433739) (lf 94560953106443) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 8486484144393913319452) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 8855473099850629562452) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332299202606) (lf 972858890352525332) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 47830836387863) (lf 918844280247222283) (lf 47830836387863) (lf 47830836387863)) (node (lf 846777897163456660) (lf 125352782102568) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 972894631594852500) (lf 6272586614173472079880) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523735135) (lf 7674593222366639472676) (lf 8523735135) (lf 8523735135))) (node (node (lf 1826975) (lf 100059182333976) (lf 1826975) (lf 1826975)) (node (lf 11732696719070564040734) (lf 918833288486420532) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1810637) (lf 999873890375745544) (lf 1810637) (lf 1810637)) (node (lf 3375401) (lf 1071950177185087530) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 155655) (lf 3506485) (lf 882806686732550200) (lf 155655)) (node (lf 11476983971) (lf 981883680853491736) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 1080962875072053300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827037) (lf 6272559594774731063308) (lf 1827037) (lf 1827037))) (node (node (lf 109960827576454) (lf 3506533) (lf 109960827576454) (lf 109960827576454)) (node (lf 1400875) (lf 810733698323644444) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 126452293746752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807456308923179341512744) (lf 8781559983183671934988) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1187977) (lf 94562295316491) (lf 1187977) (lf 1187977)) (node (lf 26941189365801) (lf 981883680853491752) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448525) (lf 1053967665586847844) (lf 14027448525) (lf 14027448525)) (node (lf 62129454063665) (lf 7969786155846221561878) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48932092846089) (lf 1026937269984591883) (lf 48932092846089) (lf 48932092846089)) (node (lf 135802505322663) (lf 981879282807078956) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568621101206) (lf 8781388844198808289288) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3293449) (lf 8191237164420267802660) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3227975) (lf 999906875724578884) (lf 1597575)) (node (lf 125906229436579) (lf 112155286831128) (lf 125906229436579) (lf 125906229436579)) (node (lf 7822338331541218279556) (lf 8634031089679745056822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 7231799293808627335180) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000833945388945089052676) (lf 3309935) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 774704906270769180) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920104516) (lf 8855401035659521736776) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 129207851638955) (lf 8191093040436098662420) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161207443) (lf 1053941275965161483) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 126450682822696) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 8190984947447971807240) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 972859988790263830) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 119855223881739) (lf 1286173) (lf 1286173)) (node (lf 35737953542185) (lf 8634040091381441675308) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777879) (lf 6789194527430081380360) (lf 1777879) (lf 1777879)) (node (lf 3326229) (lf 7969786164642314584102) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 122052770775110) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 1080973869248479256) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852103) (lf 109959619084352) (lf 48933703852103) (lf 48933703852103)) (node (lf 129757741859012) (lf 738667309400621068) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 647179) (lf 109960223064088) (lf 647179) (lf 647179)) (node (lf 103915728511117) (lf 7527172387765978988572) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301325) (lf 981896877409255500) (lf 121510062301325) (lf 121510062301325)) (node (lf 8855504637150434525356) (lf 7453367392674450538516) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339626117) (lf 117653516058635) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387137825643986964) (lf 112158642372648) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12544182333624451366932) (lf 6493929528659879837704) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781975) (lf 7674611231267590848538) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832345229) (lf 900805692213133336) (lf 14832345229) (lf 14832345229)) (node (lf 104465551409306) (lf 963869282075672628) (lf 104465551409306) (lf 104465551409306)) (node (lf 122610245001371) (lf 7674701293364533772296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 936839987327451174) (lf 3440925) (lf 3440925)))) (node (node (node (lf 319495) (lf 3277145) (lf 319495) (lf 319495)) (node (lf 31338833174537) (lf 981902372551442456) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877828) (lf 981902372551442496) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1108016365720846502) (lf 7969759128750899150860) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695879) (lf 100064618266664) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 1035913684658733084) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 1080980467258097748) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090799) (lf 6272586621870053474326) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517546404981246148614) (lf 1026930675263766600) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 6715425585324827770924) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775721031) (lf 7453178234893030866952) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040497) (lf 6494019616045590200356) (lf 1040497) (lf 1040497))) (node (node (lf 12819095703) (lf 131948911853592) (lf 12819095703) (lf 12819095703)) (node (lf 35738356228145) (lf 8486457135990288580660) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832738461) (lf 7969903241739952013320) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 828759095439196208) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286739) (lf 3277113) (lf 972878680487936056) (lf 286739)) (node (lf 15235113123) (lf 98964502642712) (lf 15235113123) (lf 15235113123)) (node (lf 125907571876035) (lf 963870381587300406) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832836817) (lf 7231790286609372577804) (lf 14832836817) (lf 14832836817))) (node (node (lf 221195) (lf 3457383) (lf 221195) (lf 221195)) (node (lf 10994736874783114616842) (lf 963856087935942684) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 129207314784459) (lf 7822338331533634011208) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 6124994653782087483412) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1712273) (lf 1026915282369413164) (lf 1712273) (lf 1712273)) (node (lf 62126769446953) (lf 900819985864507432) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178579145) (lf 5460866824533992112136) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 7674674279463350894614) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 116556688949259) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 1080958476085624876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 7010510420318724866056) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 90166933372964) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3408201) (lf 936856481612562500) (lf 1335443)) (node (lf 125906229436549) (lf 125351036977176) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167501956) (lf 1026920779055136822) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 6272586616372495335436) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293049477) (lf 3424627) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510409228) (lf 8412526031313100505116) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724082885) (lf 8634103157169387765832) (lf 114912724082885) (lf 114912724082885)) (node (lf 1062978719843958954) (lf 7969741118750436147220) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1220629) (lf 900819990092513334) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 918844280247222312) (lf 1482931) (lf 1482931)) (node (lf 14698602707) (lf 6124985639985762959368) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 7969930271034297679894) (lf 1728691) (lf 1728691))) (node (node (lf 1279038238836817932) (lf 1080989262411497483) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11511056563710617518104) (lf 981879285223211052) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14564368585) (lf 7969786148149640167432) (lf 14564368585) (lf 14564368585)) (node (lf 3277079) (lf 828753595599355942) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 8781623070961850581072) (lf 10000343173)) (node (lf 819750800901554310) (lf 981896874993221656) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 1026932871938015296) (lf 48933166964745) (lf 48933166964745)) (node (lf 129757741613220) (lf 738667311682322444) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 647215) (lf 119855827861528) (lf 647215) (lf 647215)) (node (lf 6936768500368374268044) (lf 8043735265026314502172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 1080976069211586636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574823) (lf 882786897804951572) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 810733704834072708) (lf 126452897726528) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 116556688949288) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 675614715594063880) (lf 119311307530389) (lf 119311307530389)) (node (lf 2015448) (lf 7453367395972985421850) (lf 2015448) (lf 2015448))) (node (node (lf 4228112411) (lf 981870486713761816) (lf 4228112411) (lf 4228112411)) (node (lf 12685058221) (lf 1053941275965259828) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253801626) (lf 7453367386077380771848) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195173) (lf 8781559997477323096102) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3473755) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 1026940568519524376) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 1080981565829988416) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108016365720846502) (lf 7674638245168773726220) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7600842271574581133446) (lf 109960491499560) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 900814488306286632) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 8634103164865969160278) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 6272631657866327261206) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 819742003734659206) (lf 1053952271081603083) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93696104730989123407757334) (lf 7822230229749414133804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 693629116385280008) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 6789194542823244169252) (lf 3187075) (lf 3187075))) (node (node (lf 1286289) (lf 900814488306286616) (lf 1286289) (lf 1286289)) (node (lf 5033730115) (lf 8634040095779488186420) (lf 5033730115) (lf 5033730115)) (node (lf 69825364418591) (lf 8191291192222633558024) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375405) (lf 8191237171017337569328) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 936849884542795832) (lf 1106053)) (node (lf 29140078370853) (lf 954863182198259736) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 1053942375476887606) (lf 125908377215173) (lf 125908377215173)) (node (lf 122060556402896) (lf 7969660049559096819724) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 1269899) (lf 3359083) (lf 1269899) (lf 1269899)) (node (lf 11611234467) (lf 85770363011100) (lf 11611234467) (lf 11611234467)) (node (lf 8634058124478226456714) (lf 8486421118188385828936) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630361895557480490) (lf 7453178241490100633620) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1812111379) (lf 94566456066059) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 1035927976698888232) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948553) (lf 6124949611188743929864) (lf 16174948553) (lf 16174948553)) (node (lf 132507124760752) (lf 7674701301061115166742) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10404368998033136959498) (lf 1035945571368353878) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653868811560468630) (lf 8855337969871575646252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691760790363645214744) (lf 7969741112153366380552) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211535) (lf 972867686445547556) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3195211) (lf 972888576092618822) (lf 1089541)) (node (lf 1026919682161262724) (lf 8456241176) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 918844280247222336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1603338648727339076) (lf 7453178237092054122508) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 900805692213428252) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849541) (lf 8855473093253559795784) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726093) (lf 792714902975676436) (lf 15906726093) (lf 15906726093))) (node (node (lf 46732801155093) (lf 1035927978913873974) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388643) (lf 1026930672914726952) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 7453151213295266594824) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 6272631660065350516762) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684861595) (lf 1080990363466727526) (lf 12684861595) (lf 12684861595)) (node (lf 12819341467) (lf 1035922480751755308) (lf 12819341467) (lf 12819341467)) (node (lf 1558297154224275530) (lf 828737102924939272) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522841) (lf 8191183122324250886182) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 112158642372632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 112158642372672) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273252903) (lf 747674508655378444) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302673) (lf 85766202163211) (lf 1302673) (lf 1302673)) (node (lf 8707709974640019669132) (lf 954848891365916700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 981901275455766612) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291535) (lf 81370840350740) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7822230220957683957892) (lf 131950455947328) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 846777897163571364) (lf 1035947767908483112) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311307415701) (lf 8191029983444245594120) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 972862188887408666) (lf 1941725) (lf 1941725))) (node (node (lf 6375858207) (lf 1080949679992307736) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956087) (lf 8633977045384704884788) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853205) (lf 882780300735184904) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 999890383721447462) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79790579942186610048679940) (lf 3211615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 1035953265466703896) (lf 57727112224777) (lf 57727112224777)) (node (lf 972891882211803272) (lf 1053962166686400576) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129454243913) (lf 882782497476739084) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5435957261) (lf 125353654517800) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 981879282806915112) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 1080981566769725526) (lf 14966972619) (lf 14966972619)) (node (lf 1080995317913600174) (lf 6494001593950499291158) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7896026205551422750854) (lf 109959619084299) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091735) (lf 8486313016404165951532) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 6789140484234552836104) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 7674638258362913259556) (lf 3260675) (lf 3260675))) (node (node (lf 2885984291) (lf 981879282806915096) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 8855419039062914973748) (lf 15235326147) (lf 15235326147)) (node (lf 12913288357382309134366) (lf 8781623031379431981064) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3178801) (lf 1071953475719970864) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 1071953475720249392) (lf 155653)) (node (lf 11476967587) (lf 94566456066072) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 8634112153373526245428) (lf 55530505183301) (lf 55530505183301)) (node (lf 1004422578034032798) (lf 5682263784414951669772) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 79174032212100) (lf 3391845) (lf 79174032212100) (lf 79174032212100)) (node (lf 89464347826477860678582308) (lf 128651317035032) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 58829979623499) (lf 1080989262411497536) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731139051561) (lf 7969903243938975268876) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187981) (lf 8456044555) (lf 1187981) (lf 1187981)) (node (lf 16040452263) (lf 819754091852234792) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 1080983765792981082) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 62129856913457) (lf 747680008495218710) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48932092846103) (lf 1080976068271767563) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015642841239) (lf 918828887084367916) (lf 105015642841239) (lf 105015642841239)) (node (lf 999917878962176150) (lf 7969732104954111623176) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3211529) (lf 7674701308757696561188) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138823) (lf 3342661) (lf 936853183077679166) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1080963973643681816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311429) (lf 900819989488533558) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 6051207673089068548108) (lf 15772459235) (lf 15772459235))) (node (node (lf 42334217707533) (lf 3162479) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131685) (lf 7822194192156302082076) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 8855392028460266979400) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962059) (lf 738671707447132180) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161191059) (lf 1026919680415924276) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 117653516058664) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839167571) (lf 630578719320277000) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 7969876227838769135638) (lf 679987) (lf 679987))) (node (node (lf 14698143899) (lf 1026940568519524363) (lf 14698143899) (lf 14698143899)) (node (lf 35737953558569) (lf 8634031084182186917932) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441764553) (lf 765686708141637640) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178773) (lf 6789194543922755797030) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 114356189265990) (lf 1409392645)) (node (lf 56628540203047) (lf 1026930672914726936) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 1035937872303685696) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307497681061) (lf 6493992581253686394892) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 647185) (lf 100064618266648) (lf 647185) (lf 647185)) (node (lf 103915728511141) (lf 1026906483658850332) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 8634031101774372962380) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 7674701299961603538964) (lf 15906676941) (lf 15906676941))) (node (node (lf 83418980840616371656237060) (lf 116553870213131) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1387139475112869924) (lf 954875276826345512) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48933972254741) (lf 5682272789415183171592) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023655) (lf 7231889373497756303386) (lf 2023655) (lf 2023655))) (node (node (lf 12684861589) (lf 131949851967499) (lf 12684861589) (lf 12684861589)) (node (lf 104466222563482) (lf 900818886352961588) (lf 104466222563482) (lf 104466222563482)) (node (lf 122610379350219) (lf 7231979435594699227144) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293467) (lf 7969876236634862157862) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 31339370061863) (lf 1053958868151468056) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933703852041) (lf 1053958868151468096) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526567) (lf 765688907164893196) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 94567328481320) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 8855419025868775440412) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 1035944470984310868) (lf 6376005711) (lf 6376005711)) (node (lf 110621361574202983892762670) (lf 999880488116797460) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 47832447000599) (lf 918844284475113544) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 126452293746728) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 6493947543058389352456) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8523735103) (lf 7969741127546529169444) (lf 8523735103) (lf 8523735103))) (node (node (lf 10671579287) (lf 4295295000) (lf 10671579287) (lf 10671579287)) (node (lf 12819292335) (lf 7896161325630509187124) (lf 12819292335) (lf 12819292335)) (node (lf 1810589) (lf 74773770584072) (lf 1810589) (lf 1810589)) (node (lf 3408169) (lf 909820590197129258) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 155659) (lf 3522869) (lf 7674728341350577111096) (lf 155659)) (node (lf 12013854883) (lf 1026919677798285336) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 900819985864589366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967054545) (lf 6493920523659648335884) (lf 14967054545) (lf 14967054545))) (node (node (lf 109960827576452) (lf 3539301) (lf 109960827576452) (lf 109960827576452)) (node (lf 58826892337187) (lf 819740897712603164) (lf 58826892337187) (lf 58826892337187)) (node (lf 120410416455883) (lf 1080992560946430016) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282128667113555558440) (lf 8781587004781436207116) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11879456905) (lf 900814492534374444) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605737) (lf 1080962874132037672) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448521) (lf 1080989263351119972) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107217) (lf 792716004769005590) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028832560988180) (lf 1035944471588290644) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135802505322647) (lf 1026915279751872556) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553951382) (lf 6272640657369000624136) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326217) (lf 882795693897973796) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3260743) (lf 107759119417412) (lf 1204363)) (node (lf 99517413499013) (lf 116553870213144) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 954863185017077814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 7453160222693544607756) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510458404) (lf 810733699129049116) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920104460) (lf 963880279876485192) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071986469458690250) (lf 6494001592850987663380) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12013756563) (lf 1080962874132037643) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 128649974513704) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 630578721601978376) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 82470351978518) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 119856096591962) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953542169) (lf 963864886713696300) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564384969) (lf 792708305905909768) (lf 14564384969) (lf 14564384969)) (node (lf 3162391) (lf 792724800862027814) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630683653) (lf 3539277) (lf 1071978764487606342) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 109959619084312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 954875276826345536) (lf 57729796874311) (lf 57729796874311)) (node (lf 129757741858980) (lf 7453223273088327909388) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 385031) (lf 109955994812427) (lf 385031) (lf 385031)) (node (lf 130304007577741) (lf 8855337961075482624028) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 8634103159368411021388) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 7674728321559367811092) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670533) (lf 117657073008704) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112755220) (lf 981901273039798312) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531270608053633044) (lf 6789077433839769534472) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 7969759136447480545306) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414155484147122316) (lf 918820090991050776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548469) (lf 981883680853590068) (lf 1548469) (lf 1548469)) (node (lf 120410684874907) (lf 8191210127429340741640) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473693) (lf 972868784883286054) (lf 3473693) (lf 3473693)))) (node (node (node (lf 581639) (lf 3342681) (lf 581639) (lf 581639)) (node (lf 57728185999399) (lf 1035945568885194776) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527523827993837576) (lf 1026938369496236096) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 130857387704486) (lf 8191120057635816423436) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1433759) (lf 100059182333963) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 1053928083168247836) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 8634058128869695373398) (lf 7449731147) (lf 7449731147)) (node (lf 132507192058063) (lf 7010456384819777716246) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84023517546408279848181766) (lf 1026930672914726923) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 810742495222071340) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 7674539163777948139528) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040449) (lf 7231889378995314442276) (lf 1040449) (lf 1040449))) (node (node (lf 14966579351) (lf 8456044568) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047669808) (lf 8634031088580233429044) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826911) (lf 8191264170624869285896) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 7674701315354766327856) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548883) (lf 3309887) (lf 101162049650744) (lf 548883)) (node (lf 1351717) (lf 100059853537304) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 981884780365217846) (lf 117111747289283) (lf 117111747289283)) (node (lf 1810649) (lf 666609715362562060) (lf 1810649) (lf 1810649))) (node (node (lf 352267) (lf 3228009) (lf 352267) (lf 352267)) (node (lf 10994736874783047434250) (lf 981870486713860124) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129207314800843) (lf 7896125307828606435400) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098570) (lf 675621312663830548) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14027202705) (lf 1035922481624170540) (lf 14027202705) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 954863182198259752) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16174948557) (lf 5534653800828964536328) (lf 16174948557) (lf 16174948557)) (node (lf 132507124990160) (lf 7969822184643240591382) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10404098780955983101962) (lf 116557561708628) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651925142) (lf 94566456229932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 747672309632122888) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260685) (lf 8781559996377811468324) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3457353) (lf 8191327254005001420868) (lf 1597587)) (node (lf 810742502000967812) (lf 126450682822680) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630687899719) (lf 1035927978309894198) (lf 56630687899719) (lf 56630687899719)) (node (lf 8634112179769926238370) (lf 6493947545257412608012) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112711552966797) (lf 3252619) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 8486313007608072929308) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301387) (lf 8855464086054305038408) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071985919098699946) (lf 747678908983590932) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 46732801122323) (lf 963870384875814966) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170915) (lf 954873077803057192) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 6493920521460625080328) (lf 14430134467) (lf 14430134467)) (node (lf 135255098540210) (lf 936831192845123606) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 156132597465100) (lf 1080989264223535204) (lf 156132597465100) (lf 156132597465100)) (node (lf 12416639157) (lf 8486529189186280128556) (lf 12416639157) (lf 12416639157)) (node (lf 1777865) (lf 8191147077034557440008) (lf 1777865) (lf 1777865)) (node (lf 3293463) (lf 7453313359374526644262) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074084997) (lf 3342673) (lf 999913473465630800) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1026932871938015256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 1035940071326974016) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 8781388846397831544844) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 126452897726488) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 8412670146501176623132) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 8634040113371674230868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856897071) (lf 936830091722801172) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 954848892909928580) (lf 126450682822667) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916265447589) (lf 1026938369496236072) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330785941) (lf 7453160220494521352200) (lf 121510330785941) (lf 121510330785941)) (node (lf 2015416) (lf 936833390257684506) (lf 2015416) (lf 2015416))) (node (node (lf 6375596059) (lf 1026906483658555416) (lf 6375596059) (lf 6375596059)) (node (lf 12685058205) (lf 1080962874132135988) (lf 12685058205) (lf 12685058205)) (node (lf 990912328639266970) (lf 7674728314962298044424) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227941) (lf 7969930279830390702118) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 1035947767908483096) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502109321) (lf 117656200593472) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454243941) (lf 792710507210866700) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187857) (lf 112155286634507) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 918828887084204072) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 1026938371241181270) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317913796814) (lf 6493992586751244533782) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 963857191810515078) (lf 1080973870792310856) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101717107957927) (lf 7896017206044386557996) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 6125057697579801018376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 7010555471708161441828) (lf 3195139) (lf 3195139))) (node (node (lf 10604478608) (lf 918828887084204056) (lf 10604478608) (lf 10604478608)) (node (lf 5033746499) (lf 8412697181293080428596) (lf 5033746499) (lf 5033746499)) (node (lf 12913288357382577635406) (lf 936823496263729160) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3457325) (lf 936845484885590064) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8191327247407931654200) (lf 1138821)) (node (lf 55528357437477) (lf 963870381587218456) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111478853765) (lf 1080963973643763766) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 8191020978444014092300) (lf 6913040483) (lf 6913040483))) (node (node (lf 1400971) (lf 3441003) (lf 1400971) (lf 1400971)) (node (lf 15772000427) (lf 6641602571436743295004) (lf 15772000427) (lf 15772000427)) (node (lf 8634058123378647646346) (lf 8633995070778330677320) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13355938164155175485482) (lf 6272631656766815633428) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1812127763) (lf 819754097288069172) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 100064014286888) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027399313) (lf 6272523563778688778248) (lf 14027399313) (lf 14027399313)) (node (lf 132506990543024) (lf 8191210135125922136086) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10671595675) (lf 1053959967663112203) (lf 10671595675) (lf 10671595675)) (node (lf 1515577) (lf 900814491930394668) (lf 1515577) (lf 1515577)) (node (lf 12691760790363645214744) (lf 8191102041038283653128) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3244303) (lf 1071946878650482724) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3244363) (lf 111057654333510) (lf 872488965)) (node (lf 8412526040113556504708) (lf 918844280247222296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 954873077803057216) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603338648727339044) (lf 7969687071156861091852) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 7527046286980976582794) (lf 3416479) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 918820090991345692) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 1035937873914544200) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726061) (lf 7674638249566820237332) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801187861) (lf 1035927979182309430) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 1035937872303685672) (lf 12282388627) (lf 12282388627)) (node (lf 8043744303020015894674) (lf 7674512142180183867400) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800631) (lf 6493992588950267789338) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832345243) (lf 1080990363735162982) (lf 14832345243) (lf 14832345243)) (node (lf 12684976283) (lf 1053936879261270060) (lf 12684976283) (lf 12684976283)) (node (lf 1558297154224275482) (lf 7674674271766769500168) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 828753597881057318) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 963886874261880856) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745221) (lf 963886874261880896) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029808136231) (lf 7453232280287582666764) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 1035913685262712860) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488437388) (lf 8043744272225569259548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 8634103163766457532500) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438291503) (lf 7674755343157132083220) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087519248516) (lf 131948912050187) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 846777897163571348) (lf 119855223881768) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 121510330671253) (lf 675614717875765256) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941693) (lf 6494001601647080685604) (lf 1941693) (lf 1941693))) (node (node (lf 1302683) (lf 85770362912792) (lf 1302683) (lf 1302683)) (node (lf 69823350956063) (lf 900818889976905780) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853197) (lf 909801896486158344) (lf 14832853197) (lf 14832853197)) (node (lf 3260711) (lf 1071947978162110502) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760533807327459983364) (lf 3277151) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061833) (lf 1080989262411497496) (lf 31339370061833) (lf 31339370061833)) (node (lf 114362699776136) (lf 1080983764853276736) (lf 114362699776136) (lf 114362699776136)) (node (lf 62129454243881) (lf 7453367388276404027404) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3288473609) (lf 126453166161960) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 1026915279751708712) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 8634103167064992415834) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317645164718) (lf 6789149499130388987926) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 13745439023113) (lf 963882476215304203) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 8633886968994110799916) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 7231862342004387381256) (lf 122610110881943) (lf 122610110881943)) (node (lf 3318163) (lf 7969786163542802956324) (lf 3318163) (lf 3318163))) (node (node (lf 2886000675) (lf 1026915279751708696) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 981883683269722164) (lf 14161633475) (lf 14161633475)) (node (lf 14967070935) (lf 999873891047030792) (lf 14967070935) (lf 14967070935)) (node (lf 3211569) (lf 7969930285327948841008) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 855785088968278072) (lf 286725)) (node (lf 12013838499) (lf 819754091852234776) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 1035926878798266420) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967087321) (lf 6051198665889813790732) (lf 14967087321) (lf 14967087321))) (node (node (lf 900799099506311300) (lf 3424613) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 89464347826474012186542088) (lf 131949851967512) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 99739700883462732043010058) (lf 125352782102592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129453998121) (lf 8191264172823892541452) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11879456909) (lf 9329164328) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 98960341893160) (lf 16040583343) (lf 16040583343)) (node (lf 101553901283135817486237712) (lf 8634112179761805312100) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856716849) (lf 6494019608349008805910) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31337759285257) (lf 112158642372619) (lf 31337759285257) (lf 31337759285257)) (node (lf 100617327796375) (lf 954857684640202796) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 8191093033839028895752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227913) (lf 882795691616272420) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3162439) (lf 936856480001867844) (lf 1204359)) (node (lf 99517413499043) (lf 100064014286872) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182341) (lf 918834387998048310) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 6272568601973985820684) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217805837) (lf 3260783) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 8412490002516081475612) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 954873080621727816) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962027) (lf 7674584206371291693076) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10403111059) (lf 1035926879402246196) (lf 10403111059) (lf 10403111059)) (node (lf 131953275027600) (lf 119852807749672) (lf 131953275027600) (lf 131953275027600)) (node (lf 6107603027) (lf 7453115184498247565320) (lf 6107603027) (lf 6107603027)) (node (lf 1666396739890462770) (lf 882787997316579350) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14698111123) (lf 1053962166686400523) (lf 14698111123) (lf 14698111123)) (node (lf 35737953558553) (lf 954857687458938924) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564384981) (lf 7453250292487068925960) (lf 14564384981) (lf 14564384981)) (node (lf 3195157) (lf 792724798580326438) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3440973) (lf 999917870841004102) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 1035937872303685656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 1053952271081603136) (lf 57729259987013) (lf 57729259987013)) (node (lf 125909316706469) (lf 7010501415318493364236) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253963) (lf 100059182202891) (lf 253963) (lf 253963)) (node (lf 97318390243469) (lf 1035913683047809052) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 954875279644983372) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 855765300040679444) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339626131) (lf 117653516058631) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387139475112869908) (lf 963882476215304232) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531272257522516036) (lf 6124994647185017716744) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023639) (lf 765696603746287642) (lf 2023639) (lf 2023639))) (node (node (lf 14832345237) (lf 774704900767711256) (lf 14832345237) (lf 14832345237)) (node (lf 104466222497946) (lf 918833285130879028) (lf 104466222497946) (lf 104466222497946)) (node (lf 121510733373595) (lf 855758700689211400) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326235) (lf 8191237165519779430438) (lf 3326235) (lf 3326235)))) (node (node (node (lf 73735) (lf 3178841) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 1080980466318344216) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874249) (lf 1080980466318344256) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941351) (lf 7453250294686092181516) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302663) (lf 98959536488459) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 981870489130188828) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 8855491114249139077204) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090855) (lf 8781650059574266019860) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84022336846697872777953286) (lf 954873077803057163) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930791) (lf 128651317035048) (lf 34638441930791) (lf 34638441930791)) (node (lf 990910679573102740) (lf 7010456377123196321800) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8523604031) (lf 747687705076613156) (lf 8523604031) (lf 8523604031))) (node (node (lf 12819095707) (lf 109955994943512) (lf 12819095707) (lf 12819095707)) (node (lf 12819292319) (lf 8043735278220454035508) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 1071931485487415304) (lf 14832804045) (lf 14832804045)) (node (lf 3457321) (lf 828759093157494832) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 286731) (lf 3359031) (lf 882806689014251576) (lf 286731)) (node (lf 15235080355) (lf 1035926877187244056) (lf 15235080355) (lf 15235080355)) (node (lf 97926681115943860034904068) (lf 918834384642506806) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1827033) (lf 6789068428839538032652) (lf 1827033) (lf 1827033))) (node (node (lf 1138699) (lf 3359079) (lf 1138699) (lf 1138699)) (node (lf 10994466657705893576714) (lf 85766202261532) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410282221763) (lf 128651317035072) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282160193960348811304) (lf 8781623033578455236620) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14026940553) (lf 918828887084204043) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672361) (lf 98964502642728) (lf 62125695672361) (lf 62125695672361)) (node (lf 16174948559) (lf 1080990362862747750) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107185) (lf 8781442895090918227990) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84628054252196339615170568) (lf 1053958868151468043) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 135801968320663) (lf 1035922479140831276) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 6494001586253917896712) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 8781532974780047196196) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3293511) (lf 7969930296323065118788) (lf 1335435)) (node (lf 125906229502117) (lf 117653516058648) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 8855419040162426601526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 7674521151578461880332) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017453136196747268) (lf 3482023) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1351106279510458380) (lf 7822230220953321111580) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495237412451287052) (lf 8412697192288196706376) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071986469458690218) (lf 6789149498030877360148) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14161240211) (lf 98964502642699) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 131948912050216) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 5534689829625983565832) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 1071939182068809750) (lf 1859795) (lf 1859795))) (node (node (lf 156132597514260) (lf 1035953267949748324) (lf 156132597514260) (lf 156132597514260)) (node (lf 31339638497305) (lf 8634058105779951190060) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564368585) (lf 7453277314084833198088) (lf 14564368585) (lf 14564368585)) (node (lf 3211543) (lf 7010591501604692099110) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 972888577166475338) (lf 4630814725)) (node (lf 127005875298467) (lf 954875276826345496) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453641) (lf 963882476215304256) (lf 44535120453641) (lf 44535120453641)) (node (lf 125909249589412) (lf 7969732107153134878732) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 385055) (lf 116557292929048) (lf 385055) (lf 385055)) (node (lf 103915460010125) (lf 900805695837372444) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 1026932873683042380) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929895) (lf 7969876226739257507860) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136348821) (lf 119852807749643) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740197) (lf 1026937269984591912) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531272257522401300) (lf 7010438362724686807048) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577650871) (lf 8781415875692177211418) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302559) (lf 954848888546885656) (lf 1302559) (lf 1302559)) (node (lf 1548461) (lf 1026919677798383668) (lf 1548461) (lf 1548461)) (node (lf 999920078253867210) (lf 8781505937789120135176) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490077) (lf 91266445000742) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122439) (lf 3359067) (lf 1122439) (lf 1122439)) (node (lf 57727112241161) (lf 1080981565829988376) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 1035945568885194816) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 135255434215590) (lf 765688909446594572) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1695903) (lf 4295294987) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 810742494416699432) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 8855419057754612645974) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 8191048005539336503318) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517546408279781031942) (lf 1035937874518523976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93694038668630720082395158) (lf 7379508371979579588652) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 7969687068957837836296) (lf 48934106488855) (lf 48934106488855)) (node (lf 925761) (lf 7453250307880231714852) (lf 925761) (lf 925761))) (node (node (lf 14966841503) (lf 810742494416699416) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 954862085505450036) (lf 1597507) (lf 1597507)) (node (lf 52232909938767) (lf 909801898499457032) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244331) (lf 882802288686039088) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 1071957873766481976) (lf 548899)) (node (lf 29139809902627) (lf 900819985864507416) (lf 29139809902627) (lf 29139809902627)) (node (lf 125908377182403) (lf 1026920777310011446) (lf 125908377182403) (lf 125908377182403)) (node (lf 1810641) (lf 7453151215494289850380) (lf 1810641) (lf 1810641))) (node (node (lf 614411) (lf 3309929) (lf 614411) (lf 614411)) (node (lf 11745468587) (lf 1026906483658653724) (lf 11745468587) (lf 11745468587)) (node (lf 8043708269824413548682) (lf 8043699260418551283784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545429098538) (lf 7674521155976508391444) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1204243) (lf 1053936877918584843) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645491191824) (lf 963870381587218472) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14027432081) (lf 5682227753418909384712) (lf 14027432081) (lf 14027432081)) (node (lf 132507124990128) (lf 828744801788035094) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 85232590831888008332066826) (lf 981902375571374166) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 7527172396562072010796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972287513) (lf 7453232278088559411208) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326221) (lf 7969930278730879074340) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3490121) (lf 972885278631592004) (lf 1597603)) (node (lf 1026919682631049378) (lf 128649974513688) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98530627489893313900199942) (lf 1053942376819408950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 7231817308207136849932) (lf 1876069) (lf 1876069))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 810733703289798684) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 1026930674659786824) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177963) (lf 6494019607249497178132) (lf 16175177963) (lf 16175177963))) (node (node (lf 29139004497941) (lf 1026920779659116598) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 963880277192015912) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 7231790284410349322248) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 972859989864153110) (lf 2023543) (lf 2023543))) (node (node (lf 10537361557) (lf 125352782102539) (lf 10537361557) (lf 10537361557)) (node (lf 12416630964) (lf 8855464070661142249516) (lf 12416630964) (lf 12416630964)) (node (lf 1794139) (lf 792708308187611144) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 7674674288259443916838) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 999917871512141912) (lf 13221568645)) (node (lf 1035927981061849222) (lf 1035940071326973976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852101) (lf 1053954470104891456) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616135) (lf 6789149493632830849036) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187979) (lf 126453166161944) (lf 1187979) (lf 1187979)) (node (lf 8707655931444491223180) (lf 8486457122796149047324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 963886876946251860) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324327) (lf 972858889278636052) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 954862087519248530) (lf 126453166161984) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 103916265447573) (lf 117656200593448) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 7674521149379438624776) (lf 117112149942421) (lf 117112149942421)) (node (lf 16510550200) (lf 84669375234074) (lf 16510550200) (lf 16510550200))) (node (node (lf 4228112407) (lf 1035913683047514136) (lf 4228112407) (lf 4228112407)) (node (lf 12684992669) (lf 98964502741044) (lf 12684992669) (lf 12684992669)) (node (lf 999919527894007962) (lf 7969876220142187741192) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162407) (lf 936839988938145830) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852209157) (lf 3539291) (lf 40133852209157) (lf 40133852209157)) (node (lf 31338833158153) (lf 1080983764853276696) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311039013001) (lf 1026940568519524416) (lf 119311039013001) (lf 119311039013001)) (node (lf 57731273498697) (lf 8781442889593360089100) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1140957193) (lf 117656804573224) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 954857684640038952) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 1035945570495938646) (lf 14966989007) (lf 14966989007)) (node (lf 1080995317913796782) (lf 7231862349700968775702) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963870385950048390) (lf 1080973869248479243) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957911) (lf 8043591158634331406380) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 6272631650169745866760) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 792723699068698660) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 954857684640038936) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 8486484157588052852788) (lf 13624713411) (lf 13624713411)) (node (lf 12913148743045081579550) (lf 8191327221019652587528) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3506477) (lf 972874282441424944) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 972878681561825336) (lf 1204357)) (node (lf 55528894308389) (lf 981884780365135896) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907571875973) (lf 100064014368822) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181475939) (lf 666609717644263436) (lf 7181475939) (lf 7181475939))) (node (node (lf 1663115) (lf 3457387) (lf 1663115) (lf 1663115)) (node (lf 15771984035) (lf 774704902110019612) (lf 15771984035) (lf 15771984035)) (node (lf 8634058124478159274122) (lf 8855355999663247949896) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407546245291) (lf 6493992585651732906004) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10134659219) (lf 98965375156276) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 109955995140136) (lf 97318457409680) (lf 97318457409680)) (node (lf 16174948497) (lf 6493884492663606050824) (lf 16174948497) (lf 16174948497)) (node (lf 974899) (lf 855766399552307222) (lf 974899) (lf 974899))) (node (node (lf 10537361555) (lf 1080981565829988363) (lf 10537361555) (lf 10537361555)) (node (lf 35737953558581) (lf 8412634126500250615852) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549287205854838808) (lf 747672311913824264) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3260687) (lf 6789167522324991524902) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 1071967769371164742) (lf 1409359877)) (node (lf 1026919682631049348) (lf 954873077803057176) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98531217821735768159698950) (lf 963880277192015936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134550210374361710628) (lf 8781343810401557757964) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 954848888547180572) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 8855491107652069310536) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 7969786154746709934100) (lf 16175177957) (lf 16175177957))) (node (node (lf 83417800140907063963435012) (lf 109960223064128) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466531) (lf 1053952271081603112) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 7969660047360073564168) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 7453223280784909303834) (lf 7986798679) (lf 7986798679))) (node (node (lf 86322065875085) (lf 126452293746699) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819194011) (lf 1080958477025542188) (lf 12819194011) (lf 12819194011)) (node (lf 1558297154224209946) (lf 7969822176946659196936) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 8781478932684030279718) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174565) (lf 981901273039798296) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166948361) (lf 981901273039798336) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118798918) (lf 7969741114352389636108) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695889) (lf 1080949679992307723) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 963856090620674076) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1026937271729553492) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 7969930269934786052116) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 9060728896) (lf 1237015) (lf 1237015)) (node (lf 828761849185206420) (lf 1035953265466703912) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 990910679573217476) (lf 8781325793804024987656) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1810621) (lf 6789149506826970382372) (lf 1810621) (lf 1810621))) (node (node (lf 1302679) (lf 94560953106456) (lf 1302679) (lf 1302679)) (node (lf 69823216672799) (lf 7822338320538517733428) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832853149) (lf 936823494653034504) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 7453277332776530870314) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728186064937) (lf 125352782102552) (lf 57728186064937) (lf 57728186064937)) (node (lf 118760746287240) (lf 119855223881792) (lf 118760746287240) (lf 118760746287240)) (node (lf 57731273269289) (lf 8191237151226128269324) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5435957257) (lf 131948911853579) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 1035922479140667432) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 1026940570264436826) (lf 16040845519) (lf 16040845519)) (node (lf 1076488969238724782) (lf 747680006213517334) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 48929945346069) (lf 1026932871938015243) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669479) (lf 8855247897879028072492) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631447) (lf 738665110377365512) (lf 122609976631447) (lf 122609976631447)) (node (lf 3350935) (lf 792723701350400036) (lf 3350935) (lf 3350935))) (node (node (lf 3422871587) (lf 1035922479140667416) (lf 3422871587) (lf 3422871587)) (node (lf 15235375299) (lf 8634103146174271488052) (lf 15235375299) (lf 15235375299)) (node (lf 14967070927) (lf 8781650052977196253192) (lf 14967070927) (lf 14967070927)) (node (lf 3244337) (lf 936845486496284720) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p31079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe28dcc6bb0ec146de40487f5915e1fd2899c0fd226546d635b871ca36704140fa50eb80e243aa8d8c5ad235f1d1c3a9510380a201c4881510780e2077c883514f83a601ac1b6914ea35b044c290481590fe20523efc36b0fbd210e40b88428f7b22e43de5123a24631ea8d5c09b03d246828d4c07303be0df40b951a783be03ca8d2c203047144be226912e8fdb1fb414a479f80de015404445f9915221f42fc40d58f3e03528d1c05100de440a855c0552155468608a919f89ee03ca883d10702e54676038910702e9023602b808ca3371c1c28351998a361c728cbc1130e39465604a9134a327209c3c151918f7e20a28c7c5690c09458e1fa9162a22b445406a50f385d243ca8c6c1152311462e414883b917620ea8c4c09d05ea03ca24dc09f0935461e03c8a78a30b04440fa5183863a03ca88dc0d5223605a28c0c11122f9127e04f849ea2ff1c1c284517d80e60bdc079517b88b614128bcc5150e3945ce0e9809322e545de08880f2a2eb0db43ef5173823a45c61b69134a2df037c193516d807a02b28b4c4e100ce0fd48b4516b80ce45a622784388ef303f4277865b0ef11e763ce80d4a2cf0414079479d8f3a1e1c03f47a38f4603528b2c0db01da0c7a8b1c693091545863c388528ef30a0422a80670ef1448e3b68d028f331e6406a423f847e0922849c05f212544060338261008201ea3efc067224621fc3ef82470026001c880512380ce1e2c3da9122a22b4454125515fa23a1f023f8c87f0fe1457617d86fea2b701c40f6857d02e9208e45a88229063205c4185159840a08d23cdc79b01a9442606a91090329455e17d8714a223080c888515580be080c11a515380ce03dc054807d22a31e1c3c9514f823a059a873c07321cd0a3e04a828e97232ef43b68b90a29b30243b68bd2a27b01bc89e514b90aa205c3cb5149820e0b1c18f4c8f8ed6323a8a3c055211145168a2813702762b628a2ca65027a27628a1c2f704a5450640487e7915e1f9a45ec06f117944fe038811f21d7077c0b950e785ee43aa3d0c7a101a922f602990e690b322f442c513d821a0212688c76f1a2143be08290ee8f4f1e9c45d8784a27713e407950f580e207ac87a513986b208d2883c01f21cd1fb606a91070fd91fae45c87eaa26f18342c447db916a1f6a3c3c8b50f0d44ce0358267226544d603480d5223605ba3fec7ed0ffa0c52899c03f00f51e4645d8790a26318f487cc72721f2220a893c7d9223322ec3f65115a2321f6a3ebc06b224d1dfe028805303991df641880d50efe1e8a3b9c7d70fbe1dcc3be8783105e4452415c79d01a91de606a87990f3a1dcc3bc87831056445688a807ea25f035421c879d225b22d4415512b8fbe21fc417512989f61812893c1fd049144961fa8571087d1ec603480fd04fa060406a87990f3a1dcc3bc87830f62448e03d800502cd0c5e18b80d48ffb22ec3fe408580a60212890c053010d447e04f84f501e5445e88b80d4a23b22d43d8511b8f62446645a879ca22f1e7c84e8166862f1e8418b88018efa200288ac0090871444e36b8b7aa1df02640e190ee8f5b22e43d650f180f603548788782a2230c0c039837904a51f0e45487c2a21f078407950fda1fa1f5a886c1d102cd442e45c87d68f7f22ec3df48279172209a884c7bf220f22ec3cd510581b60c7a881c10301091ece3d988a90fb944060b3807b21ff1eb487ec8b90f0543ee45d87a6a1f322fc4585095813e425287bc77d0fbd43d61bd8172847f1f7c06a877d0f4108de11b8021047d43ce0fe8246a1e322e43cc50ef80b202da876c073060643ae1018252a1d301cc181820304a941c602b9070a1cf042c04250e58832438e2f3855ea1c3169c3ab50df841a083c39a50dd82ca090c78150db8b661d4a402c8bd10094366198835ca1af425c01c50d580b608e2869c52b0b4e053c2b0480f917e203a868c5270a910dc6196824306e122ce4598726a19f1f2c42dc8b710b542f685e8b8c90df21bc45f87c8a19b078c30250cb8a2a1c52864c857218f22fc43750c582220c7a3c0c8650b761e0443850c38aea430642b8863917e218a85fc3c5078e0cfc15050bd8eda2ee2403c8b7100d42ee1098301054142e60b28576a16f0bf415050b58c961d6c2af50b38b2242c62928546a15f007c01a842a840f081c10283c8a15b0f141e4809d040a0bfc15050ab80de043404250a9823e054a853d0a71be211346f050a7a14237d42288ddea14b054c019823aa1470f3c1e450a188c6112c6f2408780de042c04340018012001400084e3089615bc21b8169213f20b484ec8a90f65426e1e6833306b5426607280eb0071425e10382090e69425627d849ea1270d640a9509180de044c23b8086a11f13fc079508d824a14f2845c5e309b14226085908780de0212842c10b00de11d40434879917221e2841c11f02a942062f184dca0ff16d43ac507d80de0434044507b82220c9a83cc505104e22e4427507785f61bf22c5c58b0e56161283ac6170ec141ce3048760a0df027c1fb906ea0e301bc0878473010d41be25984f5092d41b629a85370e660d6c835c233045600e2834c6c90bd60f5c3b050678bd61d82442c8bd110941962f18760a0c712142e0451d8a1a14740795061825e06a282fc72f0e5619bc334830504a5417629785310071416e10582fd04b5) (ReplayFast.packedGroup 6 0x1932214c429004610ca94ec05d097e4a6e1fb842aa5331d4c94bc7290c994a563988650a5271ca43a9529190e62124257528f8bb614b42b0528d86660f22945c859110a18ec3908546a513102425745c38be2170a943c22f06c14a163a78394a50714ac2b1528190b6151a93fc72f0c9a192c03183f9085549f62958560a4f722643f95279853a428a93bc5010b1e186a34cc6d10d3149d631286aca4e7177424985cea4e3177c937c1a30ba142d620d90b4a4db18a401c526b8fa621420a6c14d0ac9460e314862700710c6e18d9182a4d30f3c3b0526783e607c40795265829e0d82931c311055d498609e81b2a4bf1fe4158525d853a1aba92dc6250c99496614e83c2a4af08141505255812e02544df525389ee147c07949bf8c3e1a6a4aac9550eda26fa928c5270b81493e42487cca49b01ac417912d21ee20ac0078248a497025c2768798a2cf02648b35249803e08d2840c5dd0ba93d4602e80b89e3b126c24f83f721013bbe1ac805f04753bb677681d11e393bb67778eed03b23d42777c1d703a6076c7774f1d83aa074c78e52478f2220a2739c0ff01ee03f4739524587ea1154921c4392483464c03f523f83c6044c8cf523d80d215c4458909f02dd48ee02180fd0502118403f4ff18c561ab27f7cff11fee117c7f74ff18892114c7f8523980a202e291bc12721d548d638186570dbd48ce0eb836d02cd48c611b83d5046e08e419a835ca45f03ec02484a90159477e35c91de8ffb0a940fd87fca45b11dc04551dd8e221bf48ee86fa8c6318cc318522b85f61c4419352298c6a1cd2913c75d0e2948962f48760a4470b2c3b05221906210da884c09505d6442290fc3d506b51fb604a82eb0fd948762f184d2a29f0db48a787b3048d486e89c842aa43307243b042d7859a0b5a87ed0fd048d485e198835aa42b1e0c2728798a42700b40b95211807a116c254920f80fa48368a880aaa41707b40b952098d761aca903c01d211143d687a801f210d4816312864aa3e70fa41e891f2a4070bec18f51a780e2469a900c0ed03e947fe3898760a3fb187432051fb85da20aa8fcc1110a421c4c83a51f783c207d28fac3e923e70ce41e451f187ae1b0c16d51ef85f207bc8d0508f83de423a8f6c6fd0df618ac35951eb87e210da8ddc1eb00e246ea8f4d139085d479e42484aaa3cb13fc8e251e386ca092a8f0c38d070a1cd2847c307211d477e31286b2a3bb18ac33751db8d6e1aca8ecc7bd032d475e25480aaa3ab179c2b051d3806e08ea00cc169213a00628e8c037085947363cc87a30f0620c48e651cfa12e08e28e6c07f2397002421b489782d21eb43d2468d84921f8444b868ca39315c40b751c78a8a05028e2c3070df9470e2be8178a383179c3b0517b8f0e01fa88ac0fd08ca44528b9c727100513361f8843885af133405d42d385ae1d7416945138a261c723fec2e10ffa0a428b6c7db10a545ae0e480b6a2c70c1c1f451538392072c3b0513987f60fe439a512b80b60b4426880ba859f0b44167512583aa1e6288ac70709ce141a852c053210d42861cc8174917f015484343998e9e0e4a1c8c3910e5a0e6245dd12b087108fe035823e917301ac88a477985c61de23b9c06d0ee522de07f917a916b025c8b148b385de45ca458c4eb224922be0489152915b017c85248ab89c645aa454c09122d9229602f9138913f1194850407f80ce01fa03dc06700f50206033808080fb019c03e408380ce020a0cac0930329091e0358246815b024405640af812202ba148c0950521065e04981968337024c0cd443b80da10ea21cc06d087102a604880a88913025c244443780da10da21fc06d087d10f6036843c8333024c0cc424d80d60932124c06b0491092e035824a82df01a40b7416980d205a20b5c06902d505b6034816c82cf01a40b34487812e121a055c09101550a5604a82948917025c2454293812a0a4a042c0710109225645b88b290cb22dc4324811916e2042443c8b7110d1dde45a8776910322d444a4869916a21a23eac8b50fa91ea645a87a88f3322e43cc477191721dc241cc8b91149207645c8838901b207440647f9903a1fe23f4c81d0fd11f4640e87d08f7720743dd4875910221d242fc88110bd212e440884a906f220441b47cf91021f3a44dc8af113d224e4578892909322bc4244835915e20d2444c8af11111c9e45f8726913322fc44d488f917e223a40bc8171159225e40b889890db205c4364855902e2152412c817104921fe43f88aa90fb21fc44b486b915221f2410c8a910d5204e45488128eeb22ec3ba47d3917620823bdc8bb0fa51c9e458872680331dec00c47778eee00623bac77500311dc63b8801887c3074c17583e0a1e701ac879510d823a01a4886514380e6450a8dfc74521b5434e2f490d2a1c31d1c87050bb813a42ea85bc09d216d125e04f8496817f026405f40bb813202ea129c07304a5126604f8498893b027c24e425b80e6096a12bc07304ad0956039825484b301cc12c42a1813a0a820b9c07102e505e6038817882f701c40bd408b80de022a05cc099017102de04c80b6817b026405e417780e205da0bac07102e902260378088a0c3026c83041a9813606a28dec7450ea541f602a907ca10b015c842505b80e6416a8d9c1c323650b3e1678760a3770c1c89d4d3b9a7606b469346318c62)) (q (ReplayFast.packedGroup 6 0xac00d844d088e4f8c6ea53eda0620804220806f0056006c6ef93ed08b24f8c6e853eda06201bc6f25031a0621124230845b27da183482553ed8c1e410a818c2010c1e40c29f5c46720594fa6015801b085e1b142155031888200ac00d93e9089e4f8c30c9030a7d300ac00d902b27c7156c9f153e78056006c9f150678d8a419a9f2cdd7088e37e29f1c42f08561b149ed53cd88c2412276cced908ca119c8244ed9a08211a4822420184023b6476a806f1dcb34e42338eda9db308040378d391db23b6c234860d1dad0806100844f08aa114c7718ee10c1a3b92100c06f1a8201bc100872788a2350a100c06f1a7e18349e68d3c83ff08040ff8726a7c320b4896909d105600340b453df888e37529eec6230c994ede9db8d9ea7b7009c00d815920ce05528bac2ef22e94f66402834c8ce319c4394866ca03f407c23484532029407e8098455203d4f5e015801b0d821afc216518ba316121a9eac3f5090d4f4e36086b709314f4621a8f86a79f01bc6dd844d1b854f360378d43089a34e2921c017000e490a9e5c07100de35742268d52a79310d46f253c78d7e192a9e2c04300fa10343e98784a787187431d5247a48e02aa880c6c70ec109168808783048a1e629e0c745274d4efe12e82611b6543e6196821f0c3a4ad43a090f8a77b060c46853bb8e921d5a9dcc027003605541ea8158924f09343d9816e91bb249c83388dc9e271ae424c4187830e05f478953b784ba36da9dac805068d3cd622a8f34a76713143b053b184d235e29d7c3cd0ec1419e1ea9066a75b0ad418f4ec19d8234d41378eaca7572354465843511a14ea613382611ee54a56363822f252a0d6a9d3c073274b188c3374fe780de36ec1338fe6a747006c014823b07a608e29d0d087273f0084129539d8f1220b42278437001201f29cdc6a90d5619a29ccc2e3047d1f7e0c087de8ee71dcc124539785420ce49cac3cf07894e4e1f88445086d4e461788248a71f05640a985e90abd45ee282917b10a54dae028936aa71b037c06e86fea71712fc9c4c3f7092d4e1e08d81ad032d4e1686f8252a7070fac13f8318a70302dc05d937f87a2419a9bec5b903354dee0e8811d02dd4de603481d90f414dde08281b9016d4dd629a937387fe1cd29b8c2e904994dbe030842d0862156c240536d83ae05ba9b5c10301111a9627e86a507fe12629b4c89b0d292b5644d887294c305d41cd4a0d941a29844ea813b15a9298609b813d14c128365068ab302722fa2437c07304aa00bc07941b190de06c20dac0a703694d9e29593658e9e1cd29b1c52f08594d863a48752a6bf101c2a7885d10c2222440686410e460d229aec40726b7187c31d535983c24b229abc6230c954d5633b861d0c7612ac9a9c84b11154a6e326864b00c64a6a9a8c62505321aba9a7c74f0b054d3619b814906c14d2e44c8694a693104c20f8038836b06d4867854c8567087418682b2a68f36447d884491f654d167cf8fb50d263efa9a1c099013a1b1c11782daa6830394071809f013a1ca43a29328a67f04e4989533d8cee18ea99dc21d0c8516b62d69302a673027c04d85df0ba54cde99b8e2f094638aa99bc4a5094e3c8a99ac7450ea94a062009280a667038c0178252a6630874724532f8b564c0a98dc5e32635136e04f809d23be0264018801d0d76136a996c85f0a8d4cae35f8760a6531acc35a86b70df94c6e360931a89b7136c26c8511085d4c9e2d7855ea64b18f4991c88910114c861968346a63f17842d1927ca63b1b8c43f87a0924b249410d822111f52496474821d12494c6e04f80990a2a136298cc61f0c794c5e341863ca62b169c8d7530b813e026c2ed930aa62714942c98548a6231d0c0b28593027215dc8608548a61f0d1c986c80d10c14c2e29685d4a42703849095309911218ea983c21d256949162749244a60b00f403e915111514c0e3a38756a6030bf41058254a5ff0bdc97c4b4f80ba02ea5a2cb4f168a101459a52fd8422084c39a52fb812a0b843d052f98406095297bc4e907ea10fc8c5848aa5eb13b41fa865d087d4bce32e843ca5e3047488d52ef812e13ac3cc52ed85024b7c7de422384c207e411152eb83c2077c78d52e9820e0adc05d52e78222443a972c5e3097a1d82971c11125c3078c07952dfa5be36dc1358faca5bf09fc132827d1b3d4b76038858aa5b7187c32052d980c647a296bc4a50946384a96ace1b0306380a920c7470b561d4a797c113020a386238fcf2d1e5e196477f437389c6113c920843c86df0dbc38f8372a5a716e424352d180be0562967c1d1023a0652966d1610a0d4b2e8a880a8a38f01348e346e18d261b82964c09d05fe03ca3d3c45f0a8a1e9c03e52c78232047470247a78f4e0502962c7750f09446e034911aa2bf04640d681d1032a457c0b452c380c600e2960c1fb05520a3a95fc74d0e694af606f80dd0df54aee17081fb054a0a4295cc4f10cae10e295bc33107aa0d72927c749076a1d5a258c0a70962493c0d945a98b4616a421542cd859a0ca608380ba86430ca406e8320a56b187431e52b3911e220a898c61d22614ac62f08760a55f17842af52ad8e921d520aec5330ba1055e0ae801f02ad4aae049809103614aa629690e4a54f0bfc1f452a58bfe1262951c52d0abd4a862d8928ea53f1adc3b044338d7e1c72114c6290452) (ReplayFast.packedGroup 6 0x1e0c308898920953aee0be80fd00e601947e6903b05c644cc3c186111312411a6eec02b0036371e259906f251e10aa4c4c1d925dd234e0388eba8bdf080416086190bdd230608c92328bdf225c07380d900e601944c4817d023223040fa860f0356371c2338fcb1fea410c17180fd226607643c187ad0f7a1e640b485ef032e234c0d18f549b8f05f403980651f9e41147fc904b05c603fc89981d9242926260388f2908ce3cb2467c2c1206a18646b44897912e11044678619131235a680e845b08c241124c4c0e901b200ac00d93d7064a1b24363842c919f11047f38ed8912f04cc22080eb0056006c46788971db240d48fc842b085a185c2b0872f0c9a0b141de48978c2a225a467c5e3112f03a407380d903ea1d841eb90c48997039c06c81f50c2a48621f1c5dd09b10ef600d802906aa08d2160c2011dae01bc1608de10c324f32160c06f00e2354c220802b003605fc265853f0a8a374421588970bc64fa43b0806f00e2354c08c80731b2a03ac07493e302d21ebc3da9119102a43dc1608d6907760ef46e38da505de0db41f181fd052a093436b86910caa1bfc6f342c180de01c46a9802b003610ac0398d9501b2024c8af8d25253a132405b8ddd1bbe0b0416584e11b5a3fa408092f0912f1104265853f0056006c03785451ba210ac25093e900e2354c0bf8119026603a40d585eb112e349402288cf1ad207340e883d702d21ebc3c880ab01f24f6a467c1bb0ec1225e220802b003610ac2f593e900e601bc6ca80711aa64a7426480b51bba377c04b84e1202636b41718101223607449bb8d68899701bc0388d5302fe04cc4c488971a4a036400d88cf017202dc36484cb24d1133e3649268899701bc26584cf1bbe115c6e848cf80de01c46a9817f0b1e04cc46788d127cf17a493e489780de01c46a9811927d635a40e8889727cd4fae022806f00e2354c08c80731b2a03a40738027035206ac0a087a50f521eb43c9923302d2371c06183bf0152369415182a727b743146d649898b1e01c494789890bfa162a76bc06f1dae377c9ed889f1bc14f9e02281ad02814f8e03780711aa6075c0e88dc7077635a29efc02b003617849fc53db9dae4f3630a844101ce03642d88e9527d21d849dec3d103e94ee63a9872b0ac13b5e03780711aa6184430c8de30ada378274ac06f1d2a4ef46e84e95a446376c2218df484033b5c74a820100de4ee46e88619277b377c22c8de4a77301bc9dc86192446376a9dcc619088e110c9f94fe985c63fa2911c44d27bd3fa61748da28e971d2c2c64ed79dae118422d8fe9040218648225037855602b276bcfe91d2a3b5c80ed3eb204d3fa622a844f08923a5476b90329d2b080474a84410056006c2d8842a9d2b080422093db1d2a08047f4901d08aa1864770501d80de186469e501381d20364911831e9fd33a54037844f089a350a74ac06f1dae3a54772cee51da93a5610084411d293b5e30c82009d2b156c9f3499787a206a247bc861101a0d32393c5d30b72265a100c201088200ac013801b0bc617942f0842b11ee055439348f7804e006c0aa806f11ee34e422f8ec891ef114c2228d368e4f01bc69f8ed708923b3a100c2010e4e17b430d472788821c9c47b8e950892115422990371dc6500c9fe90749d2b1c9c0398e951f9a11a47e74e958e4e01c474a8ebb9e5611a47964e959d2a1c9c47b84411fd23aec7f793fd20393fa63938267040223dc2f692dd2772110476b93fd0ec23f9ea0190349e2303f413382e30f32446c3c1800500f523de3938e95040217b496e807300e23c448098f151f723fa42b8826711ed3c4610085ed25ba01cc03884531e223ecc7f393b98ada23da393c06f277a01bc9dc8de10e4e4ff42208df9088e40746eb53b98e4e4ff422093e3203b500c3b0445d88a211746e8472780de1c9a74ac06f203a3a54393cd390e4e34fa74ad01d1d2a11542298ee29d2b08042f692dd00e23a549dc8ed6a03b40749e693fd203d4f369fe806f277b36ec6df84511b854ee62b693bca03b407410051ff80de50149ff5035a06a40a4234902ca06b117c9e65031889211542299036a03b17b4220876101d603a406c861b23f247fc364832484031104100903127725004227844908a640749fd90350c1240ba80ed3b92802114c22782012062501c80e93fd2031502e0fe823ea03b080481893b92802114c80e9406a8130ba4960501d8c224ff480e5407a80a114c22a844908821d84a019036a80b114c22a844f20a1500681893b91db240c49dc861128011f5e17487d6a80703ac06c84c727ae1482a00d04708d2412a9dcd03100de4ee48538de500de4ffe8538df900de429c2258df4a7fb009c00d8357038a054a9fdc02b003615749fcc5e308554ee6818861127714fde6f284451bb54fd600a843ea7df1b0c3b053eda7ca37829f1c06f27c6374422e8de4a7c701bc22284511bb54e6612e9398a77301bc6f18df708a237f2818c201088201bc015801b20624ee43068de31bfa111c9f153db8ab64f6a9dcd03104021104037802b00364fb49dc8df308864f8e9f18dd8a773080481893ed27de110430393f508864ee29edd3f727b54ee603793b91bb64fde2ad93e8a77301bc6ed855b27721d829fac20120624fb49f793f380de37d26f4cde9094e34a29f8c1a306720f129f7c44100de))) (q (q (ReplayFast.packedGroup 6 0x10042048405131e259c4b945ef91ce25842f688a312da25fc35f88ff0bde08dc04b80950122399c35f88a30bda25b42508f6f11f20b347f280511b4e09ec47148f9812a025c7b780911cce1afc45185ed12da12847ef88f90206369c13988e291f3024404a80971cce024c7a481b9017917be47f88e712c225fc35f88a30bda25b404b80911f9e261406e82a10042081447c81071d1217bc726826311c523e635f8097012223e42f789871c9923e635f88a30942024c04b810311f202fa4c2c8e7114625842f6896d1f9e23fc4bf86bf130a3d0c11b8dae9e87024404b8fcf0bde1c3c17a8e891d160a8432c82130cdb19b44aa4daf8122025c72685ef0d7e261e738825d11c526167e786bf114612840498097017a02ec010805100b60a8417a88f983723d0c79f898511c723e411088e2930b26146c082671ef1261612e82611b5d23fe4738961114617b44b684a10eba024c048809509f6126424d803700460ffc2e588ff1c66260e08280ba91ff024c0488fcf0542037417f830101760f1471f8e391c621cb4339c65d0ce625523fac091012a1fd4158821b11fd25fe4e2876d12b925b63ad8093012e024436386c313664954450884b10ea12bc2df8401081210144d4899112ee259e2969326922f270c361891692c31dac3b78960925b16bc30d492183463fd2487c20304a523d62da85b112da10244b348a3812e025449086b90d8e1afc3628983130a243c4518699130d228e048809511461fe4157830f11e924864908091012a25fc36486c10d7624444d989b1125a0abc18788f8925b025c04a87f311321a644db492181220254490892d262e1b0435d89c312324954110925f11454c5e4968091012a261448786b70442260c158927b24a924b636186c913092486490892d0d7a1b244c192550c3e2274443892311e9248604a809104420ac43f9889924aa1dbc490492d921e1aec48b92550c3e2274443892311c524ae09d93129247087c98b492192b21aec4a148e791ce4eac4964909a69e44fa473c6b712561afc49192551142212c04b80910d82248425786c31212025445187f911ce18e415848e78d86242435f89230d6e24ac92a889d110e187c31e821d11cd4eae3b5892ea74f0f341e153078cf24c1a9ccc2f704b14e4633c821d271f0a1c95a9377910a1f920a1c54502854dc6019801f047545ae082916aa5e30dd412b52ef8406095a972c799002210da96ec7310cdd4b2e31286b90c994a7607e8772a52b0ccc1e683c4a473042405e523389fa0c0435486f88ee7490c3b9521983f2097c123521583fa4dc28ffc05f02b547e620492daa2bf17842b05133889e35a285bccb9197a1b3c6604cb98da61b4465c50a78e9a188c3344ed99db2429a841c10d064d411e1e482b52159227e76c8df5113e37e276cd4051db140ee204840716653ca601e8f28a03f034c06882470f6605b280ec1032471404e02990829fef17647fac52d0ba13fa631780389fcf0fcc25184869f9f082c85b4f3585de0d9c45c4f2981ee4b2c03d4f1383be46ca559c04f08b218e42064a9787a64a52545ca8b152e2a7410f8aa6952f086c10e8ab295172a2454b822115153b5e18f86c3064d3aee0de85d903513a5608881f5063e0c9c6fbc5e51bd70f5c9f74ddd80460fdc9ba8331271d370608f837702e51bde101825a8deb1bd407886f69b7f0a7416a4d2d85ee095246ec05d016d1f5622b84a901f6138c1f887d520f24e4a3eac4570952012407d8593081649ac28241bb812601b42b581d50efa4e4a0c3c65d272101960388065030e06ec3ea845308aa3cda3eac07100de35642288d5c83771864038806f030e06ec9e58d56844b1e4c3ea8224837701940c38071089e3cd20c3c06511ba11242278455030e40cc30c81ba931b179c2b248dd837618640c38e94899706e405c42018a4e151a0c3c4cb0376061c03282011a5a05f422085b10056006c217842b27d223743a893a691bb01cc0378dbf11ba196c30c8d9891bb263409d813911b936fe03786191be934b60dd85b1030e06ec3a8844100ca00ac00d842f274e16ac9d5498983f24e62265c98900ca113422781bb00de36fc69684d1099536fe0dd844100ca1134227806f0056006c2168d2d01b2006c05d86c7099535be075802b003612f4789842c931306ec2d88441005602844c4801b0856039c06c93bd25c9262622093e90056006c21585012115234e2e581a8919f184c3b04897846a1942393c28f0fe24bea2f7c091012e3972234c449206506ee03291ff00ca06ec100817d0c224b74468857100ca11542299056837701948ff8201037605fc032856f00e22344308858a837701bc03293e500ca1104100813323fe01bc07380d91bba500c6f593df0c2241d496e8df70ae207d40dd87271add061e100806f08d2061c2f7817d02fe36fa2f7c18700ca01c40378d4d08a63c520c3c20108d201bc03280710bde35342278619030d17be0378469040205f430c889688d301bc23485ef112f4f3c6de45ef88d2019403786190c2236fc96e8dc10ad62342234c06508aa113c80f861920350b060ec857102d1019623482c100ca40542338619202111a6160901f00cb0b0410088970bde01947fb84691ff101962f788cf04020b04469817d01fa04cc220807300ca3b646ee8ebb08d23f3c81e82e32266) (ReplayFast.packedGroup 6 0x47e2a09c5d90ec140d61e881a302b2073247cd3ff11f2504c24c8037206a0a82a09c0f125db0c7c9764e41806600d4720489787fe0fdc44b541180b602e2a07c88b111a203442f940da80a0d2aa03c6d717a15016392854ca807217c2a75401a3f24d4c25752778a9e49dc25553ff8bb249a2976c4f525d94ff629d81a70ba14fee10f92b4a7f313d424c53f3827228229f5c40921614fa623c805709014f9627e86fea3eb06a48fa4e91880e4c9a746c3fd025e426424f4e779d1a39dc3858e90921324242c551638e86458a9f1c6d720991a6e04f803902a61a6a9efc0ef07d105362f3842302994f6e0908152a7af0f3c83253cf806a008c0ac53cd805603ac24f53cb8b564ef63a38582a4eb188439c9274a75715349d4c85f11154e9e1ff93a187ee192a9cec213040a19329c1c1e5024e06a29aac62326f941362f8904c99cf4d54673537d8e8a19a29bac735272a1d241f4504d886a41329aac6d319c132ee36886d7197525de2f8897699c71b4436b8ce2a6a304f409d89dca6870ff401a87470b1a4dd419c81729db314dc39a489f9db2227a993c52724a243268648546a62f04f409d89c8a623421c23e52f38a2a3c72978c1dd03514bb627e8718a06b0bd481a4c67a5da31a43b58c66a5db1db4973c76f19d549d68b1869ca4df1b3c672525f98ba496e3b68cd6a47b33a43b68c64a46b2fbc3b68bc89a2310d432f4cbf8ede33ea34ec6210dae1a7265cc40721653236646876d1a21323e65c8cbe991b323c646522381d200e2908c51123af16d430d517b873e4c82118c425046219428b1c8951139453e88491338ed61dbc5eb510998161db45ea50cf83ba03ca85dc13d0a9e433c0d7503791ee153a81ac3010e2d40c607f917a9feb01d49764fe783a644223f6c1d30fd9050e0268142837713bc0dd4fe581fe4e727efc10b01151f7e13587de9f2b0b949c14f83880a4d521b9c0ff06e53dbe0ec923c9e9313c491a4f3f85de453a79dc501226536fe35e8dbe9d17011c81b4e8984d64ea2743c2f7274139e622a92229c9b40c481a4e4383aa4df2111c041044538fe27892f29b5f03ec8eb498585f24b9a4bbc5252621170e29485c28a271b04289496781f64842490c2eb051d22d627488b4916301b445848af807a22ba48cc5e1264d245e2ef8dae91ff176c49048e7841a4bc2471c4e11fcd234e0f488d291bf1af49a844db8bc6136a454c1df02e9228e0f791628feb1afc92d42d782120b5a3f9c0f711511f3619993a68ecb1ae493a469f87a64d0a339c6a7217519b635184c3058612b22f7c6c30d6e1b0425685ef01be02f405d897f004612722f7c6c30d6e1b04256849b093225fc01180be895b23e472a80ba840f024c04b8091012a25842f786b7040e19b47338e3b0d3e0efc74584ad1cf119b610385ef0d6e258435c89b311ce228c0488097012a1af448c822105621fdc42584af080a25dc20489910fe6431c25080930cda3d247b7867300b617b405f85bf034626a2336c2070bde1adc4b086b91366239c04b86bd12320884049869f053e1f347ca8f3f077e3e0c256c7651389081e2f786b712c21ae44d988e71146024404b80950d7a246411082b10fee212c257840512ee10244c884ad0fe6431c04986a3040e38cc33685ed0b9616fc4d442078bde1a8c35b89610d7226cc47388a30122025c04a86bd1232088415887f7109612bc2028977081226443f990c70eba024c33985ed0b7e26a42e58f3b040e1f3602d823c8ce7025c04888a3012a246415887f7109612b4336c50111fd17be4b08093012e024404a85ef130a19b47438e671c7619cc1df8e790ece2712339c9850cda024404b86c30d7e239c33982371c9919ce35f86c311c519b64c288e712c217bc45184a10eb6024c04b8091012a259c33689190fea1f3443992ab11be19cc4bf89a9093612742e092511cca13d41fb83fd0a5226447348e630abe267c22185a512ed1a6e1fb85648ce7024c0488fcf0d3603c427e82a1006e084c24e81a30ba238c471f8e390e5619ca34dc49b09320ff4937466d8cda2614048809511ce25842f789670d7e08dc4718e428cdb239c4b085ef12ce245c4518097012202547e7866d0a021c34256869b1089395601080231c830a8407884988cdb239c4b085ef12ce2614336830105ea1c6a336cfcf0d7e228c2508091054200dc1028213093213f44718e4b1caa390432e866c8d3719c444c89550c421a6a4c3c65d0ee5261647389610bde26140828917130e228c250875b0126025c5a780bd0176016474489190fea21cc6d789a90b824944291856513213a2645186bf1d113d0e0dc8f489d13128405d805b017a238c049809703723cfa6d7c1a30ba5261e451875b012e024404a86c70d860b3c16189b31ede4954450884b095e18e47f2498591ce25842f78105114612844b380bd01760084011849d093203c4150897f8eba1d6c4b9c1a312db174439983c891c7238c10f821b1221259e48b88a3012e024436386c313664954450884b095e12b420484050a02264447f8976922f228c04b8091012a270c48b86bf1362088415887f7109612bc2568409080a14044c7897311ff1d6c49648f981ba037c1508037093117be4b088e711461d6c0498097012202542f685ef1386245c35f89b104420ac43f987f7218e212c2df84af134e)) (q (ReplayFast.packedGroup 6 0x2ffc5be80a708122dac2148157142204e470948078ece1b0c36084ad108e201c44e8a89044210248fc884b1116223442f880d281a04ec9a889c98eda2722544c7670d861b0425686bf15122ba43b68ac49513227442388070ece1afc3ad8483014e21342018a890eda475a545c87d105d2a263b3875b108e201c44e8483014e213420186bf16d632da44ec7670d861b042568abd108e201c3b386c10d7e227454482211096101c3b686c116d630ea544c76d18a5227636086bf199e0884425840716d63282425c13d281e4b6a403c7670d861b0425686bf10962274204880716d610a4550823715162bbc5444aa3827625fea01888a900f212c44e84090c3e1d9c36186c1095a211c4038483027a25fc36086bf237a2dac2c7842902ae153c768885d0ec64da24bfc89d09061d9c4258409108e04f436186c1095a201c36086bf0d8646f45b5858f08522e740ab854f1da63b2442e844d23cd227642587670d861b0425688470d7e2a8c09e8b6b08522e5c0ab8af5080e1a14769484b8ece1b0c35f90bc900f1afc3618483154e2dc44038aa912fe2aaa403c4090eb6120c09e8b79100e222c425885f24ed201e20486c323f2087c403889d282e2bfa403c80710b6153c2a6858f0e4a1d641ce8346971f187c3618b8f282e2dac44e8b83110e4cf25bcc6c316f22eea5ccc21f16052de609e84090c3e1b0c3ad848316d62e747c186770a0218ec30d888b0b1e500a5b8c6c10d862e845d19417113a221c5b58eab172d2a9e36086bf0d862e7c5dc8aa7176a04f4a0b889d10b62dac5cc84032166153c2a68ba90b1e148c9de4aef8d0a3e324bfd417113a221ca0a484795de25fc3b386c30d8212b42f7848316e22de42048e4b155a029c257884716d6216c9304e4b88121b0435f86c30eda2adc5b580a7046e2c3c214933096f31b0481a4b718d7e3952577ce4f12ff1d9c36186c1095a1afc2418b7916e22e045778a9d0c3e10241b2897f237a163c4f781390a9e2174424889b09561a5428086cd244e1c6c338862f228525fe36186bf16f2187c7258b7b0d2a2274443863b0cee2dac5b744ad8eb612b44bf4e4f8ece120c7278ea98d7e2f3c5eb8bd127e6505a727ce4f0eda301a727c4830ece3aa435f86c30c421a5444e88871caa1db47274ea99cf61b0435f86c31caa1db481a8b6b180e10242148bdd046e2c3c33b821d1f192dae3ad8ea895df1b0435f86c309062de45b88b6b08120ce4577874d283613f4352849907fa1cd2a0dc74d0d821b0c334867107fe094424c80df09ea0c7c38d4aef8d861afc5bc861f1c962dec34a889d110e18ec33c8aeea7e722744439307160d49b628a93f303e9344631086d71a211096329864d084a49b2a03c32d06895006991834ca7ff455c38e515da2ba1c723b3c76727fe14549f9871524061c729f9c1110e394dce0889201063d4c3e987892aa6a721843dd8190a4c32f1420391bd0b1e4fcc2a751138a2a186a85dc165031b21843dd818c9d5719dc9ae4e4f9c9e2e0273dd40717ad394615489be9c9f301c9838b0e9c97444c5c04e47865a0e7c110834495db12bc9a98640953f1024053884c91f316d43a9476791f225cc54f876715a32b6c3b68abe8ecf4ffca0d8a9f246a1d9c5684adf873a1d523b3c76d11f225cc9ff8b8725da313463085d90932029c1108761006e008c1fe80bf047a174472883bb0ece391a568ca9f27fe23e491a8973198e2e9c66f80a70442337c66392ed093200dc01183fd07ee02fc11e93cb1c9239447258cd7080a15ac65385b51c9d2a7e47c89731cf62a7c564caed0eda2b2254fd3ff28364ffc47c89731cf63aac54f8483157a2b443b68ac50c3e088420492ed23f21264441803700460fdc44c823d1f161d8c34a4ad1957a2ba49768221081212648fc803700460ff41fb888b047a4f2c7c38f8b10be2b7c292856b0a8d2af6568876d15792a7e555876d153d3aae55b876d155925ce2ef83d112e539ee9ff941b27fe39ec8a6813d0356120c7558b91014e49843b690bb1905498668590bb881217644264eaba7fe50746668cd10bb23aaa761c4991d4b0ff49b94e7ba7fe506c2ec8e7b1d4a1db47618483027a06ac85d80a72802213420191d79d52310a85dc76d18a63aae11093fd27fe4bb43b08499006e008c1fe815b047a174475583bb0ece3a82752c5d91d86120c9ff8e7b027a06ac9fe8ea5014e50044268403196e3aa628d91d69d4b333c11092ed093200dc01183fd07ee4f2c0ad823d19923a8c7528eab080e15ac65085b51d513b0e2ec93ff1cf6507409e81ab21761db45c6840927fa4ffc97687610932008c1fe83f702b6174476883bb0ece3b0a85dd3fd27fe507409e81ab17721024976849900460ff41fb815b0ba24f2c7648ed103262eb42b590ba909b04f42578847109a216c3e8854d24c2148ca0fc1930ba150765d1876d170950061108409280139ee9ff8e7b2837225c24c941989ea13f438a4897806e008c44b52ed81e2037c97654178c421b5c34a4e7b8bb239ea913c6cd0dae4df45bd4e7ba7fe06ac24187611caa187c81a8409282e029c2578847108a221c44c863b0d2a1b3491384f52472146c24c842907fe39ec73f937d0cae1d8c603541797021db45b6503597c61db45e34e55979e1db46014e418a361c52256ce411caa12b481a54159516) (ReplayFast.packedGroup 6 0x1a5a7b0d1b706993c763fc888c891f123c5d04efb98aa4a5277bc21d13c13b460b28f0c9d93090c9c84eab8d0a2bc2754c2430cc12b56010803302b1219643285768d2b2b5434a4ea3a14a11ea748c54d27524d6a743c677256939fe1d18e518442501a727c88b106e11ba44dcc3d0d0a2c8a423c48508120804993885d0326226c42383c89c9717a40a7856706c2018c89c842c9c932e2c10e8b269a172b141e48033006e14f497e4643a752190a683c40915e132760108033193933f60b2830d04863bea679c305270914d629a906a99c304ac0bb4cdd86262e0a668c4fb0935333627a849a998b43ec4144ba987a20ccc5da8039175203a41f487cc9947052c1198360993b05644c14c57930601740e64c5583c230161e492a707892ffe09d930e97f3080c3374bf389f612625f6c40321652fa6311864e97c31afc9ee4bdf8d7e194a4c1c98303992f6e010803708552f6631192be8b0b44fc2c24b7b81c22dea5ddc0651195009604d802517592ebe5d083c297532ebc5d44bb5813600bc5624baf81d20a825d6c3c5078e02745d04bab813602741e34ba987a22e8401c8ba5833e2b125d0c33f068200e25cfc09b013207325cbcb9707460ebc5884b97942a0e844f24b9185ea0a825c7c3b70ead19ce1e186730e692e161fb849896fb086c1a24b7b81da07bc85f4b798d8a4dfa530c74906720f441e183c51f9e06740cf8a6096a3342c2048cd095f70fdc24e486590ca21c2568c059016d211636192688d3713d49d38498834b4c8c95a4135826a027c0d293cd0bc2211424d849d01e203bc01b803500460ff41fb869b0aca0f440db87610d860a848f990be958b0f241e282ff054126fe1108afa908b179c360937f24d2211244bc731078521163608ac515a20cae077832a895b0fdc030842c834b04d447f852d0bb64ff42e881a5095a1b0493645efa8024b6a256c32b093200dc01580230d350cae06f81f4826b04d436084ad27ae211209ac4ad093a17bc09a86bf112d04d609a832b198a17bc5d28bed095a12741fb83ff07fa008c01b849b09fa13d406f80f119ba08f41108b7526fa30ac670825b2622328c5a88405137d2a9e9bb828486572a9c19586c1095a2112553c32b0d824f5a195c4ad093613d427e8767065526fe1218f608ecf1afc38a432b895a126c077849d07fa0ffc27e937d07ee008c01a8037026a0cac976823d268648d455387670eda337c6638ba719ca335c202822127a11d9e62f8c6918c64f8c62e432b96ea13f49be80ef01e2120c36183cf24d217949e5876703520a2c9ba925f065626fc3b68c5f18c614a493a49bf99b6337c61685290c3e458c4df4b7586721d2439a4aff87d20f0a57ac33907952bc654f935a955f101c9ae8a9fa65a222a2f7c4ad093613f456286c30e2912be110821f15e104d62568a9f0eb61d7436182070bde1afc360849b093a03c407784df09ea13f401b803500460ff41ff83f7047a0a8430d858f16d64df49e5815902ea12bc5578aff15ea2bb409a8221175e28045d5813b0be23b4209acea31eda3e2c7c38e491dee3e247c7813502760bb407d81d90ae2446a57accfd199a33cc6838cb308062bd257fcbf917fe30145f98bdb15da2bd62f8843520552abe24e8023006e08f45578c08895f12b454f86c1093a008c01a849b09ea05643ad861b16d60ff49e583ff09fa4df42c786c3006e1afc11e83f70bde1d742578aaf0eda2bfc5ba822115ea31446278c5527c630ea5bac6c1093a0ffc24d84fd26fa1b0c2418b8508122e3a57fc4ad153e1d6c3ae86c30bde1afc360849d004600dc11e849b09ea186c2c78b6b07fa4f2c01a8159095e2abc3b683ff09fa4df46368c4319024f8c63b4aef8e5a1d52557c49d07fe126c27e937d01e200dc15083f7006a03bc2418aff155e08845778193039a1d9a577caef08124c9c7518b71827629e2577cccb1d223282557caef155d2bfe5dc8ba3175a28145dd8b9d081210d409d8ec8895f1b0424d849d09ea0ff49e583ff09fa4df45b5875b0c36163c36186bf090612bc3b68ea926fa2ddc9138b7516de41345bd44af97c6300c5c08bfd0812149c2a3885d1112212444d91f91ca212ba57ac4091f1e1d8c7c54aef827629fa54fc4ad108a12b49eb8a9e95db10242038c9c95b304ec2a44ac589ea2b12568c49f1e3a008c0829380959310249454ac58a2a126a422d2ed108a126a55ec0df01e20c7a557cccf19ea342465b843508063b22555c105016d2a8609c8a12908b4bb44224a9fa832126a544d3ff27c9211624f92f30bc61d84011916a900f178c8894767835247d41e344ad900e1d9c36086bf0bde1b0c256884515122e946628ad919ba029c5b584291946055c8a284051c252a263b386c30d8212b44038ad1108a1d9c40384831512187c54f82211542029c5768405154d2aa62b88e1c954f2dac653876d18792a863608cc70eda313254fc6c3174e1db45c34a898d7e213666f876d18c121163b386c30d8212b440386bf0bde120c5b98bdf17da2abc5f78be9014e187c5b5842917b210142578e7f108a1d8c9a5484b821a3a1a423c28b137d201e3b386c10bde1b0c24184ad100e2b24360875b108e212c4268a9f19a228463b68c56913b165c9af484d8d821afc3ad8ccd014e21342018b6b1965212e3618b90908f1b0435f86c317c2)))) (q (q (q (ReplayFast.packedGroup 6 0x6c015806f086211fa25bc2f50645123e247876f0eda2a1a247ca390ed628ea0a6c6410b1e4d848db814c884712dc3b0414d829a0ab6156876d0ed62e4a156cbbf0ede2e520a6c4230c820ab4423858f07a217943b0848f0a5a1ccc19f8341029a157c20a84c72132186c5bd86048a5b163c2f28c08891f16f42f2852d11fe123c62a8d6f0abd16f69548c9c855b108c42384230c8232346338bbd07a21794288886524221cb43a281f10bda2e8c5da81930372181407884fb07d213541e184010516453c11092db1106223486388990ff2203434b82ad150a39fc57b85bc950b0c4436886cf1915108e3208423150a2ef4320858f235d2ef66338bbd19921644538876d145d3326525876b14992ef62cb859319561dac6564a858c82163c2889241066617941e881f1177a30141b081a3150a03c4302861a950b0fa492b87cc8f031d0c29484850be21e045424cc78b12482c2c1448f8e6605340d1848e993b179420c851121ca159c29785e50c36070c84a84d4921b01944864c558346175261bc2ab1e512ef61e88b8f83e22bfe0db8c0491ff0f440d188ff16f63012320cbbd15fe19043968339171d19065de93610c8111ee45e847a8c8319042f28bbd18132e8c0db93b8977b16c43204ba9a54a17525d2c0dd01b60fa2247c7332616123c2ea4ba387a24afa57fc64115fe0f448db8333029e16c48af872b21b6392a5a8c51b09012bfe32084230d970ccc1e88f8288470ccc1e8814f06c242b40d1819d174a434c2f287610d9616c48af856716a214bc2118605175203c41028afe96a3159c263861a950b17c45424af78a4e14946774aed82ca3c5254fc2f907d12a1629490b88c83190419c83330e5a29961db875494c3087c57b4a118e5a1d4a44ac76d1739221e09d935e90e3330c3b68c4890cb16d45c74641a4821902423c3b7265d19065308c550326068c4238865224648f432088950a4e17c42de887110b608042048a108c832d445de8c090402088442e8861111220343208723069604ec5424865908e31540d1819d03260f442f287610d962e94864817508523e24891886515da080442b90c7110e33e444ac76d18e1221e29485bd0be22a1461b8cc102ca3c9c5b3486594ca33a2423cc5503460f442f287610d96219454f888724be211c8b58cc8910f187c62a819307a214a45d185f1110e211c2de887110b60804203876d1876225444dc74911f122566078895178d221e64e874911f217c429485bd10e21db44438b871792226c1109318993b14a43b691d717912e8e294861f18aa064c1e88cc7108e316c5d18be31c8e309c3a48b4b11f232842038eaa953f2a7c8318cf0953f3c8c6658bb319b62ff4204852504422a7a432cc55034606740c983d10bca1d843658f89193a3c8c8648865228a211c8b5c76d189d45163b68c5c90cb0f442f8852910ca211c95350c996d6146c30281f301e213fc91a48658be21db429488651821418e3b68c6a9e473c8c3b691449e471db462f4c9d87a22e9462a819d02ea3e240d18c9d1e46335c4238cc89e4731540c983d10bca1d843658529198e211c52d8ba3184e3c8c280851b1942101c8268b4a9e4714a40c9916b02ca17b45b58429194206dc203836115e23c8c8a384671aa1331e5d38cc72662418c438888725b610042028ca70b6a146c23c4c9d999633c45d98cdb081214942a3885d111247e410e8b5c98ab0f442f290ad078a2b1462a8c9d076a0d6a5bdc3d1033a2dea685c83b10a133566808c2b8e8a23e25dac3d103464bb41e283e507ce2ed2532ccd5185629942f8852922d529861e885e51eda323453083d10bca3db499e85271a161d143a49281268643243b68c4925163222864ccc32516343a685d33d0a4e16dc1e885e51eda342c0c988f926864d2c3b68c73189217c420390c90b794d2e661840715e21a145b453438ede1dac9a18c4aa503149c2db85e507a2144490885ed03c630143028193037213ec2de84d5250221c29a1c4070d022bc299ec3d10bca3db46335331843a2d4a996c0df0c0929861e885e51eda4cc453083e507ce2ed4996533187a217949768f6d265b4c3c993c76d26231dbc682530f98fe4bce3b58c7c976b0f445da81a3158a07cc01480f3091a17fc48b52ed87a2068c95fc1f11809475e6268c6518223174831861f23ad42fe20390bea54f16f4438885b0402101c610916b147942fe342933a9e4f1a147934e478e8642fc723528b880e19dc5784cd998be1dbc66c48658e8621940b28a2ca2c7019449f45178a221202285c5170a1603ca86ac20521a93fa68b183448c5b18b47f4527783460f1293ac063085a49b601b8238a4c3169493e52359dae1c6a913c3e9060e0c0c33851f5a29614128f3c81d0f1d1c9e1708726a3af225443851b78d824dfa8b5c74322d545ce986854ca2d705944324b9984422e621d1c32d07462ffa8b1d32325b5219643285bca28b31446358e490812149454fca9f23f13e0e1da8f82a227035443585f6913b04ec44e4ba587a200cc5d24c5587a2315285fc32d22e526fe10f89be9cff2ec46178e7f14ed225619687431129413634280791c9e4cea5cccb99170140d62f58f6c9f1f101c6634f8b84420c341564f898e923e1e1da87549f07053c1ae4b9782fa3c2a4f1cb97075a0e7c1d589e29edb1b043b046978c3e) (ReplayFast.packedGroup 6 0x3eca1184a5248d522e0eb90c8a77b03fc9de5489840a50f2a43c1730066096aa23cfd10e295076026941c87371d341cd429f853a0a7c11c4ea98e823aa2804d44727321c5a78bcfbd1e2e0db4804548587ae48921fec3fd0b92127a8e8c02123a1520e02c80bea86b0cd41ad53b78d8e08bc9ee53758d8e19327e8c4ff26e93eb629990b89f4f3e9c9db8d889f4f3e9c13382611efd3e9e7b382731f59396e7e58fd11f4e50d472d5481886216bc216547f84063bba081c051020551f615c8320a8f701842af50c3a1621494861547389fe51ca95fc62b257d51e63628652a8ef17a42b2521d8a2a4872803c6e71fe13fae803865b1f5d261e278898684ff03dc03f426584fe51dc1328feb04ba3ef2a3bd47704ea098c7d254779ee609a47af427fa8ee09fc13c826d1eb951de132825f04e23eb25bdcb0516f509967bf8f6704ca3e02a3ac5e70acd40fe202863a9fa7044c30d4fc98b621d4a45dc8bb1f92195c7e948bb8cb6196481f42259c26382470a84f103f20fc422288ba808f011c15582251d1551860209460a8e70c1c37d48ad86b222b2a38c25904aa0dfc86f546f806210b2054c03d015151b608e8168a8d704740cb546989f6172c9c454679dc2113c76d546589f64e22a31c5b70351054e216803502a55186139807aa8bf15bc2cd545d807a01f25c2c4f51709515e00f9456a8b707b40bc5459812a024c7195457806a10b2a2ac2e106313f067e08fb306da401a7e0c36b06d23f02412c8250f2d48b6087922ca8a70f5c35e8864a8a3082c17e8252a46b049c91a544f80a60562a26c011002e08fa83bc2fb22de41daa25c3f717e5506635c94188dcb13cc372508189264202a24c11f02ed511e1828258a88b07ac0bc53b582764ed2990c13d26414a5e270850695df2bbc1ad875d252d510e1e68360a883178428d892c8a9f04e42a743ff8e5e17442ea83ff17e54d4e9a9854ea87f13ec24b487b8bee065c3df887a89bb179c26e466b8c5619aa94bd2970ea950f603190e4a8771db461d529d85c64a72a1cc6c10d920c82a1bc101233550d634982e709da1294a1a82a70012001c24482910fe22102a1ac4a5054e1a4c1738101015a1e3c3f58292837f06fc0d4479d80ce1e72a19c6a9252a04d2a18d0df04ad50be04e809905a623929a1c197268601f2a16c4a3156550ae0ec856d219150a62779392a84f138c2b79392a33f043c03781ef233d509604e82fd01e5508e27483f5086d483e22f84a7241d508609388d28f4f00fc3d351c983b24722a0ec3f1088a1514205541b821213d425c80b90046125aa0cc6250d5d505e42c8832a82b03f403f540f90461032a06c62b24b9500e0d193fd87a20f129f9c6a909314fb62928574a7cb4acc33152c5a58a01fa9f0c7350aa60d8292cc3cf24b14f4692e829d112d497635e925ca5fb0c0497e9396a423178c9084fe589c63f9295fc6b7257d328e1ea8ca284631b241184dbf879e36fa745c0f91d1505762ec815c84531b1c11452a3879a45aa2edc5db25454f3608f88a89bbb0ff46ee424580d6091288bc069222d135e03493e089ab135c3ad84d49f2b0b943d088011f2922ee32e88bb030d4ef622d804300f94e9e03090af02a94e860298088a70b0f4c3b0537d80c210aa9bac2fb25c545768ae8714a6d339349f6536582e216229a7c171072d47ce395872d026100961e8809b013a038407191f30049040e08180baa697311436b8c46a447038c91153438f7e1e12333c6670e6933be3a6866e884f109c677533d80c20562998c039033e2eb27eccf9b1bf209847ec4f1184663c42996c1b71df54bb637592490e3105762fe815ca5bf105c2978564a57f1b9c35752a9813602741e452a7a71a1c6a872c09f21c94a0664e9280a54b035c071831ea5170364074831ea50314cc9b2524985ea0bec357523d80ae021a91ac1e502e9475e1868288a36f4e349014daf809236ba8b5c33306b945160199248a247018c32550e587ee00e2864c11902d142e61fe8496a15b0e5c1c981eb02e914d65d48eab0a69428639785d4a133036c9964f1187aa3c42831c30304a93e0e18386fe9e4f0cc448b4ba986624d9248bd0a1072106862ef853b03422ea42ef89170ba212640d090989e470f444324f11a0d636ac7884f158e9a327439a4f11828e0d72744c03f00f92dee5bd8d7b1d123d7a76cc12b0e693aae3a78ed89cff1934398835a9cf7193439886270c520d84725c147007136ae19a8337007133be1ea841719dd327619d8daa96f732745bd4dab867a00e26b7c30504a933e60358f1099df053c9a68361066a00e266bcc1b0dae30625e9ce7b17a53276139825d1b2132360a7836298ab1d64604c749076d2ef66e18feb04ce3ef25dad34f0e9e1ccc1c94ba3875a2c3a5bdcfa51d1236aa582d2df050609fc1368d8e95ef278c5828b07074e2782542c123024a1cd24b6c6bd0ec123fe47f8fa504de36aa1d7c3ab075e28ea48bc5df0b9d1fb60fe87ec91ff09a41408d90878f0f5c31286bd053a1abc47f81a30bbe25b41e3830703de47ca47fcb790c4a1af414e86af0d6613f49d0849691330f5c432c5e50ec11a5e43286970b2e1644538486599ae29a42ca8ca6908f219442385970b2228ba432cc5d187a165451648479452164c61f4697995a164c52645bda4e2245c29c84988a5b)) (q (ReplayFast.packedGroup 6 0x27404d88bb06f22bd2479c099003a027401786c704760b4a37cc8f30df123ee07080d703e923ce68e83b691d30f542f28b9e9177038c06b801d005e0c7c11a80a48df30384071809d01360fa43aa872d07950296137828104f63d72051c0a3014a22c437c86bf0e921c74420c6190ea51be6420802f01c6095445880a50146528c07286f90e92481c47c875311d2186445d48e991fa26f43438970917722ec4728da091770274474809f1176026432c86571cb523a647486590cae3e82474cfe30cb63e8a472c65b1bcd210605180a5214e2104458c0e301c23a52420c0e101ae026404e88410d7e2f8445882d911af0f5c0fa48b1803a00bc68e82349083528c07280e30df5029605292a501461a7c4208a64814b029407180e107d11b4647986d11a320a9468f46d1854e0aa46bc40a58146481c36888b1014a255a368c0a3240e528c07280e311621bfc05286d10d7e1c5a052c0e30146528c07286ff005e096c052899a8da3038c07286ff137a270449e89b90da20f6c6e748b1a9460394071935511621afc37d40a58cb60292458c6230e8a19bc48793dc8b1b1cb496e423d9c0e18e470941998bb21752051d2070332028c46b80e3003a0274017809b1a3a0ce4851823d0b1a196c4588913124a09546ba48b191ae196c00e802f047a028c33c80e3005e095447488e5044235d22c6c01d005e347404e809b0672428c11e80e301ae26bc49489150442095447e831f09b74ec46ba41998146235c052865b13821db44ab40a581c60394070809d0136029437f84db0e621632052c0e3005e096c04f8d9709d2026468d809b1ac202746c6806d01c206646d0865713721ac435e86bb122a26041f488b1014e02947f38d929163026c6b080e1005a04740b98d4690831cb407180e1013a026c2c6c3e90795136e07280e3013e027499441999b1a1a4c6d040a381c6038405181990e9a0fa20ccc841136a06640af80a30caa235c07180e101ae007404e802f0136136c39787310b1a0fa47c391bd0eaa08ec47d90a3063e2404458857113461db44a648b1813e023c04d8ded1ae2361c6ce8db509d207444c444db8cde136c05148418146027c04d85d90baa1cac397866f09b723ec3aa41998146195446b809f013200c400e809b0332210468a8d55136a16dc98585d90baa1cac39786691162354421784312956136ca3948b187ea13a422384a7231610e2420c0a3108226d404d815c90830394070809f005a026c0bd8605071217648508cee8333028c0cc80e1005a05cc3a6837b0ea9066632a88d7013e0264018801d0136351468a8d5b1aaa16e427781d507ea0664243883d107e44b43e1843f08724e1c2b58441088e34bc6ac8d510ab610ba0ccc745013e355404c8d150062007425084a71aa210b486d84308147195446b806d013e02640478031003a027404d8d25242625946908eed1162351468a8d491ab635542dc82eb09de0fd46948d57014622d424584871abe1a4425084a729523544238842c81470bac2dc8841107e210c3f887c30f46390c0cc80a300262482694c06d01f644ba690c9b5013e027404d85d90baa1ccc1e549b581ca0384920860491631d1469293352426259432a8099005a027404d88b11a5635c46d482eb136a20a488c87bf25824b3c6c381ab035a424c6a049b5813e37b41fa84e90062007421c8441088e34846ec48b18e8a195404f8031003a027427785711162369c17589b5087e10f41f884411ba634867e4842e936b026c04f8d6b013a369c04c8d27105244643df92c1259e36040d588ad1a7522c632a8099013622c441487bf136a348468b811d1c8526d604e809b1ac604744da4d218caa22c489684ef03ae01b407280e3011e026c1758d29105603e407d8d651ada4ccc8ee867092cb195404f809b1b92359c4b28d4f1a5237324b2c09f1b9202646908745006200746158fc90ea610bc3068e791b8a135425389649a53047449c4d258136027457a48f1920e1db44784d1d813a026c1e6928c936b027404d8d631a9236a449cc8b12322390a480c0991202347c08086191a51240607c80fb0c3236c2479cd1d1aee0aac6d148d791e6235a47dc0e301c20de41f448f38e8a1d5404c80e301c2007404e802f11e60ed411d8d7f11f63a5416948fb8132349404e8da505524a9447282751b5923ce3a2865501c600bc129866f0e62038c01782531b2a026c04e801d11e635fc851823891e702746d2826311e6449c3eb48f3813a369404c94091a49235e46b890111f619e433b94ab11e523ee6a980e3003a00bc47d82551b2a098c1218d7f12720ed411d4901936a19e433a8900936b26d433e88faa95700c400e851b26361204a40847c9aa71d5407280e3005e4d043a486ff04b6266e6f386591b29235e46b89af11fa1a14341897116a226f246bc8fd135e038c070802d003a00bc342825512e236548d8826d04c605d44cd88d71b7635fc6a981650ea208ec7c3893ca953039407191bd0dfd10963628424a94f1b1432554a5879e0adc17c83c903ce03ca246c48d0bfe173aa51c09d013e477aa50c29d079e36fc16d81070171471627e91c4a93f042c3cf549d8356491a8e9c06323a610baa4dc723068952664138866a92f464ca1154958972042427a8520a927464c0405491904e207aa47d079284552362648f50a48f) (ReplayFast.packedGroup 6 0x42c0f0801d01e6137c02b8e1300aa381c40b8e0f047a09e45f48e15009e0fc42238e1908722cec91f882d08ee387484e8e1b03b2061240bc30306f24e7c84441858ade06140b646e38caa205c70c82fd1c160bdc70683051c4201a416f92fb10fe396c3718ead8e0a387a72dc769124f184470e481785fa382c04a82f71c1a0c14710806905be03c4076810109ce1c1c3d1879b102e1efc36f86e30d261da470b8e1d0c0a16dc2e58e05258e066a009c1d700d20db4493882b226a1f6c009824c924f003400789269c8b0b7c17b82f91c1238440fe836d0f6709343d9937a9c53380c1c48e109c4b04a476c4ded89c638526f3c1731c050a3e17082a5051d373e0ec81d51c0648dc7024dcd904e1eb46e6836507120de47018e0f030205b26e6d05b1c2a19546e4c43d1b8b115470f4db59c1e44447034dad8cb2387a6d4c06f021a03ca6d3c44f08a638643068e1a8507115414184392326020a6d2c09505d620aa6d1c2e305d238348c68e0a9b3b0a0c70f4d97a2724b0a01dc07328c201ec703803b0406010c01c91391c2535960c58d649b1f0de47074d65a2b6386a6aac1ed02e934862218e1300ae359257ec4391567196c70f47dd82163cbc6898d8104e601046bc46899c16381c70682d3054a09d457e427184e21f747048185156601cc4168831213a1e349bd816b02da381400280c303ae076404d807b1c22387468983030216467c8478e1f0d123862559c7dd1c1206145598d1301fa114ca3087830f5a05ac0b6801501a210da559c47900e6386455984f109d213bc7108e171c3a0c1404f923e95674e4c6aa47dd830a0b8c1b58ab303f24864710901f0fba1f84885909d10621e0c9bd816b02da381400a80050186075c0ec809b086e01ec7088e1d1b02344c183919f1c312ace17384f11ad219741b5824b0fba1f8484e883127ea05aa554c1e11d292a2e0ef919c839f007c043404f87e2360427180a30d12363431c8e0d02021c2c545865b1c120c140278437039e13f470b8d2124d650b20e7c10b00de469c0798e0303c62aa2027c639009e0fc441487d3285a2acc70b84a1039d1a2e13d82751a26363470641cf90621e34417887d1b0235e468986891b1a13f4706870b039e1a2a6bcc0ff00fd073e32b8e210cb63824182807310621e3489680a309c601b4080923b1af2344c08580f3039e078441582e51c212a2e54584389b1b11e470d90851c2642ac703804f0d1201bc0518fd11c3a0bec1f8810b1b02138c03683271d2a07740ef81e11c0a380c049811d0ae210dc41487d30eea50b40fd8e172866382a344c4791c36421470983f11b023884440865725721c0c706882f215621f411e868888f3042c280858f1b1611e40454d8b80ae42226c3c1010e1614226c0c44f0896110c6898d7f9c3642147094d7b860213f435492330932126c01b85c7108a0a826bcc6550126381404b8e17012a382c440865b1c42382427e86a92466126c7e785c7108935de13e83eb28a935d632b8e13047a111c95c8a8b95161a2a6b8c29d026a0ff627d83fc847f01ac3d1823f1086005c2454d6d812a502a6b4c2691c3d359e32e84f1225a1f6c21c8017030d359622080869ac304041788267089e261a5c2c4b31709357e70f888191020a0413a8d131ab7451c70348818e0e040422684e31102214c28448818e0e195c22688810d1d3566417878b2572002403f4d55a0e2384a6a9c1cf248205e26a8c65d07e213c421f4d499a92375c227902e9a93110c2248df09a8b017c0aa4ad7879e2b5a5b9cb7305520a947144b739c4a0a9c77a4aa5954229a254ec74f0b0d271e4e38b73154a04ec54e4b73826e04e45b949c793ee271c09e89ee9a8314a42424d3ba5ae3b32699cd331dba129c70c4d338952128c70b4d2f80c610c2695c0f7260934a602c815a9a4b01840ad4d2189464a5a68fc0ff08ca14248b0807c9a37452c28346e185da1b82335c7450dce19aa68cd11b09ae345600a8436978b2f147c08fbd04c2370a5e2cbc504de098c6bd4bc59ebe09ec6c84bbd977a3d9c1418d74977b09dc13c8d9e95af428c0f383c2956b275c56b813b156923fe58288ff17792a869a88aa1156d2e7e91680a4936b098c1378d8a92032d943b68b2a89b73b0426d8d4304ce3ad226dc90104d234ca052cfa7136a029426d4af5821e4e824e0c545088a28fa4dec6970eda211a4dccb07095e2ca2494c611125126d67d3827504f6098c6c749af97ba1db45e247178eda2ca2375c6b724921bac38b492992521adc38e871527fe1ba4307875326824b8a4d1ca4d0eda28a24cdc44f0886376a4c0c71d12e304340454965a53610a24abc6070ec1171625d85c528c924f64f2876d13d924a607380d90d6e3c8c0fa4925829e0f542f48b9e922b026404e91f08d2b16bc8af45bba0ea1c72242c4850d2a16ea489c46708c23b32480c26f05023ab247ec0e301ae0c7c76b938491e71d1456f48f185520a9c74f48d78e5a1cc4334477da3da1ac237cc4551ad1028e05180e301c21be446b877d1f123a5445dc099013a23cc16c477d91e21be43a48f8701ae038c18f828304f60a04033809f0132023c00e809d005e026c11a88bb1ee63de479e8f771c8a3dac12a837d06f213a41fa845501ee195477a8f7508720744175877c91af23c437c87490eaa0ed407080d711ae))) (q (q (ReplayFast.packedGroup 6 0x386215cc1271c0a074c1ec80cd1c1204a40648027005a00cc1068e21057203d46b780f31c3213dc27a8e151c3a385c32e87690b720ba4453883f0dca22d434882791c150ba66b78e1909ee387427a8e170b7203142fc42b99c42049c70281d3019a38240358093019235d4415912d057215a470a8d511c7e384c220923d1b8a344a15cc1271c0a024c06481d3019a38240358d750f4221fc87b82b91c3a36b43b483d9019a38240948127019200cc10686e50d2209e4705921506ca05e215cc0cd1c1201ac0938e05012603240e98d75105644b43d090f71c2a197415c8e0f06ce3cd412692191ad209ac00b8e071c1a344c21c844120f90ae6a2d80cd1c12197403581271c0a024c06481d30f4243dc1ec812b0252007c01983650702485412687351c1607e49cb8e070c4a0a7a13cd39505410336095812905d20e3c39a86d90c560332064c2df0066032412986ab1c42385415c80c901a6045c016820d06ca0cf44ab86550cca1bc41778e1f1d5604ac29d8e030c0a38748e48f6f0f6e385c41886a91096382c22682791c31255e06482df0db300cc12a46ab8572032416f80330d9a0bb41738e0b1c1a1aac12a8ff10d6e51f2355c0c905be00cc12982b905da382c35582f31c221b3406482df00660e2c33482548ccf3cbc07942e98066094a15cc0c905be00cc1298e15006a00b4013801f01920ba471082ed1c162e841798e11077e0e24098853b07720b9c7068fcf056a0d8416f82b91c2e127c6b8916e857300d40168027003e03241748e2105da382c5d082f31c220efc1c481310a6e14ec019905d1c060d9470282e71c1a3f3c15c83b9019e0b7c08b820d0906199c70e91a12116386436c8afd0ade255c70d4afd9a4205ba36cc441088642bc70946678b7215c47b786d919d90ba606482df022e00cc17484f909fe13f470c8e151c3a385c333825b06ca360457e8e030ae24724690d09f28452bf601980c905be199c12d812702560e3c1c48e1125fa3dd2066c33d024e0e24066466785d2385427e8e1707ea13fc70e84f91c3203240698117006a007c013802d0caa387c226843910521efc5d08e4305de04bc70242e9805a0b7c01380c9006a007c0198ba105d20954177c6650ccd0ba601a82df022e0834095853b025e14dc701849f1c0a385c37f86551c2a24e43028e1c819b4e547e783ca819338241778e1105c6383401680c9004e2612064ce0905e2388427e8e171c2a0fd427f8e1d004e368c70c82e91c160b8c70682ef1c22034c06680c9022e00d400f802d17420efc1dc8e050b72390c3e087c7225a210c2458691208e381c0fc87770082344c6908afc9b470bc4710820d09f2368a13cc27905d238227c0c20d02e93de60ba8e029eef1a4c70547b385e215c432e87b29eeb0bac7054f7389ce0bcc4154f6b84ce50527aecd871c3d3cfe27085049e7b08341f44ef585f644ea776c7e1221620c43c184390012020226bc4d7086d3b76087808a9cb743dc90a4d8d88ce387a6bfc8550a0935be07f8eb4841b38541068d6e916709bc70f4225888647aa106cd7f1c32138c1068e09044a07740f181e11a26381470e8e1101fe15c44594d7f9d6a387c1068e0904de077c0ee81e11c063814708836d1afe363479f909d000e1e2472d4d7f8c3235fa76cc75b0e393b0607e8eb5809e344a18cc2e70631396e04084551c2936360ef81dd1c064434702420d83be380c076820d04a60d9470a804f1a2607740f181e1258e387470891c90f5e1edc88c88311b1a07dc101820b1c0e382c49082a3054a43147064d8d84aa195470a8e1f09de1154425420d83c20774106820b079521ae703827b1c3d17ee2b594290bf621ac4164d7f83be4b526bac4f11c2935be0ef8e02909715c421e48178cae3852384c0111c1610fc32a93008d1b514404a8e0a86331c1418c468b86ca094a344c65708aa524c21e45ada10e344a23cc1111c190a0e1c483791c06383c0c0828284f30b841768e0d1c42045427c917c84e30f4c86c42518e06142211ec4e30082119c6bc878d10aa03fc3848508830b13841f98488809f09e470a82251c3e028c037804f1c3611e470c90711c260fc40c29147211208f4010801f2352380c2b7827104a209546b782f71c4235d4706425184a22fa491f858b16a909c684480211c3e09e40278e1b08f238648389147047a0894a28884b04ae2fa434441859c3e385413c804f1c36114411288171c22383c0c291071c0615bc1b48b130b5a2c5a0c2ce1f04f2013c70d8e0f1c2a11e470c90711c26089440b8e11014601bc1b291471c0e0614701838f0ead06160eb856f030a09c43db8e0d10620bdca14923f1c3909e613c8e031c2a089440b8e111c3e028c085806f228e42243468e07047a008413a868b1c1a386417b884b245648b491f82551c42386c2c58e1d214e15bc3b48cf484f3089470f9107228e0df470382791c1d1c4617b8e948d1b421470d907108f23862112ce091c3e042c3888e210d1a383485590871c0e015c131804f044a386a388ce090e223834346ce151c3e09a40278e1b08f2386483884510cb60b8c8a38e07047a07e4346404f9c3e48b48a38e191c0e013c70a47119c3e0bec08583270e2238646c68e14902f205c844404f809e11e46bf4d758e0a35d240bce1f0606008412983891c060d9412a865500de) (ReplayFast.packedGroup 6 0x1ac70182f505f2382c70881fd1c8a0db43d9856f049a387470d8d6f0c1a38620ffce1501aa382432e806b1c06045c013802d041a07fc07a8d6f01e6386427b84f51c3a24e470b41ff80d6380c06a8e09049a0db470881ff1e79093670a84f100d6380c0e880c9012601a43d188310f4243dc06a8e090cba045c88b88b9049a35a400b81f91c1a10e4703844100f241f468941ff9c2a13c406a8e090cba01ac0c991f31c06074404980690192045c013802d041a0d9419e839702620e7429182950f421e8c88b9135117243dc41885710ae635a41268e1d1c1a005c0fc81ff234210e43f18e1900f2113414442959c2a01ac7018117004e00b410680f51ade03cc70c84f709ea38747b78e1681ab00cc06a82951d8234b47064295832603543728033052a199a372ce1500d6009c0168033041a137c27884ef1c423874182825b01e60cf4098853b0a6e4262355c60f1c35199e70a806b1c06024c0e88117019244d42b786659c3615c42fcc60f1c3903560c98e1500d6009c016820d0bf20c1406a838f89be138c33340d580d6064c2fc830505d2199470181d10126385403480c9022e00d400f8027005a00cc10680d5213a0e3c8e4937b1c3a15a427f86050a763c5412945f9a3e6235c334872f0261175e17c82ff1c1a382c76082671ad916b60358e03004e00b410691ef022a38448be836d1c1112ee1df8e0a830f061c709448b84ce3dac003824687c30bdc1c7c0330d150e0689a829586ca095a0cccd13030f48ec70f40cd8f8a20543f887c10fb607f41b68921048e0c341f0406b9c2a03340c38e21060a382403583011c1607f4064801f01ba0bec7068199156609220ccc2670b5901ae06681871c420c14704806b024e38141808e0b03fa0bec7068ec1033203c404980c9022e00d43ec87db22321efc4158295033613a4348838e830f03340c38e0d024e0be417a8380871f16dc24f8e16830f061c1c78e088773249c70c438f824e033418182fd070304a41e5423f8502387a0c3cd691d8208fc70e84f3030d09e6760865d1312356a0c3c19900d6049c7028093019220ac89687a121ee083470a865d030e22e400b8365087e15a40bc423f9aea3b0475a819900d6049c7028093019220ac1068e150cba359c45c845306ca470c70d4199819a03c406e81271c0a0324013802d018607540e98e1d1c22423c0278985060638846898e0d1c12099c70a8da7130d033670a81991c420e040168027041a08fc07980cd1c12032407a804f1e5e092e6c089871a2506661c0820d033238440668e09025604a4064824b0d2209e439a86a707d2382c1b281fd21e61f6488c829484f308340cc82791c21092e1c0802d004e083411f80f301ea066470880cd1c1204ac09380c9006a3e0c37d86550e02385470f838f1c2e1b9424c84a10a32228c70c836509c61134283916d04950e3e1c0802d004e083411f80f301ea033470480c909d2013c7978d810ee6344a1c0c02d047e033470482b98916387a13cc38d07d108fe0668e09024e04a406f82b9047e09e46b48e0d21460c7a13cce15070238640668e09057208fc70584df00d6049c70280930192045c13c8e2109fe13f470e8e1703aa03543e18e4284f307f426f81271c0a032400f81870cba1f846b6883103aa09e470e83f509f6385a1c0c2b9047e382c26f80df033238440668e09024e3814064802d237613dc70a8e211c3a19740ea8d6c8573037c0cc8e11019a3824093812b1ade0ba470c84f709ea175c15c8e051ade386427a8e1709ee38742dc8e210ce2382470a865d16b50ae64598d1321ea383c1368e1e847f137c0cc8e11019a38240938e05019208fc0ea8e1d09fe13dc0278e211c2a3864689865d1b021dcc1358e0f06f6354a11fc4df033238440668e0900d6049c70280930192007c06a87a110561f0c43f912d047e388415c84f51c2a386432e827907e2384c1c086911e92387a1c0c117006a00cc15083b9033616dc24e86c909761d8213cc4df01be10e445582788573049c70280930192137c0668e0900d603543e1823f1c4220ac89680df022e007c70b8e431c3a13dc70a8e190cba0fd48b4843904f3344c2208088847f045c11f4199824e381408b82b907021f0c0cc823f89fe13f43f68e1c83330e043e182b905d2049c70281d307b203347048093025604a4064802d006608341c786551c2a387c24585f91c1609e40cc86910d52387470b84ef0b7208fa2fcc1d30192045c01a81fd1ada1f5c0cd84e90fb216dc70b9119093e1a4414a448b841a09a41378e0d1b52344a0ccc2790d4e1aa439a8199107d0e3e0168027041a03cc1c087c305720ba40938e0503a603347048117006a0e3c378848b1c2e1aac84a85b70335122e15c86f11c2a0ba40938e05012603240e980cd1c1201ac094812b005a009c10680f3071e1e8c42183f50dfe01ac1068691091616dc41f87350d4e17e241fc5810c091bc615c82e9024e38140668e09006a04ac0168027041a03cc1c783810f86045c70e86f10fdb390c70b46f19c0a1aac372c49f093217742e846ab80d61a4435485f98fda382a1c7ce1509c6386428f86fc87030ae417481271c0a074c0668e0900d6024c06480d51bda0ae40938e0503a6024c06480cd1c1201ac17480d5005a009c10684df0ccd0ba6013802d041a03d46b780f309f2)) (q (ReplayFast.packedGroup 6 0x13c6898013041a05bc0ff91a91c1e521c0ba818b0e9e386c2bd90df04a908f60278d130082491470b84f503fb08f470c40cd86323884051804f1a26083417880cd01e607f470a84f1071d0336178804f1a2603c426f80cd1c2a0e3e22a8772819b013c6898013041a05bc066882f21ee478c0b94381809e344c137827b1c124bfc7034319841a0bec74a431580ae421a17fc2a506290bae27e82fb1b510ba60098f80852b138c22184cc8507388427f8e1d03ee01b46b784df0406082c7038e0b054a1c9c6e7827983b2076c714416d841a46020b5c2790b1e004c1068e0d05060a04707816b25aa0df40b9416b802605ac8d48e0282d71e0c3f582951c221eb40eb816b06ca05b42b78e1482d703d406e816b1bda3cba14ac0dd25f2381c1bc825b20b607dc1478e0a8507383414082790f12204c2c780dd073a062c12c836507660fac708838b0ead09e606e824d25f2381a126c04101ea01fc139847882f7004c10685690ade380c1c4817a8497189432841ff83fe028c7608e0d1ade3864106807503fa385422a80f500e23bd471086572342004c0ba81730e9e160c28e872f0cd2291a0ffcd6f0c3238620b7c16f1c06028c6b78e19041a01d40fe8e1508aa184430c8e1d0b1615c4468851d148105be6b7816f1c3107f66898ec11c1a35bc70c80c50026083417d82f705ea38847048e0b0cb209bc3eb87e11062385422a8e3f1dda15a40ba816f8c324b52066c20d01ea35bc70c80a31d82383477a8e2101e6385427a80cd07ea385a0b5c06720b61bdc7058e07012a0bac02090f0825f0bdc12983891c060de470781811c2a095432a83f10892010c0978e211aea10e4418878d1b3a0202097c65500e6083470f812f014601ac70c412f9ade138c14140cd88aa4ae2064c20d00e65094705878b10021e0c41c8067014603cc8be8305060638347108e111d820a0438284ed24960c641ee86e080d7045477a40139c2a004c013c4ef09c60ee2009c027005a08340978e1d002601ac71084ff01e63cbc70a816b1c123604016802700d638840978e1d1fa23834064804f1a262acc94e40c980d638840b58e09025e3874013802d009e3f4468982671c1901ae0b78013025e387401380cd1c0a01ac70691ab1c3209340b58e090192385432e802d009e4b8c0888d811a2613ec55e83271c7e098470b8701105e381c43f82b51eee1b7a0b7c013025e387401380cd1c0a01ac70691ab1c3238540b58e0903fa0324027824a80d738540b58e09025e38740098027005a013c91f8d131ac23862009c24d02d6382470a806b1c0603240ff816f04f2388432e80131c220be417f8e0d1c1635a46af87d71c321f8441892f51aa2385c8378e1282df03c4126816b1c1204bc70e8e1500d6380c08b80c31ade3b0470c8e0d0b5a0bec17a816f1c42382c3da865d1cb509e6126816b1c1201ac70180c9022e0c1c1808e111c16075c1b6919483ff09340b58e09025e38740668e0500d6380c06481170b96385c04b81ff04f238841838e1103ae45c213cc1ff019a38140978e1d0b96385c2db824d02d6382470a806b1c06032432e801325ee384434982ff1c1507fe078824d025e38740358e03022e030c6b78ec11c3238342d682fb05ea05bc7108e0b0f5e20ec13c416b825e387470a806b1c0607fc0278d13052a19540358e0300d205ac17b8e0d1d82032417e8e0b012a0c0c70881d7105644b46e48e14852b04bc70e816b05fa382c1828e21012a032417b8e0d1d8201ac7018069060638440eb87a3108609e40788117006608348c7838084f303347028e150b6e172c45a8e1683ff15bc355416b849a07fc70a806b1c06045c019804f1a26113c36c8655087a20b484e825306ca4db40b58e110302363a126ce1500d6380c2b78e1b025e17e20ffc12f1c3a009c016923f1c3107f6013802d041a03d46b780f309ee3862097c03303fa382409783030d1607f4704812f060601ac70181d91c2a15c40668e050192045c0ff9135012a12ea0ffc033049904be0fe8e09006638440ff812f1d82383417b824d852a066e32a8254825f38440978e15022e01ac70181ff23921edc418911d03fa38240ec8571019a38140968069019200cc89a8da50022382c21f82fd0caa066c12d8e21250a1da44d0412f9c2a045c0358e0303fe47243db8831223a07f470481d90ae201a4064812f226a3694384412f819a38140978ec11c1a0bdca388655052907fe0fe8e0907c23834760836500d6380c0ec85ed019a3814097803304ae094c3a586e283fb07f470680cd1c0a0834088819f03e9066e0668e05006a025404b8e0b0336385a0feceb51d8201ac70181d91c2a15c4064826701ab2acc06a419b89fa1aa40d3849e81ab4934a26843e819b03340fe8e21004e00b410682fb05d245dc0fe8e2100d6380c0e880931c2a01a406484df09fa13fc27c87a31c2e387470c883107ea15c46c08436819b01ac70180d51c12066c1b68e1106ca38340668f3c833738340668ec10cce3854013802d041a0e3a066cec103fa388406a8e0900d6064c8f98e0303a238540648117041a03c418383011c22382c1b680cd0cce066c27784e30b6e387470c86050a6e44da0fec0d51c1201ac70181d101263854064865d09e207fc0fe8e0d1d8209e41268d1306da175c70841fd83fe385406a8e090cba) (q (ReplayFast.packedGroup 6 0x344c0038e0703f2032407a800f008601dc3c1910b048e03343f581351c1a0a3c70582490076380c0b383bf048a074470240cd800e381c0fc804300ee1e0c8858247001e032407a804f1a26019c06681670f3101de0038e07009e344c0208043019203d403f8d8d1e5d001e02180c901b2013c6898013030e3cbc03b8783047a384c00387e10fb620c406a8095012e382ca448e1681ab013c68980c91e5e03d4033882b02c6385422791cb02d9001e02180c90076380c0c38f2f00ee1e0c0038247019a059406a8e14800f013c6898007033101de007804f1a2600ec70181870086032407a80672216059c3cc80cd03a243cc03b4187826a3834021800f0076380c064804f1a26059c0c381d103b2381470e8f2f04161e0c8858e151ac23884451836521e612ea105c0c91e5e03d40278d130106360470a4187826a3834021803b1c06032407a804f1a26019c3cc882b21e233e43c187db000e020c12484351c29059e04a809300ef382c1df8e048087032406f80dd01ae0ae2007c0c908f2010c0278d13001e09cc13381871c0e080c704400f819203d40278d1300ce00ec7018e1103ae003c41587db0f321e0c0b38e0906da45d4245820d00ee06620b3c043009e344c0b380411c0e05ae10180c901ba094a0b3c0430076380c70881d7009e344c03380c901ea003c3cc878301ba3cbc487823f1c0d003e0218e110076380c06480dd01b2004c04a8097001e382c70b81671c0e0814a1e8e13030e05ac3c1910b0416243c704420b86da091a0c3c0c901ba013c689826704a638220b5c0c9009e344c11e8f2e82cf010c01d8e031c22013c689827302ce38241b688ec82cf1a34021ce110192010c704816b030e384c7978013012a382c10580971c2e032406c943d1c0e003400183650076380c0eb80f5009e344c09a8e0d02ce4b5411f87830f5a38548e485f8847f013c68982730333032407a8d8d00fd059e0b390ff28c1061e064847901923cbc0278d1308b6061c3c688551eb9061e027819882d700ec70181d7019203d40278d1300ce1e643c1820d026a05ac0c38e0c841b3cbc064416b8076380c0eb804f1a26032407a836501b2035c00981351c1a1ec4707837506fe0584703804104e636343ce41618406365a09ac1110191010e1b2803b1c0638440eb80c901ea013c6898f2f022238341338e15089e04d4001800f21fa3daa01dc0c902223854706803b1c120b8c0278d1304ce0ba42b480430f06209c88581611566092400b843a82c3010c3c1803b1c120ba42b4804f1a26114c70d8ab30afa08fc70e4043802608340b9804f1a26383401d8e0904ce0ba42b480c901ea036406b801306ca1d3c0b58e1d0afe15f470d8453049a01fc0418e070086058484b8d971c2505ae171804f1a26099c06484ef1e5e36040b6848b001248843f040d5819203d406a403b9c1a0ba42b480c901ea035c0278d1300ce004c10681730e9e0e241be83871c22383c172827d1c2a05ac3c1803b1aca387427782791e5e36048e6800302d905ae70a804f1a263834106801302e60e2470882e505d215a406480f500ce209c70f845504b605ac70d915b1c3a13bc13c92e484b70834009817306fa0ba43a785690caa08fc3ab915b1c3908fe27788270192013c689843d089e3cba064c0c91c2908f6021845b1af105860278d13002608340c5817306ee383a064c0c901a208f2066c365002608340b08de68193013c68980cd1d82032470482e304ce2acc1c78e1e82c7004c106856902c63de211ec23d1c3203340648e0905c6013c68982671d8208fc32a8e1f071e13bc493423f847a386406680c91c12013c6898e1f0cb625543bc8926847b03340648e0905c6013c68982671d82113c2718ab30ee504d6033879910561e748e687830fb6001c0418165048d032611e83051c4203340648e191abe3852064c23d019a013c68980c9047e0c147108ead05be0bf470583031c221104760804f1a26004c09a825b0f061fec0418d771c1e18648d492d484b70254760804f1a26019c3cc81db124d04d61828e2109e6249a064c23d05fa382c1828e21019a3b040278d131c3e0a0438280c91c0e1ff40ff86910d261ffc70b8787170a48ec70940c9819a08f41828e211c3e1c140278d1305020c0c17e80730026080c064943d1c2611845a0825b0f9a184409a425b96824afc40b8b3c8193080c066804f1a260a0411e82fd1c160c1471082df01e2038c03980131c2e1a4c064923b1c26018c01c83fb1c2a1ad422a8b3e847b03340278d131c2a08fc0278d131b8a08f470c80731c3e0334760804f1a26083405180f309f2388432b87051ab221f4347423d80e60334760804f1a26019c1068e1f01460a04385846701e6137c11e8e151102388414184ff09fa096c70e8e1706ca09e404b82f11c060df41c48e0f1f2a3842178c57115fa508c00288310f1a05b211ece1f1c2a195426f804f1a26119c06688811c4213f470b9169225a214c6c341ff85c20bfa066ce0d019a387a0fec2f5064d05be17a93ac82db113c6bc40cd809e344c10680a3019a19541c0816d1c1201cc97f8e071c2a195c710806b03f905b6066865b1c29033606680e902d903360278d13041a033413787111c11033618c80cd0ce20bdc0b6c20d1d29033605180cd1c1205b417b92ff1c0e05bc11e8e1482df) (ReplayFast.packedGroup 6 0x349432848a7819e13f492e43cb8a3e1c620ccc1990795228e27e93f2912b024c892456d8ada1bea3fec61d043e1ff2440c36b1e3d21fe3a58b0f043a087c5c0487d80ae10c2435c8f100091c1682987051ff9212e5d08c049087016c555483f97b2095241cd09f0df520be04a82e11055209604a80911cc913668a0828889a7178c28a871d09b2041c2694817881225fc10544d389b2237426948158eba2f84162871c90271644859941708d5200627e93888fff19dc30e903e8ffb19e431f4633993a00e431993668ff70074a3742d384aa4c0417b82d28fdb2a845528adb026e2fba3f1c0350046056a3f0c1df0fad1f76240916289d7024c2dc84eb2225061e0c38a5f027a282a3edc52b255d1f66220807e8faf3f4c0fa47c785a64c04052434ba61a0d2a2bac5290be215d227cc11309f11f16226899a8f83139ca1b41a1806606820a6c6370299190631b86408e87099c3a147b589d24f523d9c4a3030908962718224857b0af486a42eb813e0baa246c5d909191ec6360921c8f4703dca2e427f807a09fa3d0c17f285500c62b59428804b00c4012428f83860a3a23bc47715e90a960db82a48f2b1ae4902478b81225162084c10929191de63a78ddc8ee70f5473d475787a24cc20d0c01f03411d2e1a18b988e870c247fa4025803a0092393c6b725d91c462e68e8c8e1f04147a844cb820a132a384c05f21ad1bee0e8946c81530a9c05446f78b964252378c3010d52495a372c1db0ed24c720b0c1611a92114c22584451ba905860b086e508be115c6ef46e5a04e11946e8416182c240a2371c5e10b62186a370c30304b107b62d381ed21c11b7e36194848db31cac86d46b58d0a1d0c21a861d0486198a355d03f080a393a347c66519711a3629585828b0b14ac2c2468b8c3a3aa227cc4f9009d19a686085788ccf10249f58665a612217231dc61d0cee197a0dac4090a4a04e40da416182c241022fccfd30a42186a2f3c91702e5175e10d821d180116b61e885df0346260a2bdc6b30d5a0c0437e4573a88e1c721dcc3b916e6389a2aad45104b20c0c1e1455380c2156c85781588a6b087ca008922834b06941a644f78e56154c2aa876106ae1d5a276c5b10eb1133630e820a897722545c141ed8a5649f42af8061085a00d41fd85830b1207b40b98dc126cd127e198853489171aec9bf424b8d72092a243c7e5050d11e62718506881701242058825015510fe1108885100a526c31e426d8c62476a12fc26d04bd10ee5988c1f075228ea21cc70f0ec1109609b813b157d0fae6ea84a51ba50e1e99b8f2086fb0df41c38b4887c30f5443243dd80c24f3c21743b981422dcc77982ab1e0d0ece1d98a17074a28a21d9c3b1075230321c7c021006605521c5c0dd24010e26019803717b610942174387968a0df42018b3a8707052c0a3862c870301848f4437f86b24b421bed03b16890de655a8379027204f4507437994c604dc5f54377827a40da18cc4ef0ad610dc183d4990b3503164148785086e031403e41458a8a051217fc4f5092d0bf608d87a685e313ac96942e980be016c0e642e388123a4215cc12103510a9609092f0851f0414141c059017109f61da90d884f31d541a7873484d709ac33a867b167509b65e2826d177909ae59e868116bd097e5e28bbd04d6097c6c441f9843e07e41a642778066007c11c425b8d7a0a741e782da849b179c7b642498d824192123c2471fba3e741308e00848f26d46d0827b1ed1066e0a5819a848b1adc803939b257d08fe373940c847b0f4c6d58360841b193c32987310eba0d82105c4090c7507fe0a5836083f34c8c31f41bf87a64a1a0cdc22d008506664cb83c2830f061c569813717cd061e09c813b156105ee27a84b9093505ae04f84fb25c1004e0098e751ca60a9473741679e7237fc0be8ee682c703b412a41619a92116c6f041358d861b24290412f8d8e194206ac3d524c9034e3d48140819f1af414e86b2819b124c90440c987a2489203bc4e503b61e62027c307221d00ee09081be804f139407d84a50b72065c3e387c310861e5424380090155004e0098fe105523dfa009c2ab054e3dc2007c6f50dfa13f43594007856a0c82002c0050192013c68981111c1a0b8c1728e091c22003c03b8273000e381a007c0050192044470682e51c220b8470582e31c12034c067803b1c06013c6898e15001e1e0c6e6817b0cc9003e0648f2f009e344c0888e0d1c2a113c00282e51c220b8c704803b1c0603d404187dd030236d2002c005004e3852003c0c901ba080c12a874d01b2035c0278d1300260de41c18e0f1b2e09f4709812f1c19001606480d901ae013c6898013001e001c704800500ee0de41c1838b1c1e09f413b8e0d1c0e080c0b0812f1c2501de0278d1321da21aa002c0071c12003c01d8e03009e344c00281811c1e0de488883b700870ccca214005800a082c3c588010f06209c3f5803b1c060744702800f000e382409a8e0d01923cbc02183830716385403b8e070976032407a92bb03fe1a443808707257a388203bc0c91e5e037406c80d70026080c0b08e1303360a52021c00504161e0c3f5803b1c060744702800f000e382409a8e0d077e382c02190ed1c0d010e0fd828e800b003c0038e0902ce00ec70180c901ea013c689806721e2001402091171c0e0d940b54007809e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5a1a5c525027a0d2c2a443ab879e4f420f7c12102a9066e0d183d106660eac0cd81ef180933e636091788fb7168c3ed4cf3a8a219c2358c5e30d6133b616c90970477016c11d4c9d8bc221125ccc6c3256117060318936836306c42e04565869e2e62296c3d30aca14b4298852f045a089c01c4c01a8ae2e625dec1df02f10fae1f58de9094612a46934b09977a2c225f5c5e9029e0ef4552915f00c64d8a5e2c14f25452ef61108af284db0f5c1364bbb820e0c9a5d7c38f06c12eb60d482b904ee010a507c1070179006e00d8a0e8a77006c29d4539803614e2319c01b0c651c2600d87089097006c42544f9803613e22b9c01b0ae508f600d823c82d7006c0b5438980360e22316c01b0c590e0e00d83829743006c88f4b998036365a5cbc01b287901ae00d806a809f006c0274b73803652925adc01b1e292d2600d9182968b006c5d74b3f80363f423abc01b0ead1dce00d8772967b006c8724afd80364a0257ac01b1e21127e00d849e95b7006c6d544278036109a285c01b0a152afe00d8c9c956b006c5d04ab380362eb24ddc01b2691261600d935892f3006c8c4497580364b8a4b9c01b259125be00d89848637006c18d496b8036459a4b4c01b24cd257e00d925292a7006c8474949803641aa49dc01b20d903ce00d80f28a3b006c28e4039803600e249bc01b20b924d600d905e80e710249f593a900e519062f283d11bee4a7c3204933874e2c4a1d6c92b075a23da358c6c927090536267848b029914661bd944487c7006c077926684db1b2405a82da834f327c3b78c3a8163006c84081a724e6124c35b83bf04da1ac4847851901620f8a44bc29d112e033a066c0cd077e4202066c6bb09260334358862b23c92436939872f0bba124c06683bf0ba518c600d86308337066c4864931881230f2486c01b12e649c414d8538920707740db81f4882b105487148eb8036052c72541fd822207f246ac11f02e92296712817487d70fac69147dd845e1b1c73f468f845e0b72296c90306c103560a780d50e6651da1dec14f01aa1ccc2b043678d7a1aba032c06506c103ae09c8e9281d3101c30e868e81cf1d147e440d98cf243e2039c679278501c62c990b080df1ae43b040658e66457a015c5d9253d00a65cb8ebe803700a400d852d11d601cc03780d901d20c7c0528235047223541b3839d00ca1f740389241076a4f0401585b5126625bc4868cfd12d100ae06c80e911d614b418f802906ce01cc03780a5114a248c00d8239278249041de839d00ca1f7407381f5005617944b7890d12d225e4995830d01d625d2491cfc90b621cac8af452d81d214b40738e948a5b14b4361871d01ce03640fa83d720e9236644d83b68a5b14b446c80e701b211fc0fa48d991d601cc03780e901b20c9c05280e7274621940fa452d80e601bc47580e901b20c9c0528367073a0194014875b0d8e1b2477788d90a5a25aa46cc8eb00520d9c039806f01d2036419380a51dde0e7403287dd11b20c4c4ba852d91f21cac3a885610a59236603780e911d60364193807309b623541b3839d00ca2364341867912ea30ac4dd48d980e201bc6db817d1e1923563ee8367073a2eec49188d50ede2362491c367073a16d45dd491d87a24fc2481c7330ac923ae4758902919704ec46548eb8eda1f7246ac06f16a1232ea028346918b2214402949b124522061eb80b50d920b7223fc3d70d8e21921edc85d0cea0f6a1b4c0c300f903ae07580e900e21b4c37e836887b71874984402b80de00ac00d848108fe144483a864908610eae199927686d7053c1ea94770e660d721b3d2ad06cd0da67878ffb0ade400a1b3d07f01d2039c1f487dd00e601c41ed806507560d9c440836908aa3f0478c436980e601c40378d9306d6353a1b3c06500e601c4037893106d20d9c6a384551dfd0eae3ee80e901ce0fa41ed8065118a01cc037893711d60eac12f88ff123a08bc94543db918a01cc499897912d60f6c9e088cb1101231603988c5126625e41ed88810eaa1d14465c96f1fd60e9c46548c580ca1d543a28747118a24ec1d388d4918b0194038806f0cee25244988935086a3cb46f28181118925264409021086a24d249fc6c3270924c61ec807300e23c5c1b483671e0924b62f0892c910301cc0388f1711023f0a3eec7dd01d2039c039807112be458c49f932f12922acc3a2874907d2254c49884351f823c641b38efe95671f743aa495fa0fe1f763ee895e92b709cc6cd47dd8ed6256c1ce91630a3601bc2da87dc8f8b0f3412443c187821cd2234c7c51bea11a482248d78e621cb4399866f19e6235a3e2cf3b0f8a3792555c7530e52193a552c5e90acd2a86394872b0b6642d2514c7030e16400a507c09b219d282e217842b0d8a4f7214fc795053d135e254804908860fc414a94910819004668c801109ad06662e58198936b024404b8e3a8b93172427d90b883330ce40cc499b977e0c34648499789e210f24c4c3cf07851a4e34987b2930f13842528505229602b24abc0950122025c73349398b5e249e2f0856692431b0c8cc48f1860a094a29dc7350a7314ec29c8038870f4cdc1c38e2d09523cc2476c76d19f5237627f860491a3139c8bf432582220c9245cc5d90a661d1c2fe87e18fc2161a45ac1e30c3522ce2d5861a890b1884367848488f7146c23d4651a3fe) (ReplayFast.packedGroup 6 0xf4c34744158a5e1052279caa121b5066e68e819a89d7075427542f385e613ca5b9cd1d1acd2aa66b08bea921b0be455440cd8d0203a2058c0b1019a24320c3c1ab030d041e0838b728133007404c4dd3819e229c24b4b7f843e2dfa5eec409080a329a370c6e10f991d2e3a58bdc941f283c91c80bd1aef1c6c8da938c930f03ec4c34651950a19426b2c24319c9354636393dc90df04f48b993208dcb043416e462987aa1cc431386290dc90266070809d01ae038c072886f0131004e04e80128133421c009c0a30132004c052942e8a1725ac2854bad86660f3456283c51759260e84b922885d30ba44c1432980b60ca2213c4271aee35846b2834f1aa137463a082430cf24f949834d2f9ada34bc1b04dcf84ae4bbca1a40eb848605940754dcd8a220bfa316c62d27c132363b78d0c8a17142c845420b8a4e082a0b6c35119190106020816c8faf21ac74e45f98bf203bc3eb43cba71a0f2a6e4d4671a852a5e28d85af0bc23702109ca9704262b141e282b8952f0f246e482b889bb106426e43c581da0a846e4420b88124eac10541eba46e30140f583c487d7495c1f4c3c31b920fa21c3ca9707d605f41c34dc98786079c1e446d18ab6369a1dcc3b902fa1b422f5c5eb237137163cf907d232d369e6cb8da69b8322d40fa4db78ed636d63b78c4a8a734ce429c85d099d31a0433b8a8099cf03c49ef465f8c3a197c959863c99c733a46718ce69b5b037406f86fc99d333ac9378ce89ab71dac6ad4dab8bb2507a6d4c6152709330e3b7876d198536863b58c1c9b2b029c73b4d8d8ed629626c2cfff1fae09747cc44918922477a69dc4071b711dce11787728a933b8c2a48df894cf29f42038a669a6706fc117873126e934962ad93a699e716e46f7445da6d2393422e8d8c8af74e242bd4a979a6634ec76547fb88b62a5a217c035085d170664b84290ff647440a783bd0b821582475c64f041a18a431388ea992f17a42f58428902f053c21446e78dce33cc95f46f98c3211a2357c6af1b21062e37c8816830306047dc81831df906060c581811e05196664b86590cb6405a64bcfb30cae3efa472c8e51b2a195c6d04b399942325c2f88c948d5f3ecc2278fb6801f003c35745198a3234924bbcb4312ee2ce24adc95b277e36141338f7c92b73eac4ad8f649b4f018421740299b4e099c0144da79d6605f478148e58cb22392154cf5f1cae0aa47cf4da59bf23e6c7ec8273228640026d1d26d085d367621786b124d9365e01a802302a9364e7f782671f8a11247e64d8f807e00f40024adb96821dac5a146f9a16e2b6a234c6f908d1363672693f697f31cbc3958bf886c74484a4f83629b031ccc2b147058e0a4164800870720a135e63b58a7e9977140c3554c8f827225fe203897f26b92b6e65d8cc28c87101c3218cb8952f11247aa49318fca0a2240bcc8f1981201e33a861d102d1ec628d88b523091c862f188070a2a1ec445a912888f7178423d85668a9b1c842a646218c421b5c7544757880a24c234fcc4d0402314220fc5670ebe0d820cfc757033e00e219fc22f0d3e0f4c54b835b0826107c56d429b879e0cfc14d83c915ae0ae2032c939083a089c0324c4998921dac62546959aee1a52440c21f280d09b644081fd04d935de1b58925082e2bd2212d317084a28b2425c24317a1067e0cf81e1109535d687694510f9935c62ec893e8d2b1a540a7836b00c648c2257c4af137208745b647738d3e1b1c32687310ee535be1c5896a99472ef479b477399461dca1f1c0ed07c5351607b8d44829b17ac0a648d18202234245cc5ab117115d639d8574815303dc0544389805e0e22213c4271acb24946b24d61924a358244bc3cf112d0ef62f483bc864b0be419241a1806a06824dac09313691de603392c48d1300d43bc41ed8e8e07b2278c4f10d112dce04c8b729a8b0124907487b83aa21ea0a2c04d02890e26010838885fb062417e45fb89de17ea013c1d5004d2eae35e94a08f4f06243d34b4597562d1257acaf51a89109e49284269adb01842184cef880e10145274c8d8e6a44e42ab937c926f1454360931b19dd1a561ea8c8c8a9305f479b441d883a10442a489370d2928a62af85670a5e1522382ca290e0935960a780d528ee08cc6b24d6983463012194c2c7065114c60bb94490a62457a6b3c33306351f761e987dc86370c6c15a8ad69a8b0f5490f836302962b6a372c8eb06c113ce27986e4975f0d6c1ae82771a890cd619a8bae97f32fe449a42d985b20b526b2c22b126d35862f4814f25be0ef42b085311291357e36491c08df31be473c8dd108b2377a656c76d1959356e3b68c849ab3047c6aa4d518c8e35426a9c3d7220114de29b8d5293d71dac4f5468f8d8e1a3a5a4c0ed01b60c8a40ac455089a34f2165c6bf1a2633e42f18515102a0b2c27e915d25960b1494f42cb8a2a422c1658248902b145440a82488c97028c4dd8b490c95354e3a793649aa3154439a42d9a8220b62544d49f247a194a24fc9490c4e127a269cd130d82145454484d29a9f00dc01182389a931cbc2e74d2d937e2c2a1f3c3e507ce03ca692d2352529348e24093e9210d348636084d28a9305442a4423b85aa08ec16c4d198eb6184c38a4d138d82432a67ed47b0ac133ee088851f1db23f4a677c573100d15260a48038849f093c6774397823e)) (q (ReplayFast.packedGroup 6 0xf8c0bc416781d605b41ac816715b60d3c97781a70ea241a49778adb034e08b4113949f07aa0f84a2982d10c32066c0cf8395148629342f88a40833f067c7528426834f527c1f082c9005233220b3c12f01d605b41ac834f293e4bbc1908277199205dc0b380290ea24bbc190816700520f8449181f10c32353c13b83d5180a35a40dc853d13061cd435d86a1070e069a0b3c32102cd00a626d835f005205fc0c48d4b04d2351a014c0291b3609a46d94427870e50ec650435f8a9205fc0c48d5c84d71be422e416d82da010a0c5c0a502cf059c579416d86a20f545c7416796822c4c58f8b3704d60c4476840eb825e03ac91e816703160d54031834f02da10a46d191e90d921d443b084c5113d05b60c5812f02d908363a8855104f1062e097816701d6062c02141b5803e10ba0c5d23d06ae1b4444f832b20ea131c8d6416781d604bc56d81670852062c0318d9c8317369c214923d0712095c0528321287241dc1e9824706c2062c398924920f5059e097816702db22b44914167924604bc56d80eb247a0d5c2ae81671abe25b48e886f50316095c123416781d648f4190838b041903ae097816d036a059c0758271a93e1be2075c34f06aa22b43a88bbd04e23324358949f25de186430a832b12da0b3c76180ea84e33324a4f92ef0c3218541c588430ec20fa41f586bb0d4603aa0b3cfdf02da1be40b3838b04b1059e0b382710d7a36a215ec9ef1651059e1908166836b16c40b6c12f02da010ca4f834f08ba249c1aa81b50d6207aca4f92ef06560e2c8d684d507d20af415f941309360d7a0dad49f08ba0cac1c586fd07d606d42f191b8836b0cac19091ad084e1c1465a8c9f159a292c6558ca5036a2e6a213ccc3108d107e8d186e501150c7e6c0841e82db0d641ab816d0466448422e838f04ae1ac418f42718dea09c218fd121051e0e2c18f907b05b90c7e1c5832b0dfa1af4138c18b048e2b6a0b6c35902da08ce957820f8e563f220b6c32122420e3c12b845d02cd04be0b686bf1e4605b4097820f0ea208ac2d8827106aa08cc1a78249243509c669992cb0c32194a107c16d0d7e1d4c94c872906aa08bc10789290dd61afc67d831f0b75083e35f9299045e41d4329416d825e083c138875120ce109c5ed90af0aca18a40b6804284e309c4107812f09ee19241f044f787aa12c6508836084e3083c6b083d5025e0d441ac877325960e240db8ac4841f04bc107822b0ea216c4021835504660d3c242921a84570d5c2428d24841f083c097822b06aa1ae4312848528260cac2bd420f841e34cc27b822b8086083e1ac820f0d8e4a62107c12f06ae083c11593a70d8a4eca115c4210aba18442fc421395262d1c2588af8841f04bc1ac820f274e1b1494c420f864248f42ae889f1b820374106c25902cf029456d412f842604bc31383d5041a1d44138879511d6419c1f085e5046608ac1a78bbd05d21afc32283e30dea14ec13c871107d6037407885210c0a11a40c589a3041e2ce40b3420d8c9e1e543138213041a0d3c2d683d5025e419c8d680f107d516b61a7823307aa04bc83385ad07d6179430d80f12199194e3b391b70865193e94993c68c4f1e54109812f041a13de1a7835507160faa106c20d04270d644758359049644841ab835109ee1d44329864f28f22f7c3ad86c70e5e189c1909431014a291c30693f90b9e084a523c6f5290611a40c584bb15222d046ca8b3289ef0d6455544858d8a41921caca49148e29045218a4b090a28f21afc0eb199104be0df822f0e6204ba198cb1102ca2c92138d121293e48f4106420f89960e1a075c38718422ccc5658c93193603ac64a416380ce01b46dd414b9f6613bc7dd41498bb2173a0a3c3310e92051c13881630292052c8569217041e1d7427b873484e30cc41af827107290cf63a7833c96ab1dac5b1400f8c4a003a59dcb6316c22cec5af8b5527c62d625b7c5af09012d6e3b68a08965f2b7c586cb690eda2cba580c21f043a2dba0a3c331028e09c41e98163044e485a56fc76b0ede2cc2319cb5716ca18cc5b34aa395464f0a1d7cadf075e284c1d88bd695bf2cc45d189ec93df2c8c2038b1e937f26fc5bf8b00937f08741108b0c872734b44df821d16ed051e198814707260d7c1cac277029742b487492f9072a03b40ba414786620e5c95b814b028e469485649df8e922b7a1cbc331243d0e4e1c7816382c6418c1cb90ac82c70e541c9816311a921ae002886b05563ada496c92d13be087c4f7433d867a4d3a4bfc13b12fd2abe5388a4d150e29a40668a828fbf221474346338cee1f7a2b1c73f0cee4d749598d1082e305c4319442da3aa10b42b14aa199f210a423447df8a4a164455746dd81fe1b743ef493997ba3e3a496c2211ded229e21a8f92895f18dc25748978d860f4c9584727880e101462646f399ce25a21a0d23702e60d049fe45ff8d622eba26ac29d07d1125639390c487fb144420c892d123224e41fe90ef09a902c624980cf112e1cbc058447b853a503437983e884b716bc23d41078056041c5d587310046374a0f3c5f11a81041e12d8bab24f249646df8107003e079c0d48ebb114e17fc24a8d488563087415842b3814e0aca440c62b16b51216294848482a7158467e81530abd0eb609d83ac8d1f18746e8468b8cf21a2a29cc5df0a710e861d088808a5f) (ReplayFast.packedGroup 6 0x13941dc80f5094a261c28282a7109e3e7c44a80771e820efc7d743e388c63ef21dcc1131f6e3ef4233810b1b210e666c88fb3072b11547de438991a63d021c3c6f11f3d02b605682a707070efc7cf437d8afa3bf21afcaa7260d04c6195838b0036469c098435d957e0e62058c3c701610b6692482d886ab17a40a7852c869f468c052434790be15320c6c18d267d05c6295817115390cde4ef8a1d13d20e9451740eb8c360cdc1a3924f0bb217943af833301d63bec1ae938303ba004c83087470b0d0d1e24091470c361d7c19b8fdf117a0d8439688f882c33f7c220842902c105b6199816c866f31543a943358b9650fa178c3f3094e0bc48f380aa864f156c99e431f8b6a145a182c3b905df21ac3eb4231812a47ea067ccc313be0ecc58f40b18c4a08c41e780b1053a49740678491168a2ad48e2927915ae11ec830888085d3434c365801317890b26402885905910b763a48fc885b70ed400942d1995a30fa164c3470e4a2b6215cc7451f12004c3aa4279889e092213bc76d196d09c66ad8d0c84db1dbc62d426b940e27841d28a0884a75194837861a849b138c28442499b1e01f2123c17515fa05ca11cc6bf04721c5435284fd278e4e24219864d27fe1afca0982c5218908e635f84f50d3618943ca82392712146c28f89650dd63fdc0ee8ba08473027c31282390dd6257a11cc4f50f2a18049c44233860a51c4177837511ad08b6036809709d220aa115c4af13722f3c10d8b8c84272c04584420d848a1d343734209844247f20d1c1a31a16238a0d3c0f9105d068e27084a3116d067e2218478833b1eb4413857109de3454160419b859e0ba20c9c4b5084504be89c8d2e81db03b4097418b9ad218120bbc9031df50546538876b14dd04be06d832681330f1491386730ce1004e0098099025e05dc311892302a105de3a28bf904f10546097834f01321d1496c80990e8a062c0978355069e054413880d482a32fe439a862b1aea19c437686ef07d624fc3618b730c261c72097c013008500ae598876f16d1004e04c835106b20d5c0158745224204d43378383025e004a09ad45107d20c0c3e6402ba2420d6404c802b005e007401680e302aa094c8de855911fa004a015c35706b20d4404c8745031604d4015934d02a218b2015c6d1005618648908468826b0d641158be88057035419a874502ee147c287860d0c26233c49a802b026a173c94f8bac82ef0cd4890816702ee0294478871a82ef05dc3618da8831746f404c40eb8bb20a9477d40d59986312204cc0d501d623a41ac8099025f038c06b92a5122a0c9a075c8fb01ab04bc07580d506aa0d640c5903503261b7c2f492750b62159a0c9c18b01aa0d641a7835501d604bc0cd87510325066e07580d506aa062c81a812f0852527c22e851901d603541aa818b025e0d641a790350852066ca4f92ef07c217946fb86b705d20fac0ce81a301e2181430d87130052268a0c9d03507c217946fb86b705d209dc6a781a30a7a260a0c5c0d5069e0d54075832b07163bec00d8113022235da015c2491d4a125c015849881ab062c06a9121247a16c418f40d58316248c07581930a2a04bc06a818b0b6211748e885e1127e147c1a88357253e240c5624193831616c444f80d4831704bc075819307aa40d42148fdf01aa0f8422e858f0d6e10a4234850f0c1a1c4c38686410b7a2cec0c58b9e8327010c07580d5025e369c0cf838f04ae365c890835706a204cc12481a70ea211a4280850f0c1a184c4678713253e4f4c052863506fa1cd484685d30326084c1048b630c662d4a104c76d16462ca459585631659069e06a812f1b4e448422e419fa24224fc22e861308d1035606a8042820f1b0c8d1808b063a0b7206ac0eb01aa37dc0cf80d501d635c40838a91166a279c5898977166d041e0cf8d9701d603546b8908d0d620f4c19a825722420d44361893f025e029418e828305b6041c3a88d190e6a1a9c31a410781aa0f4c07586b12242067c19a8257014a0c7409781070412339c7c18247034e32dc34b8cbd0cf23692104c9032529067e06a889701d5035609780eb01aa067c1ea9035085216c42e0419f81aa04bc075819f08524dcc67c419f92460354075812f06ae067c81a8816833f03541ab812f01d6369c12691d104ae059c91e819e81ab035402141a78eda4d2a06ac0d50ea2163c09780eb06a20d5c89081a7206a0f840b3818b0d6e02948b286411ad2308c5228ca9196e32bc64c87811965069e7e48167071e095c890819fa6e602920bbd165180a0ae40158b9102db0fa417c87cc81ab05b41ea84b102da035407583d5206a04bca24817703372cd44f38b13166e0df40b285931e4905de0bb818ba8a21b820bbc16d06a23f7c1ea80a522ca2bfa0b6c0eb02ee0c7c0b3818b0eba40240b6808b0a3e04346bb418b896205de0b38357224208cc19a825702db0e2c86289bd12b5059e58f876d168503ae09780eb02ce05b4031835902ee353c6d18239041208343a9872b085905de1a7822702ee1d448348c0082ef41a42e0416d81d604bc0b3816d247a010c64b83d506a2053c1c084290ea21d84263889e82db48f41ea818b06c20cdc473817702da09b4491842882db0c840b6418b992e48f41ea9449029e10a41c4876120d2095ca1c816d831633220b3c0eb02da527c13580eb02ce))) (q (q (ReplayFast.packedGroup 6 0x3d0408d81ab1f66138c03684c30cda066c7cf8b7b1fce24347d7407f87e203fc271807f0f3a40c43bc878d05be128c921885512d63ed428484fd0daa3efa034c05101b501568d18016804f16e40d140179cae009c0ee8f4103c63eec0c281731dfa005c7d88d91030205f4757855b023a07847d7805501c2041403480fb01223ef417982eb035607140e38fe7087207f47cf42eba52a055a0c2c0171f6200e418a402782e63bf402a8e57030a009c7dc818102fe364475791211f7a11041758a9f1f5d0bae7d9856f0146041403480fb0122075c1758fbb167e3efc32c8f73225a265a175cfb301f6024417982eb1f6a1294a4742f39f7e196438182f2804f005c7d8805502e63bf472b8039210a36440be8eaf00c224340fa8903035607143078f411f7604740138fb507ee2aca0c2c90d072105ce0b981df255a05e20b9c18500aa077c01c8173068207d20b9c1df02e600b4673896e830b01544868e57002e3ec402a818504fe06ac7578045067a15a40ef85e706763ef405180391f6611349238fb5167a2e5c02b825f1b220dcc32c82e585f613f48d3427f83be00e40fa42659b2200f403085690a020fe41fd83f717523ed47d986af293a42a20c2c0171f6201547de80a304ca0fe41fd8ba9030a4c0a132c061121a0d720ccc4671f79061608f832680ab3ef401c80171f620c546c88fa51cae119c13f878d10aa1d64307814b1b0d011e07d8d1b0155005e01c80170882116c0458d90802f395c00b8047116204146c884a900aa0a8c917879710aa22da02ac90d1f5e04146c88067095203ec048803926e606ac6d7878f0f2e207442a85070e020c8c5a482df05ea0bec3cc80771f3e3efc0eb81d31f761a4c77e8f411f6a049c0cc9236808f005c6c88fa51cae108c2548793107a214c3f98e8b0f820a8c1538f5f1f7e3e7c10286f106020a847da86910309005e72b84a90092036c00e801f00aa3d7c7de863905ca3e941328e8b008e1e4c00b940e85cb3ecc254804907e2135c2068659103e2cfc4138fbb044a15c42b4821191523bf20d3c7b90321041627384e51f7e2cfc7dd40db8072421a056c4a9081500e601c80ac81af12a48fa8dae807304140d387310e5a036c0858d9107820c2c7d880d701be03744ba8fa501b625ac72b810b1b22069c39687330772044c7db87a30f061fac17284a1094a3ed41fb833517e63d0434883e9115e06b4757812300c200e438482111ebe4aec7cf43e9834e035c1558f5f00c62ad2172c3b90f461e143c8803d034e1cb439980f501ae34ac74580ab05460b947af81ab1e82018c8e781ad156a105c19987e31d5d0c2e06b80df01ba25d47d280db12d6395c0858d91034e1cb439983b902263edc07a84a906163d041f489671a5606b415182ab1d5e3d7c091805f0e12473c1f7863727890fa606d810b1b2204140d387310e5a0f06452860f03010c2e06d80dd01be25ac72b81131f6e12a406b89751f4a042c6c881a707720b94695860f06160602172c1a70e621cb439982a705c90e1641382251f6504160898fb7020a138c7d942e587823e7a082c1050527183c7dc4105820a163c0d3872d0e6616240d3872d0e660e140948cc6820b069c06f80dd01ae3ebc0828e57021625d47d282e50526074c0eb8f411dfa0c2e19c92368527364401e8fa501220ee407a87430f39091e8428fb8834f0fac1858fb902263edc0d38fb1048e1f547d94247834e3ec412380d701be02b406e89751f4a042c6c8830b1f720ee40898fb70f4634ac3c1878d05460aac153881d10aa3d7c7cf911524ae3efc34886a90f663ed20d3c24701ae037c05680dd12ea3e940858d9106163ee41dc81131f6e0a4c3d18d2b0f1a0a8c15582a710aa3d7c7cf911524ae3efc35481a709c23ed2149c24701ae037c05680dd12ea042c6c8830b1f72044c7db80db0302062475788d5023e16042bf91390e120fa47d9424781ae037c05680dd12ea3e940858d91007a0c2c7dc81131f6e128425284a91f6a3ec41fb944b28ca0a4c7df84e70e0e347c0858d9106163ee406b818103123abc0308247023e18c2149c4a1015a044c7db84a51f6a12a47d8944b0d22035c06f80dd12ea3e940858d9107720fcc7cf82e1054e0a4c21187ee848f036c06b8061023e091a213c56904490fa67d28f5f0082454474543878ad2508a185c60f0159069e1dc81131f6e03d47de827f0e164b32056c1131f6e3eec27283b91f66041472b810b022236447d2803d015a3ed425283e9130e0c2c81840ad8216364401e81111f4a02b40898fb709ca0ee407a81a70a0a40c44288b7b0f221fcc15182a7070d069e0888fa502163644048806d02263edc27283b901ea037c06d80d7094212a41f986a51f623e7c1fb938905c2126434881a70fde44643f887870f364de402081d51dfa018c7a08127048d069e15382e100da0a4495d81f71ebe2e5c21181a703aa07647a081271df9108e3c3827e87e7128425488a307ee3ec2056cfbf015a0fca1c6c7031f7902b6048806d02263edc27283b901ea037c06d830905ce23444298851109e1e1c3c8879900ee2254085804103b23ebc7a08d9107d23bf401e8fb5024e02b425084a902e648d47d8838d1f5a425c5cb40419b222dec0208f5e87e704447d2427f8e8609fa1f5c1051cad0fa66c8803d00ce3e9404881131f6e) (ReplayFast.packedGroup 6 0x15c2398dc6820b16dc837406b89ea027c01c861903ba006c16f806b03b607647d78efd024e0f9c875406b9f72024427a809f007600e408280f701f236447d2806b12f225bc7df8faf0ed217ec7d883f720de2e14259928f283221f2082c56b09de01b44159113225a16dc018906f1f61038601d8eaf035a021406bc6191f71021601d8eaf023613bc00b856b10f616dc8378fb1010700c466291c680a7183c7dd403b80763eca024c15702aa017c84d403b80a63ec40ae8fb90092005c222803b0a7e17842af812501063bf42b7945f10ce209c3d6819d28461bec7dd83891f69020e01d85e100a605742af81250fb614fc7d883f11f72111400b8319020900ee0248039010a020c72b8ad100763bf408f86b11a5100ee042803902ba3ee40298fb1088a15bc01d82d10a223a8a01dc15d1f7215bc0af8085007201240418e5715a21b240298fb1002e162c2fe8603079e00ec8398f41030a3eda042c03900920a0c72b808381063edc06b8efd010a18440a540d781063edc0ae8fb900a63ec42228049002e404c6c887a30f06209c018819a810b05747dc80531f62111400b856f23d620b4410859e810705747dc80531f621114024803909c6060407d81590a0a36444298085225a509c77e405382ba3ee402480171f66014c7db81091cae04747da80d71b22020c07040d780a6035a08ec0531f6e3ecc0ae8fb920e23644229815d00a63edc8388d9107ee12cc5c2809f0092042472b8fb300c23ee400b87a30f061e243d68821023a14fc21892cb02b6047c0908efd1e8215bc37d415b9292056a08ec15d1f72005ca2f859b1dfa15a49e640539f6605747dc8049002e00e4225805310a61e1c0d18fb502e6395c3d1811c82e712fc14140539f6605cc0e3815d1f72112c271850100a6364407f8505094212049be41c78092365a0d1c15d1f72112c8968083284505ce7d9815d1f72112c27180490072068c1fb84151f6a3d4472b80fb094a14144298173225a0e1a0d1c1a302e73ecc0ae8fb9089605cc83f82d08347155c29f8fb302ba3ee422584e3002e15a42cd886710d2209c42994231f6a24242fe84fb287e4e2c2508e5701f614120b8c38d1f7d057601c90a51b223ecc0ae86191f6e1abc27180ff02b23ec42ad817109421414004885282e305647d880ff0092005c01c8f5126fa395c1fb87a31f6a1e342528d7e82bb3ecc02a85af0092055c6cb8441007242946c884e301fe05647d880611f7a002442985050a12361c25087010e063e942188fbf05f60cfc19141598092005c0c093bd22c222da024c0490386395a054cf9f01523e92024c8bd1b2200f40248fb100c206ac00b81b7038a3d040d18efd023e44fc9e6856902ba071c7db82650d5e064c25084a50b523ed404f849d28ca05c44848159127635b20e3c0170c3241bc7dc8fb501c23eca0d1c01703a2068c30886191f763ee42b687af0f7e51ac2db85b920de3ed20d1cd911f6e068c7de41bb8f7a4b3a0d1c1d1007a03dc00b846703261e8c25084a50f061e347da87bd10aa51ac2db93891002137c1288fbe81af41c47db4049809203dc45e8d90809306ac01c80491f72068c23b93a11f6e3ecc22084e301ad068e0d580171b22259c02a4049835600e40d18efd0376163c024801708be064c4b38d4509423edc7da84f50c2244fc9e6874f1f5a160a0ddc0851b21068e0d1856f1f65068e0dd882d03463eca0ddc017213a1bec0db8f408347509c0188fb7033718447dd41938f4603dc906416998de19e463640db904e1eb421b801502d1020e2b4817280a7014c06d40099f7a364400b912d0f0e1e8c03e80831cae002447f825f1156196417d9148830b20e411241818072128425482831cad05ce2b5856f1f76356477e411da14a3642082cd551f750386229802680ff11447de404188a615bc013d4970f45005e01c80411b2201fc0c081df1f720624757811f227e240c7a080e1279a1d3c0138e5701ee005c7db86111f7607d4082811d072e0d4c793890d1a3a3e9424f84f925b23efc7d882e703763eca08ec0171f6e01fc0208d9103023ee40c48eaf279a44fc3a7803903be047c0fa81c5020a06ac481815d0c223eec7a080271cae00f407b93cf267a3ec41788fb503260bfa082c6110d1903860208d9100fe06047dc81891d5e44fc00b8fb700721434070810501360f9a082c1051f4a01046c8807f0302077c00b8fb70a1a00e407089731f3e0b843088fbb1f72062475793cd0ad244fc0138e5701ee019c7a0815d09d63ed43448dcc820b2434070c0171f6e18440208d9100fe06047dc81891d5e4f345da913e80ff005c02ac6191f6d010600b8fb7245a00e40458fb9002e3edc8388fb1117a3abc2a286111f7611047d9856b006220b44108598804f005c7db91a31b2218647dc818103123c4c7574017804e00e40fa801723463ecc0ef8efd03c63eec2b88027002e14046c886af030205f4757828f21de1ac40ab85af0b460b42013c01703863abc02a8d9103123ee407f81b91e8207240e58fb309c601b401c860f1f761d840ea80271f62017489584d1059a02ec0208fa505861e1c4178f9e804f005c0dc8f4103863abc02a8d9103123ee43078fbb03aa05f477e81df007e1404357811b01263ecc03f80e1004e3ed2070c017039607243b080551b2203fc0e18eaf0372)) (q (ReplayFast.packedGroup 6 0x3abc02a8fb1009a00cc7a0811b0126004472b80390546015c011805100b62fcc6c88f5f0d22019c0b582df05323e7c0fd82910fde1ddc1f88fb280af01547d885c909f600ec75780331e82046c0088e571f72005c01c80b90356471c3d287bd0396011c24d81a107fe16dc0cb81d103a63bf47d791e121d501560088e5700722d3c2e2944b1ea2011e1eb896c8067004472b809f007600e402a8fbb09f607a407980470356234c019801f006a04b495180b9016e1bdc92c84c3052e0f3c4a982f911be08ea023c0471f6e3ee40088e5700aa3eec27d85cb27163ec401d8eaf002e015c77e8119238e1e9441394271f65015e02a8fbb03d213ec04f8039024e482c19c83e7122d01560088e570372004472b8483008e3edc00a85ed203a130430d40159b2203fc00a4047808e171c01c80111cae12e427a8055017248e40118499079e25b202ac0110372395a023c0390022395c0238fbb097213d47dc803b1d5e005c9c584971f623ecc1f78545088a0c62023c4b90b960cd40bd941b0046070405d86bd20e500467dc809f00763abc00b80551b2203dc7d984530f4600447a081ad05fa02a400581051f61004602a8483008e3eec308848300aa011c7dd8d911f723ecc22980f71f6e002c0d59421002101567dc803b1f66015c7d8811d1f6e112c02a40579f663ee403580571dfa111403140579f7200ec75780170072077c044801f00ae05d47d89283138101ae7d98fb900763abc00b844100aa04747d885450c223eec2b58031860e00c2031cfb300763abc2a280170ade018c9c980d121921edc436859c80c7151418340559f663ee401d8eaf1f6e002c07d81ab035a3d0402a80119dfa15bc27180170072018c7dd85cb02d6234c30582df006a0044a1f909503ae46e41dd8fae80c715bc0ce88670b3d01560ee9421024e3aec30d40479b2203dc00acfb91f6a00ec7578d91007e005c0238fb708ca139403e8d1f0f06209c03180550029018e7da84fd02e101567dc80471f6e364423284e5002e00ec757803f00fa1e3442a850509424e242db8d911f723edc232803b1d5e005c01f807d0f0621e42728d1f1f6615ac3b585f4808f3ee401d8eaf1b22005c0238511096651d47d8845f0a8a28fa023cfb900763abc6c8803f002e011c03d8783104e1eb443c87a11dfa015400ac0151f6101567dc8d9120de16dc2f6809f00763abc01f801700723ef47d9814b0ad613c42fb8fbf03b646ec7d7404791fe097c1948fb31cae01ac0708f40802b00c47d9400b80763abc00b8fb700ee0054023811b1e82026c02a8063015a36440058fa51f7a23fc233870b1e522a645a082a3054e48c47cf841315ea4562005c0ad0d5e02b404682a31b22005402a806300763abc023811b1e82026c08c8efd0016045c03b8fb701f6011400b803903261e8c25084a50f0e3ed41fb8b3d066a08147dd8f9f09ca0b941928fbf1f5e076c1184055802a362c03b8055011b364400b86af115d011e00a80771f6e00ec7578045002e011c7dc808d07ee0f8c0568d9103261e8c45784a10f0a43ec0a0853f00aa018c240842a80ab0a8c050803900aa12dc15440ad9b160052046c0471f7200547db803b1d5e011400b80391f6a12940568d9101a6110404640d380763abc0228fb71f6a129407d80ab0f2e215479f40ad88ca064a023cfb700763abc0228017008e36440568fb5094a06640c940ad808e364400a8fb701f600ec050801700123ecc13c87830f5a1ef43078fbb05823bf491a8f4103aa0652023d085002b3edc7d8801508863eca00acfb71f6236bc3c987a9225a005c01d8eaf008a00542a180ad027e3ecc6d78793104644b43c784a9012201b402383f1044a0a5420687710e7e086433a832f226102b601d8eaf0232046c77e8f41246a109c7d940159b5e1e4c3d480fb008a02b400a814080ef3edc07d803b1d5e011400b80771f7205547d884570a8a36bc0568793002a034a0aac07700763abc0228fb71f66138c7dc8701002e00e468f83151b21011e271804680ef3ecc3808fb700763abc02284e300ee3ec4023c4a90886011a03bc077007211d404640778e023edc07d80171b221abc3d1878d10aa09347d940559b223d7c00b8fa516f630da027c04f097e00e47a8803b27ce017425f83f7086200e425f8b4f0d8e22647a8404f897e01741fb85a880130fdc2b4809f002e00e40488055088211d42388fb31b22058c7db8fbd01fe1e8c27180090f06214c4138437087a005432c815b09fa3bf42be8fbb009e469a02ac05500ee05646c8407781f605547d984e300763abc02283f70ad2005c7f2807d0f861e0c3c6882710aa10dc00a815b1dfa15f47dd80771e8207540d6819480ef15a41fb8fb302aa03ec00b803b1d5e011403e878d10aa138c3c18827086e00540ad8efd03ca15f47dd806d0122027c01c815d09fa03cc027c04f05be01dc7d7415d9f66138c2b4801700763abc02280fb00fa1e0c413843d0cb23ef20adc0171fca4274271809f00763abc01c86fb29160b047a08faf1f7605ac19a895305f212847df919b1f49056601c808c82ab14047d9844b048e1aba054c03b1d5e06b408d87830f0a1ef43c880a9032d047e01d8eaf1e8206b46c880f7002e3ec44b382fd01ae3eda054c03b1d5e06b401c81d503a63eec7d784fb130a25bc054411d87ee) (ReplayFast.packedGroup 6 0xec99f84350a4a19a201cc9df007e010403c83b11826304455c8c1f183200e499f843510ba215c41a889310c611b468893ed0aea100c60d85ed182a49cc6074041962e2a3458d8b15163a4cfc21a813910ae218443187d127da15d40d785ed1b562c6201fc9df07662c4a01ccb110cfe306200bc9df002d009601280df073a41fc04580f107a217943b080df1dae277c1ce87550e8a03c439683d100724cb4951403b93be2c7c49989e68073277c1ce8259007100ce81a932b085100960128033073a1d5439683d12552277c1ce8ba50de60be418188ff15ee05dc951402580660e743aa872d0e8a277c01283d128064ff41e1905b12d20a9417a92a3007323fc57b4033873a41fc7ef40318eda302a016cb5b1425009e4ef826a80472af48b28978803f0f340b7816c802f278c1354015a0123d9a008d49f083d002e1ea81fe80132d4c6b28c2c800300ec757801700220054000800920e23ec49168fb9154a15149818a5c80133ecc6c8839500763abc01f8001002a06ac00880091f6a3ecc1fa806d012e005c0139423018a395c41890fb03721e347a080811d12046c07e8775027e3e9410b91531ebe016c16b4001800200540d5800b1cae07240e581b908821abc3bf8086800300540d5800b1cae3edc000802301fe007a011c0091f6a00447d9942310621e3400a81ab0016395c000803b1d5e005c744801fa206364200ac27f000100460088569000200ec01c88a9005a04ac0948130802315a400080091f6a00ec7578017035600446c8803f002a013491a8f410c1e18647dd8fb70d5e07542dc80ff268500562b4800103be4eec0bc40118ad22a2c000cfb31dfa004400a800100763abc77e811900123ed47d983f509d201b404b80232846007c3d7883b0f221ed424485b70d2200c47dd85b91e8200cc0d581b91cae011405580f9015e1dd47d282a303ee0a345c88f9e8067077422081cf035100c67d980091f6a3bf40008023284618443078fb708963ee200fc0091f6a3ecc77e80010046508c22083f509d2005401d8eaf023201b404b801700720b0437d948b1f763d047d7879f1ebe012c00f8489107a1ddc0fd8382803f00e404d89530012007a011c03b1d5e04640048fb507ea13a400b8039105220b441d909d09120b0437d948b1f763d047d7809b12a6007e1df9344802b3bf47d980091f6a00ec75780171b2200fc00a83990046508a00acefd1f6600462b88fbb0ade0a4a000c03b1d5e3bf408c80091f6a3ecc2748017094200047db80111f62129c72b801f268e00540cd4023905a20c484e878d06d2432200fc03b1d5e04640048fb509d2005c028901d099642440d58f411f720744222856f238e036c3d240119dfa00047db8fb30022395c3088fbb03b2007c6c890851f7215bc01d8eaf00123ed400b90c90f6e20c403f9422803f00247da80170c3201047dc40119dfa00047db80091f6a3ecc274803b1d5e005c08481b91e8207440088fa520e2364401f80fd01ae0066229856f00fa036c3c140118212017416b91528003128401d8eaf023200247da8fb307ea01b404b8017007212942518e571f6201743878b4f099606ac7a081d1002203fc0808d911f4a421415b82c71f723e7c7af856f000207ec00c401183a200ec75781191f6600247da80110f5e44743df822d032e0b7c2dc8fbb03c625ac27f8fbf05ce0bb47d282b71f3d00460e8850100763abc7d98017219215bc7dc90851b221abc01f807d03761e0a004c0110c323edc7d9801700123ec40188d91277a1e3442a8783104e1e1c07f80670066008c72b8011052a013c77e88a9246a077c00f8f41012601540ea805280ab138c0048fb1013e00e441582df01e613f47df82310daa0b9c7cf819f1f4a1284974404f802200cc026801700123ec40188d91277a1e0c3d682c100a5013601d8eaf022e0464108403380123ec400b80330f064ef40188d90806715a400483851f6100c601180691cad008e0048fb10022008c2b480311f6648b47db80fb09520894271844320f100c601180a11b2203dc6c8856900123ec4008803b1d5e005c7d9934704921e0c41387ad23d603440a590c906f9008e01d801100123abc0118f41035a002c916811e8047008c00892351dfa183c7dd803b1d5e04640048fb1002e3edc7d9844309c6005616085710f6e20c48f54009802200ec7578017002a395c0048fb300463edc00580fb035a3d048428d910d5e09243c192351dfa067402940238c32004200ac01100ba00e425f80b9169e0fdc2f28d53290100460088e57002a01440118fbb1f7200ec75780391f6615ac01880b9094212e425f8fb71f620894a48941c8063008c7dd8fb91f6615ac0a5803b1d5e00cc7a0811b0022395c00b81ab01063ec402784bf10f616dc7de88010cb219c4536401580463eec0198f410022395c7dc84831b2200547db8fb308a600c40d58084806315ac01d8eaf002e04247d885450061008e01180111cae013405a803903c607d2026c03b1d5e004472b8023097e3ec425c8fb728ea130c25080331e82046c01c938100763abc7dc8545009a115c00b805100b636447af93bd0f0a1f4c87d840f02860884530402389f600ec75780331e82046c0088e571f72005c01c80551f62015c05e80bb020606ac0118d91238e0bf424b87a5018616dc8ec40578076)))) (q (q (q (ReplayFast.packedGroup 6 0x42200cc8bd063e000e2da924f117a0a3c0db80c10006032c0638093012238f468b913f1c46060c00c8e3880a316d428d80508297025c0488095122225444d989b71362498c93d869882931db448d414787a20396103886481c7024404a82b0813f0ccc09a409d813a027c07180e50ef9050698f85a3028216120a2cced05a9050e1e78d5f028644040f641438b4a46ba0a0c5a70e9e1d4a09fc9bf176d04c66ec8fc704ce3fca096c15725a241a48a2412b8cf24e3a014d147005104a62cb8190824f146c691411fa6e20dfa08ec3a31505046e09c802c82331db463740fb877a03ec49282270839045e2a281450b4221b43d540af876a23e4057411582163702087cf7b1f52098c6c2410982ce21c41878cdc809304840db8048820314bc117834e815716cc05540ff84860382009c3b511f216ac009400f8c4a0d9c0078dad05b103ee492835480b7016c0dc832a818714542d893150dc646f406140f98bc2107451440f380ea3b22078c61d0742087c33c932481c319e4186821d06bd00066e78000802f005c07086b71402187c4d1893d0d0a0d0c496863d1116217c31b82370d8227d492089f917da27dc2d891bd114e27fa070c9a3002e49044fc80e113fe19dc21a893d0c6e0d0c10f82371f25038600b80250686268c3a291bd1f92163c4fb892d26be3c8c4e340178686005c64e893d0c6e268c017842919de1b0c1a1821f0d0a03844b88f8d201e0b146048753119e11a2070c9a30d0a18dc017842919de0d0c36180e081d31db43f640e18e3a403c604884081bf04f406dc21f069a07e41a3880a81af053c49140d398aa436a068c1331245033e92082da819b02d499a40c58ede2c32061c38b0656145436085e30c1e078c30289751b82142c24983ca817b0ed40a340658b5e019202dc1dd00b502ee317824e80cb0f4c03240b98d0232ea05bc597191d02d61da8c2b015f490400940ada1a61b7c009869481570ed498a801281531db460640a184ee310a04dc76b10e10236a4f8106811340246cf4085879e1352041c6850c85020633c93072566188203fc99b16d101ee1878311166101de770845b1da501b6187821b09b22df2035c74921b501a610f830d087e24c2033c21f0fbd018e47b854a80b706e46b74059884a2ab202bcc0920fd015665c93a90ffd014e2f081ec805f178c267401d805e007445d8234809b4904026851b0c321d643a9804f85b63022026c6bf009a1d9c02794a900a315cc075404f8d7e185438e81110ece013c99582c52405013e35f92990c321c74088861527fe1d9c5f0804d009e37ac901404f86561bfa026c04d19f2013c02686250a2a1252027c2cb009b1afc312804d22461fd2026c04d0d7e1c7430b86bf0c4a4b2c94f82390d664e7415d93af0469013611c86250d7e4924a5187650dd2013408880f2809b4b2c35f86250d660ad492491048097016402d8042808b1db4020c87f16c62ee410d8c02807f1db453f40398272082a013d44919c22632012c9df073a00e4012924120fe1d6427687550e8a289c50e8a170b1e286c39587290e6e288c21a8525004e430c859876b0bda17c42f9885d10ae289450f88351126218c2bc803f144219dc30e863b102611b436e8662807f17642e786bf278e4a6c259848d24e64572013c401080e100c51094a71431009601c8025073a009c920907f0eb213b43aa874513ba27444e5858f139e1cac39b89d7086a00fc02089d50ac6101c4ec90c30bda17c493989d2808300e40128027073a1d54394803f294e1004022907f13961d144eb924113a210d439b84ed139e1d642c789dd0ed6430c4ed85f11a42134c24989d2807f00e40128027073a41fc4e587550e8a275c92089d1086a1cdc394872b09da273c3ac858f13ba27345f6840310ba1dac861888913b617b42f887ff13a601044ea402780720e7401f924120fe1d6427687550e8a163c39587290e6e009c51e8a5714b62944527804b009a10049e38d8c809b00e451e8435149e1dac8618a590bda17c435f8a5325360522025ca550cee03a2013c5e3099e00e4025839d0eb2163c2769241009a009c1cf832d13e228b4517834b042a08849658a32809b00e41ce87550e8a0094026404b873a1d543a28039004a012c026c4d3091d012e2f183cd237100fe01f84a100720e7483f84ed008a10a402589a30d860e7483f804d0e3a25c4234404d873a1d6401c8613127e005a025c03f008a0e743aa872b0eb21d14276907f248200e40a8804d0c2618340258aaf14fd012e25080cf0852013c29084f50b9e012c2f88051086a1dac533902a80a3298c53d840319d240e2027c9df01ba043c08a8259160a27aa026c0390942033c0a88429009a2a0453e8a67086a33a4816404d8942140c6bc8cef19d240ca025ca6b14ea297c53b80cd14e501161ce80390fba005a01fc4a100720e7401f924120fe1d6427687550e8a28144fc89f30b1e27dc39587290e6e27fc5f6843508062174861876b111217b42f88a030ffe27ec4fe80418bb21afc94d85ce807f029c01c803f0eda279401f876d094200e401289df073a490483f87550e8a0cdc51a83b3091e10d433f8a0f1d0500fe01c89ed074a277c21d4039a48200e201dc4591a6d00e601289df073a41fc3ac84ed0eaa1d142c7872b0e6e00e41d383a9151e2c945958b230662) (ReplayFast.packedGroup 6 0x6fc8d8822f020233c489e81651a8e3c1413d8ef0804730c45ae805318fe008c0668d01048603840268cfe80a70ea453c4035804a31fc01a8053019a2ff453c808f0112336c09d924119e214940468d510d8e08549ab840100c502366788cdb17fa29e45ae8bb304360eb2044c0e70069014e67f8c7f006a1d1401b8fc919b500d65ae91870046025c5d98053012633fc5ae8d010cfe110453c803518620ea4121806717fa0f4c046808880cf090c33f8067043e121a01ac09319fe2d747c48bfd043e3e245fe8a79012e2ecc029809319fe2d7468089ad006a202444487fd0ffe101c6658cdb290a030a01ac9df18fe00d466d834d019204dc5734097812633fc5ae8d010cfe0874983888d0fd229e404b8c3113be0a241868c7e812f0ea476440539a02024c67f861d012e014c5d94097811e1b0c3648d050172332a029cd01012633fc30e8b5d0cfe023c2209307111620dc04b8d050d82332c20286ab08da140421a8cf100a616ac0b04097a60e22343f4821d061e02560128288812701345ae8a7900f2340433f8441012a2a249208092812b2d746828c7f0626340435c86c71a061bd419086cf2009024e5ae8d010cfe4f24678409182760b22047ca790b2a49046784055809a4c9a01bc04b264e00dc65887c51996490467882b900aa3402025d3272362023c02584010812332c2da8720811f2d7433c8cd480974c9c8d88cf10a4a023c2a3885d1112012c9e18d00811f46c4678859314f1012e8d88cf10a4a1d148de858f15e20914681403797fa00d65ae8035006e32c4203868516e2036a01bc21f236233c41d68a78806b277c1cf8c3080474c9c63f40199b3e379432e8e00801f19e49fd400d809602fa002c29d0162003a001c01912c2257400c8003128a16c44778005121601348de895112aa038c78e93068007006400680930122232409c81b30f921f2c42d8003012e431c928894f267e22e44a54019800a052400c876d120900660488095061a0abc00687f70f9e4aaa006c00311b61db44704005801a000c0498097012200144d588e10032264c29381b08033001400188e1001a26ac0498097012217840a189a10a5206c2002c005009a1db44b0895c800b00340118019006a023c3b68093012e02444a88005006d023e04980970122170c4398849079e25b42f0876d12a24a244a240358d7a1db49eb8942803300d404980970032228443a808f24a2170c3b68037928a00dc4a5408f801a008e3b6894e803300340498097012a008c04786990d3a00644aa804d237a26a42d892511321023e0498097134e49442e185bf131e26742f681408033024c04b809524aa1a744d2895524a21d1400c40238006024c04b8091012a21dc3e8808f0046495434e89550e8a4cd40d98fc9016a2832047c04d011e25643b789c2811f1b1c04b80950d3a25541e792690e8a30ac9db8623090a178493f8b7514c900de2f08142806b000c3b688da801b003401a892f1ae225844e24035879e0d0c103941280471db44ac40199f92262a006c76d079e25844ae85d927dd001692884092521000e0498097012a000c1eb8865000a0b0c7a183d728a6219416190690bca37ac23f8093012a00346688afb0936333424e80ef1166186c01a81b902ea16d47a38f4500323baa006d45320d20f5c43282c30bca37ac23f8093012a068400685c90b96512c30085fd02ea3bac7a3809501263d1400c8c2b0b6a24644aa86f51e9a3d3c2b78ce30cae26644be899d0a8a1504171401981260254a4a8f4b26d6110c6b188cd12c6060c47a8f4c801b179416780b307ae023c0f891b3037214e401b823d01c90016a2990690bca37ac23f8091012a00343c58957104a00642e685cb279639b491a8e270ae2001200cc957104a024404a8cd115f633347318e690c36110c2da88f512c5003600689b507ae219415f81b700860392006c1f303e20f5c43282bf0bca0a5c0b58ba10c3622cc2da80e505b6426a002c94b0ede267a001c14707c200140848003028e0f5400685ab05b645aa006c14707c22aa4063800d1fbe1172006c0cb08510016001814707aa0f842f28c2b0b6a052c06b800d18ae03040dc85e518ae025c0488095000a07cc18a80191cce349c9808023031239747388267118503062da946907ee186c9fc88f90d721cb46974019812e024404a8e851cd651a41fb86a327f2186a006c1471856052c06b89550b6a11041ea800304fa0f841a185e50356024404a800d039a001491b8019018239ac3518fcf1af6397c747865d1d01030604880950182398c71586a31f9e05fc72c88c30486231a060c545128a1db44c94019812e024473e8e851c5a05fc08b400d8b6a06ac060800d0126025408181b9003219b474c8f4d1e8a1e9c6b140198182003404980970031052e0a383e10213419c35d86c1021100667ac8d6b1d361e9c7a94003828e0f8400c814b0006070c25e81b71369052e00c8147029e0f541f085e50066032c21486bb021305340a540cb8c92490416d8aee803306dc00c40c792821db44bd4019828e00647ef83e10126024404a80c71c6626d471b8d1703e61a8c7e780231c6238e471a844904ce059a063c28f028e00647ef83e128721b0406381b70386024c0488e371a2e38d430c87fb0211031e3609439038606dc04980911c7a38dc68b8e3508be)) (q (ReplayFast.packedGroup 6 0x1e406780ab0b2e02a4019405581de00440ab809d026e02342208b4d16b2165c20380551d9e0e4c017842881df013406780c5164d033e0088157013a04dc046844100f202ac2cb8cd881573f7c69f40a98eda00d2046c0110b62055c04e808d0152186407740a988823f7a04ec011156249045f880ab0b622f9c99f88610f76027405440aba6c200449208bf10b2a2ac45e18165019e16c429880ab009a46f45fa8bf70cee3cda067c02517ce061c0c640ab80222fec008924117e22f0c0b285950ea6328c3a2867b17ed02a60128be7030e04a2050c21f01f1027603c8b0a811b04dc09d8ad28047087c02a4011802230ac0548023013a3e240508011015600940468c1518f239240678243025601d4079c5b516a1033e7c480a1019e2ec461780ff18f9028607980a081ab1dac06a40f3802216d4064c51b0d861c7418e8d22816f009410e91d6802302a4011809d0046032407980ab020200947c48039015201e40468ac3017a30542038597027202dc2a78c7b10ba218444487bb217e063c5c5816507a61ac435e8c6b085216ac0088dd6820300e405480230d0a0272079c5b101f503563b68c7c819f1dac01140ab80461db459340a9809a0286011808d25e502763b68c7681372a1c09d8cea81331db405e403981364cbc04c80390572045a04dc0cf0133026404d80ab01e5026e0b389af015223cc050809b069a04dc4d1409b815602a4405885f01361d149208fc900660b4499f89a28137026c04e40ab8eda0272050c099042a087c9ee80a08153027401c8108813b00e465e874514ca490401c8cbd05a2059c4d7809d1896028410f82d113461d247e483ad194d02764d1874913be26bc04c93dd26ae46f410a8fc90802163c653813b0a4a018a01cc039009a035201cc099013a00e42f193ae8073028404e81670cf200947c4861d013202a46508c4b184a330c07f8b9d07a635c401a89a307c22e645678039194d02a6050809d02ce19e40128f890c3a02643b5876d10e230ec606824301564ad40958883111a01d444787e90d160a1405486cd0ec60c241e681010bc21c6421487570c1204c2055c167013208745c183d31ae231044d18b9907c202f401c8aba813b028404c89af01561db404e8167004a003c446880d069a268c09b80f39e462aea04ec09d135d02ae4d780a101560094050809902ce003c446880d1e460d344d18137159d027605580a0800b02741e783c7000902a69d780999b6e21c436180990152040c25d40a981e63e240548c248133026408bccbd02131db4622410382ce00946db8871009a028435b80ff188e03cc0b38db710e23e2404c804d0142312c6068081188904067c4809e813336dc438875d01e63e241998135013103ce07989ae81331d1436186b70eba3e24199866f0e5e18bc04c40fb8ea61d643a382da81e703ec625875b0eba03cc050932b013503ee3ad875d01e602849958cc281e703ec62580f313be0e7c61240f381f6312c66180f30c6e03ec5ce8101184a39444048889065a0d0c3a58c4b0eba1d6c7b686b7194233048fc861f1fd2329c20081ed05a2391c29185b10abd04061a180f301f61d2c5ce8c4b0eba1d6c3a4810110e23db465081670ea6163c4d18641159e0acc09b8f60820336d407dc0fb0eda30ec360809a81f70d0c0798213004a1dac43886b70eda311c07d92db0bde222c446813310be20344d188cb124602f207dc6b7188e187c25086370eb610043ab81ed0b620b448de85db2696079c62040f9804a2312079c75d0eb64fbc0798cc3189503ce3ae875b27de026a077cdc9102a3b92072c04d179d038e3b780bc81c30f6c85840cba09e415c2dc8f5a8033239400c40c98eda28c2063c76d16a5030e0598b0681831dac64540bf823233da05ecc67006728b40268c61017e318c591867900661b0c9208c5d018235c405e8c6918be304480485f1048605947ed945b1e0903069208b23009a31845e4821f0182015e02b88f881833174516804d18c202fc631867900661b0c61e8079086a3e4c6e28de4806700940268c61170e030c5e48221017e318c5918237260e03044468c3d101a0d34516842500f20f442f2903500663f7c3938d7c818701345c38c61017e318c59180250cf208749838883111a223c3f480c1187a3e2460882430d6a1a3c9c8828518ba114c18483cd06661f1409a85ab0852364a060c025009a2e1c63080bf18c6226c2da851b182203cc24040bfa37a28b499a874500262f2447c8c3d041a31941ce804d18c22c8c53280790d0a087c98c888d0fd20a241438309048219ac6328f89179246f42c78025187a01346308cf90c821c9c21285ee8173527c7c840b5804a0dc2059c84b178102c619c8fcf05420f941cd407f8eda33aa001c003062d01ee03f807b172a0c4c58140ab843e059a04bd22304a9002e00581f481271db461c4083843e020a047c76b006902363b6802281133fe44b88de480cb37948908eda80ab009444340539112003a025c10b090100d601a8023006f3f2460484ec806b31fc01a8cb119b6012c02a8cfe80473e24066833300462ecc1e98c7f006e5144977939905aa1b0c988403780462ecc1e98b5d1862014c6808243000231fc01a8cb1135a07ac0448cff006e336c05580f900ca03ec14d408980462ecc5ae8c311a02090c53c80351962) (ReplayFast.packedGroup 6 0xd6c951805f0eb213b4467838f1a4a07bc1e48c05057e0a7c1e24049a4823e2417482db009105d6890949f008505ce3ac80fb8ea603ec604415180f20252044c07900d100e609380890071039e0a880e682d305a40a5815f1b7905a60b48dc282a305446dc8159201505460b081511b75004608c8bf3002105c6855836082df045c2c5416d9a7a3b840a58ed481d700941a640e7a01a36f40ad9010807704ec01d40c19bfa33cc6b9409b81ce026c20d851b018209c4075867d16a903ae3b78c80818303ac3b78675018103ae0b680eb191105b63b68d0f01d719e4586403b80764c8c104409b813603ac480811f1a1e1db464440eb8112051c586409b809a026c054814701d5026e04d8143120105ae3b68a8282d3056480d407d888201f20b3c4410b3d00e6235803882c711bc01c4161888600e20afc44d00710576225803882b7112401c4159889e00e20aac4530071054622d8038829f119c01c414b88aa00e20a4c451007101e603c8038828f19fc01c41438d0a00e20a0c459007104de2238038826b118401c41318b2e00e2095c445007104a62ca8038824f10d401c411f8d0e00e2008c5d1002104662ea8010822f17f400841098bbe0042083c5d90021040e2998010800b1ae4002410186b2047a07fc0250a69004e3a8801281fb2a8401c40f9879a3bea034c02500d101b6012806c81df0f340b640eb8e2e2d8a011cb53163a008c58740d58a363b72068c749245a1d4a067c469007102d644f8038802b08dc00a40ad8bda03aa054c6770071029e2f286b70ec2146c12d85af288222d40e2928f22be4984129872f11ba1ab2050cce504862d4a04dcc810eda3422041c403007102062c8803880ef04e499f85932175009e01c8685043e10140138f8d20e23622013c027043e00e43428405094218dc7c685b10851009e01c802708a6087c3428f9a804f00e410f86851f25008e1a183af153621bc2938525002222e45ab400d8b6a00e42d8858f004a0204013800d009a2a1c586809b00ed00362c785b5007202042d880270b5610a40508083004600345864083927a020c538400d804a16d401c85b10b1e04ec44382150082190442283cf02ae184c083800c814300942da80390b1e2d8c53f807902764d4a013c039004e100c669804d199d02062da80390102100c13640818e02123c0128adf027616d401c858f00ef01e49a94049879a0ccc95180491df500ee110834c801b0034489803b1a79003603b8d4280071dbc000c025015a31b4592800118263e245e5821f145e00dc06780bd113a00e2000c0031796000405487c518e5000e1b28b25015202b463689470742202440188890fce224c4078c75011a02fc983873d043e19e4121868b016a0a1c14282e70db60f7c07e80028003313c0548c73015a31b40688bcb1f1203345928c75182602fc0b4824300022e2410e80a101021f944488c71050a1a2c35b83e106121b343b18ac1275e0ccc1e68135001a1c6405386091cc100060548c7301a22f2c7c48c13164a033405f8243129a0f4c361800100a20b6a068c0a918e602b463680d5041a1d148de8c2b18e23f242c7803901a202f44bf8a2e819f30ac06740a1910a4c1c05080be81b3247400840d5819e2c92068c0390d0a2c92050c0a1019a2f2a050c859100a009410f874501421a1401c875321b6163c05e8a2f15b204ec39283488143009410f8885263210fc6388b89047e028463940cf82d231b410f8025019e004406a8133254202f409d8a2e819f31b406780bd01a231b40b4821f004a03560d280be819f02fc10f80250a4e03646098749145e227447c8038817330ac05f40ad809a31cc054c76b18e902763b78a8680cf1444033408f86ea1632033c08f0d92019a047c3fd0d76019e26e8419234611f201ac5dd0021009e49c8038802302a4008804d261d00460548c77013a00e40088a31004e02f42cb808f0c8231f2013c027015231dc04e8039002200d463e8503029a314201ac0a9164e00d404e8011015a02a4518809d007201e40128035182a2f341db8067266a31e2013c0a918ee00d460a809d0072023c63e8b271462035498a8c6b02ca03bc20084050172314401380ce81df02a4518809d00722c9c06a931518d61654008904d0dbe2e2a06ac09d007201e434280a9002202f42038597209a11bc5c5883307ae221442c8ac926b61a7c2f58c7a819f009401c8079076e3f7c6a640b9815228c404e803900220f5401282db164e0d8c1b580791a7602f201ac2dd01522c9c04e8039146201e405c8c791f122f3405e813b0b2e008c63b804d18fa00d436980cf0b563f7c29b8d3f1bf64b4499e824b0de9033e0548c79013a00e45188b2700f219fc6358fdf279102e605482dd017a02e463b804d18fa027401c8b270d0e188c7c48bcd0e9228c403c813b1fbe350c54292d1267a2fa205cc09d1f1202a45e68039237a2c9c2c78a31004600dc05e409d802200d406a85b503e6049a046c745019a2992044c67b007101562818038802300440548a308067101c01c4011806600e4008805680674904019805515c62b0c2208add086a0234570804d15ca19ec54a807906260222046c08d00662b742ca844100aa2b8c21a809d0cee2a5403c821f0172379202ac08d237900ce0198011006d00ce0088157013a04dc046844100aa))) (q (q (ReplayFast.packedGroup 6 0x7c02540539f120f3404f404b80a6012c03e85b51faa414413782691be242ac7fe407d9f1230ac977404b9f12012c2da8c2b1f2e09649cc825701ba3ff4010827504e6421c6fa404b8b6a012a02dc05b1fae09ec13a8d9900e344f4087405b84c6098412e8df5227a3ffa025cf971faa098c828401f807a011c7c48039003e0d641ab804b07b2027c94a8903117a0444052404b80720d64025805b1b963e1489e8fed04ea409202dc04b00720d5c1ac8f89174a027c8528d991b06098c6fa404b80720d5c1ac8f89013e012c7b1826f1f31012e130827b1fad007e025803d008e007c029403b80b6366200fc0431f120f3404f91470076366400f811100b5007e8a38f89079a027c6cc801f00b736c41348df480773e2419980f900b6077402183cd013e163c0c18d8f0112007c0fa8e730bca01f430d87830f121eb441081670ad215bc01d80708113060c07a8111174a01f43c187890f5a20840b3856f00e33f2c1338fed11823af2025c03d008e014c7c4807106660f3404f804303d63c048a38d5704ce012c0888f0880e33e2401c8359117a44fc77c8d5704e609846158f0927323c02025cf8906660f3404f804303d63c0400f82671e1100f602380531f1224f40258333079a07ac01e83d9174a01c41998f8925d603e4481800b1d2e06246ab407186663e240bf818303c203e4481800b1a7900f67c483cd013e0ccc49e929500e200f449e818302fe3e240ee800b1b3234f41b681b702422c54a31859302062c5a01ec93d252a3e241e6809f066600e478081dd00b638bc0058d57031203dc01e8e970fb20d6448187851df204443bd8f090556088a005d0890216451c00540719e3605fc0c18ec5117a372a025c071127a014c7c48333079a07ac799808907b24a54025890306c23b7c45f817d1be102267c4833320462e9492081e101f247dc01d81bd0c3501c62da805380921d1c0578038808f1db4023802d017a2c1c0298157155a04e43b58bd5009a226c5e781431dc1014e023802d017a2c1c8a7804d11362f3c09880790066050c0b18833110a2b2499d8bc720d22db2023c3b7007100ee67383d1031500e6012907f007240648088155025636f491e900c807300e4806901b026e404201cd08502f236f2015c11f028e343a011c5b301a5006e4838b310036008c0bb802b16a64c5416d80c50d6e0142015c023127a14fc01580e70b2646c45ab402b8076038c5b1802b0072008c7c48b531696039c6158b650c3a2c7449e8333079a15540f5812f0e8e2d5c0b286671e56196c781403b80463e2458e802b0072038c5a98b631696102449e8333079a07ac792816524822d5a011c01b00562d2c0718b6300720ebc58780230bca011c581807101122d4c01d8052811300ac5878039011101c6071801b16c600ac5a58b0f004617940238b0316620ebc6158b6500762d4c05380c48077038c5b1802b1696102401d893c8037006c03880ad16a6038c5b1802b169610246158b6516622c3c1d78039127a00ec3b78b0301922c32056c01b006d01c6015801b161e00e40388b5301134c545ab893d025206340c74071803624f40158b0f007202240c681310e8e063a00dc0e7166201c45a980d700360312038cf89163a30ac5b28741005624f40718b6300722d2c204924116ae14942c9816500e2038442b8b0d10c6146c0568576807300ac5a5858f0b5616d42d8893d16ae2d4c041807110ba222441a8849022e05845b1804d0d7218945868055095600e42418b650d5a1d149d2933524fe08ca0b0cb3102c22d9410680c4822f16ac5ab85b116a614942da858f00562d2c5b380e316c6341c0548b650e8a0ae40448b0e81c7045c598402b9662045c0718b0f16c600ac49e40e3920e2cc4073819116621b040624053a37a2d92011c3430942038c5a98409001a4d84011402b829a2a6c483805324220cac1c589750a2600aa029c0e316a60094019813100a5064602880c4831f2d5c0128bbd163a0edc576418d8e9202245a980e3868600da044c343001a1d4a029c34306ee00bc43f401b8b6646f42f0851b152e1ec4953400981322d4c0448099185a00245f780e319d60134046818f19bd00260448099185a06440298569017a05dc16d8a6918560594004801b06de204440d876f07da33ac184830d12422e9a00dc17705b616d44ca83d9252a0e2c19581dd0036147402540c78d8e05dc16d822f0b6a4a62044c0bd018e319c44d804d1f12277c02980bd109a03a40a180bd01322fbc5348089043e005c9ec812900f2069a08bc04d0189014e02980e3017a1db466f804d19d5014e02980bd24b646c40734053831a497c2d5809917de2d4c3f6821f069a46f4404805319c9040e2d58747020e040c08b87e0831b02f41ce89df02ee4cbc0c64191873a05dc4ef80bd185a0e7c5f7418f81e233920c6cc29073e2f9206dc0250066036a0c3c7390e7602fa0b0c0a90999050691681611db6050476a4161826e0584770418582864cea0c0cfdf1b1105ee0308a0a82d305a40bd4135826a04dc6ef415ba08a056c6fa417b9b7605e60b49015029e4042048c13b0122069a01ac035023105de83f80e682eb0ccc48180f881cf4904024c2db01ce01241e6833309da12142ff40e7a4820b6c951817700921d6401281751a4a039a0bbc049079a0ccc7c4924105b6) (ReplayFast.packedGroup 6 0x321a009c01300ea410c0a78de2802741546fe81592095002e5b588f90026078c396800a8027004c5a840158eda005200cc1272091005600a86d30d9a00645868b11009a3e243a48b290ea618742c7889b0152490401b8d13000202f43338b208033024405e8077028e0064369802317aa28e409d807900ca049c04d4023812202f403b81470d9a01349208001024e344c21480232059024603b85b102e501de44d807680e72f3c0398bc680ef005436986550d9a335c03b8c1c8033005436986550d9a3e2466b8a15183a1adc38a900901aa390403c8018802b005407380150eda1b4c0488b0d14720d9419983cd00a607ac12186cd013a195c8d8800102ca1c7a04ecf0502ca026a048c0150eda0d9436b804d236200040488a3719062cb40b282430cf20ccc1e6805303d63c12048c6cd00ef1adc72040158eda024436b86d30d9a45345ea86b71c821db404886d317aa1b5c8a686cd009a2f3c35b891f06ca195458380c3002a01dc5b64015815201341b286550546087400a409ba482000204bc58f0ea502461a1808f86ca016203bc6b7075649741e7829d00ee339c39787310e520c6c0a240779b7e0eac92e829d153e1cc456b4011802217849dc4011917a0042012c0250121013e01280768027004c027408b804a037a031c02500c50226604804e810f1464027407d804a10fa037c025276901ae0128bfe80cf009481b4061804a0fb202ec359009d016e0128344806b0dec02740118022019c20884f326de1d4c3a4811302ea0162008c061262a012402d8035009a108402e81c5082e44842ab8011016a1844082806a80231784037801080bb448419591ad0169016e0db93da806b448405a805b2242155c08984b301361844481805d0069016e89093150092155c2f084ad02a606dc08c805b0c2201ae04d805d819603040aa806a80b7448405a4059876e013a023d1bd0c32013c3a288f91fbe02bc01b8047019e10a4043848b009e46f4023874511f23f7c06780af006e021c03e85ab036a22a453280bb0162013c3a288f91fbe011c05791bd006e033c532808f25b247a402e8429010e01f404485ab036a22a402d80fd00b1022619090c52872455a043c04f0e8a23e405791bd006e3f7c067805b008e007c21486150042133c4e3401f803e021c0af814f1a71021e6a181591db501f6834842880eb057c0a58df280b3123c18282ac808f46f4027804d0e8a02bc01b88f9008a011c247804d0b1e319c028c02500b1011e0268b2e808b01348a7403d8eda3232010c04f02ae3024151805100e201d40228321007a031401082371d3e1dbc0234021854623e403c8d35247a4dac043808b293e092c177802101ba0a82022c07101ae013c151804d046e302447c807500e201440ab830d00f2011474f89711a6100f6186803c80eb01c449e830d005a086c02882a302ae01f411b93731d3d01c60278051181202f4038893d005a015c03a8a3300fb0134247407580fa036a038c04f004a055c02880bd00e20a8c1db8075113604c456f8b0d009a08ac15e903680eb013c0ab8051017a01c41db821b113600941a6880b10be02f409890d102064c4c0004071809e30241db8b0700e2226c03c81310156350c0a0923d1da501c647c804a80a303a4028406ba07a412c2dc8f5680bf04246f5405980f20242028c42500b2046c05e404f8eb216d47ef87590c3200943ac85b502d1011e2eb813e807b0c4458640398ede343a00ec039003a011c00f9121009e16c4057815700be01442a9803d038a121202fc13502b5016e9e78553025a05ea028cdd52066052c813404f803a03ec01c40478e8e013a01ec3dd06a20e0201dc09d1475008e019808318a5007600e8023014e0382011c01f117a2dba00ec03b0046007201dc03b00a2007c01c8359008e016a00ec03b003e014401e801d0072040402dc05b1b0500f601d801f00a2007401c913d020200f201dc01f0076429406e805f00d62b54615825480d701d401c405f80d6007c01d85af214a03748de82588077007c028801d007251fc6c1803b00be01ac8df939880bf017c61582f7273209547c48ad480bf007401c947f1b0600ee6d882751be9007601c84f3007601c41ac805f040645548a386c71bea192c0928123003a4bfc5ec90e680e301340388df51b0609d46d882f706422eec1148d5105a501c601c807100eb3e241ab809e80e3429406e944f076e2b540928123107d00ee01d805b1ec63e646c1826900e100ee279804d00720d6403a8321228a513c01d407588fe00e41ac84f302ad014603a8088803b11f41ac820328fe45543638647082601443a28651150a0f5c00e89ba80a3080c02f92ef012e1d24542401f9dc2007c02880ad009a006c0698ebd014634f4137827b1d623a9c17b82371f12243a051c0511dc2007c00d80d31d7a2af48b280a3021a45f4758826321563a9a028c051015b007c770801b01a63af407680ad007223e42da872d0e92120400583b680a31b0c77080a300a202b200fc0c9003e0d0c05680e191b200e206bc76d0035034e14082751a7a451c75340b9a48202e2064c0ad0b66178436c8560815b3b8476a816d029204dc76f90851d99029e00d8343003d02262da848080fb23e40a1404b823e2f540a180e4808f00e489e8359007b016c0878f9904d23d8a00fc047007a)) (q (ReplayFast.packedGroup 6 0x3c0a68000802b00542da893680271c0400140018026004405e8007000a30ac8d8889b000230641d18a348027000c008800f017a00cc00280130036008c00c8015237a109400e86131089008e00786410037004405e80070035004e00880bd000e004c00dc58f026246f451a401380221404214800f017a00cc32080130033004400280bd045610940334013801e1b0c00a808d0026033a00ac011017a00cc003800516562b1c0a1808a801f001c0238c80800f023c008800f017a00540038005001a305c3a480191465003e006801b001e001c011876d15d1008e6fb80228037006c003800d004500960988050803700443b6804d0356002400a8007000a022453f8019812e00640124015800e2cbc00a801a801f000c003804d217a00440108011000e0014007801b00b21d24001804d177229fc66f8c87008204ec18680eb10121f9c47c814702a100560268716801f1db4047802b000e0014007800d0456305c3a48035146604ec075880b10be24ac04b800121a216ac0b7400f801a001c002822b0056023c60b8a33027603ac405885f0e92025c86880d8800f004400380bd0eda00440028007002a19e401b80bd001e2e9c0788069185a1d24534801991f201e200ac01116a5003e00880bd1bee4b9a003c059001e001400c813b000e4d4400a8a051bee00ea00aca3b0cf20c3403e9307103222343fc83d106723e2c14583c307b20182007c059000a006409d80070c6e00a40168237029a1db410f800f111a203402d87251116217c33c80150e72197c51584090a8e226c0aa815d1fbe009c6c1402d8052001400c813b1bee123a014c005003204f409d89c880330014003800f000a001c10f888d101a03aa003c005127a022447c80a9006604c45514005800a1db400d80052266001c0268030800f39548a78011008e015c0a1802917de301c019861d000e00b4098866500222fbc100854f0031001e008805700522fbc01980051702001c0a1818526ee02da014c76d0009006602f8ab6802703444c0400780f200b2002c00718562c1c003800d179e00145b68bd10c3a19e49838883111e46c45eb818700ee198444d80b2800f001c5e7800d809a000a003cb07009600142578637046e00b403c8180800b01145eb8bcf001a453c1068bd10e72005400c802900222c1c5e7820d17a219e430e80bd000a004c42e88891126133431f8ea90cc22f1c5e0826120d2001c556802d02ae25c409c8d42800b004405e87530e8e00140004029801a453c2da87530e921cb439486eb0109006600880bd006610242da8937178d00368a78011179e45345838057028602f4019935b1116217c00991bd17a22f4c0064013802202f42c7820100be2ab42a7802c801b00445e78b07028602f401986c326b6222c42f8883111e187c7548bc10e921d4c01683cf0b1e153c3b0820102122ab2003c0110d862f3c58380bd0e9200b43a9871d01a2163c00391b10a2601cc0004007802219e432a803300f2376c8e9842909921f1a002c0810031000e2478b2f000a000c09980430666001c1e680e700a63e240f585b50051001e7c4800701dd0016008914f000604ec6334003807a1dac0088047002600f4006801b000600bc6038c030cfa00148a686f50d9e3ba423f8156805f000c00d804700260f3c01e8f8901ce0ccc02981eb248216d40638cf51a1230cc33e804880070044023803d002600340018089180e2fbc47c8131005e201c5f14003807a011c00992411f120f3c19981eb00a6039c2da86b10006004400d8683009230d46168c270b26201a024c01102ca3cdc7828593014100f6006914f007a22f48a38042807b004c199803d07b226240298b0d03fa012201ecf8900a62c3401e804903fa03ba024c4db00ba029201ec3331f1200f45d290a5117e010a01ec01313120a5c841803c8027015407380110642012400991b100c602f4000859300ca006c03d808d0b6a322c33e900080cb1dac00940638ede004a02ac00d229d01260068f89229d00f645e8eb91d8e09d48a38ea0802700f444d8012807b003401e8093001a490402a8049229d0156008803d248216d447c808906422c34029808700c6059402a859300fd018e92088ec80ab3cdc78582691e0500f60089241017a2f540008f89009203340298087161a164c60e85b521ba3222009c00d24820124884400d80220d0c02a80bd248200042928593007a1d2447c8065161a00345c980710436018c041803318b22de4642400d802200f40328b0d00aa1d2447c80bd248200042c98525001a01ac64286c715121b1c3a4875311f20f3c93488cf0c0e041c2f8801280d7004405e821f0066018a032c76b001900f60068055007a368202ac76d001900ae0088098801b490401e800d183e3244000874900a900360088c67007a0d0c3b78cbf187214942c987490ea623e400d800d00f200bc00d8bbf00f6086c07580631012100401987e71a1a0254362935700550156008801b017a0d0c47c875300aa1c8c0328b95001a03fc0388b79190d019600880bd068600bc00640558022047c03c80bd0b2601bc0368833172a00bc62d808300aa058a01ec32d007a004405e806b013500f60088c6722f6202c42f892b007a45ec405885f125646bc2d5803d8ede23b201bc0090023083c2f085b10022157a011c03d1ab6) (q (ReplayFast.packedGroup 3 0x1400380030017004400485b501aa002c47c801323321cb400740138ebe0f5408a8010801f004489e8170800b1db4004800f0026001444d80b9023a30d2009c00900263c8c00580388023004400140138012003c5418f89186a2bac02791b1017d0046079800981ce00340238001000e00243b6800e80130004003816b026200440018641001100460038d090eda0002007c01119c9002600180110012003c2148001006e00440108157000a005c019800502763b4c0a180d68013000401f80110012001c0028025008e2d7a007c003008e004428a800719f225c41bc8157003d0006023800f002600040038c89002a) (ReplayFast.packedGroup 0 0xc0058005001a0002002c0091856)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31079 : (runProg 6 (evenMask 217) (s31079,get4 s31079 0) p31079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h93 h96 h99 h112 h116 h124 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31079 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,(R Z7728 u116 116),(R u1 Z3 1)⟩,⟨(R u1 Z827 1),(R Z4780 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,Z5405,Z1712,Z1712⟩,⟨(R u112 Z2431 112),(R Z6883 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z165,Z3763,Z165,Z165⟩,⟨Z989,(R Z4895 u76 76),Z989,Z989⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5638 u96 96),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2678,(R Z7018 u99 99),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z344 7),(R Z4180 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R Z5070 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,(R Z5831 u127 127),Z2030,Z2030⟩,⟨Z2878,Z7222,Z2878,Z2878⟩⟩,⟨⟨Z554,Z4536,Z554,Z554⟩,⟨Z1377,(R Z5207 u127 127),Z1377,Z1377⟩,⟨Z2234,Z6800,Z2234,Z2234⟩,⟨Z3333,(R Z7529 u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3633,(R (R Z7780 u99 99) u116 116),(R u65 Z22 65)⟩,⟨Z882,(R Z4807 u76 76),Z882,Z882⟩,⟨Z1755,Z5443,Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z6900,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z247,Z3808,Z247,Z247⟩,⟨Z1072,Z4925,Z1072,Z1072⟩,⟨Z1924,(R Z5662 u127 127),Z1924,Z1924⟩,⟨Z2751,Z7086,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z418 65),Z4271,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5116 u84 84) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2079,Z6722,Z2079,Z2079⟩,⟨(R u57 Z2945 57),Z7266,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z632,(R Z4619 u127 127),Z632,Z632⟩,⟨Z1396,Z5263,Z1396,Z1396⟩,⟨(R (R Z2268 u48 48) u60 60),Z6817,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3388,(R Z7571 u99 99),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R Z7823 u99 99),(R u1 Z38 1)⟩,⟨Z917,(R Z4840 u76 76),Z917,Z917⟩,⟨Z1818,(R Z5590 u96 96),Z1818,Z1818⟩,⟨(R (R Z2585 u54 54) u58 58),Z6946,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z302 7),(R Z3895 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1110,(R Z4982 u96 96),Z1110,Z1110⟩,⟨Z1959,(R Z5704 u127 127),Z1959,Z1959⟩,⟨(R u126 Z2812 126),(R Z7126 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z462,(R Z4423 u96 96),Z462,Z462⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5135 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2138,Z6745,Z2138,Z2138⟩,⟨(R u57 Z3033 57),Z7322,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z686,(R Z4708 u127 127),Z686,Z686⟩,⟨(R u93 Z1490 93),(R Z5314 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6845,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,(R Z7598 u99 99),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,(R Z4862 u76 76),Z973,Z973⟩,⟨Z1834,(R Z5611 u96 96),Z1834,Z1834⟩,⟨Z2635,Z6968,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z324 71),(R Z4119 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z5030,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z5779,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2849,(R Z7165 u116 116),Z2849,Z2849⟩⟩,⟨⟨Z499,(R (R Z4467 u96 96) u127 127),Z499,Z499⟩,⟨(R Z1339 u122 122),(R Z5179 u84 84),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2185 u122 122),Z6766,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),Z7493,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4752 u76 76) u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1574 u29 29),Z5369,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6865 u99 99),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3506,(R Z7641 u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3568,(R Z7739 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z4786 u76 76) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,(R Z5414 u127 127),Z1729,Z1729⟩,⟨(R u112 Z2482 112),Z6888,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z190 u84 84),Z3780,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z996,(R Z4904 u84 84),Z996,Z996⟩,⟨Z1894,(R Z5644 u96 96),Z1894,Z1894⟩,⟨(R Z2687 u60 60),(R Z7025 u116 116),(R Z2687 u60 60),(R Z2687 u60 60)⟩⟩,⟨⟨(R u71 Z364 71),Z4191,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R Z5076 u84 84),Z1182,Z1182⟩,⟨(R Z2055 u48 48),(R Z5856 u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u64 Z2895 64),Z7243,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z561,Z4554,Z561,Z561⟩,⟨Z1384,(R Z5238 u96 96),Z1384,Z1384⟩,⟨(R Z2239 u99 99),(R Z6804 u116 116),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3355,Z7541,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R Z7799 u99 99),(R u65 Z26 65)⟩,⟨Z897,(R (R Z4826 u76 76) u96 96),Z897,Z897⟩,⟨Z1759,Z5464,Z1759,Z1759⟩,⟨(R u121 Z2542 121),Z6906,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,Z3823,Z268,Z268⟩,⟨Z1082,Z4932,Z1082,Z1082⟩,⟨Z1937,Z5674,Z1937,Z1937⟩,⟨Z2761,Z7091,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z427 65),Z4296,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5121 u84 84) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u57 Z2095 57),Z6726,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),(R Z7273 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z647,Z4639,Z647,Z647⟩,⟨Z1402,Z5279,Z1402,Z1402⟩,⟨(R u112 Z2273 112),Z6826,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3415,Z7583,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R (R Z7828 u99 99) u116 116),(R u1 Z42 1)⟩,⟨Z940,(R Z4845 u76 76),Z940,Z940⟩,⟨Z1822,(R Z5595 u96 96),Z1822,Z1822⟩,⟨Z2605,Z6951,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3999 u76 76) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1115,(R Z4987 u96 96),Z1115,Z1115⟩,⟨Z1963,(R Z5724 u127 127),Z1963,Z1963⟩,⟨(R u126 Z2818 126),(R Z7145 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z476,(R Z4434 u96 96),Z476,Z476⟩,⟨(R Z1312 u58 58),(R Z5142 u84 84),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6752,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7337,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4738 u76 76) u96 96),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5342 u96 96),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2332,Z6850,Z2332,Z2332⟩,⟨Z3451,(R Z7612 u99 99),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3727,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,(R (R Z4867 u76 76) u127 127),Z977,Z977⟩,⟨Z1838,(R (R Z5616 u96 96) u127 127),Z1838,Z1838⟩,⟨(R (R Z2660 u99 99) u116 116),Z6977,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4128 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z5046 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R Z5785 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2854,(R Z7172 u116 116),Z2854,Z2854⟩⟩,⟨⟨Z515,Z4478,Z515,Z515⟩,⟨Z1347,(R (R Z5191 u84 84) u127 127),Z1347,Z1347⟩,⟨Z2189,(R Z6772 u99 99),Z2189,Z2189⟩,⟨Z3231,Z7500,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4759 u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5376,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u126 Z2393 126),Z6869,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3515,Z7693,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3575,(R Z7749 u99 99),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z4795 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1740,(R Z5433 u96 96),Z1740,Z1740⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6892,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3786,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R Z4909 u84 84),Z1046,Z1046⟩,⟨Z1903,(R (R Z5651 u96 96) u127 127),Z1903,Z1903⟩,⟨Z2719,(R Z7036 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4231,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1197,(R (R Z5089 u84 84) u96 96),Z1197,Z1197⟩,⟨(R u112 Z2067 112),(R Z5870 u127 127),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2914,(R Z7250 u99 99),Z2914,Z2914⟩⟩,⟨⟨(R Z572 u16 16),Z4579,(R Z572 u16 16),(R Z572 u16 16)⟩,⟨Z1388,(R Z5243 u96 96),Z1388,Z1388⟩,⟨Z2244,Z6808,Z2244,Z2244⟩,⟨Z3373,(R Z7548 u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7809,(R u65 Z30 65)⟩,⟨Z909,(R (R Z4830 u76 76) u96 96),Z909,Z909⟩,⟨Z1763,(R Z5487 u127 127),Z1763,Z1763⟩,⟨(R u121 Z2550 121),Z6919,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z286,Z3833,Z286,Z286⟩,⟨(R (R Z1101 u30 30) u54 54),Z4944,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5686 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2769 u125 125),Z7102,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z436,(R Z4318 u96 96),Z436,Z436⟩,⟨(R u121 Z1265 121),(R (R (R Z5126 u84 84) u96 96) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2119 121),Z6734,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z7278,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4679,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1411,Z5289,Z1411,Z1411⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6834,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3425,Z7589,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R Z7844 u116 116),(R u65 Z62 65)⟩,⟨Z961,(R Z4850 u76 76),Z961,Z961⟩,⟨Z1826,(R Z5600 u96 96),Z1826,Z1826⟩,⟨(R Z2611 u122 122),Z6956,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4014 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,(R Z5011 u127 127),Z1121,Z1121⟩,⟨Z1969,(R Z5749 u127 127),Z1969,Z1969⟩,⟨Z2827,Z7149,Z2827,Z2827⟩⟩,⟨⟨Z486,(R Z4447 u96 96),Z486,Z486⟩,⟨Z1317,(R Z5153 u84 84),Z1317,Z1317⟩,⟨Z2164,Z6756,Z2164,Z2164⟩,⟨(R u124 Z3107 124),Z7367,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4742 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5347 u96 96),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2344 u125 125),(R Z6856 u99 99),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3458,(R Z7617 u99 99),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3737,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z981,(R (R Z4875 u76 76) u127 127),Z981,Z981⟩,⟨Z1855,(R Z5621 u96 96),Z1855,Z1855⟩,⟨(R (R Z2664 u99 99) u116 116),Z6986,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4140 u84 84) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R (R Z5060 u84 84) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R Z5795 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2863,Z7202,Z2863,Z2863⟩⟩,⟨⟨Z535,Z4496,Z535,Z535⟩,⟨Z1363,Z5197,Z1363,Z1363⟩,⟨Z2207,Z6776,Z2207,Z2207⟩,⟨Z3317,(R Z7510 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R (R Z4771 u76 76) u96 96),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨(R u1 Z1663 1),Z5382,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2413,Z6874,Z2413,Z2413⟩,⟨Z3524,Z7708,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7759,(R u1 Z18 1)⟩,⟨Z873,(R Z4802 u76 76),Z873,Z873⟩,⟨Z1749,(R Z5438 u96 96),Z1749,Z1749⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6896,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3800,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1053,(R Z4918 u84 84),Z1053,Z1053⟩,⟨Z1920,Z5657,Z1920,Z1920⟩,⟨(R (R Z2743 u54 54) u61 61),Z7056,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4243,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1207,(R Z5094 u84 84),Z1207,Z1207⟩,⟨Z2072,Z6717,Z2072,Z2072⟩,⟨(R Z2928 u128 128),(R Z7258 u99 99),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z623 u29 29),Z4599,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1392,Z5252,Z1392,Z1392⟩,⟨(R (R Z2263 u48 48) u60 60),Z6813,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨Z3382,(R Z7559 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R Z7815 u116 116),(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R (R Z4835 u76 76) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1788,(R Z5507 u127 127),Z1788,Z1788⟩,⟨Z2576,(R Z6925 u99 99),Z2576,Z2576⟩⟩,⟨⟨Z295,Z3866,Z295,Z295⟩,⟨Z1106,(R Z4953 u96 96),Z1106,Z1106⟩,⟨Z1954,Z5698,Z1954,Z1954⟩,⟨(R u126 Z2803 126),Z7119,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z453,Z4348,Z453,Z453⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5130 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2126 121),(R Z6741 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),Z7291,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u80 Z680 80),Z4696,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u93 Z1475 93),(R Z5302 u127 127),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2310,Z6840,Z2310,Z2310⟩,⟨Z3433,Z7593,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R Z7851 u116 116),(R u65 Z66 65)⟩,⟨(R Z968 u84 84),(R Z4856 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1830,(R Z5605 u96 96),Z1830,Z1830⟩,⟨Z2620,Z6963,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z319 71),(R Z4038 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1126,Z5017,Z1126,Z1126⟩,⟨Z1974,Z5765,Z1974,Z1974⟩,⟨Z2838,(R Z7155 u99 99),Z2838,Z2838⟩⟩,⟨⟨(R Z490 u76 76),(R Z4455 u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1328,(R Z5166 u84 84),Z1328,Z1328⟩,⟨Z2175,Z6760,Z2175,Z2175⟩,⟨(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),Z7384,(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4747 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,Z5353,Z1553,Z1553⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6860,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3500,(R Z7628 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z161,Z3750,Z161,Z161⟩,⟨Z985,(R (R Z4882 u76 76) u127 127),Z985,Z985⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z5627 u96 96),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2670,Z7003,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z337 7),(R Z4167 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R Z5064 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),(R Z5813 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2874,Z7210,Z2874,Z2874⟩⟩,⟨⟨(R Z544 u76 76),(R Z4510 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1372,Z5202,Z1372,Z1372⟩,⟨Z2213,Z6795,Z2213,Z2213⟩,⟨Z3322,Z7516,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z814 1),(R Z4775 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5393,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2425 u48 48),(R Z6879 u116 116),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3534,(R (R Z7716 u99 99) u116 116),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,Z7729,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z4781 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R Z5407 u127 127),Z1723,Z1723⟩,⟨(R u112 Z2434 112),Z6884,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z166,Z3775,Z166,Z166⟩,⟨Z990,(R (R Z4897 u76 76) u127 127),Z990,Z990⟩,⟨Z1871,(R Z5639 u96 96),Z1871,Z1871⟩,⟨Z2679,(R (R Z7020 u99 99) u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4186 u84 84) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R (R Z5072 u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2042,(R Z5834 u127 127),Z2042,Z2042⟩,⟨Z2884,Z7223,Z2884,Z2884⟩⟩,⟨⟨Z555,Z4539,Z555,Z555⟩,⟨Z1378,(R Z5235 u96 96),Z1378,Z1378⟩,⟨(R Z2236 u99 99),Z6801,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3351,Z7533,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3635,Z7787,(R u65 Z23 65)⟩,⟨Z885,(R Z4808 u76 76),Z885,Z885⟩,⟨Z1756,Z5448,Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z6901,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z261,Z3809,Z261,Z261⟩,⟨Z1076,Z4926,Z1076,Z1076⟩,⟨Z1925,Z5668,Z1925,Z1925⟩,⟨Z2755,Z7087,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z421 65),Z4291,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1231 u84 84),(R (R Z5117 u84 84) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2083,Z6723,Z2083,Z2083⟩,⟨(R u57 Z2946 57),Z7267,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4620 u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1397,(R Z5267 u127 127),Z1397,Z1397⟩,⟨(R u112 Z2269 112),Z6818,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3390,Z7577,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R Z7824 u99 99),(R u1 Z39 1)⟩,⟨Z926,(R Z4841 u76 76),Z926,Z926⟩,⟨Z1819,(R Z5592 u96 96),Z1819,Z1819⟩,⟨(R (R Z2586 u54 54) u58 58),Z6947,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3979 u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1112,(R Z4983 u96 96),Z1112,Z1112⟩,⟨Z1960,(R Z5706 u127 127),Z1960,Z1960⟩,⟨(R u126 Z2813 126),Z7137,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z464,(R Z4427 u96 96),Z464,Z464⟩,⟨Z1288,(R (R Z5137 u84 84) u127 127),Z1288,Z1288⟩,⟨Z2145,(R Z6746 u116 116),Z2145,Z2145⟩,⟨(R u57 Z3034 57),Z7326,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 Z689 80),Z4711,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5319,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2321 u61 61),(R Z6846 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,(R Z7603 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z974,(R Z4863 u76 76),Z974,Z974⟩,⟨Z1835,(R Z5612 u96 96),Z1835,Z1835⟩,⟨Z2637,Z6974,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z325 71),(R Z4123 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z5031,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z5780,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2850,(R Z7168 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z500,Z4471,Z500,Z500⟩,⟨(R Z1340 u122 122),(R (R Z5182 u84 84) u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2186 u122 122),Z6767,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u64 Z3219 64),Z7496,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4753 u76 76) u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1579 u29 29),(R Z5372 u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6866 u99 99),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3508,(R Z7672 u99 99),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3569,(R Z7741 u99 99),(R u1 Z9 1)⟩,⟨(R u65 Z849 65),(R Z4791 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,(R Z5416 u127 127),Z1734,Z1734⟩,⟨(R u112 (R u80 Z2484 80) 112),Z6889,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3782,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1023,(R Z4905 u84 84),Z1023,Z1023⟩,⟨Z1897,(R (R Z5646 u96 96) u127 127),Z1897,Z1897⟩,⟨Z2689,Z7026,Z2689,Z2689⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4203 u96 96),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1183,(R Z5080 u84 84),Z1183,Z1183⟩,⟨(R u112 Z2058 112),(R Z5859 u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2897,Z7244,Z2897,Z2897⟩⟩,⟨⟨Z566,Z4567,Z566,Z566⟩,⟨Z1385,(R Z5239 u96 96),Z1385,Z1385⟩,⟨(R Z2240 u99 99),Z6805,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3357,Z7543,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7800 u99 99),(R u65 Z27 65)⟩,⟨Z899,(R (R Z4827 u76 76) u96 96),Z899,Z899⟩,⟨Z1760,Z5469,Z1760,Z1760⟩,⟨(R u121 Z2544 121),Z6909,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z269,Z3824,Z269,Z269⟩,⟨Z1088,(R Z4936 u127 127),Z1088,Z1088⟩,⟨(R (R Z1945 u46 46) u54 54),Z5677,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2764,Z7092,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z428 65),Z4299,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5122 u84 84) u96 96),Z1235,Z1235⟩,⟨(R u121 Z2112 121),Z6728,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),(R Z7274 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z652,(R Z4647 u127 127),Z652,Z652⟩,⟨Z1405,Z5281,Z1405,Z1405⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6829,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3420,Z7584,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R (R Z7830 u99 99) u116 116),(R u1 Z43 1)⟩,⟨Z942,(R Z4846 u76 76),Z942,Z942⟩,⟨Z1823,(R (R Z5597 u96 96) u127 127),Z1823,Z1823⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6952 u99 99),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4002 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1116,Z4991,Z1116,Z1116⟩,⟨Z1965,(R Z5731 u127 127),Z1965,Z1965⟩,⟨Z2821,Z7146,Z2821,Z2821⟩⟩,⟨⟨Z483,(R Z4435 u96 96),Z483,Z483⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5147 u84 84) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2160 u58 58),Z6753,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3058 121),Z7338,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4739 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5343 u96 96),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2336,Z6851,Z2336,Z2336⟩,⟨Z3454,(R Z7613 u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3729,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z978,(R Z4868 u76 76),Z978,Z978⟩,⟨Z1839,(R Z5617 u96 96),Z1839,Z1839⟩,⟨(R Z2661 u116 116),Z6978,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4130 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R Z5050 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R Z5787 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2855,Z7176,Z2855,Z2855⟩⟩,⟨⟨Z517,Z4490,Z517,Z517⟩,⟨Z1349,Z5193,Z1349,Z1349⟩,⟨Z2194,Z6773,Z2194,Z2194⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7501,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4765 u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1611,Z5377,Z1611,Z1611⟩,⟨(R u126 Z2394 126),Z6870,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,(R Z7695 u116 116),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3585,(R Z7750 u99 99),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z4798 u76 76) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1741,(R Z5434 u96 96),Z1741,Z1741⟩,⟨(R u112 Z2491 112),Z6893,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3789,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1047 u29 29),(R Z4912 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1905,Z5653,Z1905,Z1905⟩,⟨Z2735,Z7040,Z2735,Z2735⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4232,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1200,(R Z5090 u84 84),Z1200,Z1200⟩,⟨Z2068,Z6713,Z2068,Z2068⟩,⟨Z2920,Z7252,Z2920,Z2920⟩⟩,⟨⟨Z599,(R Z4587 u127 127),Z599,Z599⟩,⟨Z1389,(R Z5244 u96 96),Z1389,Z1389⟩,⟨Z2246,Z6809,Z2246,Z2246⟩,⟨Z3375,(R (R Z7550 u99 99) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3653,(R Z7810 u116 116),(R u65 Z31 65)⟩,⟨Z910,(R (R Z4832 u76 76) u96 96),Z910,Z910⟩,⟨Z1764,(R Z5498 u127 127),Z1764,Z1764⟩,⟨(R u121 Z2551 121),Z6920,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z290,Z3837,Z290,Z290⟩,⟨(R (R Z1102 u30 30) u54 54),Z4946,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1951,Z5694,Z1951,Z1951⟩,⟨(R Z2770 u125 125),Z7103,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z440,Z4322,Z440,Z440⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5127 u84 84),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2121 121),Z6735,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2963 121),Z7283,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4683,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1419 u60 60),(R Z5291 u127 127),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R u124 Z2282 124),Z6835,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3427,(R Z7590 u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,Z7845,(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R Z4851 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1827,(R Z5602 u96 96),Z1827,Z1827⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6957 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4018 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1123,Z5013,Z1123,Z1123⟩,⟨Z1971,(R Z5751 u127 127),Z1971,Z1971⟩,⟨Z2830,(R Z7150 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R Z487 u76 76),(R Z4450 u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1322,(R (R Z5156 u84 84) u127 127),Z1322,Z1322⟩,⟨Z2166,(R Z6757 u99 99),Z2166,Z2166⟩,⟨(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),Z7371,(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4743 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1544 126),(R Z5348 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2345 u125 125),Z6857,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3489,Z7622,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3738,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R Z4877 u76 76),Z982,Z982⟩,⟨Z1857,(R Z5622 u96 96),Z1857,Z1857⟩,⟨(R Z2665 u99 99),Z6987,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4144 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R Z5061 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),Z5803,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2864,Z7203,Z2864,Z2864⟩⟩,⟨⟨(R Z540 u76 76),Z4499,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1366,Z5198,Z1366,Z1366⟩,⟨Z2209,(R Z6777 u116 116),Z2209,Z2209⟩,⟨Z3318,Z7512,Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u80 Z799 80) 112),(R Z4772 u76 76),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨(R u1 Z1666 1),Z5386,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2420,Z6875,Z2420,Z2420⟩,⟨Z3527,Z7709,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R Z7761 u116 116),(R u65 Z19 65)⟩,⟨Z875,(R Z4803 u76 76),Z875,Z875⟩,⟨Z1752,(R Z5439 u96 96),Z1752,Z1752⟩,⟨(R (R u112 Z2501 112) u128 128),Z6897,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3801,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1054 93),(R (R Z4920 u84 84) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1921,Z5658,Z1921,Z1921⟩,⟨(R (R Z2744 u54 54) u61 61),Z7062,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4251 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R Z5097 u84 84),Z1212,Z1212⟩,⟨(R u112 Z2073 112),Z6718,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7260,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R Z625 u29 29),Z4604,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1393,Z5255,Z1393,Z1393⟩,⟨(R Z2264 u48 48),Z6814,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3384,(R Z7562 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R Z7819 u99 99),Z35⟩,⟨(R Z914 u84 84),(R (R (R Z4837 u76 76) u96 96) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1789,(R Z5587 u96 96),Z1789,Z1789⟩,⟨(R (R Z2581 u54 54) u58 58),Z6926,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z296,Z3868,Z296,Z296⟩,⟨Z1107,(R Z4979 u96 96),Z1107,Z1107⟩,⟨Z1955,Z5699,Z1955,Z1955⟩,⟨(R u126 Z2806 126),(R Z7121 u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z456,Z4350,Z456,Z456⟩,⟨(R u121 Z1276 121),(R Z5132 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z6742,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3030 57),Z7308,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u80 Z681 80),Z4698,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u93 Z1476 93),(R Z5306 u127 127),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6841 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3439,Z7594,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R (R Z4858 u76 76) u127 127),Z969,Z969⟩,⟨Z1831,(R (R Z5607 u96 96) u127 127),Z1831,Z1831⟩,⟨Z2623,(R Z6964 u99 99),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z320 71),(R Z4071 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1127,(R Z5020 u127 127),Z1127,Z1127⟩,⟨Z1975,(R Z5767 u127 127),Z1975,Z1975⟩,⟨Z2842,(R (R Z7156 u99 99) u116 116),Z2842,Z2842⟩⟩,⟨⟨Z491,(R Z4458 u96 96),Z491,Z491⟩,⟨(R Z1336 u122 122),(R Z5167 u84 84),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2177,Z6761,Z2177,Z2177⟩,⟨(R u126 Z3207 126),(R Z7393 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4748 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1560,Z5359,Z1560,Z1560⟩,⟨(R u126 Z2380 126),(R Z6861 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,(R Z7630 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z162,Z3752,Z162,Z162⟩,⟨Z986,(R Z4889 u76 76),Z986,Z986⟩,⟨(R Z1866 u99 99),(R Z5628 u96 96),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2672,(R Z7009 u99 99),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z338 7),(R Z4168 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R Z5065 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z5815 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2875 u127 127),Z7216,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z545,(R Z4511 u127 127),Z545,Z545⟩,⟨Z1373,Z5203,Z1373,Z1373⟩,⟨Z2219,Z6796,Z2219,Z2219⟩,⟨Z3323,Z7517,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z817 1),(R Z4776 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5394,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2426 u48 48),Z6880,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3545,(R Z7717 u99 99),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R Z7732 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z4783 u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z5408,Z1724,Z1724⟩,⟨(R Z2453 u127 127),Z6885,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3776,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z992,(R (R Z4900 u76 76) u127 127),Z992,Z992⟩,⟨Z1879,(R Z5640 u96 96),Z1879,Z1879⟩,⟨Z2682,Z7023,Z2682,Z2682⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4187 u84 84) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1174 71),(R Z5073 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2052 u48 48),(R Z5836 u127 127),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2885,(R Z7225 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z556,Z4543,Z556,Z556⟩,⟨Z1379,(R Z5236 u96 96),Z1379,Z1379⟩,⟨(R Z2237 u99 99),Z6802,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3352,Z7534,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7789 u116 116),(R u65 Z24 65)⟩,⟨Z887,(R Z4810 u76 76),Z887,Z887⟩,⟨Z1757,(R Z5453 u127 127),Z1757,Z1757⟩,⟨(R u121 Z2538 121),Z6903,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z263,Z3818,Z263,Z263⟩,⟨Z1077,Z4927,Z1077,Z1077⟩,⟨Z1928,Z5669,Z1928,Z1928⟩,⟨Z2757,(R Z7088 u99 99),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z422 65),Z4292,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u96 96),(R (R Z5118 u84 84) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2086 57),(R Z6724 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),Z7268,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4627,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1399,Z5273,Z1399,Z1399⟩,⟨Z2270,(R Z6822 u99 99),Z2270,Z2270⟩,⟨Z3412,Z7578,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,(R (R Z7825 u99 99) u116 116),(R u1 Z40 1)⟩,⟨Z935,(R Z4843 u76 76),Z935,Z935⟩,⟨Z1820,(R Z5593 u96 96),Z1820,Z1820⟩,⟨Z2593,Z6948,Z2593,Z2593⟩⟩,⟨⟨(R u7 Z306 7),(R Z3990 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1113,(R Z4985 u96 96),Z1113,Z1113⟩,⟨Z1961,Z5713,Z1961,Z1961⟩,⟨(R u126 Z2815 126),Z7140,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z466,(R Z4431 u96 96),Z466,Z466⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5138 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2151,Z6748,Z2151,Z2151⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7335,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u80 Z690 80),(R Z4727 u127 127),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5340 u96 96),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2323,Z6848,Z2323,Z2323⟩,⟨Z3447,Z7608,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨Z975,(R Z4864 u76 76),Z975,Z975⟩,⟨Z1836,(R Z5613 u96 96),Z1836,Z1836⟩,⟨Z2652,(R Z6975 u99 99),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),(R Z4124 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),Z5033,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R Z5782 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2851,(R Z7170 u116 116),Z2851,Z2851⟩⟩,⟨⟨Z503,Z4472,Z503,Z503⟩,⟨Z1341,(R (R Z5186 u84 84) u127 127),Z1341,Z1341⟩,⟨(R Z2187 u122 122),Z6768,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u64 Z3220 64),Z7497,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4755 u76 76) u84 84) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1590 93),Z5373,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R (R Z6867 u99 99) u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3509,(R Z7676 u116 116),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3570,Z7743,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z4793 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,(R Z5431 u96 96),Z1735,Z1735⟩,⟨(R u112 Z2485 112),Z6890,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3783,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1030,(R Z4906 u84 84),Z1030,Z1030⟩,⟨Z1899,(R Z5647 u96 96),Z1899,Z1899⟩,⟨(R Z2690 u60 60),Z7030,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u71 Z366 71),Z4206,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1193,(R Z5085 u84 84),Z1193,Z1193⟩,⟨(R u112 Z2061 112),(R Z5861 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2907,(R Z7246 u116 116),Z2907,Z2907⟩⟩,⟨⟨(R Z569 u16 16),Z4570,(R Z569 u16 16),(R Z569 u16 16)⟩,⟨Z1386,(R Z5241 u96 96),Z1386,Z1386⟩,⟨(R Z2241 u99 99),Z6806,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3359,(R Z7544 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R (R Z7801 u99 99) u116 116),(R u65 Z28 65)⟩,⟨Z907,(R (R Z4828 u76 76) u96 96),Z907,Z907⟩,⟨Z1761,(R Z5472 u127 127),Z1761,Z1761⟩,⟨(R u121 Z2547 121),Z6911,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,Z3825,Z270,Z270⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4939 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5679 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),Z7096,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4303,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R Z5123 u84 84) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),(R Z6729 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),(R (R Z7276 u99 99) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z657,(R Z4648 u127 127),Z657,Z657⟩,⟨Z1406,(R Z5284 u127 127),Z1406,Z1406⟩,⟨(R u124 Z2276 124),(R Z6832 u99 99),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3422,(R Z7586 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3679,(R Z7831 u99 99),(R u1 Z44 1)⟩,⟨Z943,(R (R Z4848 u76 76) u127 127),Z943,Z943⟩,⟨Z1824,(R Z5598 u96 96),Z1824,Z1824⟩,⟨(R (R Z2608 u116 116) u122 122),Z6953,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4003 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1118,Z4999,Z1118,Z1118⟩,⟨Z1966,Z5739,Z1966,Z1966⟩,⟨Z2825,Z7147,Z2825,Z2825⟩⟩,⟨⟨Z484,(R Z4436 u96 96),Z484,Z484⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5149 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6754,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z7339,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z703,(R Z4740 u76 76),Z703,Z703⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5344 u96 96),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2339,Z6853,Z2339,Z2339⟩,⟨Z3455,(R Z7614 u99 99),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3732,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z979,(R Z4871 u76 76),Z979,Z979⟩,⟨Z1842,(R Z5619 u96 96),Z1842,Z1842⟩,⟨(R (R Z2662 u99 99) u116 116),Z6979,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4131 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5053 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z5792,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2857,Z7179,Z2857,Z2857⟩⟩,⟨⟨Z518,Z4491,Z518,Z518⟩,⟨Z1358,(R Z5195 u96 96),Z1358,Z1358⟩,⟨Z2196,Z6774,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7504,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4767 u76 76) u84 84) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1627 u16 16) u30 30),Z5378,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2401,Z6871,Z2401,Z2401⟩,⟨Z3519,Z7700,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R (R Z7752 u99 99) u116 116),(R u1 Z16 1)⟩,⟨Z864,(R (R Z4800 u76 76) u96 96),Z864,Z864⟩,⟨Z1743,(R Z5435 u96 96),Z1743,Z1743⟩,⟨(R u112 (R u80 Z2493 80) 112),(R Z6894 u99 99),(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3795,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u29 29),(R Z4913 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1911,Z5654,Z1911,Z1911⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7046 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),Z4236,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1205,(R Z5092 u84 84),Z1205,Z1205⟩,⟨(R u112 Z2070 112),Z6714,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7253,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4588 u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1390,(R (R Z5246 u96 96) u127 127),Z1390,Z1390⟩,⟨Z2251,(R Z6811 u99 99),Z2251,Z2251⟩,⟨Z3376,Z7556,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,Z7812,(R u65 Z32 65)⟩,⟨(R Z911 u84 84),(R (R Z4833 u76 76) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1773,(R Z5502 u127 127),Z1773,Z1773⟩,⟨Z2556,Z6921,Z2556,Z2556⟩⟩,⟨⟨Z293,Z3854,Z293,Z293⟩,⟨Z1103,Z4947,Z1103,Z1103⟩,⟨Z1952,Z5695,Z1952,Z1952⟩,⟨(R Z2771 u125 125),(R Z7105 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z450,Z4334,Z450,Z450⟩,⟨(R u121 Z1270 121),(R Z5128 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z6737,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7285 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4684,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u124 Z1424 124),Z5298,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6836,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3428,Z7591,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R Z7846 u116 116),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R Z4853 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1828,(R Z5603 u96 96),Z1828,Z1828⟩,⟨Z2613,Z6958,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),(R Z4030 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1124,Z5015,Z1124,Z1124⟩,⟨Z1972,Z5757,Z1972,Z1972⟩,⟨Z2832,(R Z7153 u99 99),Z2832,Z2832⟩⟩,⟨⟨(R Z488 u76 76),(R Z4451 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1325,(R Z5159 u84 84),Z1325,Z1325⟩,⟨Z2169,Z6758,Z2169,Z2169⟩,⟨(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R Z7378 u99 99),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4745 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1545 126),(R Z5349 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2346 u125 125),Z6858,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3491,Z7623,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z141,Z141⟩,⟨Z983,(R Z4878 u76 76),Z983,Z983⟩,⟨Z1859,(R (R Z5624 u96 96) u127 127),Z1859,Z1859⟩,⟨Z2667,(R Z6990 u116 116),Z2667,Z2667⟩⟩,⟨⟨Z334,(R Z4147 u84 84),Z334,Z334⟩,⟨(R u71 Z1158 71),(R Z5062 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),(R Z5806 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2872 u127 127),Z7204,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z541 u76 76),Z4502,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1369,Z5199,Z1369,Z1369⟩,⟨Z2210,Z6793,Z2210,Z2210⟩,⟨Z3319,Z7513,Z3319,Z3319⟩⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),(R Z4773 u76 76),(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨(R u1 Z1672 1),Z5391,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2422 u48 48),(R Z6876 u116 116),(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3531,(R Z7713 u99 99),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7763,(R u65 Z20 65)⟩,⟨Z877,(R Z4804 u76 76),Z877,Z877⟩,⟨Z1753,(R Z5440 u96 96),Z1753,Z1753⟩,⟨(R u57 Z2509 57),Z6898,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3805,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1058 93),Z4921,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1922,Z5659,Z1922,Z1922⟩,⟨(R Z2745 u61 61),Z7083,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4254,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,(R (R Z5101 u84 84) u127 127),Z1224,Z1224⟩,⟨(R u112 Z2074 112),Z6719,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7262,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u93 Z628 93),Z4607,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1394,(R Z5257 u127 127),Z1394,Z1394⟩,⟨(R Z2266 u60 60),Z6815,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3385,(R Z7566 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R (R Z7821 u99 99) u116 116),(R u1 Z36 1)⟩,⟨Z915,(R Z4838 u76 76),Z915,Z915⟩,⟨Z1790,(R Z5588 u96 96),Z1790,Z1790⟩,⟨(R (R Z2582 u54 54) u58 58),Z6928,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z297,Z3875,Z297,Z297⟩,⟨Z1108,(R Z4980 u96 96),Z1108,Z1108⟩,⟨Z1956,(R Z5701 u127 127),Z1956,Z1956⟩,⟨(R u126 Z2807 126),Z7123,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z459,Z4352,Z459,Z459⟩,⟨(R u121 Z1277 121),(R Z5133 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2131,Z6743,Z2131,Z2131⟩,⟨(R u57 Z3031 57),Z7309,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u80 Z682 80),Z4700,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u93 Z1481 93),(R Z5309 u127 127),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6843,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R Z7595 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R Z4859 u76 76),Z971,Z971⟩,⟨Z1832,(R Z5608 u96 96),Z1832,Z1832⟩,⟨Z2632,Z6965,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z4102,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1128,Z5021,Z1128,Z1128⟩,⟨Z1976,Z5775,Z1976,Z1976⟩,⟨Z2843,Z7158,Z2843,Z2843⟩⟩,⟨⟨(R Z492 u76 76),(R Z4459 u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1337 u122 122),(R (R Z5171 u84 84) u127 127),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2180,(R Z6762 u116 116),Z2180,Z2180⟩,⟨(R u126 Z3208 126),Z7490,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4750 u76 76) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1563,(R Z5362 u127 127),Z1563,Z1563⟩,⟨(R u126 Z2382 126),(R Z6863 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3503,(R Z7632 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z163,Z3754,Z163,Z163⟩,⟨Z987,(R Z4891 u76 76),Z987,Z987⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5629 u96 96),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2673,Z7010,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z340 7),(R Z4172 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5067 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z5824,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2876 u127 127),Z7217,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z548,Z4519,Z548,Z548⟩,⟨Z1375,Z5204,Z1375,Z1375⟩,⟨Z2222,Z6798,Z2222,Z2222⟩,⟨Z3326,Z7518,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z823 1),(R Z4778 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R Z5396 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2428 112),(R Z6881 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3546,Z7723,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R Z7734 u99 99),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z4784 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R Z5411 u127 127),Z1726,Z1726⟩,⟨(R u112 Z2481 112),Z6887,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z189 u76 76),Z3778,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z994,(R (R Z4902 u76 76) u127 127),Z994,Z994⟩,⟨Z1893,(R (R Z5642 u96 96) u127 127),Z1893,Z1893⟩,⟨Z2685,Z7024,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4188 u84 84) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R (R Z5075 u84 84) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2053,Z5853,Z2053,Z2053⟩,⟨Z2888,Z7227,Z2888,Z2888⟩⟩,⟨⟨Z560,(R Z4551 u127 127),Z560,Z560⟩,⟨Z1381,(R Z5237 u96 96),Z1381,Z1381⟩,⟨Z2238,Z6803,Z2238,Z2238⟩,⟨Z3353,(R Z7539 u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7798 u99 99),(R u65 Z25 65)⟩,⟨Z895,(R (R Z4812 u76 76) u127 127),Z895,Z895⟩,⟨Z1758,(R Z5463 u127 127),Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6905,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z267,Z3822,Z267,Z267⟩,⟨Z1079,Z4931,Z1079,Z1079⟩,⟨Z1931,(R Z5671 u127 127),Z1931,Z1931⟩,⟨Z2758,Z7090,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z424 65),Z4294,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5119 u84 84) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u57 Z2089 57),Z6725,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7270 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u93 Z644 93),Z4635,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1400,(R Z5276 u127 127),Z1400,Z1400⟩,⟨(R u124 Z2271 124),Z6823,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3413,(R Z7581 u99 99),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3674,(R Z7827 u99 99),(R u1 Z41 1)⟩,⟨Z938,(R Z4844 u76 76),Z938,Z938⟩,⟨Z1821,(R Z5594 u96 96),Z1821,Z1821⟩,⟨Z2596,Z6950,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z308 7),(R Z3991 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1114,(R Z4986 u96 96),Z1114,Z1114⟩,⟨Z1962,(R Z5716 u127 127),Z1962,Z1962⟩,⟨(R u126 Z2816 126),(R Z7143 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z472,(R Z4433 u96 96),Z472,Z472⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5139 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6751,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u124 (R u121 Z3047 121) 124),(R Z7336 u99 99),(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u80 Z691 80),(R Z4734 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5341 u96 96),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2330,(R Z6849 u99 99),Z2330,Z2330⟩,⟨Z3449,Z7609,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3725,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R Z4865 u76 76),Z976,Z976⟩,⟨Z1837,(R Z5614 u96 96),Z1837,Z1837⟩,⟨Z2657,Z6976,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z327 71),(R Z4127 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R Z5035 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),Z5783,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2852,Z7171,Z2852,Z2852⟩⟩,⟨⟨Z514,Z4475,Z514,Z514⟩,⟨Z1346,(R (R Z5189 u84 84) u127 127),Z1346,Z1346⟩,⟨(R Z2188 u122 122),Z6770,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u64 Z3221 64),(R Z7499 u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4756 u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1591 93),Z5374,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 Z2391 126),(R Z6868 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3512,(R Z7690 u99 99),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,(R Z7746 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z4794 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1738,(R Z5432 u96 96),Z1738,Z1738⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6891,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩⟩,⟨⟨Z194,Z3784,Z194,Z194⟩,⟨(R Z1044 u29 29),(R (R Z4908 u84 84) u96 96),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1902,(R (R Z5649 u96 96) u127 127),Z1902,Z1902⟩,⟨(R Z2691 u60 60),Z7033,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u71 Z367 71),Z4211,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1195,(R (R Z5087 u84 84) u127 127),Z1195,Z1195⟩,⟨(R u112 Z2064 112),(R Z5867 u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2908,Z7247,Z2908,Z2908⟩⟩,⟨⟨Z570,Z4575,Z570,Z570⟩,⟨Z1387,(R Z5242 u96 96),Z1387,Z1387⟩,⟨Z2242,Z6807,Z2242,Z2242⟩,⟨Z3372,Z7545,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,Z7808,(R u65 Z29 65)⟩,⟨Z908,(R (R Z4829 u76 76) u96 96),Z908,Z908⟩,⟨Z1762,Z5485,Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z6912,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z272,Z3830,Z272,Z272⟩,⟨(R (R Z1100 u30 30) u54 54),Z4942,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5681,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2767 u125 125),Z7097,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4311 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),(R (R Z5124 u84 84) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),Z6731,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),(R Z7277 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4676,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1408,Z5288,Z1408,Z1408⟩,⟨(R u112 Z2279 112),Z6833,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3424,Z7588,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R Z7838 u116 116),(R u1 Z45 1)⟩,⟨Z958,(R Z4849 u76 76),Z958,Z958⟩,⟨Z1825,(R Z5599 u96 96),Z1825,Z1825⟩,⟨(R (R Z2610 u116 116) u122 122),Z6955,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4010 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1119,(R Z5001 u127 127),Z1119,Z1119⟩,⟨Z1968,(R Z5742 u127 127),Z1968,Z1968⟩,⟨Z2826,Z7148,Z2826,Z2826⟩⟩,⟨⟨Z485,(R Z4439 u96 96),Z485,Z485⟩,⟨Z1316,(R Z5151 u84 84),Z1316,Z1316⟩,⟨(R (R Z2162 u46 46) u58 58),Z6755,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z7342,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z705,(R Z4741 u76 76),Z705,Z705⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5346 u96 96),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2342 u125 125),Z6855,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3456,(R (R Z7616 u99 99) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3733,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,(R Z4873 u76 76),Z980,Z980⟩,⟨Z1844,(R Z5620 u96 96),Z1844,Z1844⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6980 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4139 u84 84) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5057 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z5793,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2858,Z7185,Z2858,Z2858⟩⟩,⟨⟨Z519,Z4494,Z519,Z519⟩,⟨Z1362,Z5196,Z1362,Z1362⟩,⟨Z2198,Z6775,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7506,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4768 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R Z5381 u127 127),Z1659,Z1659⟩,⟨Z2412,(R Z6872 u116 116),Z2412,Z2412⟩,⟨Z3521,(R Z7705 u99 99),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R Z7753 u99 99),(R u1 Z17 1)⟩,⟨Z866,(R Z4801 u76 76),Z866,Z866⟩,⟨Z1746,(R Z5437 u96 96),Z1746,Z1746⟩,⟨(R u112 (R u80 Z2495 80) 112),Z6895,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3799,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1051 93),(R Z4915 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1919,Z5655,Z1919,Z1919⟩,⟨(R (R Z2741 u54 54) u61 61),Z7048,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z387,Z4239,Z387,Z387⟩,⟨Z1206,(R Z5093 u84 84),Z1206,Z1206⟩,⟨(R u112 Z2071 112),Z6715,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7255 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z621,Z4590,Z621,Z621⟩,⟨Z1391,Z5247,Z1391,Z1391⟩,⟨Z2257,Z6812,Z2257,Z2257⟩,⟨Z3380,Z7557,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3658,(R Z7813 u116 116),(R u65 Z33 65)⟩,⟨(R Z912 u84 84),(R (R Z4834 u76 76) u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1787,(R Z5505 u127 127),Z1787,Z1787⟩,⟨Z2560,Z6924,Z2560,Z2560⟩⟩,⟨⟨Z294,Z3861,Z294,Z294⟩,⟨Z1105,(R Z4951 u127 127),Z1105,Z1105⟩,⟨Z1953,(R Z5697 u127 127),Z1953,Z1953⟩,⟨(R u126 Z2800 126),Z7107,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z452,Z4346,Z452,Z452⟩,⟨(R u121 Z1271 121),(R Z5129 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z6740,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,(R Z7288 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z679 80),(R Z4691 u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5300,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2295,(R Z6837 u116 116),Z2295,Z2295⟩,⟨Z3430,Z7592,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R Z7849 u116 116),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R Z4854 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1829,(R Z5604 u96 96),Z1829,Z1829⟩,⟨Z2619,Z6961,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z318 71),(R Z4032 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1125,Z5016,Z1125,Z1125⟩,⟨Z1973,(R Z5760 u127 127),Z1973,Z1973⟩,⟨Z2836,(R Z7154 u99 99),Z2836,Z2836⟩⟩,⟨⟨(R Z489 u76 76),(R Z4452 u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1326,(R (R Z5164 u84 84) u127 127),Z1326,Z1326⟩,⟨Z2171,Z6759,Z2171,Z2171⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R Z7381 u99 99) u116 116),(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4746 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1546 126),(R (R Z5351 u96 96) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2347 u125 125),Z6859,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3498,(R Z7625 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z156,Z3741,Z156,Z156⟩,⟨Z984,(R Z4880 u76 76),Z984,Z984⟩,⟨Z1862,(R Z5626 u96 96),Z1862,Z1862⟩,⟨Z2669,Z6991,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z335 7),(R Z4154 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R Z5063 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),(R Z5810 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2873 u127 127),Z7207,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z543 u76 76),Z4503,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1370,Z5200,Z1370,Z1370⟩,⟨Z2212,Z6794,Z2212,Z2212⟩,⟨Z3321,(R Z7515 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z811,(R Z4774 u76 76),Z811,Z811⟩,⟨(R u65 Z1692 65),Z5392,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2423 u48 48),Z6878,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3533,(R Z7714 u99 99),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R Z7764 u116 116),(R u65 Z21 65)⟩,⟨Z879,(R Z4805 u76 76),Z879,Z879⟩,⟨Z1754,(R (R Z5442 u96 96) u127 127),Z1754,Z1754⟩,⟨(R u57 Z2512 57),(R Z6899 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3806,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1067 93),(R Z4924 u96 96),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1923,Z5660,Z1923,Z1923⟩,⟨Z2749,Z7084,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z415 65),(R Z4264 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5115 u84 84) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u112 Z2076 112),Z6720,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2941 57),(R Z7263 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u93 Z631 93),Z4611,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1395,Z5262,Z1395,Z1395⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z6816 u116 116),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3386,Z7568,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R Z7822 u99 99),(R u1 Z37 1)⟩,⟨(R Z916 u84 84),(R Z4839 u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1791,(R Z5589 u96 96),Z1791,Z1791⟩,⟨(R Z2584 u58 58),Z6931,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z298,Z3881,Z298,Z298⟩,⟨Z1109,(R Z4981 u96 96),Z1109,Z1109⟩,⟨Z1957,Z5702,Z1957,Z1957⟩,⟨(R u126 Z2809 126),Z7124,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z461,(R Z4422 u96 96),Z461,Z461⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5134 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2136,Z6744,Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z7314,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z683,(R Z4707 u127 127),Z683,Z683⟩,⟨(R u93 Z1487 93),(R Z5311 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6844,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,Z7596,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z972,(R Z4860 u76 76),Z972,Z972⟩,⟨Z1833,(R Z5609 u96 96),Z1833,Z1833⟩,⟨Z2634,Z6967,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z322 71),Z4111,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z5028 u127 127),Z1129,Z1129⟩,⟨Z1977,(R Z5778 u127 127),Z1977,Z1977⟩,⟨Z2848,Z7163,Z2848,Z2848⟩⟩,⟨⟨Z493,(R (R Z4466 u96 96) u127 127),Z493,Z493⟩,⟨(R Z1338 u122 122),(R Z5178 u84 84),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2183 u122 122),Z6763,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3209 126),Z7491,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4751 u76 76) u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1572,Z5363,Z1572,Z1572⟩,⟨(R u126 Z2384 126),(R Z6864 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3505,Z7637,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z164,Z3756,Z164,Z164⟩,⟨Z988,(R (R Z4893 u76 76) u127 127),Z988,Z988⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z5631 u96 96) u127 127),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2676,Z7013,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z341 7),(R Z4179 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5068 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),(R Z5827 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2877 u127 127),(R Z7220 u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z550,Z4531,Z550,Z550⟩,⟨Z1376,Z5205,Z1376,Z1376⟩,⟨Z2228,(R Z6799 u99 99),Z2228,Z2228⟩,⟨Z3328,(R Z7520 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z825 1),(R Z4779 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1704 65),Z5404,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u112 Z2429 112),Z6882,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3547,(R Z7725 u116 116),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31079 ok31079)

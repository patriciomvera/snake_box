import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s20008 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15435874328) (lf 155653) (lf 155653)) (node (lf 16040452263) (lf 1117009264277127252) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 7453340374375221149722) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522841)) (node (node (lf 221195) (lf 14227767324) (lf 221195) (lf 221195)) (node (lf 1515577) (lf 675614717875765256) (lf 1515577) (lf 1515577)) (node (lf 6913040483) (lf 101162049650744) (lf 6913040483) (lf 6913040483)) (lf 3424597)) (node (node (lf 84022336846697872777953286) (lf 131953610063926) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97926681079912863791333380) (lf 7231799293808627335180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130857723052202) (lf 98965106622492)) (node (node (lf 125906229436549) (lf 9150485879449511854132) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921869) (lf 7453313349478921994260) (lf 44535388921869) (lf 44535388921869)) (lf 7986667575) (lf 954865384912748602))) (node (node (node (lf 1204359) (lf 1080962874132037656) (lf 1204359) (lf 1204359)) (node (lf 12550840499) (lf 134699570298892) (lf 12550840499) (lf 12550840499)) (node (lf 48934106505241) (lf 7453340379872779288612) (lf 48934106505241) (lf 48934106505241)) (lf 3195179)) (node (node (lf 385041) (lf 954863182198259740) (lf 385041) (lf 385041)) (node (lf 1414164371814629402) (lf 828737102924939272) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603336999258325028) (lf 972885277557784644) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539301)) (node (node (lf 48929945329673) (lf 13422805064) (lf 48929945329673) (lf 48929945329673)) (node (lf 43435608825923) (lf 738667311682322444) (lf 43435608825923) (lf 43435608825923)) (lf 16175194343) (lf 9329164316)) (node (node (lf 1035927981061849222) (lf 9150503894947532996662) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 7969903248337021779988) (lf 5302214727) (lf 5302214727)) (lf 136905573990584) (lf 112159515197516))) (node (node (node (lf 2483134469) (lf 1117002666804314136) (lf 2483134469) (lf 2483134469)) (node (lf 101716973625493) (lf 1103492972131467326) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 909818391173873702) (lf 1794139) (lf 1794139)) (lf 3506485)) (node (node (lf 1204243) (lf 1117024657037197340) (lf 1204243) (lf 1204243)) (node (lf 11732412989545260630046) (lf 74773770584072) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 131407143526567) (lf 3449251)) (node (node (lf 156132597514260) (lf 131955757547606) (lf 156132597514260) (lf 156132597514260)) (node (lf 48933703852103) (lf 7969903243938975268876) (lf 48933703852103) (lf 48933703852103)) (lf 16175169712) (lf 16107266160)) (node (node (lf 26941055082509) (lf 1080966173606936634) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933443) (lf 7453250300183650320406) (lf 5704933443) (lf 5704933443)) (lf 3195139) (lf 1080983766665396314))) (node (node (node (lf 188423) (lf 1117010363385823256) (lf 188423) (lf 188423)) (node (lf 93696104703966975552176150) (lf 5534689829625983565832) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810637) (lf 7453340386469849055280) (lf 1810637) (lf 1810637)) (lf 3195205)) (node (node (lf 46731190542357) (lf 116560312827956) (lf 46731190542357) (lf 46731190542357)) (node (lf 1597507) (lf 6272559594774731063308) (lf 1597507) (lf 1597507)) (lf 66527500738633) (lf 100064886702104)) (node (node (lf 15235063971) (lf 7822230229749414133804) (lf 15235063971) (lf 15235063971)) (node (lf 99135754527523827993837576) (lf 7453178241490100633620) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1859763) (lf 981883684142137396)) (node (node (lf 4228259887) (lf 9150566957436944203852) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522401300) (lf 909809593470238742) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293453) (lf 119852807454744)))) (node (node (node (node (lf 155659) (lf 810742494416699416) (lf 155659) (lf 155659)) (node (lf 1369121227842879504) (lf 9150621006130030886998) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311441748119) (lf 909811792493494298) (lf 119311441748119) (lf 119311441748119)) (lf 3375389)) (node (node (lf 1269899) (lf 16107044892) (lf 1269899) (lf 1269899)) (node (lf 66524279119897) (lf 6493992579054663139336) (lf 66524279119897) (lf 66524279119897)) (node (lf 15369789635) (lf 909831583300108350) (lf 15369789635) (lf 15369789635)) (lf 3359063)) (node (node (lf 118209782145171) (lf 116560715481146) (lf 118209782145171) (lf 118209782145171)) (node (lf 117111747322053) (lf 6051225687487578062860) (lf 117111747322053) (lf 117111747322053)) (lf 1941733) (lf 109960223064092)) (node (node (lf 1026919682161262724) (lf 954862085505450036) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886871749) (lf 828743702276407316) (lf 130305886871749) (lf 130305886871749)) (lf 16577781975) (lf 102263642112058))) (node (node (node (lf 1335435) (lf 918834384642424856) (lf 1335435) (lf 1335435)) (node (lf 12282388643) (lf 1103492969715548186) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 972867686445547556) (lf 66526426865689) (lf 66526426865689)) (lf 3375405)) (node (node (lf 1433739) (lf 102263037575196) (lf 1433739) (lf 1433739)) (node (lf 855787295844221082) (lf 828737105206640648) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1099008066820260036) (lf 111056043720774) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3285391)) (node (node (lf 1269787) (lf 126457528238156) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 765688909446594572) (lf 56630687899719) (lf 56630687899719)) (lf 16040911023) (lf 12214919222)) (node (node (lf 10994466657705893576714) (lf 954863185017077814) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 972858890352525332) (lf 7449862223) (lf 7449862223)) (lf 1941725) (lf 981901276328181844))) (node (node (node (lf 9463472261) (lf 981896874993221656) (lf 9463472261) (lf 9463472261)) (node (lf 9002839869819446395028) (lf 134703731245130) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558295504352788506) (lf 7453313361573549899818) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277113)) (node (node (lf 10134659219) (lf 100067101294636) (lf 10134659219) (lf 10134659219)) (node (lf 12819325103) (lf 8191264170624869285896) (lf 12819325103) (lf 12819325103)) (lf 130857387704486) (lf 3416479)) (node (node (lf 4228112411) (lf 136354072559706) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964745) (lf 5682272796012252938260) (lf 48933166964745) (lf 48933166964745)) (lf 811091) (lf 1138814)) (node (node (lf 95119232770189) (lf 9150548940839411433544) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 7453313350578433622038) (lf 14698586323) (lf 14698586323)) (lf 3318163) (lf 1117018061242564708))) (node (node (node (lf 1237127) (lf 1117018059967332376) (lf 1237127) (lf 1237127)) (node (lf 105015642841239) (lf 666607516339306504) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364418591) (lf 96764003139632) (lf 69825364418591) (lf 69825364418591)) (lf 3260743)) (node (node (lf 83418980732527781374738436) (lf 126455917625396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6644359235) (lf 7231790286609372577804) (lf 6644359235) (lf 6644359235)) (lf 13282196226605860028488) (lf 112159514787864)) (node (node (lf 1351717) (lf 9150485875051465343020) (lf 1351717) (lf 1351717)) (node (lf 13490487432) (lf 7010501419716539875348) (lf 13490487432) (lf 13490487432)) (lf 2007269) (lf 98965375664180)) (node (node (lf 7449468971) (lf 1080976069211586636) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237829) (lf 972859989864153110) (lf 121510599237829) (lf 121510599237829)) (lf 3260687) (lf 136347495137304)))) (node (node (node (node (lf 548883) (lf 981879282806915096) (lf 548883) (lf 548883)) (node (lf 16174686383) (lf 1080983765792981082) (lf 16174686383) (lf 16174686383)) (node (lf 1108004270019068054) (lf 8191327230915257237530) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3195173)) (node (node (lf 42334217805837) (lf 819749693805658140) (lf 42334217805837) (lf 42334217805837)) (node (lf 136901614297269) (lf 747672310303211528) (lf 136901614297269) (lf 136901614297269)) (node (lf 15504007331) (lf 7969903271426765963326) (lf 15504007331) (lf 15504007331)) (lf 3277151)) (node (node (lf 117659959222406) (lf 112163608428616) (lf 117659959222406) (lf 117659959222406)) (node (lf 125908377247941) (lf 6789095450437302304780) (lf 125908377247941) (lf 125908377247941)) (lf 16175177933) (lf 116557561364508)) (node (node (lf 10846928735012479320070) (lf 981883683269722164) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062970472097464516) (lf 882786896194338836) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2039929) (lf 963880280480464968))) (node (node (node (lf 1597603) (lf 1026920777309929496) (lf 1597603) (lf 1597603)) (node (lf 1482805) (lf 134701181108260) (lf 1482805) (lf 1482805)) (node (lf 136903762043093) (lf 7453340380972290916390) (lf 136903762043093) (lf 136903762043093)) (lf 3211569)) (node (node (lf 1695919) (lf 1080980466318344220) (lf 1695919) (lf 1695919)) (node (lf 12685107381) (lf 7453367386077380771848) (lf 12685107381) (lf 12685107381)) (node (lf 1099008066820014244) (lf 6979977286) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359091)) (node (node (lf 85231410240267290920763402) (lf 119860995244116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98531217785703672605851654) (lf 7453313345080875483148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856716849) (lf 13691314252)) (node (node (lf 102816082649251) (lf 9150611981338590085174) (lf 102816082649251) (lf 102816082649251)) (node (lf 62127843434569) (lf 8191048005539336503318) (lf 62127843434569) (lf 62127843434569)) (lf 8523604031) (lf 116557293273172))) (node (node (node (lf 10000375941) (lf 1117004865827602456) (lf 10000375941) (lf 10000375941)) (node (lf 34638441930791) (lf 6051162634893771505672) (lf 34638441930791) (lf 34638441930791)) (node (lf 999920078253867210) (lf 909820588586516522) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162431)) (node (node (lf 10403111059) (lf 125355869110316) (lf 10403111059) (lf 10403111059)) (node (lf 12819308721) (lf 74773770665992) (lf 12819308721) (lf 12819308721)) (lf 62129454243941) (lf 117656804573195)) (node (node (lf 6375858207) (lf 136354743648356) (lf 6375858207) (lf 6375858207)) (node (lf 44535120437257) (lf 7010438369321756573716) (lf 44535120437257) (lf 44535120437257)) (lf 2023669) (lf 981879286095626284)) (node (node (lf 103915460010125) (lf 9150620998433449492552) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134467) (lf 882787995034877974) (lf 14430134467) (lf 14430134467)) (lf 3211529) (lf 229400))) (node (node (node (lf 9740205138888510980100) (lf 1117024657037197336) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135802505322647) (lf 666607518621007880) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967070927) (lf 909823888732012592) (lf 14967070927) (lf 14967070927)) (lf 3457353)) (node (node (lf 98966046916740) (lf 102266795671606) (lf 98966046916740) (lf 98966046916740)) (node (lf 15235326147) (lf 7969660049559096819724) (lf 15235326147) (lf 15235326147)) (lf 15906660523) (lf 119856096296984)) (node (node (lf 10773348923200854310916) (lf 9150611975841031946284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 8191093040436098662420) (lf 1663051) (lf 1663051)) (lf 8523817079) (lf 954863185889493046)) (node (node (lf 11879702699) (lf 963886876946251860) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406084) (lf 7453223280784909303834) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195157) (lf 12214255640)))) (node (node (node (node (lf 1138821) (lf 1116987273641295896) (lf 1138821) (lf 1138821)) (node (lf 3691421747) (lf 134699301863432) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603593) (lf 7453277329477995986980) (lf 48934106603593) (lf 48934106603593)) (lf 3227943)) (node (node (lf 112159649513604) (lf 1080962874132037660) (lf 112159649513604) (lf 112159649513604)) (node (lf 1531963) (lf 7453250292487068925960) (lf 1531963) (lf 1531963)) (node (lf 57731139018789) (lf 107757508804676) (lf 57731139018789) (lf 57731139018789)) (lf 3391845)) (node (node (lf 31337759301641) (lf 125357748158536) (lf 31337759301641) (lf 31337759301641)) (node (lf 8412634141899923931268) (lf 8191048000041778364428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906480301) (lf 126452897726492)) (node (node (lf 88859811120685952352403462) (lf 9150666023434607001652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 81369229738004) (lf 5436465227) (lf 5436465227)) (lf 136905775325369) (lf 963882479503720524))) (node (node (node (lf 1409359877) (lf 100064014286872) (lf 1409359877) (lf 1409359877)) (node (lf 1387137825643986964) (lf 134701986218032) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711885013) (lf 91266445000742) (lf 16711885013) (lf 16711885013)) (lf 3375413)) (node (node (lf 5435957261) (lf 1117010363385823260) (lf 5435957261) (lf 5435957261)) (node (lf 12685058221) (lf 909801896486158344) (lf 12685058221) (lf 12685058221)) (node (lf 56631493189671) (lf 999910174259544138) (lf 56631493189671) (lf 56631493189671)) (lf 3539315)) (node (node (lf 119857170497674) (lf 136353669906516) (lf 119857170497674) (lf 119857170497674)) (node (lf 44535120453701) (lf 7453367388276404027404) (lf 44535120453701) (lf 44535120453701)) (lf 16175186156) (lf 15301927012)) (node (node (lf 1417261) (lf 1080963974583681078) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540187664) (lf 7969732112650693017622) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1040497) (lf 1080981567373705302))) (node (node (node (lf 13221666949) (lf 1080980466318344216) (lf 13221666949) (lf 13221666949)) (node (lf 34638307581975) (lf 630578719320277000) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810651) (lf 8781559999676346351658) (lf 1810651) (lf 1810651)) (lf 3309887)) (node (node (lf 14161240211) (lf 11543756844) (lf 14161240211) (lf 14161240211)) (node (lf 1548473) (lf 5534689831825006821388) (lf 1548473) (lf 1548473)) (lf 62129454243913) (lf 1138712)) (node (node (lf 2886000675) (lf 15436071014) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 7969669061156398088212) (lf 48933703852041) (lf 48933703852041)) (lf 2023651) (lf 900818890580885556)) (node (node (lf 8707709976289488437388) (lf 1117002667207360584) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 909809593067552790) (lf 48933972254741) (lf 48933972254741)) (lf 3326217) (lf 109955994845208))) (node (node (node (lf 109960357789828) (lf 12080021532) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925142) (lf 675614715594063880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 7453367412465659838520) (lf 1827037) (lf 1827037)) (lf 3244369)) (node (node (lf 116560313360516) (lf 117659958689846) (lf 116560313360516) (lf 116560313360516)) (node (lf 46734412161093) (lf 5682272791614206427148) (lf 46734412161093) (lf 46734412161093)) (lf 16040681643) (lf 9060728856)) (node (node (lf 125906229436579) (lf 1116987274044571692) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698537163) (lf 7453250299084138692628) (lf 14698537163) (lf 14698537163)) (lf 8523800663) (lf 1116992772475125814)) (node (node (lf 11745452199) (lf 1026937271729553492) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 7453250302382673575962) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277079) (lf 14227767320))))) (node (node (node (node (node (lf 286725) (lf 16107044888) (lf 286725) (lf 286725)) (node (lf 16040583343) (lf 8412697199984778100822) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 7453367395972985421850) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162395)) (node (node (lf 352267) (lf 14362001436) (lf 352267) (lf 352267)) (node (lf 31339772813337) (lf 693629114103578632) (lf 31339772813337) (lf 31339772813337)) (node (lf 6913024067) (lf 909828285167910968) (lf 6913024067) (lf 6913024067)) (lf 3473749)) (node (node (lf 84023517438318590189256710) (lf 136351656640566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 117111478853827) (lf 7453160222693544607756) (lf 117111478853827) (lf 117111478853827)) (lf 129757540335786) (lf 98965375057948)) (node (node (lf 810742502000967812) (lf 9150503893848021368884) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 42336231399437) (lf 828743700665794580) (lf 42336231399437) (lf 42336231399437)) (lf 16712130791) (lf 963872583899070522))) (node (node (node (lf 1335431) (lf 1116991671687872536) (lf 1335431) (lf 1335431)) (node (lf 12148170915) (lf 1103472078591655956) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882073) (lf 882795693897973796) (lf 66526426882073) (lf 66526426882073)) (lf 3244331)) (node (node (lf 647199) (lf 981884780365135900) (lf 647199) (lf 647199)) (node (lf 105015911276699) (lf 7453313342881852227592) (lf 105015911276699) (lf 105015911276699)) (node (lf 1603338648727093284) (lf 999906875724660804) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3457383)) (node (node (lf 48932092846101) (lf 116561923440716) (lf 48932092846101) (lf 48932092846101)) (node (lf 56629748359235) (lf 7453232280287582666764) (lf 56629748359235) (lf 56629748359235)) (lf 16175194319) (lf 11543863340)) (node (node (lf 1035927981531652230) (lf 918834387998048310) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989323) (lf 972858889278717972) (lf 6375989323) (lf 6375989323)) (lf 2007277) (lf 963886877550231636))) (node (node (node (lf 2483200005) (lf 109959619084312) (lf 2483200005) (lf 2483200005)) (node (lf 103915996881045) (lf 16442327110) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909840411) (lf 972868785957175334) (lf 52232909840411) (lf 52232909840411)) (lf 3522869)) (node (node (lf 1543675923) (lf 131949851967516) (lf 1543675923) (lf 1543675923)) (node (lf 11732696719070564040734) (lf 1071931485487415304) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 135805726941351) (lf 3506553)) (node (node (lf 156132597514252) (lf 136353804124246) (lf 156132597514252) (lf 156132597514252)) (node (lf 57729796874311) (lf 8191264172823892541452) (lf 57729796874311) (lf 57729796874311)) (lf 974947) (lf 16644104312)) (node (node (lf 1351104630041640972) (lf 9150503904843137646664) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107619411) (lf 7453277321781414592534) (lf 6107619411) (lf 6107619411)) (lf 3227907) (lf 1117012563415990362))) (node (node (node (lf 319495) (lf 117656200593432) (lf 319495) (lf 319495)) (node (lf 101717107957911) (lf 6789068426640514777096) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832804045) (lf 7453367408067613327408) (lf 14832804045) (lf 14832804045)) (lf 3162439)) (node (node (lf 46732801155093) (lf 117659824472116) (lf 46732801155093) (lf 46732801155093)) (node (lf 4765294659) (lf 6493920523659648335884) (lf 4765294659) (lf 4765294659)) (lf 66528037642313) (lf 102263909990424)) (node (node (lf 11476983971) (lf 810742499382820908) (lf 11476983971) (lf 11476983971)) (node (lf 119310502109321) (lf 6272631656766815633428) (lf 119310502109321) (lf 119310502109321)) (lf 1728691) (lf 1080962875944468532)) (node (node (lf 7449485359) (lf 9150611993433217990732) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530389) (lf 7969903249436533407766) (lf 119311307530389) (lf 119311307530389)) (lf 3162383) (lf 125351036682264)))) (node (node (node (node (lf 286731) (lf 900814488306286616) (lf 286731) (lf 286731)) (node (lf 11216124826914795126800) (lf 9150666042126304673878) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110881943) (lf 7969903251635556663322) (lf 122610110881943) (lf 122610110881943)) (lf 3440925)) (node (node (lf 1400971) (lf 16643981340) (lf 1400971) (lf 1400971)) (node (lf 1405154423445291032) (lf 7453223270889304653832) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15369789603) (lf 104458973921342) (lf 15369789603) (lf 15369789603)) (lf 3408215)) (node (node (lf 100065692762246) (lf 131953878499386) (lf 100065692762246) (lf 100065692762246)) (node (lf 125908377215173) (lf 6125012663782550487052) (lf 125908377215173) (lf 125908377215173)) (lf 1941709) (lf 109960491499548)) (node (node (lf 8412526040113556504708) (lf 9150548929844295155764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 7453340371076686266388) (lf 112713566560397) (lf 112713566560397)) (lf 16577781943) (lf 102263910547514))) (node (node (node (lf 1597579) (lf 954863182198259736) (lf 1597579) (lf 1597579)) (node (lf 12282388627) (lf 1103483074781839396) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 7453250308979743342630) (lf 66526426767385) (lf 66526426767385)) (lf 3391789)) (node (node (lf 1695883) (lf 954873077803057180) (lf 1695883) (lf 1695883)) (node (lf 855787295844155546) (lf 855758700689211400) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1099008066820260004) (lf 999910174259494982) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3309935)) (node (node (lf 32437673631771) (lf 136353133035596) (lf 32437673631771) (lf 32437673631771)) (node (lf 47834057990211) (lf 7453277316283856453644) (lf 47834057990211) (lf 47834057990211)) (lf 1080995317645164718) (lf 12214951990)) (node (node (lf 10994520702001000833034) (lf 8043744286519220420662) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14966972619) (lf 7231817313704694988822) (lf 14966972619) (lf 14966972619)) (lf 1941693) (lf 1035944471588290644))) (node (node (node (lf 10000343173) (lf 1026932871938015256) (lf 10000343173) (lf 10000343173)) (node (lf 9002857884217955877012) (lf 16442523728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610379350171) (lf 7453340383171314171946) (lf 122610379350171) (lf 122610379350171)) (lf 3359035)) (node (node (lf 10403094675) (lf 109962706092076) (lf 10403094675) (lf 10403094675)) (node (lf 12819292335) (lf 909801898499457032) (lf 12819292335) (lf 12819292335)) (lf 135255434215590) (lf 3359103)) (node (node (lf 6375596059) (lf 14630764634) (lf 6375596059) (lf 6375596059)) (node (lf 57729259986953) (lf 6124994653782087483412) (lf 57729259986953) (lf 57729259986953)) (lf 811059) (lf 819749699509993516)) (node (node (lf 97318390243469) (lf 963880279876485192) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 828744800177422358) (lf 14295916739) (lf 14295916739)) (lf 3514795) (lf 1117019160485757030))) (node (node (node (lf 1368199) (lf 125352782102552) (lf 1368199) (lf 1368199)) (node (lf 100617327796375) (lf 7453151213295266594824) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913148743045081579550) (lf 909823887121399856) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3293511)) (node (node (lf 83418980840614172431630340) (lf 131953475846196) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97322144410151951708749891) (lf 666609715362562060) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 16040960227) (lf 116557292929048)) (node (node (lf 55528894341157) (lf 918828890439909420) (lf 55528894341157) (lf 55528894341157)) (node (lf 118760746287240) (lf 7231862348601457147924) (lf 118760746287240) (lf 118760746287240)) (lf 2007253) (lf 837769595577647158)) (node (node (lf 4228243495) (lf 1117004866230616140) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237781) (lf 6272631660065350516762) (lf 121510599237781) (lf 121510599237781)) (lf 3293455) (lf 8455946264)))) (node (node (node (node (lf 548899) (lf 1026915279751708696) (lf 548899) (lf 548899)) (node (lf 16174686381) (lf 1080989263351119972) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568621101206) (lf 7453232293481722200100) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3227941)) (node (node (lf 80999653353768227677749252) (lf 954857684640038940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16711622839) (lf 747672311913824264) (lf 16711622839) (lf 16711622839)) (node (lf 1859779) (lf 8191264200311683235902) (lf 1859779) (lf 1859779)) (lf 3293535)) (node (node (lf 13745439023113) (lf 116561655005256) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182341) (lf 7010456379322219577356) (lf 125908377182341) (lf 125908377182341)) (lf 16175177901) (lf 117656804573212)) (node (node (lf 10847144907794593103878) (lf 9150611980239078457396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062970472097464460) (lf 7969876226739257507860) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8121032793) (lf 1026930675532202056))) (node (node (node (lf 7158066364012550996100) (lf 1035927976698888216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638464533) (lf 1103492970520854566) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384969) (lf 882796793409601574) (lf 14564384969) (lf 14564384969)) (lf 3244337)) (node (node (lf 113261375733894) (lf 1117009263874179100) (lf 113261375733894) (lf 113261375733894)) (node (lf 12685107373) (lf 882780299124572168) (lf 12685107373) (lf 12685107373)) (node (lf 1892455) (lf 118754235842630) (lf 1892455) (lf 1892455)) (lf 3424627)) (node (node (lf 85232590831888008332066826) (lf 125358553464916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217821735768226848774) (lf 828739302619283468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7584161873) (lf 13691347020)) (node (node (lf 12550791339) (lf 9150620988537844842550) (lf 12550791339) (lf 12550791339)) (node (lf 62127843418185) (lf 6272631657866327261206) (lf 62127843418185) (lf 62127843418185)) (lf 69826438225983) (lf 116557561708628))) (node (node (node (lf 11074117765) (lf 112158642372632) (lf 11074117765) (lf 11074117765)) (node (lf 34638441930775) (lf 6272523563778688778248) (lf 34638441930775) (lf 34638441930775)) (node (lf 999920078253867162) (lf 7969903260431649685546) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211583)) (node (node (lf 12013723795) (lf 126455380754476) (lf 12013723795) (lf 12013723795)) (node (lf 1564857) (lf 972852293282758664) (lf 1564857) (lf 1564857)) (lf 66527500755045) (lf 9059926040)) (node (node (lf 1335331) (lf 15301853284) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 7231799298206673846292) (lf 48933166948361) (lf 48933166948361)) (lf 2007267) (lf 1116987274916986924)) (node (node (lf 8707709976289488486564) (lf 1035937873914544200) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134419) (lf 7453367393773962166294) (lf 14430134419) (lf 14430134419)) (lf 3227913) (lf 94560953008152))) (node (node (node (lf 9740205143287027277830) (lf 131949851967512) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 135801968320663) (lf 5682272789415183171592) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038159) (lf 8781560002974881234992) (lf 14967038159) (lf 14967038159)) (lf 3342667)) (node (node (lf 116558232961156) (lf 109963377180726) (lf 116558232961156) (lf 116558232961156)) (node (lf 1613893) (lf 8191020978444014092300) (lf 1613893) (lf 1613893)) (lf 15906463915) (lf 126452897726488)) (node (node (lf 10773348927598900822020) (lf 1035922480751755308) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175256455500754599946) (lf 738671709728833556) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8121147495) (lf 963870385144250422)) (node (node (lf 11879702695) (lf 9150566961834990714964) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 7453232287984164061210) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227925) (lf 12482723864)))) (node (node (node (node (lf 1204357) (lf 94566456066072) (lf 1204357) (lf 1204357)) (node (lf 3959857203) (lf 134699302060040) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 792723701350400036) (lf 66526426882133) (lf 66526426882133)) (lf 3260711)) (node (node (lf 918828891447050372) (lf 1116991671687872540) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638576050203) (lf 765686710423339016) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727339076) (lf 972885277557702724) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424613)) (node (node (lf 48929945346057) (lf 126457259802696) (lf 48929945346057) (lf 48929945346057)) (node (lf 8412670170696942895236) (lf 693631315408535564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1957999) (lf 136348502523932)) (node (node (lf 127005875298467) (lf 1080962875072053300) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 972858889278636052) (lf 5436465223) (lf 5436465223)) (lf 136905708437720) (lf 963882479772155980))) (node (node (node (lf 2483101701) (lf 918844280247222296) (lf 2483101701) (lf 2483101701)) (node (lf 1387139475112755220) (lf 134701986414640) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 136903762026697) (lf 909818389563260966) (lf 136903762026697) (lf 136903762026697)) (lf 3391797)) (node (node (lf 3288473609) (lf 1117012562409111580) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 74772159971336) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 118754235842640) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)) (node (node (lf 119859250946186) (lf 14228111444) (lf 119859250946186) (lf 119859250946186)) (node (lf 48933166964805) (lf 909804095509413900) (lf 48933166964805) (lf 48933166964805)) (lf 132507124990128) (lf 15301959780)) (node (node (lf 26941055131685) (lf 9150485882748046737466) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 7453232285785140805654) (lf 1728595) (lf 1728595)) (lf 991345) (lf 1117010364392734806))) (node (node (node (lf 13221798021) (lf 1117009263874179096) (lf 13221798021) (lf 13221798021)) (node (lf 65424633159703) (lf 7453115184498247565320) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853205) (lf 972870984980430890) (lf 14832853205) (lf 14832853205)) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 100067638165556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548465) (lf 5682263784414951669772) (lf 1548465) (lf 1548465)) (lf 66527500755017) (lf 94567328481304)) (node (node (lf 11208532131) (lf 136355548954736) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874249) (lf 675621314945531924) (lf 57729796874249) (lf 57729796874249)) (lf 2023635) (lf 954862086109429812)) (node (node (lf 1433647) (lf 9150539935839179931724) (lf 1433647) (lf 1433647)) (node (lf 1531272257522516036) (lf 82468741365782) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3178765) (lf 112155286536216))) (node (node (node (lf 13422895238) (lf 12214255644) (lf 13422895238) (lf 13422895238)) (node (lf 9076626847213796245654) (lf 7453160220494521352200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827033) (lf 882806687403638840) (lf 1827033) (lf 1827033)) (lf 3342673)) (node (node (lf 1237015) (lf 119858981978166) (lf 1237015) (lf 1237015)) (node (lf 55530505183301) (lf 6051207673089068548108) (lf 55530505183301) (lf 55530505183301)) (lf 15235375275) (lf 9329164312)) (node (node (lf 99517413499013) (lf 8412535051706494795828) (lf 99517413499013) (lf 99517413499013)) (node (lf 8043708269824413548682) (lf 7453277320681902964756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523800631) (lf 100064618856502)) (node (node (lf 12819226795) (lf 9150621005030519259220) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 7453277323980437848090) (lf 1761367) (lf 1761367)) (lf 3293463) (lf 14362001432))))) (node (node (node (node (node (lf 548869) (lf 16643981336) (lf 548869) (lf 548869)) (node (lf 8781505959783715651750) (lf 8855419057754612645974) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511405016791359471638) (lf 909811792090808346) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3277083)) (node (node (lf 614411) (lf 14630469660) (lf 614411) (lf 614411)) (node (lf 66524279136309) (lf 7453178234893030866952) (lf 66524279136309) (lf 66524279136309)) (node (lf 15504023779) (lf 101162049732664) (lf 15504023779) (lf 15504023779)) (lf 3490133)) (node (node (lf 84023517546404981246148614) (lf 12214845494) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 125907571876035) (lf 675616915288408076) (lf 125907571876035) (lf 125907571876035)) (lf 130857051963562) (lf 100064886702108)) (node (node (lf 1026919682631049378) (lf 8855392017465150701620) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535388872717) (lf 7969822183543728963604) (lf 44535388872717) (lf 44535388872717)) (lf 16712130775) (lf 1116994971229945914))) (node (node (node (lf 1597575) (lf 98964502642712) (lf 1597575) (lf 1597575)) (node (lf 12148170899) (lf 1103483073708097556) (lf 12148170899) (lf 12148170899)) (node (lf 66526426865737) (lf 909817289648947236) (lf 66526426865737) (lf 66526426865737)) (lf 3260715)) (node (node (lf 647215) (lf 1116992771199516700) (lf 647215) (lf 647215)) (node (lf 105015911211163) (lf 828737103596027912) (lf 105015911211163) (lf 105015911211163)) (node (lf 125909316706469) (lf 107759119499332) (lf 125909316706469) (lf 125909316706469)) (lf 3309929)) (node (node (lf 48932092846089) (lf 117661435084876) (lf 48932092846089) (lf 48932092846089)) (node (lf 47834058006599) (lf 6789167508031340363788) (lf 47834058006599) (lf 47834058006599)) (lf 16175194287) (lf 12080701492)) (node (node (lf 8486322024707295297670) (lf 7896161326730020814902) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 81370840432660) (lf 6375989319) (lf 6375989319)) (lf 2007261) (lf 963886877818667092))) (node (node (node (lf 4630683653) (lf 954875276826345496) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424759972) (lf 16442523718) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558297154224275530) (lf 7453277332776530870314) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359031)) (node (node (lf 1812111379) (lf 136347898544156) (lf 1812111379) (lf 1812111379)) (node (lf 96114251522628260181950494) (lf 909801896888844296) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 135255904018658) (lf 3187075)) (node (node (lf 156132597465100) (lf 14362329174) (lf 156132597465100) (lf 156132597465100)) (node (lf 44535120453641) (lf 909804097522712588) (lf 44535120453641) (lf 44535120453641)) (lf 974931) (lf 16644137080)) (node (node (lf 1351106279510409228) (lf 7896161336625625464904) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107586627) (lf 7969786155846221561878) (lf 6107586627) (lf 6107586627)) (lf 3252619) (lf 1117012563684425818))) (node (node (node (lf 581639) (lf 1117012562409111576) (lf 581639) (lf 581639)) (node (lf 105015777091751) (lf 7010429355525432049672) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 909823886718713904) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 46732801187861) (lf 119858847760436) (lf 46732801187861) (lf 46732801187861)) (node (lf 5033746499) (lf 6789068428839538032652) (lf 5033746499) (lf 5033746499)) (lf 13282160193960349040712) (lf 109960223064088)) (node (node (lf 12013854883) (lf 9150404810258172526636) (lf 12013854883) (lf 12013854883)) (node (lf 14497161412) (lf 6493992585651732906004) (lf 14497161412) (lf 14497161412)) (lf 1108019663920054450) (lf 1116991672963498036)) (node (node (lf 3154468903) (lf 1035940072937799756) (lf 3154468903) (lf 3154468903)) (node (lf 121510330785989) (lf 8191264178321450680342) (lf 121510330785989) (lf 121510330785989)) (lf 3211535) (lf 126450682527768)))) (node (node (node (node (lf 548875) (lf 954857684640038936) (lf 548875) (lf 548875)) (node (lf 1369155862660497424) (lf 1080981566769725526) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1108007568621101266) (lf 8191264180520473935898) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3490077)) (node (node (lf 1663115) (lf 1032220) (lf 1663115) (lf 1663115)) (node (lf 1405189058262908952) (lf 747672309632122888) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1892579) (lf 104460584534078) (lf 1892579) (lf 1892579)) (lf 3359067)) (node (node (lf 117657878806662) (lf 136351925076026) (lf 117657878806662) (lf 117657878806662)) (node (lf 117111478853765) (lf 6272586616372495335436) (lf 117111478853765) (lf 117111478853765)) (lf 1941677) (lf 112159514787868)) (node (node (lf 1026919682631049348) (lf 963869284760207412) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 121509793800333) (lf 7969849205141493235732) (lf 121509793800333) (lf 121509793800333)) (lf 16577650871) (lf 918844284475113544))) (node (node (node (lf 1335443) (lf 963870381587218456) (lf 1335443) (lf 1335443)) (node (lf 12550824099) (lf 1103492970386636836) (lf 12550824099) (lf 12550824099)) (node (lf 14564384981) (lf 7453277330577507614758) (lf 14564384981) (lf 14564384981)) (lf 3457325)) (node (node (lf 1433735) (lf 1117002666804314140) (lf 1433735) (lf 1433735)) (node (lf 846779546229620890) (lf 7453340364479616499720) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1099004218327990436) (lf 118753162035270) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342703)) (node (node (lf 50031738724379) (lf 13691240524) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630151012419) (lf 792710507210866700) (lf 56630151012419) (lf 56630151012419)) (lf 1974385) (lf 12483387450)) (node (node (lf 10994520702000933650442) (lf 9150548930943806783542) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040714443) (lf 7453178242589612261398) (lf 16040714443) (lf 16040714443)) (lf 1810621) (lf 1117009264881107028))) (node (node (node (lf 11074084997) (lf 1035940071326973976) (lf 11074084997) (lf 11074084997)) (node (lf 9002857885867424645268) (lf 5460866824533992112136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245066907) (lf 7453367404769078444074) (lf 122610245066907) (lf 122610245066907)) (lf 3440955)) (node (node (lf 12013707411) (lf 116559775957036) (lf 12013707411) (lf 12013707411)) (node (lf 105015844192430) (lf 972852292208951304) (lf 105015844192430) (lf 105015844192430)) (lf 135255904018598) (lf 3383707)) (node (node (lf 4228112407) (lf 126459138850916) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852101) (lf 6272568606372032331796) (lf 48933703852101) (lf 48933703852101)) (lf 679987) (lf 954857688331354156)) (node (node (lf 103915728511117) (lf 9150566955237920948296) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 7969822184643240591382) (lf 14295916691) (lf 14295916691)) (lf 3547567) (lf 131950724497520))) (node (node (node (lf 9739988966106397196292) (lf 1080990361923141656) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 105015642742935) (lf 666607517010395144) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658223678075989245982) (lf 7969903263730184568880) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342663)) (node (node (lf 117110136283283) (lf 136351522422836) (lf 117110136283283) (lf 117110136283283)) (node (lf 13624713411) (lf 7453151215494289850380) (lf 13624713411) (lf 13624713411)) (lf 16040960203) (lf 116557561364504)) (node (node (lf 55528894275589) (lf 9150539918246993887276) (lf 55528894275589) (lf 55528894275589)) (node (lf 14497161352) (lf 7453223277486374420500) (lf 14497161352) (lf 14497161352)) (lf 2007221) (lf 900819990092513334)) (node (node (lf 7449468967) (lf 8043744303011894837332) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 6493992588950267789338) (lf 119311307415701) (lf 119311307415701)) (lf 3326223) (lf 11543085080)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922479140667416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131953275027628) (lf 134699301781512) (lf 131953275027628) (lf 131953275027628)) (node (lf 1108007568553951382) (lf 7453250307880231714852) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162407)) (node (node (lf 81000833945388945089052676) (lf 94566456066076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16711622837) (lf 6494019600652427411464) (lf 16711622837) (lf 16711622837)) (node (lf 1859747) (lf 909831585313407038) (lf 1859747) (lf 1859747)) (lf 3318163)) (node (node (lf 31337759301653) (lf 117661166649416) (lf 31337759301653) (lf 31337759301653)) (node (lf 8412670172896167502018) (lf 7231817308207136849932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906676941) (lf 117657073008668)) (node (node (lf 10847144912192639614982) (lf 9150620987438333214772) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062970472097415308) (lf 8191237155624174780436) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8121032761) (lf 1117002667811340360))) (node (node (node (lf 1089541) (lf 1080963973643681816) (lf 1089541) (lf 1089541)) (node (lf 1387139475112869924) (lf 1103492970789290026) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16711885015) (lf 909818389160575014) (lf 16711885015) (lf 16711885015)) (lf 3309873)) (node (node (lf 1140957193) (lf 116556688949276) (lf 1140957193) (lf 1140957193)) (node (lf 1548469) (lf 7969876220142187741192) (lf 1548469) (lf 1548469)) (node (lf 61029942616135) (lf 122052770775110) (lf 61029942616135) (lf 61029942616135)) (lf 3473779)) (node (node (lf 85232590957989897410068490) (lf 126458065109076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217821735768159698950) (lf 7231979437793722482700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129454063665) (lf 14362402902)) (node (node (lf 12550758563) (lf 1035927978309894198) (lf 12550758563) (lf 12550758563)) (node (lf 12396576851988690042896) (lf 6493992586751244533782) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 14093884494345342271550) (lf 981902375571374166))) (node (node (node (lf 13221601413) (lf 963886874261880856) (lf 13221601413) (lf 13221601413)) (node (lf 31339772698647) (lf 6493884492663606050824) (lf 31339772698647) (lf 31339772698647)) (node (lf 999920078253801626) (lf 8191264189316566958122) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244351)) (node (node (lf 14161207443) (lf 131952938975276) (lf 14161207443) (lf 14161207443)) (node (lf 1564849) (lf 999873891047030792) (lf 1564849) (lf 1564849)) (lf 57731273498697) (lf 9328361496)) (node (node (lf 2617548835) (lf 131956831289446) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 7453160227091591118868) (lf 57729259970569) (lf 57729259970569)) (lf 2007251) (lf 94567329153068)) (node (node (lf 8707709976289488486540) (lf 9150666034429723279432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 882787995705966614) (lf 14698569875) (lf 14698569875)) (lf 3260681) (lf 100059182235672))) (node (node (node (lf 9195012228) (lf 136347898544152) (lf 9195012228) (lf 9195012228)) (node (lf 7010591510958326464662) (lf 6789077433839769534472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610177982670) (lf 972874283515314224) (lf 122610177982670) (lf 122610177982670)) (lf 3178833)) (node (node (lf 116560313360530) (lf 112162400469046) (lf 116560313360530) (lf 116560313360530)) (node (lf 46734412128323) (lf 666609717644263436) (lf 46734412128323) (lf 46734412128323)) (lf 16040878283) (lf 131950455947288)) (node (node (lf 99517413499043) (lf 9150666019036560490540) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893214411) (lf 8781388850795878055956) (lf 13893214411) (lf 13893214411)) (lf 8121147479) (lf 981884783653765174)) (node (node (lf 12819243183) (lf 981901275455766612) (lf 12819243183) (lf 12819243183)) (node (lf 9002984002601856041108) (lf 8191102050933888303130) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162391) (lf 13422362648)))) (node (node (node (node (lf 1335429) (lf 900818886352863256) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 1103463281961631756) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603545) (lf 7453313358275015016484) (lf 48934106603545) (lf 48934106603545)) (lf 3309863)) (node (node (lf 112161729912970) (lf 98964502642716) (lf 112161729912970) (lf 112161729912970)) (node (lf 32439015923739) (lf 792708305905909768) (lf 32439015923739) (lf 32439015923739)) (node (lf 1603338648727339044) (lf 999906875724578884) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3457381)) (node (node (lf 48932092846103) (lf 131954818023496) (lf 48932092846103) (lf 48932092846103)) (node (lf 8412670172895966150788) (lf 6789140486433576091660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 69826438291503) (lf 136348770959388)) (node (node (lf 819750800901554310) (lf 1116991672091082804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6376005711) (lf 81370840350740) (lf 6376005711) (lf 6376005711)) (lf 136905708437688) (lf 981896878281670732))) (node (node (node (lf 4630585349) (lf 954873077803057176) (lf 4630585349) (lf 4630585349)) (node (lf 99517816152213) (lf 1103492971728814136) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885001) (lf 7969903258232626429990) (lf 16711885001) (lf 16711885001)) (lf 3424565)) (node (node (lf 5435957257) (lf 1117018059967332380) (lf 5435957257) (lf 5435957257)) (node (lf 34638576148511) (lf 972852292208869384) (lf 34638576148511) (lf 34638576148511)) (node (lf 108203214782563847118798918) (lf 122052770775120) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375481)) (node (node (lf 981886983751221386) (lf 125358687682646) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 57729259987013) (lf 972854491232124940) (lf 57729259987013) (lf 57729259987013)) (lf 132507124990128) (lf 15436144742)) (node (node (lf 26941055131661) (lf 954865384040333370) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 7969741119849947774998) (lf 5839167571) (lf 5839167571)) (lf 3162371) (lf 117656804900950))) (node (node (node (lf 1105927) (lf 116556688949272) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407855654) (lf 630578719991365640) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853197) (lf 7453313364872084783152) (lf 14832853197) (lf 14832853197)) (lf 3547567)) (node (node (lf 1220629) (lf 109963242962996) (lf 1220629) (lf 1220629)) (node (lf 1515697) (lf 6051198665889813790732) (lf 1515697) (lf 1515697)) (lf 66528037642341) (lf 98965106622488)) (node (node (lf 11476967587) (lf 16107159664) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745161) (lf 6051225691885624573972) (lf 57730333745161) (lf 57730333745161)) (lf 2023603) (lf 954862086377865268)) (node (node (lf 3288719403) (lf 954875279644983372) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522515988) (lf 972859988790263830) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195149) (lf 116553869918232))) (node (node (node (lf 13422895236) (lf 12482723868) (lf 13422895236) (lf 13422895236)) (node (lf 9076653869361651826838) (lf 675614716265152520) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810649) (lf 882806689014251576) (lf 1810649) (lf 1810649)) (lf 3375445)) (node (node (lf 47830836387863) (lf 125356540198966) (lf 47830836387863) (lf 47830836387863)) (node (lf 55531042054213) (lf 6272568601973985820684) (lf 55531042054213) (lf 55531042054213)) (lf 130857723248842) (lf 1138716)) (node (node (lf 125906229502117) (lf 819754096684089396) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 7231952420594004721684) (lf 1679437) (lf 1679437)) (lf 7986798679) (lf 100064887291958)) (node (node (lf 16040452267) (lf 9150666041026793046100) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 7453313352777456877594) (lf 48934106488855) (lf 48934106488855)) (lf 3326231) (lf 14630469656))))) (node (node (node (node (node (lf 286727) (lf 1032216) (lf 286727) (lf 286727)) (node (lf 1450033) (lf 9150611998930776129622) (lf 1450033) (lf 1450033)) (node (lf 103367511432038389123694614) (lf 999883785980395546) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3293467)) (node (node (lf 1155211) (lf 15301640220) (lf 1155211) (lf 1155211)) (node (lf 66524279136281) (lf 6272631650169745866760) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876195) (lf 972878681561825336) (lf 1876195) (lf 1876195)) (lf 3539285)) (node (node (lf 84023517546408279781031942) (lf 109963645616186) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125908377182403) (lf 7969669056758351577100) (lf 125908377182403) (lf 125908377182403)) (lf 1974509) (lf 102263909990428)) (node (node (lf 1026915284114751620) (lf 9150539922645040398388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849541) (lf 8191183112428646236180) (lf 121509793849541) (lf 121509793849541)) (lf 16712130743) (lf 1116994971498381370))) (node (node (node (lf 1204363) (lf 900819985864507416) (lf 1204363) (lf 1204363)) (node (lf 12550856883) (lf 1103492969312894996) (lf 12550856883) (lf 12550856883)) (node (lf 48933972287513) (lf 90166933372964) (lf 48933972287513) (lf 48933972287513)) (lf 3309867)) (node (node (lf 81605370723245044590002182) (lf 100064014286876) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 855787295844221098) (lf 7969822176946659196936) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 130307497435301) (lf 972885278631592004) (lf 130307497435301) (lf 130307497435301)) (lf 3342697)) (node (node (lf 10330573028832560988180) (lf 125358016593996) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 56630151028807) (lf 7453250294686092181516) (lf 56630151028807) (lf 56630151028807)) (lf 16040911055) (lf 12080734260)) (node (node (lf 1400875) (lf 9150539923744552026166) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 8191327227616722354196) (lf 7449731143) (lf 7449731143)) (lf 2007229) (lf 981901276059746388))) (node (node (node (lf 4630814725) (lf 963882476215304216) (lf 4630814725) (lf 4630814725)) (node (lf 9002857885867424759956) (lf 134703731048522) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558297154224275482) (lf 792726999885283370) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522871)) (node (node (lf 1812127763) (lf 98967589650476) (lf 1812127763) (lf 1812127763)) (node (lf 12819325111) (lf 7969903241739952013320) (lf 12819325111) (lf 12819325111)) (lf 1108016365720846502) (lf 3219847)) (node (node (lf 2080595991) (lf 131956025983066) (lf 2080595991) (lf 2080595991)) (node (lf 57730333745223) (lf 972854492306014220) (lf 57730333745223) (lf 57730333745223)) (lf 974899) (lf 1106046)) (node (node (lf 97318390292645) (lf 9150539933640156676168) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 7231952421693516349462) (lf 14430150867) (lf 14430150867)) (lf 3293443) (lf 119856096591962))) (node (node (node (lf 1122439) (lf 1080989262411497496) (lf 1122439) (lf 1122439)) (node (lf 105015777091735) (lf 7231790284410349322248) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451415) (lf 96762392526896) (lf 69825364451415) (lf 69825364451415)) (lf 3227975)) (node (node (lf 83417800140907063963435012) (lf 125356405981236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 5570617411) (lf 7010429357724455305228) (lf 5570617411) (lf 5570617411)) (lf 13282196222757368004680) (lf 112159246352408)) (node (node (lf 15235080355) (lf 837764097147093036) (lf 15235080355) (lf 15235080355)) (node (lf 118760746287240) (lf 6789140490831622602772) (lf 118760746287240) (lf 118760746287240)) (lf 2040053) (lf 98965107228724)) (node (node (lf 4228243499) (lf 9150666036628746534988) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 82470352060438) (lf 117112149942421) (lf 117112149942421)) (lf 3244303) (lf 131948911755288)))) (node (node (node (node (lf 286739) (lf 963864884028997656) (lf 286739) (lf 286739)) (node (lf 11879702701) (lf 9150612001129799385178) (lf 11879702701) (lf 11879702701)) (node (lf 999917878962176150) (lf 909811794104107034) (lf 999917878962176150) (lf 999917878962176150)) (lf 3522845)) (node (node (lf 1155085) (lf 810742494416699420) (lf 1155085) (lf 1155085)) (node (lf 12416639157) (lf 7453232278088559411208) (lf 12416639157) (lf 12416639157)) (node (lf 15504007363) (lf 909831583702794302) (lf 15504007363) (lf 15504007363)) (lf 3490139)) (node (node (lf 963870385950048390) (lf 12483280954) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125907571875973) (lf 6493947545257412608012) (lf 125907571875973) (lf 125907571875973)) (lf 16175177957) (lf 116557292929052)) (node (node (lf 1368103) (lf 9150566944242804670516) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 882786895523250196) (lf 130305886822541) (lf 130305886822541)) (lf 1117028512710705334) (lf 954873081225707592))) (node (node (node (lf 1597587) (lf 981884780365135896) (lf 1597587) (lf 1597587)) (node (lf 12550824083) (lf 134701180911652) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764553) (lf 7453313359374526644262) (lf 119311441764553) (lf 119311441764553)) (lf 3178801)) (node (node (lf 1695879) (lf 112158642372636) (lf 1695879) (lf 1695879)) (node (lf 1548475) (lf 882780298453483528) (lf 1548475) (lf 1548475)) (node (lf 9003074083391570215076) (lf 122052099571782) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3482023)) (node (node (lf 32437673615379) (lf 117661971955796) (lf 32437673615379) (lf 32437673615379)) (node (lf 98530627489893313900199942) (lf 7231952416195958210572) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129856913489) (lf 13422878792)) (node (node (lf 12550774955) (lf 963870384271835190) (lf 12550774955) (lf 12550774955)) (node (lf 16040845519) (lf 693636811356061718) (lf 16040845519) (lf 16040845519)) (lf 134156258083004) (lf 1117009265149542484))) (node (node (node (lf 13221568645) (lf 1080976068271767576) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 5534653800828964536328) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 909820588183830570) (lf 122610245001371) (lf 122610245001371)) (lf 3506491)) (node (node (lf 14161191059) (lf 117659287601196) (lf 14161191059) (lf 14161191059)) (node (lf 1564861) (lf 999873890375827464) (lf 1564861) (lf 1564861)) (lf 1108016365720846502) (lf 100064618266635)) (node (node (lf 6375596055) (lf 131956697071716) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874309) (lf 6789077440436839301140) (lf 57729796874309) (lf 57729796874309)) (lf 1666396739890462770) (lf 963864887586111532)) (node (node (lf 130304007577741) (lf 9150611991234194735176) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 7453340372176197894166) (lf 14698602707) (lf 14698602707)) (lf 3178761) (lf 136348771008632))) (node (node (node (lf 79791760533807327459983364) (lf 126452293746712) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 135802505322663) (lf 7969660047360073564168) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967070935) (lf 8191264192615101841456) (lf 14967070935) (lf 14967070935)) (lf 3408201)) (node (node (lf 117110136283269) (lf 12080627764) (lf 117110136283269) (lf 117110136283269)) (node (lf 14161584323) (lf 666609716033650700) (lf 14161584323) (lf 14161584323)) (lf 16040960171) (lf 117656804573208)) (node (node (lf 10773132750418740527108) (lf 954857687458938924) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118760746287240) (lf 7969732111551181389844) (lf 118760746287240) (lf 118760746287240)) (lf 2023543) (lf 918834388870463542)) (node (node (lf 7449600047) (lf 9150548947436481200212) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 6789140494130157486106) (lf 121510330671253) (lf 121510330671253)) (lf 3178773) (lf 12080021528)))) (node (node (node (node (lf 1106053) (lf 1080958476085461016) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 1103492968507588616) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 765702103586127908) (lf 1777753) (lf 1777753)) (lf 3211559)) (node (node (lf 94567463469188) (lf 900818886352863260) (lf 94567463469188) (lf 94567463469188)) (node (lf 136351858475188) (lf 765686708141637640) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876069) (lf 972881980096708670) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 48929945346069) (lf 119860189937736) (lf 48929945346069) (lf 48929945346069)) (node (lf 7822338331541218279556) (lf 7453178237092054122508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906676909) (lf 125353654517788)) (node (node (lf 10847144912193109417990) (lf 1035926878798266420) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695823) (lf 909808493555925012) (lf 1695823) (lf 1695823)) (lf 13872496543862660726840) (lf 109960223506504))) (node (node (node (lf 872488965) (lf 1116992771199516696) (lf 872488965) (lf 872488965)) (node (lf 1387139475112869908) (lf 1103492971191943216) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14564368585) (lf 91264834388006) (lf 14564368585) (lf 14564368585)) (lf 3326257)) (node (node (lf 3288473613) (lf 981902372551442460) (lf 3288473613) (lf 3288473613)) (node (lf 1548461) (lf 882780300735184904) (lf 1548461) (lf 1548461)) (node (lf 57731273252903) (lf 972888576092667978) (lf 57731273252903) (lf 57731273252903)) (lf 3506547)) (node (node (lf 102264984453258) (lf 131955623329876) (lf 102264984453258) (lf 102264984453258)) (node (lf 1646665) (lf 7453340366678639755276) (lf 1646665) (lf 1646665)) (lf 7583965233) (lf 14362435670)) (node (node (lf 6862972516324592599178) (lf 9150666024534118629430) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553901283135817486237712) (lf 7453223278585886048278) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1040505) (lf 981902375839809622))) (node (node (node (lf 11074183301) (lf 1026937269984591896) (lf 11074183301) (lf 11074183301)) (node (lf 30239992635415) (lf 7231754255613330292744) (lf 30239992635415) (lf 30239992635415)) (node (lf 990912328639266970) (lf 909820590197129258) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277119)) (node (node (lf 12013756563) (lf 136350985551916) (lf 12013756563) (lf 12013756563)) (node (lf 12685090993) (lf 1071931485487693832) (lf 12685090993) (lf 12685090993)) (lf 66528037642343) (lf 1105944)) (node (node (lf 2885984291) (lf 136354877866086) (lf 2885984291) (lf 2885984291)) (node (lf 57730333810761) (lf 675621313334919188) (lf 57730333810761) (lf 57730333810761)) (lf 2007219) (lf 819754097556504628)) (node (node (lf 8707709974640019669132) (lf 1080973870188331080) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 882787997316579350) (lf 1744981) (lf 1744981)) (lf 3293449) (lf 102258473926680))) (node (node (node (lf 109960357789828) (lf 11543085084) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925158) (lf 7231799291609604079624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967087321) (lf 7453340390867895566392) (lf 14967087321) (lf 14967087321)) (lf 3211601)) (node (node (lf 954862087049461892) (lf 116560447045686) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 55531042021443) (lf 8781316788803793485836) (lf 55531042021443) (lf 55531042021443)) (lf 16040878251) (lf 136348502523928)) (node (node (lf 125905692565667) (lf 1080958477025542188) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698520779) (lf 7453232284685629177876) (lf 14698520779) (lf 14698520779)) (lf 8121147447) (lf 1026920779927552054)) (node (node (lf 16040468655) (lf 9150611997831264501844) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 6789167515727921758234) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227927) (lf 13690830872)))) (node (node (node (node (lf 1597573) (lf 1026919677798285336) (lf 1597573) (lf 1597573)) (node (lf 12282405043) (lf 1103492968776024076) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882121) (lf 828752498369429540) (lf 66526426882121) (lf 66526426882121)) (lf 3162411)) (node (node (lf 253969) (lf 837769590141796380) (lf 253969) (lf 253969)) (node (lf 1414164371814629418) (lf 7453277314084833198088) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13134550210374361710628) (lf 107759119417412) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3506533)) (node (node (lf 31337759285257) (lf 136352864600136) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670172896167501956) (lf 7453223273088327909388) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13503521126143398363182) (lf 9060728860)) (node (node (lf 1035923583015338118) (lf 9150485880549023481910) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 909808493958610964) (lf 7449747535) (lf 7449747535)) (lf 1121531563521802424) (lf 1117004867103031372))) (node (node (node (lf 1409392645) (lf 963880277192015896) (lf 1409392645) (lf 1409392645)) (node (lf 103916265447573) (lf 134702523285560) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117012018962530504) (lf 8191264187117543702566) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3473717)) (node (node (lf 5436219409) (lf 126452293746716) (lf 5436219409) (lf 5436219409)) (node (lf 69823216705591) (lf 999873890375745544) (lf 69823216705591) (lf 69823216705591)) (lf 108203214755541699262988326) (lf 3408249)) (node (node (lf 15944730714125) (lf 126458199326806) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 909804095912099852) (lf 40136939708425) (lf 40136939708425)) (lf 16175186096) (lf 16107233392)) (node (node (lf 24741897609229) (lf 9150611983537613340730) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 6494019608349008805910) (lf 6107603027) (lf 6107603027)) (lf 3187075) (lf 117657073336406))) (node (node (node (lf 73735) (lf 1080981565829988376) (lf 73735) (lf 73735)) (node (lf 93696104730989123407855638) (lf 630578721601978376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810645) (lf 855780690921766960) (lf 1810645) (lf 1810645)) (lf 3457347)) (node (node (lf 29139004497941) (lf 112162266251316) (lf 29139004497941) (lf 29139004497941)) (node (lf 104466222612656) (lf 6124985642184786214924) (lf 104466222612656) (lf 104466222612656)) (lf 62129454227529) (lf 98965375057944)) (node (node (lf 12013838499) (lf 16644030584) (lf 12013838499) (lf 12013838499)) (node (lf 99135754527527676485877828) (lf 6125012668180596998164) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1859795) (lf 963869285632622644)) (node (node (lf 3288719399) (lf 963882478899740748) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 82470351978518) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244301) (lf 117653515763736))) (node (node (node (lf 106507) (lf 13422362652) (lf 106507) (lf 106507)) (node (lf 9076653868811560468630) (lf 7969669054559328321544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14899970264) (lf 101160439038008) (lf 14899970264) (lf 14899970264)) (lf 3391829)) (node (node (lf 47832447000599) (lf 126456051843126) (lf 47832447000599) (lf 47832447000599)) (node (lf 55531042086981) (lf 6493929530858903093260) (lf 55531042086981) (lf 55531042086981)) (lf 130857723248810) (lf 94567328481308)) (node (node (lf 125905692565637) (lf 7822320306140008218676) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 828743699994705940) (lf 44535388921925) (lf 44535388921925)) (lf 7986798647) (lf 954865384644313146)) (node (node (lf 12819226791) (lf 1080980467258097748) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 8191183115727181119514) (lf 52232641372183) (lf 52232641372183)) (lf 3408153) (lf 15301640216))))))
set_option maxRecDepth 524288 in
private def p20008 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36f46a58081029236fc6168c2b151e2eec59181e10536017c06381bd0356188c31086bb0d8e17dc3298101020e0b1408d8467187a11ec61f4dbf8292020403181eb1b7e2a7c6228bc316560a6c0ac80c7016a00dc0d686230c421aec36385c30c32179400a8199014e0cb46324dbf83d605240408dbf1b830a6c0ac8d41835a188436386531a8136fe0f5814917822a6405d8d250236314c23d8c55017607ac628839d1b2e0ffc6274dbd986231846008c4b155a2f3c59b806303be02040ac80bb028e031c01b81bd0352188c31086bb0d8e170c2e985e5002a01c405383211911352e6df8d4b1acb2fcc5fd8b1717f2018c0f5807f037a35926a5cdbf010205246de8149010207ac6a58c4517860a6c0ac80c7026a360e6ba81ac9a9707ac0a48d83017619546a58d250236314c23d8dc09b87083426c8c569b83314c47d847d08a9360e0a48081153229ec14d8d41018e360c09a4d4b83d6018c0408bc116060a6c68d81bd1a9606aa6dfcdbf17e609645d64dbf810205241d88dbd985a30ac5dd8b2303c20a6c06381bd026a06ac6bacd750c090ec60a4808100c607ac12c8bc314f62f0458180bb0536056401b81bd035a188c31086bb0d8e174c2f2863100e2029c10583b117c1196634a86589b7707ac0a4865517822a6405d81191a4919560f580630292350432a8d1a9b73051c6dbc2551a49195630c86bb0ca936d66d98bbb04a630ba6d9c25904a22f22339c65b0ce5180e36286029adf00546b7861c9b6300bc18e4daf82b6061a694cd29035901e6033804d00f118be05385310c5d36b605f839d014d17a62f480a69b57021c30d4da9810e02626adcd5b021501f6027807c9b4f02240594da5840202ca6d1c47b082136860418d369b3f198c2e74d9d87f611d21b9c2e506e5199e33380a68b67079468d446d8b6611b26cbc1490102365a6cdc1b90411366612c8d249b2f031c12c8d369b2b14c41064d939aaa188a6c8c39900be0b941a283308b8b02ec1d284b70b8919d633a83b69b1f01a405945ed8bda029a6c6c5b3058917161a5805f0b89362e2f180a68c5f18bc106418d831a064a66cc05719b1362602f803b00d9350614d82c09a4b017c6a086950c3a064400780031a49350602f85d70bf63502333c667032d195e35486569b0f1a543134d8580d2102c086466d8cb619b26c1c6590d2a181a6c0c15d030535fe2f280a69afb07dc29c4d7b8b6e284a6bcc05702b6060a6bbc0690215040606381009a0f01ac6834d758d5218926b9c1a90126178631386950bc135c604381cb0c3535be34a85c69adb07cc0ce4d6b80ce34f2693c0691a4d172e2e586849a0f07cc6834d698bd6029a33fc6c90cfd359e10d823699cf187c67382089acb05646a6cd4d1a350a362db828c9ac7086c11a4d61843a0afc1504d5f809a0d8a6aec2410305356e00d80748d87086c3614d29814e34a43104d598d8a187a6abc6bb0c31355635d85d29aa7018c6a94d3780c2029c69b81068d8708d436182a08c971b343254d53807201b26a8c6c70bb9353e041806302b235146a6c1a91a97185c69ac6c70c41199e69a86188b93018c6a245bf810e012404b40058c2a18742df85c90b9e19ac00245e78bce029a2e2c0a70bc6179c2df85c50b9e199c002c00500e1352635d86669a8f187434a866a9a8b05640c94d4385ca0ffc19a4d4180da00040804d3f812608242ee86c70c6134f602580749a77012c6654d398d7617da69bc5f71a6b1aec2f346358b9218d2002c0050661345e0438d168beb1b142fa4d1980da029c68c85ce9a671aa43024ce999d20822698c04906c534be1cb80b29a47348c30a4d2d828e0402695c6c50c29198e36286629a531b1c2f2413b811204ea693c0c90215186e02980968bf317e4354861a9a4b040403685f51a471b142e74d218d8e17c268fc5c90c3934760248074831b187405385c90bd506160c2801d0319346e0ac81908c5f18bc68cc6c50bc5345e02880969a2b235c2db88d89a2701ac0ff8d0782b606724bcc06b03fe056c0cf497592f216e44ba413d811204f2323c56b0612118c1f845cd8b9a191a361cd070c95059e2b584310b3d05960b281670ac9166e2b3843b0b35172e2e586c29a2304b40a0463b8d9218ea687c56d1a1d10062be83290801343e10f82469a1b161c2b382930b3d342e66d80329a13014c0c346458d9a1912683c6cd0c7134161df83dc9a0703fc12f46b38d66153a340c60b0d821a022cec5670b39111e22382a10d1e1a5c3274d018ace166a67fc40119fb19f4344c6cd0d1133ee11b863d8c161b0431e4cf9842202ca67bc0ff080507ee0fd81b699eb15a425485a907e133ce20c8cf1877a0f6a677c01b005e0c5a0afc15f02ba0ab2676c23d019a03c21a3c347159a0d0c55e434786ae2b441a38aba99d703c4016818899d31854673c6c50c5d1946362865099cb0adc2d7435786ae0d045604ce38cd2338635485f899bf0ac4110824499bb02ac057803299b7057c0b0856499b309040784cd78a7215040fb8cd5875e02ca669c46107250d8e033807480ef019c1b1807699a303240794ccf88c20e522d0c43d0b4133362b385a09997019c03c44138826156c2074cc988f216ba663c18102f200ca662c163036d1a663648698998711842d746cb8d9a1b2a660c0d9027132fe1e583cd0065) (ReplayFast.packedGroup 6 0x1a5602b8cea8d2307946a7468f80ae35721abc35906ad16862b385a080e3017c038406d80be01b2039c05f00e5064603181908353020c0d44133810204ca09ac08102690cc60328330812701fc049432f80ca0cba19ac06506690cce0328332832b018c0ca419980c606620c9c0630325065e0318196820f0184083410380c2040a082c0610209025603f8094835b020c0d641ab810606aa346c6c10d651a16360869a8c571b2431546138d76184a2f9c6bb0be519763628d8a8b7b1b142de46438cba190a307c65d0c1d180632e86008cf71a5c34746718d2e1a12306c6970c190bae35782ea8cc31abc351465f8d5e19c232dc6af0d39170636685c08ca7196c35646498cb61a9a316c65b0cf5189e34a86aa8c431a54352461f8d521a4230cc6a90c91005636380148c2b1b1c33046118d8e18422a7c6b90a9d181e35b854e8bef1ad42a745c18d62153a175c65f05d500562e080148b7b16f400a45f1853605240f382c08b67018c2d945eb818e018469645e580d635b22f1c5830b35059e2c2816683f7022c0fd45dd80ae33b21bdc08d06f5026e043809a895715a425542498ada0922125c56d04950676035819c834b01ac0d241a180d606820cfc06b033d068e03581a2836f022c0db459f811633121f9c56b07e50446034811080f7019c03d409d810e0272087c069021d0436034810c895315a425444b18ad212c2256c569095912be2b484ae87f315ac1fc43f58ad60fd21f8c56b07e10fde2b583f6848f15b4123424d8ada0932122c56d04890cae2b3859e82e302246604139811204e209bc089026d04c62c18d00814f15b466f4077809e01da037c06f014e30c462581591802020463081df1a4e2e2c0988b37016e06f401f813f1ae504c65208604814f01bc0b885eb014e2fec6168c45165602040a481eb053605640d686270d2a181c19540a782622fe40538b2682170b0c2dc820c814f30ac54c81490102349c5bc81e100d2042c088802d0036029c0aa8c150bba0484629840b189e31542e28c568bbb04fc6158a990176020401c80c51aa6174436385dd0be2024c073832383722f62053c0bb00c605240408039018a07842fb812118a6102c6278c55074a029c0c685e30bca1b1436385cf0b8201c419180148bef02ec0318149010200e406281e11aa6173c36285e30b7a18542fb80a682630784041813117e62a1458b81590176170e0de83248263349c0f0806902920a6c098810b03c2020c14d8159035a188436385e50c461aec30c85c300c6052406082c50c3a02ec0538d450c3e04fc01c8015065a2cea30fcaed006e00541968b968c3b29ac09f8a5a8263020c5918b77037a031409f81ab1aea04c230dc4930065182628585ae8c0b01a4085801b012d17ee357862c8bef018c00a8193065a313a2f5c2bd00dd171e05d8d52857b01a4085801b0b8d02660ac806301060544606840b180a302c1a480710b9e1b1430a861f1a360af40d64097810e026404b84450a32174e15b81d28b8f021c04c80970a32118415b85af0aa6140a222c0870132025c28c81d119850cae6bb808101820324098813f16f505c60b8806e864b339c0d442c58106052414d8d83026101d6024806900e905c60348d5a80df01bc1628c3118c230046258d31166e05c4105cd5f184105c60ef808102b206f40d486210d8e18c431186bb0c2602dc0208d4f041605c42688c94858b0b145fd8c2d188a2f0c0408149053607ac0ac82591a810b160f08d31058a0c945fc8bc1164e02040a480c704b20cac1d8cd5f18290cae05b806302aa01040c8861d0d2a17ac2e385fb014e0054083832b189d0c960f0808302b20c945d68b03053606b431086c70c6206f405b8208864b09640ac808300c607841928b17037a3532192c259029a056404181e105363502162c1e100ce30ac5f98bbb1646020c0a4829b018e06f40d586270d2a181c098813f1a7a2dda080c14900c60964080406f858a01bc6188c611802312c5568bcf028e056404081df00c60c9408d811319222e2c68b847b0372324c0d486210d8e17946d68c8e864b031c0a380bb02b202040ef8063047e06a431186210d761b1c2e985f70bca01cc08180a7064a322211fc087037206ec30d8c2080df0b1411f8c2d18562a3c5f98bbb01060a6c0a480c70c0a04d409880bb00be020c0f0808f17ca188c35d85d30bee194c61f83b102060f0c222847b0d1a30f461d86cd06b2182403780390289194e31086c70bca194a5f2c08317c9181614d808303c21814354862517cb06b40d58157037236ac6094be3810e025a5ecc23103050ec608d847b187908fe162806303d608fc12c8bad178629ec5e0808102920a6c0ac81ad0c46188435d86c70ba6179431883b117ca02ec0f582090372345c23d8b5517c604846a943b18176029c1d28bd8847f07ac031823f150a2fec5fc8bad0176020c0ac814d1a36349430c81130d762d843118d17037206a211fc1eb010205246e0814903d6021c6228bc1153228d405d8dbb1a4a312408d811318a62de40288d170132146423e85af072208fc1f680f8858b36f416283b1185a30ac5478bf317762c8c0f080830536017c05d8149006e06f40d586230c421aec36385d30bca194c61f847b187a30ec08d835900dd194e02f81e11b5a30ea1d8c25907622eb2162cdbd1aca)) (q (ReplayFast.packedGroup 6 0x1acc1278d2716f204fc11f83b081d702040ef8063023a04546298b7900ee34ec6268c57066e314462783850811028e6988b26802b012400a80b701762c9c6988a98802b001c351804917f206ac00a8b270b8e028c0a58c5518922a6401b806d0b9e34ac33181df1b722f04075801b021a35dc6c283fb049e314c62781910692004c19740eb98922a6401b806d0ba234846a885cf1a56198c0ef8db9178203ac0c881530026003c0aa8c1506462de4064810d1b0a0fec6298c4f06920cba191ca99006e04fc07383230125171e03181df01022a6401b806d0b9e1974627839b18a10c9636c80b284e312dc62b40eb953200dc03685d70c6a17446908c49049e35dc69380c116f204fc073823301d6305200ac049000e2fe435181ab002909a613882690ac9025e17585f6802b312454c8015146a025a17bc20319a90746243850281d708c41278d9b0bc100560408063006a0144029805500da2de460a8c4d0ba203140aa82331a42184400a80eb05ee05ca0d5c6a3009231245fc8d31164e0d8c01a804b009a2de460a80c5027e0704119809301ce17cc2ef4049800e056402481bd016e020c1924049800e1a8c0d58b1717fa074451481df0d4e2d8408f8123150a302c0248ccb00ee0cdc6018c09181e30141cd86a483a306ac58b8a290d4e06ac58b80070d462ff46988a850d722fc40e8805302b2077c5b085c70b9e34ac6ac85b30352093c12a81b90d8a2eb2204c53507361022020c1bf00811aa610d829e8b8b3154627814b0b8a315a003cbf3000e30aa2faccdb030d17be2b385ae8207040c2fa85ee8ceb0ffc08345c38166080c639440b896e3192204c65d0ce906ae20581ab000e01bc35b80bb02b2018c0ee80830b8610241698b31024a04645a08b031a4e03241278d850b662d0c68f86a9167510260ac85c3143e02ec35c8b1f00ae0b4c35d8d27019209c4134824f021a16cc68f85d700da01cc01e833716720bc43608b4108120fb42b284a506351b061ae8b448d6f01bc20581ab000e05642e18aed0d6e093c2d98d1f0bae171c360811304ce2c0a35bc00702b206ac03785c308161adc16986c08b8702ec0ee80830b851b06576811f16611ade037800705a602ec0ac8083059e0c9435b81b9037a1aec6bb802d00361b02358c14b1a3e1a72356c4630b5d17866bb802d0305102e0d580bb000e0564041806f0bc20b4c35880bb0d9a047c51e840b0d5a3072366c0bb144e102c3568b6c8c0b355403845e18c0a014c2f081b917c51b166bb802d0d83034c12381828bc302ec2f0460585a61ae40ac81dd145a307435386c516da171c2e78d2b0322093c30246b9817607740dd84448357001c0d586b9017e02dc59f46b982b2020c35c86c114b51a9617184b70d4a172235ac6b50c451b266b785c88d8f0b8c19841ab80de34c40d58053142e025a0d5ca1703561a9c53541ab951606ac1698aa28d8b18cc5db81ab16a91b060de83248d73357c35c46bb966218cc58146b982b21ade041840b064a06f458f46b19a2e06e419246ab8306058428141d180a607445f146a982961a761d28d688c6709542f5c5b30bf217aa2f0c1dd01060824192863300063554036444582ae00ec0d48d9300d901060208157012617840d4440b810606ec34e400780de111459180b7037a077404186a918261aac5bb813f007e024c2ef85db1aaa35640d480071abe2a3c036811f022604846178bbb187a099c088840b187e30d40a583a50cb91aae59182d3185e35ac54786a91826015c01b80b7037a077410486331aaa01b40928119187a2eec0648cd1085a0432354c0b7037a020c34ec15706490bc617882ef0ac911163518c2f0d3a304c0298a3308891a7651981ab0d391a8e169806e8d3b1a9c5bb46138c8a18e20d5c1dd0376010c085c157046606a40b786130c4501be037824f0356042c35845dd8d4606b2190c13f04f908fe0ef80b70082070434e410b80de06ac1908bf9047e2c9c12786b318962c9c0858a98858b04fc5bc80c90bba065e162810c821700dc05b81490102077c031810b1a3e175c6b480710d56314c1ae8c568217077c1278197049e00dc05b81490102077c031810b0bce35a46aa86351b8601c2085c037016e077c0a486a90b9e175c328863502151aa635480708d670ec405b81df02aa07046748190864306ac0ef823f00de093c0ac86b3162e06f419081a88d6b355c2d946b382b2077c19081ad03520a6c0de8b36847f06ac037824f047e1ac66308bfb0caa3112357c1ad0643188c6ab8190847f34c40d5806f047e2fe454c8c4b0292020451a824f0d4e2de4062832102aa3054356c05308891aae23d8c55073a3142354c327189d0c8651a86a716f200e405d81df00c6064430b8d1f0bae35a403880150642313a353c051012d08fe0d5823f00dd0b162c68276847f05640ef824f058a16cc30b8d35047e06a2162c24f02b2077c2d986171a6a06b40d4829b037206ec6d58bf084fb0314162427584ea157413e46a59a8e0cc20d5c06f049e2fcc6188c2b185a0a6c0f386a5164606f40d586250cae17c2352cc31185601bc1278bf302920a6c0f38be50d47189432b82c0864b0774192469d80fe34fa0c6c0630319199e03186668b8b077c2e2400580ca0012162c1e705890dce042837288db0ea4236469b83d6365a34bc3a31a85) (q (ReplayFast.packedGroup 6 0xbc418b4045802a010c05e80a1008a01b4003410185b616ba07dc15905360af40d6824f0d6901b60ac8c8f053606b43118d570b66094416e8c82808701140218a851a622c5c6af8bf1037e301460784b70d21010e00382d50086001c0228159002a028416e8d6b01f5010e0228159000e0054050804300da0a746988d5f012701cc5c58b3718ee0134610407382b20a6c049807280db2ab413e8a6a80870b740808d5f05ba04042e3806d008634c42ef8b368203056407dcaad08122a8a049c2510d5d010e0ac810101261aec02185bf037206a4085862318ee102c5e44093955a29ec12c85ea80db0b845354015800e0b5407d801517f201140038c4b03d60a7462482511b72081c5e08c15051a2de402b82eb164e00dc162806d0b9e17442ea8d2b1aa218640c8809302a606e40c1823105150a360f58251029200e403685cf0baa194430c828d05850b161628d2685d707ac1288207182a072c68b429d85ba001a103c1551b12348c0c840fb800e0b5407d41c5827e35ac5bc412f843e091207dc0151896001c54c8bf9008a0b7462480fb076209440a481eb00ce020403181550322347c6b48397064903ee00a8c4b008a001c16e8c4904a22fe40fb8c59076205240f5808100c605540c88d1f1ad20e9c6274015800e0b5400a4041804e35da00ac041002a001c02280fb025e3002099c02d01e104be58b803700da173c69585b304a204ae16e8bfc81f730040f2815905ba2ff412885b30c2e347c69a85d7035201b40dc80391a2e2d82062c5d9012f18b41dc40738bba2cc200ac041008a07940ac808300c6001c2e180fb00e6052400a8b37006e01b42e785d11a5635646a88d210b6617240d6824f0afe0a74095812f1a4e02542de8b8b090603a41e082f50bee0bac25b8c94802b05240f281590106018c103808f088a345c5c580c5007201b42e785d11a5635642de8d210b6617240d681a9090615fc14e812b01d20f042e0854f0c52173412f8015038901ce00380450082170c0f281590106018c0998073035a0a6c14e8b37006e01b42e785d11a5619746a88d210b661724127857f012e349c5c540978c06025a039c1e50106018c3118d351aaa355c6bf806d00e6172401b8327167504ce0038045008204cc0f2844506590f162858502865b07940ac808300c6345c5c580c5007201b42e78d2b0cba16f42e4832d191104ce0f281590106018c14d81ad0c4634d46b88d551aae35fc6c480730b920c9c6124097818a04fc2de8133012a03a4241832d078a0bd404b45df82b21954128824f1662349c2eec3211701170e2e185dd179e195416e8db28bbb07946dc8d2504b20b7463b44458372072c2228c208083001c16a80408b8b006c1b1420b890e12a2080cbb70c663072020c045000e01046008a8503ca05646988b171abe0b745f88bfd037e06a412886b480830114003810103ca05642e38041155a0a6c19085c5035901060f28041041605641908d5f1ad62db22e3c08f03ca056409f82e1155a18741d4c29b035a0ea431242e185c235ac5c542e183ca056414d8149035a189432b82dd05c20b041288b808b8b189453583a98cae0b82080c3a9008a07940ac808300c617145568a5b0536052404381ad0c4634d469c8d7f02020e5c6c78a7a8b8b01140f281590106018c00380671a622cdc14d8149035a34d46bf839701661b8c16d82aa8b8705240a38bce87530ea4022440b9a7204021d4c00703ca056410782dd07522cdc59884098536052412885dc875316fc191caad1546094432a4045800e0b5402241ab89021282022c00717e630ac618804505360b6c15587d6808b2fcc6158045151e06ac59180b5006e001c036813f16ee30c42e7865105c30b742f8824f1a4e36d211fc34b188106ae0038bf3185601140d5823385aa30c20d5ca8f1ae2304c01d81e705362f943118d5500da03ae05e8c3a81cf03cc07c80cd048901d6246850280df10bc1e38646809b00fc07340498a4602ca022cbf300ce35ac68e8b77164604fc3e840078d46001c6168bfb188a28dc62e806303ca02040248045153e049408c811f18da2f0c5bd86a71a4e0324595824f1b0a02d42d98c6f1a3e052c34e8c64808b3174616804d008a03aa026cc2d188a31740228b2b185a07940264045988a056404081e500c628dc3538b7b018a048c636807718c631c463282e3008a102c3644049800e2fec61686a318ba01bc0248a9f188a18cc5e180750356056404081e500c608cc595803700da173c2e88d2b1ab2354469085b30352093c0df8d2718322dec062813f0b7a03a404a82e107ae0df417a8c6300b60c5a119c06902b207940318087046608fc63782f718e612ec632423f810e02040a5823f072e0ea42e1423f9afe197469a85cf035201b40dc80391a2e2dea119c1e50d2217240dc8d1f1a2e175c5bd803900d901d603a81ab817a31aa03ac33703ca01cc2e78d2b0b92102c6384049800e01d402480eb965602e463540e7837e042a03ac007188a30b45fd81e500922cac026c363009601345bd8c19027e0102024c007188a1a8c62e8c2d17f618cc03a8bc2802b010c11980e6800f1a8c003804917f23124040801501d62a640928119023e314c5e08b79019236142e240eb81d602dc05140eb97f234c459380eb028e06aa075cb2718922fe407581ab9782) (ReplayFast.packedGroup 6 0x86406f82368c67086411b462988be10b4128425f84be1d142db87488c4b2be4585825916251876386812d0f3917ce0468087072510c6043808b011204b404885f3161e06ec58642a18b761d0212fc25f0dfa0a5415086d8879f10c430c42a181be1c9a12fc3cf004e006414a80f105020104045808905421c1438386d50e06087411b86390c8a10e412f87150c331614680425f843a097a2f8c08d0112116c2f842a18e5a1cac1e7802700320a54078832305410f3e14a82810c3a0f3c3b587570ee2086c11b86410c1a19c438286e1011a02240a0812d0eea116402684570ee60eec30c461d8c3a189436f80e50dd9189607080df0eb9187636a870301c61c421e7c3cf004e006414a80f105020104046808b01121bb43c087110eba087411b86390c8a0a8402687a504bf160407f862904bd0f3e37e872d004e006414a80f1079e0a860208281052a02a4014819d0c3a120c10e808b0112189411b8639054218a407f82590f6e04b45af4629969a0a6c5a4462581121d843af812d01fe2d22150c21d0c8a192c150812d0f6e188e2c08d028c3b087404486df0de208dc096863916922d7c325825905410f3e0138019052a03c4054836305020104046808908b20f3c22a845708ca0eec16686d9043a18543af87bf046e0afc3208b5114ca19c408d83dc8c370ef430cc41d07b918562c080ff083a03842018cfd07b9184e1ee8603846e17de32186868be7021c045808916122fac0de8bec8be30f2422b45eb8a2607522f2c65b093503ee1d080fa8bc313743a045df803200a40c345db8bb61caa2eec5b70e4109262b682488bb70a1439343cf811a02241e784568baf184c12f45d58b6e1df22e5c5cb07b917462c2832a8b9f07e40b1819e8b9b171c0ad85e50b1607cc0c382150306143c24284a905aa0b6c10f81010aca091c13c83e519a1171e0f985c68b9324cc49182fb1225171e0ad819e8b8707ac0a885e6871311841c485ae838f07c40e385bf82ba06da2dec2dd05a6317a245c5bb0b6e275a241c585086a3402226c05701ed112602d8032835307740ab81bb035111161d384b50661102e068810e88130b1c11382a6878323ac47684dd11cd0ec6240849c8753117c2d743a588be0fc21c8c5870b3903e61e7845281eb03e400d80f4865b157c25443278792191a192c3c907e10c8e21c82c48643141c2d7431f8472152c25043158a1e15020bbc48b02ee12aa17ac315003e0c7a177c2ed062d0bae321823485c3158425742c588b60f241f942c386ee0132160c22105590af633f8699093615241ed429d8b1a1052146c58d04f10a2e1e383f484fb0c2c1fc42718abe12ac254805b05de0c5a128c3c707e5092615a85ae847f087c1244233856a091a103c311095d074624384fc839f11741bb8450839b0c2c67a41cb8c2a19da0e2c48b091200ca0dcc2b30b5d064624384aa82e30efc224415380c619ac6a48d1f0bce002c0c9413b8036060a085c45d08ad005600a8bb081f70b941a580eb8662367c03840a380c20ffc34b8ce3020d026624684fc812b03446bb4093889a05c2039c52f096a147a026c3cf08b211bc2284043819604da01ac50903a1005609b813b01b21142003c007002a010c615803515320b7462481250232047c6298bc116f203240868d8507f6315462783a502162c9c01b8073016a0132039c34b18ad013603885cf0cc609c4199403598a200d405c80a2806b2fe462880670102018c6988363164e0b5400c8035009e07146258c4d03d605241c280950bb619741cb839f01323162021c015000e010c039804d017a02d459f8093021603aa049ca4701262f84089811b173e32dc68b81cf039a11f42d740939812079416980fb191d013602680931ad62a12049c0070086013414e8152809b0a7402181e501262a145b08bfd1abe0132049c00705aa010c14e81e50646357c0498043053a34c4191415385aa35ac191412b892a186a050c0a1073a0e9465440a199720e6c655409983ee02ca039c0a100860054003807302562d840f2806301060b5416e810b18022ff458b81250232094401b8c0b175a16cc0648d1f1b0a043460680991ad20e94602412b823e04aa039c0070142010c00a807303ca0564031808305aa0b741d48c77024a04646488bcf0192349c6c2824f192616cc3588c8882170b6c16e8d1700a2073c0e58da901ce118c2b5810080e70b5403940eb973e047c641407385ba0794075807305ba03ac0ac81e5053606b4312865702920b0412782bd1b6503ae63b811f17150286003804303ca05640508d6b150a0b541d48aac8143001c021815900c6005407582dd02162a145358aa302462b1c23d8ac905aa052c1ce80a11559042e003804305ba07946af810b16c22ff4026cbf1009a34c458b410b800e010c16e8d5f1a620b540f2809281d705645628c09173e34c416a8b3f0642323a021c043151e03ac0218a8f186a08fc00a8043151e0a746178125187a04645dd800702162ddc0648d85187e043461a83a517e6052c1fd805f0466020c0f380a10bda004c336832e8217047c16e8c2e8143020c0f3829b1a51010e6b58042808b11841c84043800e357c6098b7717e6055c6988b23064208ca00ac0150086011454c80bd18a1011602180151a622c9c05c8c508087005402180bd1812001c16a804480db)))) (q (q (ReplayFast.packedGroup 6 0xc5c3ab80f30ea11d5e010801701e6019c3ab8a6906a62e3a3abc3490676299a3a8c06714de2e6c19f8b928e9f117c079425784ae119423f474185b216ba392c0670e961c9236ac3ff0f72138c3dd435d8daa326c1ae8c9e8dab0d4c36a472b867e0d2c1a48ca684af1cac3a082570e951d360b5823b0cab1954251474b86920d2c1a28cba8e83095c174872a8e7f05346cc472b84ae019c1a38ac100ce1c961a38ad300ce0d1c1a08ad08c63118418b46118c2218c2381c70315791c5601280170ad615a418d425784ae1c54392872b0e7e0ce403386dd156d1cfe12b87150e4a1cac39ac06715a11cb6562838314b91cae0338343067a1b7455947258e2a095c0338abb0e4a0d3c36e8aae8e4b1c540338ac08e2b1c5419f835108f632ba38ac25708f61c5238ec35b193d1c5e01280170636145418b47158e2a0d1436e8ca28e2b327436ec3ed0db91c0e55a833d15a51b561aa8cb28d7b163436a42e985d20d641ad8cb285d332b41ae8cb084af095c5cc806705cf29a41ad8b9c84af095c1a2825b86962e9212bc0670e0629b2008c4bb03da179c6a4833500220ba41738d3704b6095c2cb85c10d791c4619e8ab28e1b1214255470b8abe156420844cd8dee16dc37c44c9899a1564264425188c60942383c025002e144428783188e0b019c550834315511c0e0338a71068629a2075c013000603aa380c06900ce2a041a18a788dff095439446fb8a1e12a2379c3bd08011bc6378834506a22e3a378c06714d20ce453346ef8b0e0a4c2ce46ed868a0d0c56a46e98a2e16ba371c0e307c10a462c382910d891b8602083b08dbf1d1c2dc873e8dbb008400b80f28bf306642fc81068d4b0d2c5f346978d2e1a9236dc0e31ace1904338861a8dab089c13f46d38de61b9419486ee8d9b1b5c39a80ff0e511b2639486d705061c92362c06b00d2087c13d466580d6065624284ca82e70554332866b0c22347c3108173032a0a1427346c186c600740ce46bb83be063235cc1191b6d001600281928c0b07b40c943b5876a181433c46b785da0dea35ac165033904d622181348d6705440f78d8c818f051c06381068d630b4c16c82a68d5f053408346ab886611fa204c2af08111a9e06f80e510ad1a9636986eb01ca1b7234bc6970e02038c387469781c2037c3ad42eb81220baa30ec2af0b5d184e1e385dd8b1a15922a2c5450a8e184a2eac48509510bbe25584a900b60bba206c58d08190c3e11280ed04950c16182830f00650bae0a2868107bd02ae00d8db080eb02340458074809b0bac055804c85d7001c2f587410b761d12026c0070bd61d042dd825f0b3a1d12020c2eb0d410056043808b0a2e05f40eb40078e5a097c0208015009a1744003874f0bba1bfc04680270032022421c80f30e9a1b6c1de80e101fe18545a48b5508ca110c23e84550ea1001e12f8041000e174438a808d0056009c00c808b006a02ac38b832b087210f438880f30daa1c2c665831b01fe0bf45a98a77023e2f1a003c25f0baa17440208697088204b400385dd81560caa003c089010e1a9c0488439087a11f423d85dd0032332c046802b0116022401a86af000e0c6c3cd86e901fe187234bc25f0baa1744046808b0112001c055832b087210f4046808b006a0104043802b00320c6c34b846108b21edc3ce86f101fe181a34bc6af0d4902ae05580a9011a022c2ac85830d2d1a960208087004e006407986a50f6e1ea43ce86f10122038407f8ad88d4b0234044847b08a9094e070861a809b0054026825f0ea61c74129869188c21aba129c04101520234043808b01121e7c04880350d221f140968b1115f2094c1668b128d231f243cf80a9010e00ac00c85f10f5e0c7416687cf05fe0afc59a4625856a091230ec0870112181c3ce878d088629cc5d783511755181e3038b0506fe2c02303c38107062f522f9c5830b3917765ff8bb104aa2fd22eac0a90052067200ac04d0ef2097c02080ab011a022438285d5088204b42e887730bba10e422f877d08ea119c00a8c1107fa301a2eec705025a1d2c04680870056006404580890ee21774230876f012200d43bb831d0d4917762e887050bba1d2a2e8c4350ba117763be812d088202ac04380890ee611d42338b1901221abc3b745d584be0234044877508b2115422b855b08f60caa026c04d0ba9176e23085f2809b097c348804d0bba17c42b5860708be176c2d746078a0e0a822edc5ab056a16dc2dd80870112181c30e85f30f42024431285db1621187604680870032022c04487c10ec604b414286ab162206fc5f746078b6e16ec04580890c0e1f043b1812d050a2fda303c5f30c0e0a143b44607810e022c0448bf7164a024430e404d8d22181c2ee86b30b6e097c020808d01121ac4026845508ae1efc23283bb0c2a1bea358c5b70d6a1f1c3d0812d0d611ad62dd85f30e811ac605480870052022404886b08d6716dc3d946b1833a1a9a357c08d010e142c1c946078d22118422c86068d4f2c4457c825516151a9617f8b148c0f16dc39085b70c0e189609687c68c0f16dc02080a9010e00a4044819d059a1e84048862487b7181c33883da8d4719c4303469d8a1e16ba34bc5030a0a141c29546918b6e1d522f9c5110be519de2dd85eb0b6e1f32331c43707e1197624e86558cb618fa2f5c2b7010e022c10985ea8ca3) (ReplayFast.packedGroup 6 0xbe46794777890a12b23bac50f0e191d6607188408387069c04781c2881f349c20746e580221b922b9c0110eb108be2b885770ae626d2116c2a90556022c116822f00651a762b4869c83730a240dc45ef8a1e17ba345c63b0d1501062a380408ee700bc00f80f08ee30a1447e476f8ad61444231861c8ed716242b2476988b60f2402d805707ed1d8e2ae859c8ec3038c1ee42bd85fe0af23afc0e110491d76230847e8d0b1a141d846038c060f82387c6210cd51a7e387869e8eb708642bf85c08ea300443c7474b843208d23a0cd7d0a811cfe2c5827a8e6b038c3ec472b811e0512392c60308d516562ca849c8e3b1a1c30081268e3310f468047178502167238ac64304711c4e1578227058e0aa22a6c69f0d42190c338854d04711c460298da88a9b15341ef470f8ce20f82383c58909891c161b2804f06d9136e26d894c8e030adc2f746f58dea16e42db89fc8deb27fc2dd8a008dd7007c0c446e784f21b7606881388dab1afc31d867f046e15341ee46d381ca038c3f5430187a61592174c2e906011b461d6853c8d9f0bf467946c186522e6a35ec5b70b76266a35dc2130c3d1a6e34d85b90b762672352c28505121fc234dc99b0b6e2662332c5710aee25f21dac0bd076908360f0820c8cc702fc6ca45c380c6170a051c14f014501ce1d3807281d31434074465783e61b02318c34b0e210d76395835c8c2715ac3094615877a185230fc5110a8118161d0837288db054423645bd88be198a0c8c50f03210f6611083d883a314240e84015857200522cfc1f90b3d16ce029809a8b3312ec00244e38b5212420a1c2190506050c06f8cfa899b05ac0e14491886e11fa235c0e30c350cae21c832a87d310bc1f843d985620a9a0d1c1f303450e3e016801b03110e360ad81a0871315842654357890e142425543558ac609ea075c22105620aa2002c0eb00090d1e22f83f28247048c53042a589be0a9218dc345007d0ba6174834686030ba4568835715a50ba63a582e8859b2464152c4e312a1095e17f82fd122109460ae818683cb124401941b990722094142887482ab0b3415782ac827f011c1a784990601040e43b888702d621e207ec459027103a60d781d2817307cc0cf40af80aa2f8a03fca6f02322d62011c4bb0c09004603480670022008c3808a7c8047008c0088069068a1a92008c02300fe0cfc1a2834b0022329203fc7510023004408180e90046095c03f8113066e02bc21c873501ba019c05c87070c5211ec36a8ace81730cdc38a8113015e0fa43a040af804a005c18d80af090a199438e8599087d02be03580670e6a02bc25b8a90815f1eac070871880ff040c266843901d2040c2668599066e008c01280170636199421a86d280bb055435d40118022040c19b802306860d1438a806701fa297a008c0230206095c07480dd027e0044314847b00ba0d0c1a2806715961bb41c083ff0f310176047850b19a5004612b802301d2040c09f80b900fe0d0c1cd8345066e1c5420b80dd015e01ac033805d004a18a421c8a9308f61bb40a783ff0f76004456b81b906f6110427c846b1536187c0f285e8827f0cdc38a8025011e04fc00b831703730b641c4413f866e1c5c012801719a60c5a09ac33f1949040e392802281d3019c0748705154903a6011834b068a3212011c02301d232041ad8c7e81d3095c074802281fb005c5f18da908fa0e3c67240e985ba03a408982d301d201ac07e8c39196231a464681df017a1cfa07ec06b06b630dc6338c8b03be02ec39f40e980d22f6c1ad8bde8187077c39f403f8dba0d441aa8cb08047019c12b8aa10046019c01f8abd00d229e4061806b00ce2a340348a79004211ec55f82dd05a6053c54e8aab1576077c05f8259073a1a6c69b8a830d9e1b4435e8136807f019c19b8025002e00fc1eb83d9155e0c5c230871700ce28543a0403f80ce037401080e9007e04e4541403f80ce01a453c811701ba03a401f8a59082e285400b8da917c6146407e8103026a1ed409681b90f0504d628c82510f4e04b40dc877e8207019c1c68abb069a2aba07ec71304a21c3a01fc06700d229e406180fd1506051c081803e81fb008409c40e9882e01a416287a308de104a011c0671576008c1ab8abc807f00fc09f80e8815b009400b845f0c61008e0338abb04ae01a453c80c31542285419b8025002e1b9c07f80fd08fa11ec55f82d90b5e008c28c851706321d42011c39d00d6019c54686eb0046077c0f585bc80471bd40358067151a02b402e80230bd2179c69986571aae16cc54b81b7053213cc2778ab9158604d43598a83054a2aaa37ac0670106021454b84f315711bae03380bf05ba2a72373c067154211f4375843905b21b9a375c0671542285437b8741066e019c3758aaf0b761c1c37a46eb85e61d42373c067142a0cdc37384610ea21c5c2d746e78dd60cdc0338025002e1b9c18b82f9155d1d5e25482e78abe0fda12bc2e704ae1d460338751155e2aec1a78ac08ea3019c3a88711156d1d4619e83390e691c76035858909951c461a1871085cf1c741aa835105ce32c238ec2e704ae1b7638e8c988bab143c2ea42e786960d1419f82571949096e15a824a84af095c36e82e70ea2096c0338a6c8ea30b9c0338345068629c2173c0670ea20b9c5cc47518dba095e12b8337004a008400b846108be)) (q (ReplayFast.packedGroup 6 0x38c447473381be03844b04723901a1f4c07288088dfb1bf45cf838315dd1bf61c2837f15d90e2e2b4856d02b60622176c0550ad215ac176838a87330dfc1cc46d38fde1fe407287d08d23160c2908a7a8347068c54982b28be31b4c3af889c826f035c09b45e18a0e28da2efc34506722ada22bc2ef05e91156567834b195d0fa61e3876a86df0ef420d83dc865b0c2c19685bc85570c2c1f440159612005213ec45f086e09f200ac01508a9055600c8029031100562ed801502aa17ac1b782ab05a6115a218c437068d0dbe2f58b09003200a400a818b0bbe176c1b781550b6e10c22efc0150bd6176c0aa82dd08af006401380f1010e1c9c37e87330db21c8c14480df01222b9200ac2b508ae29cc2f88015145a09242ef850f0bc117c601380190e9d1786150815488af0b0400380158bd6005422ac73b0bc205521b7c089011a116422b855506de1434672436f8112023422c84570ac619242ad855508aa009c07c810d000e1a442838089011a11642f8845508f600641b18b0906dd1a466648a2705b209e21b7c15500560064348831d06de0ba43da87928f1706fc0de8b648c930abc50b44e98aba158426240b5806e13a405a86490bb100fe1a5803e82ab1d14377804d01521bbc0458089055605542ae82d30b391d56529875514a206ec52a4755837a06fc54443898aba0e22390cadd09322ba2218c78b0f8e1e843aa84310e410aae0458089055e0aaa160c08b01120ac41604a5394a62a1c0e08a94961714542544b098116023401a4b05814e18d402b8ac29597286c5658a4a95f317ac0034ad78ace15ac21f4ad58b6e21ca565c34514892b2605e80bb14712b1e2a5823490b7216c41180e50fd106be0d7840887170e2c18e4ac588e61aaa44dc8b301c6226a382c36d0e0a0d8a0f1c0bf03c52b0e0d781b5030d297e11182448c23145c255420988c60c441f8416f94be00ca0abc0bb03ba055c01d81bb041218440b7445b8ad6116c2d74ab98c52117c2168aad80b20fc2555ccf1077a33fa14fc2bf043a0a7a159c48d05652a9e028809a819f032c067845287d30f1c1f44aa38a4202622ccc3a70b3102d605a80709543118c1fc47c985f6126a26bc4391a01134626b895112b613444ab47b792a21edc47644d78f92253c26b894c953f16ec48047c989a613744aa47658f921d4c0b58764953b090434a4a9b8b6e2a662dd8872952f110409c4929863200bc078462f9252024446941e383c618ba549c16303f20672548c0d102192a3e0c28daf043e0a3c15a8057048d05ce25b81730661063600680130319174e28985d282170ddc0854a8d8192043a545c47108fd2a1607286328083150c02043b784320a14392439987320eda541c19b030529fe158824a8923117c248448f891e132a53dc48d098d1b46368852309f929e62d683f2945b0ad45164a7787a61042539c28f1a1d28b6147812e827f0dfc09f43a187420b941974a27859e16ba33ac14f0ce919be33f866e8d2702ec03846598cb21a4a362c06b00d215842ac827a895f162c36242e785ce12ba331c1e30cc5028623280a08567141c51642078a2a081a074c2b301d103e622c80f882ef145c0bb46358562289a192c45b06490836064810c83c307846b486350419083e10780b294e3016467780f294d70ae42d74a69844a091a340c3bf01c20f743408d10942b01fc5c28aa702262f322cfc4ff0b3e133a381ca1504290d761ae870294cb04242084a61821209ea52fc22912f529762ad855d01b527be4f784b094b3130c2b24a41877e0f7a51ec05901ed18862c68620946f149450a853c81f311bc07c4a3591c2237417c88de94670c1c1e583f6945b148427f43018b120c0250bc08901160ab250ac1f103ee13fa0c8ca17032121de24384ab142a21da514c50f095528062db8a00944f08841234a1f8e260b4c075829680ff01fc08f811514fd285e287848705de057209dc02d0275285602d84a89403280447743a384260762050c3a301412806144880693df0c5c24484aa910f043413d477f8ad217742b4897b0efd07460ff819e82bb121c28781d10a06057444345dd843e17720cbc19704e927562c582290ac926d606a856492fb32d43768cbc92f7163418048d98956158412248878a0614940db4877890e140c6c084aa90eb088c1128032845308a4115803290c3004439748578402067a187c30f0496088c01944018786119c200440d881a16342b18276819b033406785648f4f15c43d342c9859202ca42ac86110ae109c20e89c8884b1094215885490c327bc42d8421138d215e420841910c1195632a8234903f25f414388248faf2f5453b834517a11f3e14188048f8b35dc20847c18ae215d450647bf8ae215dc4dc47b9875611fa3dbc16b11ad1ed627084dd12391eae23387aa8f671afc2cb47af81fe2f323d5c3c319ed1e9617f87a48f5327642dc89d48e33161c38c47a78af215ec4d647a585fa270a3b8c77112f60a1c40f47a382ba3422020c041093907962c48565091e07923cec05b063200c40c3479b8a220e52345c16b11b1100e10c82830e4908de11b868b08051a8e35183de8bff18ec2ff47999ad60d9a3c7c4d507611e360b5874a8f070bc418c46b584021ad23c0c0e30c051dfe1e88cc68c430f442b244e78c42139a3bec265054d1c9607187248ef3) (q (ReplayFast.packedGroup 6 0x346b48d870351003604a800b829e05441784009818a01c2001caeb00260084013800915e6003c0018cd515ed000e0118ae3001a018c56c800315be029404c8aeb0976002c222402395d6000c56f8047149a198c577400f801a000c56f8aeb00c62b6404c80a5001e2bdc25d800b15ce07d4571863715dd003e006800315be018c56c80990182080c0fe8ae715c2053412c8da0800700245798aeb00c62b640118047149a000c259806315b2018400781f315c602ec04c81f915c2020c0ff8ae7029a179c6a4826515d5000e0048af3001e07e45708083013207cc57180bb00c62b6403081ff15ce05342f68673000602c4060802d1b3a0342001c00315b62bac220844f0c0a2bb2011c3fd0291003e0068aef15d6018c56c80c1005a011c526834503d212cc199866919c2067412786af020a2b9c08c813e801b2bac0318ad907fa2bc406a8009805a002456f800f03fe0cc40048adf001e07fc0318ad9029e2bac1ff800315b6036406b8099018200b450e86750bfa19b40528d37010602140068ae115da0cd425981a509f609bc2b2400f95ce2bac060806315b2003c33a85fd0cda34e40048adf029e0ffc0308099014a34dc0f38364801f002456f824f00c62b640a7802d0342003c0ce400980c62b64004825900462b9a004caeb00ba2bdc25d806315b2053c1ff8099018202940048d368047008c571806315b20954039405d80462b8c0318ad9029e2bac1ff80990182029402e83b91a6d0176041808515c213e457640238176018c56c814f15d60ffc04c807702a6063419a4003804e000c5718023004202ec02e400380062bdc010802703ee029402ec0b300062bdc0318ad9028e0204575806101320e5c1d683af0bda2bb45798aef0cda0b941ff870f065d008e05d800315ee027c56f806315b22bac1018ae704b2036c009c39b15dd000e0528aeb074e027c56f84bb00c62b640a3808100c202646b485ed1a3e19b405c80c715c601740118a4d0026000c19a80ff1a31031e0318ad9013e2b7c1dc80b995d60e9c0318ad9028e0264040809f15be12ec333409f805a031c04f80bb01722b8a04fc0c7029600b404f80da82972bac0108027072e0e9c6d28af6829311ec57840db95d6018c56c8081028e030404c8d3707fa2bc41ff80d588f62bca063c12900c6008401380db040234bc031812901b6080405284c115b2051c0408aeb00c20264060802f00360084013802d143a17a467080d50cea031c57983fb075e11d41ea89d50339036e52e84e9098a157c06d40d5805a0cc2068cd37013f093c0d0406395d6018c04f8af704022b7c06881fd15c2056404c807703250346031809f15ee080456f80d115b6080c57381fd15c20a6c0ac809901aa185a04fc1490c2e018c04f8ae303e62b7c0f88ae102b2008c575414981a22b6c031809f15c607d457381f115c20a6c0f98adf02b2026406acd350359027e57580d115b6027c04085c5149a017c1d381e315dd017605d84bb00ba1f1a04fc06301a22b6c04c8021004e027c0a5814915e62b9c17b804703fe2bdc5268adf15d608fc2cc40638042009c03180b280e70b445724063814a0e5c06a8adf01a22b6c04c806302962bcc1d7804715ee2bac5778a4d09761c3c0024063872e035456f806301a22b6c04080991ad217b4313867303b62bdc5758aef00e62bd20f7c3870b5d076e1cb83af075a2bac5798aed08860dca06ac0d501a6287425a82730aca12340f440a5873e2bba04cc1db005a11240ce809915ee2bac22480a501822874127822b03de12cc260852709322bd44bd80d507aa2b6423a8af30cea17f4336839906862bba0f7c44903b607a6016819e813311240ed802d0a3607bc0f48ae715c213940ce819f0132143416381b689cb11240ed802d033a07a457084fb03de2b9c28d844903b600b413784c5033d12d6016819c820f041c67183a08147028c56c449989822962224cadf03be2b8c0f5844585aa2b9a1dcc25504b22b941688ae6873f02f41cf40bb81760e7e0238a4c87330ffc1994365801a2b8419a84b30b9d0cc6127819c83330ae468740bf873600ec1ad81730bb218b405e85330771011e57a8d5f15de2b74575804706ca12d2007c4b315de07e4570808303e62b8c1008af700c2076c05f839f0a6217b4329851e8017053403082590012179c69b8d57001e0662004c009001617e2178cad904da2b9a171c0d3136902560a7814b15b2025456d4265866608fe1a28aee83cf020c0f385e683970bc4224413f84ca2b9203bc4b715e9011e171870f07360054222804709322b8c05f853500ee12dc56f8201047e0eb45768399039604fa11fc067016505ce05e807080ef13941984047888a0d94578807715d20b8c387839b1abe2b74390804705ba2b940b98adf0cae0d8c11f801d10ae12cc3bb833111ce1ffc335828909cd11161b28af100ee2ba41718af70a5e357c2224365882e013c1b2807a809f013c1b147d3817e14d41dc470f868a0d0419c8a4d096b2bc403b8ae8888b12d45748721067a1114272c70f09c9198e05f81ed068a166231bcaf5012f198c1a18531017e0e6c04b86368f8f357c56e47a19b4610523c9c793156a0d14650479386720cfc566476b848a343c3afc05701e51d3e3a781bf03762bfa3a7cafb037a2ed2399c5f110b91c8e39187331126) (ReplayFast.packedGroup 6 0xd5407086870c02183c093814101fe04a43bd8713000a1e2436d876681ef21842198388808f011c2e880470b421b941d0875100221e440238021002e03dc148876d01fe03cc0088069169e038438440f78ea200443c8806900ce008400b80f70ae601dc071847b06e5011e1d0801105260a5424183a30f221d443b68573008e1b921d1c43d07110e86430843b07110e7e2b1834687371164190439989ae10e42ad8346872f158c1fb43938df2108c3de438980ce0db21b9cb4f16fe0ffc5c3429d80d601a40de829c86df158c123436580d2019c3ca86f70f761f2c2108329157a04645ee435f88be11fa100c91f12a213544ab413584022b4409a8cb0863715842ae856309961ad427442018636080456043598a2a0c442318756839b15642ad843b03990d56070836e859b15ac06683e703950a9615287b5059a253a152c95b054a247a1a9c1ed1585058e0b180e504590d462c684110e16158c0b742038aea080a1a6c43708be0fe20b7c62102dd0d262db85bb13d1035630380d516060e145f042a387da03d209bc2a3026d0d0e2b586ac86830abc153433b8d1623ba19cc98d0836262219ac0850fce039441043338c2a282a198c331066620dc20d882c8667107421489ac866320ac4d28423134d0cbe3c5800081470bfc34f80a285ef03941de82ff0d450bc620c8cf30cde0d7a172c3ad0d6d0b8626a84810f9108261e680f0840f08242af820685a30eb41bd42798be21ccc45a80df131109ce01380f084df03d40f480f084db33bc51e4265971a16c45d34257878e0e9211fc85b1136038406f89868417082c3144081810221c20a5c3e10bee052a116c5f70471082e02180f8840715dc2b889ae84030d0c2ef41ff8ad60fa20fcc459151507de28386d0835b117c0d641c983921e8a011c2b9004507d610985d283e3162424741e18a2607820f6c509041507ae2838aa283d30f1c55c41e78af21eaa0f1c56d0bb9078615b83a2829f053c42a41df850a1f3a0eec4e109b5076e157822c8397015c68541bf81e203d402c8324837b156c1aa406380c61e4c1a4834106762aca031c063037a0d4c1a68aba837b32641ac8aae80c7018c64d41bb843a188a0d6c43907e505ee0bd86ce8353108c3d741a58a2633920ceccfd0809064e322867c815f11842888045808a02bc1c9418d8ad60ea20bdc5e50d0505ce24084d50979059617f83bd01c20baa031c063195901c615b807082c703941f0415981ca05020a9ca11025a230a0a8c9f10852218a0a7c14f083e10920a7c14f084610a44e2414f907a106c41f40d981b21d3c57e414d827611320a5c21b0471019613c827b03fe01920a4c2950ec618920a3c439199904fe10f877e821705ac34c863b158e127201ec03d0abe042a091c95b023f16dc4ae411b8b7616e44af4115890215f42a7410784361952082c4d30dc1036e5598381156103563038bd281a3034406a892681b3023c3a78bb303822efa06bc01d005a03ca06ac5c901a20be448c40d184ae1722063c50d0e01031615b851308b503060288da8817f037c14181270bfe18ca030c5a90b5a0184170824a817700b400d81868173144466140a58a26084c2a040498a4a0122051c2ff0935027e15a8a2d00ae29ca04cc4ab0b5604ba04bc571129502562b682b5043e28b41478a7305be09dc02b85cc810b021407080e31131021645880df1309020e04683ab0165002e0058b2d164206ec59440819182037c4cc407f80fe2d5c5e5811f14f901fe03f8a6d02322e0a03fc11502262a9203bca15001e01dc5a7812114e901de08d811714c501ce2b486e880e3084c16f40638f260d4455e4061860e0c4c1f7830e80bf15b4535405d86122a82023c2190e4900f61bb83c4804705ec077824a802715842ac8276801f01fc08e81250245003606581388017002c62381bf1835002e0e081bd182d001615a8a728007088453f400195d6004c0238a4d000602ec0008adf03be01dc0028af4800300041008af700062bbc31b8aea80032bbc03580030176011c526805f15ea005429a835b01660e5c0118aeb012e2bdc00683af075a06945798aed049e002c042800115b209b40f08ae680030ffc08383a1000219b42ec800e80472bd457584b3072e011c526835b0006025c57b83ad15da36446a486790fa5000e571800315e9003e1a2817280130d640044003808e293400184b3001e2b7c2e38add00c22baa007c003096e2baa001c0030e7a000c03580690712003c2c582dd04f5003e001806b15be01a456c800f0dfe2b92007c00305a2011c526806b15be2bac0528ae703d6004c002400380460174264805d00462bac2748aef008e29341a58015000628740318add1a0e056c2c581cb15d2003c01e866d0bb205ca02ec05d15be171c56e806315d501960b2819e80c7011c5268061817e2bba02ec02315ee011c52681ed014a2bac1d3800586960012011c015008e29340fb8aef01660e7c1cb83ad075e2bac5768af31b2202146a4805d01f600ec56e85c700462b7a02ec01515de011c52683ad15da2bac6c8866d0bb2352404283af15e60e5c1ad839f00462b7c2618071008e29340018a1d000200f401d8ae915ba341c0ad81cb049e09ac05140238b861112007c39b06721b1a006caf7075a2bb41d78af3010a01941cf839702b6058c56e8ae103ba))))) (q (q (q (ReplayFast.packedGroup 6 0xfc1f44037807200dc00045d3923a04d62dc8920807f00fc09a45cd80b2016c12645c9900a10844a1425f851e0b0412f45c58236256a2e1c58f19b516d62dc89ea8b5b34ec03c824c8b5714541a1459f83aa091a2ccc0ff128516562dc886a8b1316e4431457b91ee03fc49743f98b722172122c245048e015c66840e781ce09321cec5b712590c4e22f879907f100261ce800883af022c04381d685cf16b42d582e6804b28cc0128313061d15e61a6851f02ea0082155c45f055515ce11a85470b2d15c61d38244866b344c54983d8810b0cd4042885889b7157426d433f9a760cfc55442cd87260b3444b442582222fa2100c559084907760ee82008aaf0a0c3284555843e1daa004c0bd0011153e284887681cf01640734531951a043c112823289571454255431d80b20c72297c2fd05f62112294c56d00461e0a293c51f0b7914960898be88a3f0c3418181d5072e10c228dc3f107f20f2c0ea43b7941a0edc4dc44f992020a1c40141a9850e06a21a3c10f151a0f341a343b7876e21ca0dfc0cb037d0a2e217828a872b0c241ca44e9861a015c1fc407f857201fa18dc55706350c1618286fa89cf27e4214886a826f032c0014043826e010c12344e58d4a236c14387ee89b7158c11287c489a7091412380bb0ebd035e11180d6899f152425044c588de0ff21a7c0e50c05054e0a989c0807f00fc3188aaf069e2aea261c21903c9067e2e7819e819b033407944c18b221bd2256c305095912f613e830b086e1e6225dc8070b72200a25ac5b7100d111e223811f8b76047a0dec4ad0962157c0de41f38ab215842af8569041a01920cfc19f03e6074a051c7f501462442223c3b90a1e14e42918446895f15a408044478a1e1d04223449b8b1a299224cca2d000a03b41cf448f80f201f4258448b88b216ba23dc031003e061a14ec29d12a50ee61dc844d889a11762db8952889f083413a444d8b6e0a76269895883bb077414e81dd12311126516809f030d0ee622283b8888f005405944458a0e148429c40db81b61ffa221c5a30a81082e123820b0ed503ae54880ea887710cc382425d883e10ac3fd41d581de09720c4c1d303120752212c55f0829106e55683f28833005428883a10eb9103e21589ca82a3054420d842310b90ee6116837389ba047a171c227058e1b9c389425d81da00ca116c5bb1af50876548827e8417032413d41e5877a039411683dc837b16a41f8417187a2079208ac0cb01e503161f483ff133e22b44dd821d13b20afc2bd89cf022a05c44e680c5041621044b489c901fe06f44c082830bae1e320dec9bb022a063e22f856b05c505c610e82bf025a3584327860d02e2272423383c3088d05c631480dd02810456456821d057e271c0b889cd081e26040de8115077208e431c864b1ac21aa409481a701f200f41598372822b103c4c0838302e2273422c82b70a2616bc2a985510aaa103c4c0821d057e15ec54286390c861b2c322864b04ba35840c7812901f2114c4e48465077a04542da89d10a36133a207c171139a11642b682e3856a0c820b8c21d0af604b41df8d610c9a193c346867b090205c417189d087ff16dc49043fd878e0ff212bc42d04ad0ff6314842d081d0e26230838887d3122c3d443858a4e14a4059418980a606221c1c28310810dfe10c8104824f1604141812681470354051811907060e141c0837f165d0e1663c83851661028e051872d06fe0e1452d43839666320c1c18c7a878b0f1446e43d595a604645f443c582d6232a1dcc98102d625a2166c3930e69035e06b824a827304e400680bb0005004600882cc875300446d3435180220d420b7c01102dd072e00881ca83b700440ed40838022020a0f2c01103c9018600880608093004402441c580220712107c011041d04fe008813e8593004416443a7802221d2187c011061d08a60088228860b004418243a3802233e21d0c01119ad0e7e0088cc6816700440594033802200ca1cbc011197d0e4e07280e110390e2628c805e86e7270c4e489d1115a15f424082f684cf099c08842bd857a1eca1b8c5190e010d961df80e3045a1d821aac16b01ca341434186870cb6190c11c823b0a961652142c289050a209a171c37103d50b3e246859e853b134c48d4291938e1e944e742378aca04ae008812a837b1d644e3417b88ba182207bc515199d036e4a8828911cd02b6171810c8147036c52b407f82fa145c46c406b8a2a019a034c50b00cf11841244025872e092a010c39f0495005e21480e10145004600887470b6e1d0a008c3a30e5e004436f8021002e1d0c14386d6802f093c14085670ba21b2415a80b9002e17bc2ce80ad0ab21bea00bc731004a005c18c873905f6093c36680f6804305ec39480210dde1bda010c06900220a040358275059e08dc0348011050201ac13a82c70dbe1cbc01086ef0a1e1a743c2871b031a11643d687c3084e1a02010c6df0e5e0044140806900d606f403380250042005c078800f08f611f414e807f15ae02e418c86f107ee1a5a11bc06900220a0403586c5037a1b7c01080170ada0ad414884af03c600141b280f307d60c820bdc5b70e8d03de03480670fad011e17e848102f5004600880470e8616dc07b8796824f03fc10c823681ef03dc21b838881ef011c3a185b70e3e03dc1c986f90f7a008400b87b101e6) (ReplayFast.packedGroup 6 0x21a450388bd0256064c12940cd8b721e9c2d882bf036e03344d689a1134e0cc41de82ff07b612044d980c58a0e03121a1c9db012225b20a8c95f01af096c19980d702a10cfe2dd89ff057a0d2206bc2b501ae047a0a8c151066b16dc101c807050e24120a8c20308ba16dc14e81510b2e1afc33f893b057a22bc4ef825310a50cce00d802f059f158c111852684b7006c2b08225044612b4017401b859e096c00d802f06ae02ac1b18368860f105c38242679116250c133893881af123415985e101ad0c1626e895c8603172c2cb425b84b60b3c079804b00b20da401742cf805e096c160c4371ad60db203ac50d00e90ab62b685f4854b222c495809111ad0a461ba80b2827308841588139055906de4fb88bd1362281c30a886881af06dc2df80d684cf094c402425d83420e3452f425984b226b42be89b284b315fc2c08a08838b071418240b7817602da066c0cd10e10956640833f18f905760ae82908493012427f403d834e00f2123c577057908f62858342841f1484246870684030ebc23f41ff882e104c0a7412b937e21a44d881bb140d0236077811480d71254095806b011602320bec4df09aa21b2035c12b09ee13ac054806a82e311541ad86ed157d05760ae89f705f20bf44f1415d85f60bf44ed405f88fa017a08ac3970a4d03364fe89b70666230204ac5b9109d01ae249808d19ba14aa01cc397019900be03d8039005e0ad40358a2d012a163410f838902fa04542aa824507a61e8208ac52904ad025615a8039012a0b7c017806b0b1a087c04f8005145a15b408a827b02b605740e8848503fe03320aec06b145a00bc2c68039043e0454547827a822b0ad40178a2d0b1a087c04f856d048a0f1c12b861319b612940c34095805e01ac2c6821f145a00e416a8115012a095c1c4817d0a5104562c6821f013e001451682b50ada15540668245004e09ec2e3848504020974239820e80d701ac0ae8315014a0ad401c856d00d602e40b88249005e1e7412b811482bb0ad40358039005e084c0fe83a3049211cc1fe815d0d3a11f4209415d849204560ae84d280d700e401785d1056a05c4035838902fa045415283e9049208f417a80d118662f5c63e8ab704aa04643f8423d885a0ba2035c039005e0ad4124806b048e05762b1855d0f4101ae15a803903fa05c4017823d00ae0964035817902ba29c40f6415d82ba095a12cc5d109a610b412c417180720ad412686250aba158c0178d270f4101d603a817084bb087c26942499a4e29a46bb41f397521494569415f8bb225d201cc2dd0071018643382fd10b100fe23983a2807300e40358060807307cc01c829502be11f412484a7007d05c6246830102e200ca0f9c35700c301a401cc02f03e610b417a8061052a00e20f9c29504b201862838540804b018401241c9841a0f520e3c48503e5055e16e861e805f055c017415f85d2177a01fc03f0bbd03f616e853e818b148416740a3900a1664481402f805e0a5401a402f856a16b401782b50146093451680a702920d5c06280fd07da0ba207ec0a3145a029c0a4835701f9028e0518157831e00ba063c5070319028e01782b5018e028c02d826703fa072416040a3805e031c29882b50ada07b4183825d03fa11ec034845f02ae09240ea8d1701460cd419281c7018a04e40af433587c6170a051c115099213b401f80a2860f051c01740c7805e031c13382c116120c1c24c42c180d21e72063c02f018e00e2133c02f04bb15b4061c50d0185031e10f80050ada34342c383eb07c6159466d80c7090e11220e3c1c706b9096617483e883fb0b0400341fb92f2171c16f404d858201320e4c17902bb0c1c0ae41c784ba17220c8c5bb09f105761d3859e82af0dbc1fb40fd807e0312061c45f19c900be03d802f018603f412f81138a0e012429c40fd8292053c21f8357145a0ad407380a70bcd030e017850701860b742a040c3805e141c2a081fb005e02942eb82b50ada0c84283821105aa071c06182b3087e171c13a82e9018a07b40c8838702b9030e15a81fd0b3a16fc034855d0ab2140c17784d2816f0944046402f846200bc51680b7087e053c1ab82a515a630a406182d305ba325c63a815718b62a4c62180fd04b2109207eca9f1205030e15a802f145a02dc0a7843f06ae0a9405380e70bba031465387f905fa1ffa05bc02f029100d608f85c4805f00d42b681fb005e07f419a843f029e090407582210d620b4c16e80b70a12187450f81ed01fa01a467740b7854a07246218ad317d22ea45a38c75192e044c05b80c283f7088415a81fa83fb088415a829503f718d402b80f300d2032c5388353055903ae13380ea83df0e74495403583de05e40be84870a1200d40db81fd09fa01a417741ef8bda07ec0a78241051e10fc1528ad31752044c0f741fb856a115c03f8179090e142438181fb0069115e2f6814f087e0a942ee81ef9536201201ac1ed0a12121c15a856d006a07bc22b408d89fe1404046812a8bdb0ad414a8ccd0b3a1574123805701e601a423e8cef018e07b405d41fb83f60b7a2f4c4b51009179e1ae80c48bcb157426945df924216dc48f45dd8bae0f561ea8c86822b341c68982de8227044c212402f800a027c08a8712803f00bc00f80f2835316ec2db89b9141a06a443945d98b7616dc4bb45d7856a14c410f82448073)) (q (ReplayFast.packedGroup 6 0x64045802901121d943a9818b16c62d74197829b05aa2da2062c22b14c103063aa811901b101162858375008902f621c8d0c815302f428e86b880bf1444124804903660a4427e400b80be031424b80190052061c51680c5092e017c00c8029030e02a4043808b088e030400d85db042a002a062c05f092e280415a821f0502134c24b805f140228b404f818702c209445478281005e001410f845f086e184c1068275059602cc248820107561412061c16b0fdd030646382890fd902ae39f80c9110d017e33b80c10712030c0608281092e0ae40978d5f005e14342aa80ab00be0daa061c0c105720a0409781750332015c08a802e818302940c840a78c8e082402e40858396010601886ea8043061400640078b6e080c0618069000e1374061859100421aec15b850b08c2024c2d780f5010a0a5c51240218186001c28584e100420ffc18480cd0699008600384dd092e16dc44680210b2608d44cd897714220d544ff402189ba030c06282c3014e266a003c00700d2030a003c021000e030c15b823c8043001c05285910b761bd4112842915a9001e00380210182030c231856b0b6e142c30e80c30bb2142c085816b008216ec35f89c10b2e041c20b82f31542033668b8cce8183001c35e404182d60102003c0210ad6030c23183210ede001c041c51102a1008601080830bb2042c2dd86bf0f7e03342cb40838d7a008601085b7010622544b782db0375020e06185db08c214442db810b0d7e020c06085770b2e105c1d0847e818326a40dd84291071020e0b588a70432041422288be8043008415780c30172154c2ed84610b6e19942f080c51322020c20b8339018211fa041c9890b2e1afc33f82791a09008604180c308c216dc0628279025600844b789a9137a27d442e874d025a0bcc0a1808f0f3500860dd8429088a21bc0108838825719944128989132210a41df83008107030c06280c308c2001c28885b7113a04ac35f81390aee165c20b847f036e084404180448273227c450889111461f5410d816b08520d92095c63b02161c8c3198890818b0ddc05740c3892e0e741dc85b70406030c017801b018a117c21b84e9025605d433b81148257031422f80c3005e006c21b84e90b6e16ec2d980bb04a2063c46185d9012204ac09c8153027a2c6a095c4c5058a0d1c12081a881cf10dc18940c58b6e03142bb80e7127610a440340c5953e0cd406182b50a0e06342db812a8187030c00d8349014a0612061c0c3003603140c240c38b6e064c2db824d0036030c04981848187006c0b480c31275093600d81850b22029434d40e9842603a2123c2ff07bd08d6222829c83231af41448a9a8037006c0068a2d1401030623980b2814f16dc2c883b70de9006e00681910036003414082b703c2030412684e48037003414084e50b2207f4053801a845f0fcc20d892907e1088e10f84da839b143c19641b9839a166a06bc091034e133200bc219043623c2006c357001a005c062c5b70189030e11882ff09461a84321822e802f16dc0068093018624b4446893b002e201a061c5b706ae003428680c3056e06340dc40c38b6e00341ab80c3018b0294182895281870cfc2b6800d0186003419f80c5014a28b42c885bb0f7e035a062c5b706ae0ccc052800c812715ac061400d801a28b422382230b6e091c1a9868b012625ac08586bf069203143508643046a08ec2a380dd0b2e18a44ef842310a503161d889e50a0e162c0624093801a28b411185b7048e117c1a9868b088e0d6c08586bf0b760d7435086431ac608d411d854701ba165c20b83f306fe124404987131152037c403437f8c520af21aec45f088e0ec4251849d05e60bec2a18597082e0fc42ad831306b90dce506842310e50d764eb89d30a0e03121adc68b088e22542ec835b0d42190c11d80df10350d6e1d8844512e50d4e0068a2d067f16dc47742db8852206a123c8ef088e091c4ee88af037610a44294247888e1a2c117863f0cb6128c17f893a845f09e411d41b993f221ac27381b8818b15ac22f861d0189054616d81b6801b0544006844506e6088e1ab845c83f3234426e88d4801b164411182b5005e07f400683570b6e24ec4a9892d120a07e4403422386ae164414b85b712a623bc3458c1e83f310a412341b185fe128a0a8c15106ae16442db895312b224143a4802111de0ad4006802e80431a2c1bf400d886e0084046801b0446029c3588a1f036200340fc80b282a30d5c226822f06ae16dc4a9893b125a054440343338b76284a198c16b11a501960848064843b089c10e82a8857b0af4211841f10850af6207886284cf102438985cf0dba09d20dcc0e30371096e31481e9078e10b424d80f0844b16442dd869b0dea02140dc420f8b7223ba0ddc0e50373151436a8596836f012429e41938b2206e440f40cd8b6e2a6421480cc82cb173c3be40cd8b7627fa00dc5b70406006c1ab80cc82a310a415e412b914e26a441c8017802e10a42a182bc81cf0af449d40d78b7616dc37a833f085221ca066c5b7023e254c49689050aee201c0c7893b08520af4107829c8037006c10b855d044a035c0a8825b06660ad408780cd050209340738aa712a2222c495893911ae028c17f80911601033648680cd025624e40c989ad114a25944d08165106d064e4a1880504ce064c0dd412b93ee) (q (ReplayFast.packedGroup 6 0x3a600580c109ca208a060c4610a22159c080861e8143118400d4073856e01ca047c16b11990216017826e8093055404240378016001c3b8402b9102238406f87f880131c14017802b011e01243ae847f0012006c388870500f211641af80a1018203d401b40c1875a13d41bd86fb0081028623f85a90e8200ac3ae800900361644382835f03da0554050402b811e01243ae847f0012006c38885a90e0a01e42c8845906be09b402d82e5062e00ac3a080370143148c6c781fe806f00045d38ba314de2e84050803707020ed2047c7050eba0024095801a80930d7c3828049112e0e4c4bf4049859a22ac06f883c8013041c3ae80090f3e0122004c0c106be1d74382808f092e05740048169047e03a408b82470a9215342504117938e045c3508643047608e40058219134d045e170852113f503a634186870cb6190c18f40c1811e1c1423f845906be1d744c78983130e260406083bf048e1a0c32d852105c22652047c0090e0a023c095898081830d7c11f408f86be00240b4870508fe11643ae80e9047e0d7c49c875d06be1c14099800902d2046c4e188ad01ea045c11d86410c1a051404780c10df9046e3ae835f08fe116438281330286002417c811b0d0e34142138850828727cc4f082f9139904ce004870508fe11641af813313e622ec4e680e502361a1c1f0842710c904ce1af8009047e046c3438a41127104ae03c82e8823705a4321823b0472002c10c890281d3057445e8a0f13ee0efc07283df0d0e190c11d8239001608644d840098e0a11fc22c835f0eba0d5c083815d001222f44f18993141e27dc1df80e507be0bac34389710c1e344407489be8013041c476875d06be1c141ab810702ba0bd41af852d01ea08fc03d8b6b172a2e445c98a6702da0022083c47f0b52150416e8ccc8197238c14187fa8187093c07f811117bd017e2dc8820803b0074099401388660db2006c713081206cc1d48409001a13ec08d82c703ee0de416e8106801b0abc20481b5044e046c0f58163035e032c02f81850a0e1c4c16386ef0532002c127812b0aa6156427b80130b5e09fc06186dd07f6110422d817b089603d400687b7047e2da45ba8b710d661964236412b8236141c27e811b0a4610240d983a90e25017e08d80cb035e153c08d82270c92121c02f80c0819710240da82270c921c4c0178005051e027c58280cb038904860c287b71461046e3778034822f002c142800b0706267a07bc02f11ba036e3fa800b050623ca06cc483122903161e7891481870abc113816504390306287853909ea0eb437d86b7062a143c2b48459020102ae02d830b04a102660b581aa80bb10dc02e408b90c616e442f40758b72251201cc1f3022e048454040338ab6135a013c39707e9003e22c84508017002c007802700320a04019802f056a0d8c2aa843706160daa019c00f0dde1c9c36c82890e89002e005873b001f01d401c800f050200cc242813f0131019604f817900ca04fa03ac039001e0a04095403980ea0a04007821f000a02ac0cd858b0116071c01c408b850201d42f9800b00d901d603a800f0116090c01982810186047c0608075001e022c12180330502030e0fd844f05aa0c52060c0c30b8902b619480911679022e516800e80eb003c10f8281046501b64a985b712a100ce00782b5005e087c00582810e3200cc26980a5045a2542019c11b001f03040078719014a28042e2400f80160a0400785d101b6030428b80330e1a05fc0bb8569090a050c0f8806d06a209ac03a406d8502174400580db0a2e15a423e8ce4801f002c140839101b600cc2c580c10a2e121425481950e1a05fc2478569012610fc07a818f00da09ac007403381820a040b785690a2e022c0bb80f701b20314032803307a216340568ce504d2105423b8410815b0adc16f8101199211f4206408b818205bc28b828102ee036407b818f012607b407a848f05020e4421f89ef04e215a467784a5011615740cb8269001f003c17487f481170bcc07a816905020e440a7843f00da085c0568269001e022a056c0ad04e9063e15b818b8ad21184304416f80161bbc06d41638b9e07441534143845205ba032c5690abe122403240f7856e07ec0cf40d982fe0d5a032c58d0452019401940c58b1a0312060ca01018101162308491008a11d2060c0c102c6050c0c540c18182062c12d80f50dde08fc46b816301b2027407b40d98ad2036207bc0011116024449540c182c61bbc06085c501ea08fc4af831505aa03dc23c847d0e0a053c13240f78a1e12ba060c1630ad21bbc22f818b0a1e073403d80f7013a235c140880511da222c06f892b012200045138101041a09d42e78d79018103de18880f71a2e0d620c5c6ef0b8905c618585bc82c7002c377895081b3144423080d882a7161c19541518b6a279a0a1c58b0baa1dd40ca805b150504f667e8d04827305c44be40398ada087c2b2809f00720012097c1e9046d04ae2c6821f145a00bc15a81fb04f609dc12282cb08be2b14059411b800a0b040174119886e0db2055c58b015503360528a8e8017030c00587450199044e31e8144820f099c2c582e2820b141c22f856b01b1033608980cc81b304040db40cd8186002c4ad80c3023503262dc893a8187161c38b408b8ff21f440b187ee81131fdc17f87f8810f030c3f64029810e) (ReplayFast.packedGroup 6 0x160c4ae89550b6212e42034059824601e406e823101ea02f448082830c6618e4322821900e2250431182bb08721dcc192809512ba016415f81db121501e603c86ef120101e6444848300f202be03088ea80f3250407f824f050608642ab80df0c721904322860d0ce2188c12982bb126e10e40d68323068e158c4a38b4f02820b64094812d0552242a038c4830245018614a80608083177c01788dd008201c44898435122a1fd420186ef11e501c605a8041924202bc2ef8d0d11e600bc46e887f0fea155c31c864b0c7e196c00481311232246c240875b0776010446583c5013212741798419074a0342020c5df124201042b382b70a2607d424581a7122e0a7c1df89071226117c30e404180e2177c020829311e5010609a891d0012177c03c8913018a00bc46e8079026a2474065891b02d201c4140874b0c722464240875b0776010448983c30182033c48b83a508321da418c40cb8bbe03040984079805e2374038807911e6177c3fa840301b101e614985de80e3174c065807900e1032e2ef891302a6177c4898167122a00bc004887f11ba23cc06587f4819f120431f86390cb61d6c24f83c305e60c9448b40cb871e0a0c06f80ff0d2a043c5a740c1922602d621c85de80f30e442ef407190fe00bc46e80e507ae177c29681690b2223cc10c82390c82183406082bb00e206140a6849701ee01e45c48145016a298a060c02f11ba21fc0728169043208e431c86450bbe036c3fa86230ba22452057c5b9123902a628385210d22068c29d4095864610e40df408d823235ac1cc408b801a001a043c263021d01fe30d86e305f22452004c50f0012150423e84ae8013143c2b4800908f204042a040098a1e002429c405380a2014c001405f92ae250c194891e8097236c464816b11f9011e19d8952808b1edc515401385920d02007c00b0502004408d800f106e120c2d08ccd028e16742c18839105a209c20b882b0ab615642b7883306520ef40098aab19e616e4232846708d21a0c33e8835105e197c3308689080a011441884d5090205cc1788361015212fa022c45908a2143c0e782ee80270bcc17e82f910622c2c414400f82360044140800f0fd2120c2d08ccd028e16742c187eb0fbe1f6420b87dd0ab615bc3f28329002601143f182fd1556119423381cf0fc10116008811b001e1fa4140859d0ab2004c58582f300fe16843ec85830fca120c3ef83290ade051c3ee8ccd082e1fac2dc8aab0fce119c05783770fc1004e008800f0502046c3f485a10fb216742c187e509061f7c194856f0ab2156c0a387dd199a105c3f587db0ef20be434185b91556196c3f3846508ce0b843f0804b0fc5003e00882810026011424185a1199a051c2ce8583082e156c2ac856f00be20ec4268853108e2114023800f05e61bec04a400f802220ec19488450b722aac427846508ce143c42482ef001d011e42584d5008d017e022846106e20114140859d0ab2333420b814709060044043805f0432022c060881710b2217c0f2816902d612ac433408b808a021c008805f0502051c07a859d0b0616842418589011616e4437408b87f203dc19484d901ca2e7202fc011104a03a402f4087808a0a04030c5a1005d0116009811b00222144034801480270114030811b0022029443885b90025018602280a5008a01fc140859d0b06051c2d0848300220df407b808b05ea021c436886700c20ca40be8c9e810f0df41d985950a5e05f4652407f850216742ac8ccd0b42120c008807f0c22145c009807901961c0422c847701ee04e423387fc808b0df408d80110502011440c84830b4233340a3859d0b06206c407880b082e20342ad85590ade20543bc832905f21a0c55585b90cb61194233881705c22044409804b88b2143c1778450808b02441be811b00220a0400985b9008a201424185a1199a051c3fd802f082e1fe426187ee808b046c008828102d2201440181470b3a02740a485590fde03d40438a290d4e0002009c807002300442418013002b002c27288ed03be240a009c011005e00546af8012802b00bc219828104461892008c015020e012c08d8011022e002c14089031286257c49c861508ca119c4a48459063608cc31280cf0ebd0056083804b0502002c298802f056a046c21b80f31ad602340e480150062345c02280a3054a04aa022c4370089023614082b5005e047409280f3086e1d140188d17149e0a94022c327008900c621b857901de023401881750ae1012e08d810700960a0c476412b868e2c1a025c11b020e012a08dc00b066900460058335020e0044025c00b12050046083800b05020a0c143895704b223b43a282b5005e09742c7804b002203ce1b78430802310dc077808d1ad600c41b5857102c20042025c107050e0a0c476895f0502002c298802f056a250c051811712720ef40708253083a185433e846508ce1a244a4840508b2046c06780f30b9a012c1b4411b96b612dc5a54117822e0a1c4454117801621ea083c00b020e21ec0058281028e168401781070be6046c2ce855b199a105c46d800b11f223fc47b890504a619f434386890c1e1bcc2008465022e23ea08dc00b11e5041e14085a1005e0a0c46e8281028e1684017859d0ade333420b85f3050621e447480cb020e238208bc45908a604a40ac4107877a094c07f83290339)))) (q (q (ReplayFast.packedGroup 6 0x111c00585b7011a00c401f85bb0b6e1634150887300ae010c15a8a2d013e087c03282ad078e134a021c5b70b7600fc43980550852010a02ac03f0b761af4223800b0b6e21cc01885d90b2e015404d822d13fe0aac1ab86290276021202bc03f006217642dd8447001616dc14786bd00ae165c02a809b045a27fc1ab86290276336202bc5bb0b2210a421589ff07d20aac03780208087096c4ff4031807e16ec2db87cd008600fc2dd8447001616dc0188057011b1f041b9859680af16ec22385910016008c43986f508520892018c2b7088e002c2db802f043e0a3c018824510e60a340468a0c80870adc01f800d012a16ec223800b0b6e164416988c310e6023450680230dea10a43408597044a025c02180f8807f0294004809d088e16dc01f842d086600bc023818501ea09e45b9403f813a0024005803f0036141c01082b5031a015a01fc5db0a221d7401f81b6813b030400584470b6e165c2ba894480ab05ac02a409b81c6151204ac5b7121d02362ba84230b2d012631481e90091021e53c824a810716e44a54075884e1e02039c43d000100de21c8000804f00dc481402596120c2c01280ed02e20f2c1f1839f03790096185802502f2060421b8026804b0b9c0124057856a087c147858d019a082a029c0530135007612080f508be007402b807303050156223800b0b2e15cc2a1865c80330064139404980aa03c2011c1e9009208ac01180f10c5101ae27f82d10a050126314858d0046184c03584870a1a0adc1e3856b0092075c097406b80aa095a011c629078e078c2498495043e008c28680ed03aa17ac03540558212163453b84330212163401782a314ed00ce51285ae8003000403a803d0066108402080e7009e0db2019c001012600cc0008ccd007a01d41fd82951a1a0234088805511b6037c0418131037223fc360804080ab3434666807507f60004019808d022200f414a80ff010e2d6406f82dd05b22f1404a8b07013a2f8c02a8aa0812b02440e088df177216ac0c24087807a03fc1fd88c701be021a046c0330002333401e807507f60a5468680dd151a007434780ad017e03fc5dc808d008204c404a408d803a1a3c1fd8a8d007a03fc5dc80ad0bc602d404688e8816b0fec546803d01fe00742f181a1177a037405a84b717b902fe6868ccd00ea00f4000803307f62a3414a801d0d1e02b406e828111b6232447e804b047618fc32d80bf0bc623fc04c82f30f3102fe66682951a1a236c06e828100ea00f4000803307f62a3400e868f015a012c11d863f0cb623f4020878f026223fa056c0dd026206e41038041154e02fc47a88c9015a23fa05fc3fb01fe030c3178b06806701d4666803d1a1a21ec07f83fb017e2a340008295019622141928033153a2ee40498102806706e41888032819702fc06e8ccd052a21e4686887b007a01d41e1812708ce223205fc3990001021e1a38b588003333414a803d005603d403a83fb1a1a032c00088db01fe04445ac40019a1a333414a807507f6032c05f803d00560a04000846106e2021c43d82530db61a1c4788643055e08ec0c5804a810f100c01e40019a1a333414a807507f6032c05f803d005603d4140846b0db619f4322800110f621f407f82190c460abc5ac82bb010d000603a8d0d199a0a541fd80cb017e00f423586870c86183c01580f5050218cc11d88f502d21cac00080911192078402c85b9120902fe01e88810af623dc05f88e08197333414a803d005601d41408d0d0ace107444088f711c218cc10c863f0c7217ec3228623057624ec2dc82bf00b224240048d01055e24cc2ae80a501720a9c46680d71245021e2058087055102d65f48a8d175102561fd80c3012a0236198894c810706145ac8b6f01fe012a03ac075199a186416e89450b72187c4a040758c3201d449e80b5128901d630c8ccd124a020c49782ff052a238c01e80e31a1a23e41408075128204c449f86330c7e196c04c80a5119d020e30c8083011a2452041cccd0c32033c49e8d0d11f2032c098893f050200f414a88e31106037c319863f0cb61cdc1708925010608f2067c0090197016403ac61900e903166988d5f03b1030e07f832908422f745468b9a818316dc18382bc817b117c3148491086210dc10083c908e902be02d85f48113117c28f851a805700ac07080e310f100ce017843908be02240048033045d022602c85b9111900f62f480af0ff2022420b803d0fee03043f780bd0ffe34042b785830b0a161c40087fb0fe2120410c82f70fa102262f4808901ba03041cc86d2811317a4007803d017a1ffc05780890ff20f84343864301821fbc31980c4815f02bc25d403d900e12d440285b900b2030c3f6803d018b1bbc3f840c38ace11840d2403d896a20142b385b900b21444230861d0fe60afc3e880c10fde02f43ff816b001e1d2c3618639025204b432587fd007a0a7a060c5e90976030405e82b5052a167405285e4818300bc06084b5052a2012060c5e9086e333205ec807016b00242dc8058815f1b64082409591ce23a414984d50652030c46d406580ca121409f4071886e01c2009c6490025021e069808680f30cdc12a4071857215e2035c48d00d501664018123015e048c03c823101ea02f4480821900e225042c080dd050618cc31c8059128e0f0c2e0864501fe0984311868909ae) (q (ReplayFast.packedGroup 6 0x24c001809f043601b40218029047207bc320875d0c1a344403c400b802200d4052806b012a0024003804300620ef404980b107ba079434382190c86002c11d4011802200d40528027005e10cc00482b50446134a013c035000e0ad40358033007a009c056803b012900ce0458035014a0024034401180d600cc01e8281000e012404a80ff00210126147808a8077107409e81e6806710ec0174031883a00f2013c0270105008e02c805503dd006e0528034800700d400185110035000e01a800d0046000c0f780091a2a001c036801302d600c410c80af05fe02fa018c06d02d6001c0098029047200c405a811280530bfc11c854d0c8219c40254023806a024c00480030562088400984d3143e2a5c05d81368027008c0098029055e031a014caf90209008e1e78034803f003c11d40138026095c01980488027163401183c704b6004c077808d1459004e2c68023078e087c017842f051600540434003800602c2008c61b083a1c72001c007001a009c157808f010601742848011005e07f403883d9036a01442798221002600a402780eb00a600ec0b48003003e0c740f780a301a900ee003800d004e0abc047808300ba14240088221002607f403882a907b204a454984f309de13c403b803b016501de0368027000e026c2ad8141098e182c05c84d10d09013e013804e80e3001c0068027055e023c041805d0a120044110801303fa0b4c014c221005e009c02e82af09a602cc01d84e2802300f40088297030a010c5b38aa700522c72027c0790d5500a60af8091016d00660538019005100ae5c4802b16fa2dfc062807d14c500ae0618b7e800f00ac039800700d600ac039803d01c202c201cc2d70c3d00ae003802f0055001e06e8629007a00e4003834d086e10c41e6810d009e01da01cc03901ba0284003c037007a00e4052800901ba18a401780070086061403881dd017203046134071888a00e6040803701ba18a40178005056a0d3421b827d022203cc01e804f04be01c41c284d1007101c616e82d905a6117c06e8081005e097c1a6830d060610dc218811500e20c3c2af815b0156081405987b90a09020601b8081013a00f2050c0bd01f902762dc80a101be027202dc05b00b101061a28040818b0d2c02040c3867a0102060c3290081022626f8040807711c401d407988de00ea013c4590075002e00580268073037401c4051886e022200ec03d0022014402083110a2a12c41ac801d00f102fe2a68a4109421a1c2a5871480df01ac02881ee800f001c037405f800e017a05cc00712ad02de0038150816b001c1a14029800e00a2051c0070145020600380808163001c44540af800e269a056c00712bd029e00387868143001c4ce409f800e243204ec0071189025600389428127001c476408b800e240a035c007127100c600388b28043135402040138162004a00dc46100b9001e003845d0012047a003c00701260082003c007012a00c435f8699088e01ac04581b102d2006a045c08b00d60d2204ac4c101170294010406b80ce00862db800700621afc31d800b092e0084045896700d6011c6b1896280d7047c0108507000e00c435f8699088e125c516809f02d202dc29083b112e5008608f8007092e0084034ca2d013e11ec0c3825102c20ad42838069012a01aa010c007088e002c01886bf0216047c3158699092e0614023802101420ec4251899705e61e6c0e182b28137114401d40678a3211840334075887a010421a807505f2277c42984030dde268a03ac03d00ea0864377890480eb01d421c893a80eb003c21e804100ea23ba015c02b0da5018e03183670081005600a80ae812f005411b4095802a0e6a047c0150c11023600a85f4810b005405c4083802a0c82033c01519c9017600a861c80a3142c02e8463072a014421b8067014d004e0d9801280df262c06f88b880cb023c499405b89b2010202bc2f305f6039c02040558766010201fc2fd008100ee01f86ef0075012e17f84cf048d00ee01d8949009623940418001086a10e40398041082e01544d588b713da281410c800f00120d3c17e8a0280ab00f402a840311f5015600084391261012e030803f929200ee2db894a8067009401740158076357c00a80330ace15ac2b6823e802b00ec6b585a3002a169c01f81d9006615a42b3856d00a900ce01d8d5f0b6e00ec00a85690b4e168c2b680c5008e00ca01fcd31007700ec00a8442807700fc01d85530aa2132a01fc0150ad2159c2688a3b149614dc02c403b802a15a42d385670b4615b401d84d10b9e00fc51881d3023e1eda01fc0150ad2169c2d1856d02b6012a01dc057007615a42b68185007d00ee02b8a1b00ae29140328057096600542d385a314962b2c020836900b6076451882ed00761a4c5248d9f1b21019602b80151475015e02c801500ae14cc51c40578966015c02c853514860d2c020836900ca016e02d838a80cb005456485690b4e159c2d1856d145e00ec07d8a4705da28840ec81c103f21eda02bca190a6a0162025c189030900fe518803f00ad0116319804a8067111c5184015802a0b742d285690b4e159c2b585a30ada28fc223804504260f0449c803d01c603d401940458ad2159c2b681850089015e2b485670ada048200ac5670ada005202ac7b71445010e3db803f8b6e011a018c03f0b76) (ReplayFast.packedGroup 4 0x1403a803d09060a4c140818b055e005c39289448023002c00680f516e5003e001807300160034003800f01ea00aa002c00300e60034008800505ea0024009400580060054149800b001a03d400280070fde238c00c88db01fe04445a940198022002c0068a34802b000c005800d01ea0014003800f0be623a447180c116fd004600a80130016003407a800f000e01ec042803900222e0a00ac0730005004e02c800b041d0046531804116fd003601b80028017018400140058906000e005800300120012001c005000612f405c805b000a003405c805b0006004c02f80231961003600e8002800b00d4002806d0172000c1eb80a5001a00440ee80931a2a022c037800f0f1a18fc32d80570131004600280a5008602e40368481093a1a843218093000e007a006c003014a0034002800700320412002c003056a00445168005006a357c04183ef07d6018a008c01b005e000c009800b0b1e004401282b5005200541f280830069004601382b50496000c009800b0b1e00440778027009a00a41f380968053000c073802e804f00bc001804d059d0046001802f009a00b4028400b888a00d2001c0350052002401a80a50022010c036800b0006027c0358093000e02c40a58027086600fa014c00b00d6004401a80a5082e002400380b1004f))) (q (ReplayFast.packedGroup 2 0x3c005800d01ea001c02c800905260a040028185008a2daa008c003001a003c0038059001224cc1be8293001602a449a8073014a0bd40688021030a00446114007800e00340644011800a0034032400780060004002800b0b72001c039807500ce004c0238185002202244a9401380060004007800b0b72) (q (ReplayFast.packedGroup 1 0x342418009124623d420189248013055c00740018006001401e801101c60df400380590012000420b800d090601cc17a80d100fe1a1c32180a50006) (ReplayFast.packedGroup 0 0xc000800f000e016401e8293000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20008 : (runProg 6 (evenMask 217) (s20008,get4 s20008 0) p20008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h96 h99 h104 h112 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u96 (R u80 Z794 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z800 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z804 80) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s20008 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1174 71),(R Z5788 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2210,Z7364,Z2210,Z2210⟩,Z3439⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4911 u20 20) u78 78) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1394,(R Z6762 u116 116),Z1394,Z1394⟩,⟨(R u57 Z2509 57),(R (R Z7752 u99 99) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3710⟩,⟨⟨Z514,(R (R Z5099 u20 20) u84 84),Z514,Z514⟩,⟨Z1735,Z6909,Z1735,Z1735⟩,(R (R u117 Z2769 117) u125 125),(R Z4058 u78 78)⟩,⟨⟨Z910,Z5361,Z910,Z910⟩,⟨Z1928,Z7131,Z1928,Z1928⟩,(R u57 Z3034 57),Z4384⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4796 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1268 121),(R Z6082 u104 104),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2251,Z7533,Z2251,Z2251⟩,Z3519⟩,⟨⟨(R u7 Z305 7),(R Z4956 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6841 u99 99),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7808 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3783⟩,⟨⟨Z561,(R (R (R Z5137 u20 20) u84 84) u127 127),Z561,Z561⟩,⟨Z1766,(R Z6957 u116 116),Z1766,Z1766⟩,(R u117 Z2852 117),(R (R Z4120 u78 78) u127 127)⟩,⟨⟨(R Z967 u84 84),Z5462,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),Z7159,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3123 u116 116) u128 128),(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4847 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1328,Z6578,Z1328,Z1328⟩,⟨Z2295,(R Z7621 u116 116),Z2295,Z2295⟩,Z3569⟩,⟨⟨Z387,(R Z5054 u78 78),Z387,Z387⟩,⟨(R Z1574 u32 32),(R (R Z6867 u99 99) u116 116),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2652,Z3861⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5162 u20 20) u84 84),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1823,Z7023,Z1823,Z1823⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z4180 u20 20) u84 84)⟩,⟨⟨Z1088,(R Z5585 u127 127),Z1088,Z1088⟩,⟨(R u57 Z2091 57),Z7232,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3319,Z4640⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4874 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1365,Z6731,Z1365,Z1365⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7699,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3633⟩,⟨⟨Z453,(R (R Z5078 u20 20) u84 84),Z453,Z453⟩,⟨Z1659,Z6889,Z1659,Z1659⟩,Z2680,(R Z3992 u76 76)⟩,⟨⟨(R u65 Z847 65),Z5198,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1842,Z7062,Z1842,Z1842⟩,(R u121 Z2962 121),Z4284⟩,⟨⟨(R u7 Z1137 7),Z5730,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7278 u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3378,(R (R Z4743 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4768 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5809,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2219,(R Z7383 u104 104),Z2219,Z2219⟩,Z3451⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4918 u20 20) u78 78) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1410,Z6795,Z1410,Z1410⟩,⟨(R u121 Z2541 121),(R Z7776 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3716⟩,⟨⟨Z535,(R (R Z5105 u20 20) u84 84),Z535,Z535⟩,⟨Z1749,Z6918,Z1749,Z1749⟩,(R u126 (R u117 Z2803 117) 126),(R Z4074 u78 78)⟩,⟨⟨(R Z914 u84 84),(R Z5381 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1956,(R Z7135 u116 116),Z1956,Z1956⟩,(R u121 Z3058 121),(R Z4418 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4802 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1276 121),Z6270,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,(R Z7562 u116 116),Z2258,Z2258⟩,Z3527⟩,⟨⟨(R u71 Z325 71),(R (R Z4978 u78 78) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1496 u125 125),(R Z6846 u116 116),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2607 u116 116),(R (R Z7818 u99 99) u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3823⟩,⟨⟨Z599,(R (R Z5143 u20 20) u84 84),Z599,Z599⟩,⟨Z1773,(R Z6980 u116 116),Z1773,Z1773⟩,(R u117 Z2864 117),(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R Z1046 u53 53),(R Z5472 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1997 7),(R Z7168 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3207 126),Z4560⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4851 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1338,(R Z6666 u116 116),Z1338,Z1338⟩,⟨(R (R Z2320 u46 46) u61 61),Z7646,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3585⟩,⟨⟨(R u65 Z415 65),(R (R Z5058 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1581 96),Z6871,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R Z2662 u99 99) u116 116),Z3875⟩,⟨⟨(R u7 Z719 7),(R (R Z5170 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1827,Z7037,Z1827,Z1827⟩,(R u57 Z2945 57),(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨Z1108,Z5678,Z1108,Z1108⟩,⟨(R u121 Z2115 121),Z7251,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326,Z4688⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4892 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1379,(R Z6741 u99 99),Z1379,Z1379⟩,⟨Z2420,(R (R Z7716 u99 99) u116 116),Z2420,Z2420⟩,Z3647⟩,⟨⟨Z462,(R (R Z5083 u20 20) u84 84),Z462,Z462⟩,⟨(R u1 Z1675 1),Z6893,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R Z2692 u20 20),(R Z4008 u76 76)⟩,⟨⟨Z864,Z5256,Z864,Z864⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z7086,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4312 u127 127)⟩,⟨⟨(R u7 Z1145 7),(R Z5751 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2173,(R Z7288 u116 116),Z2173,Z2173⟩,Z3386,(R (R Z4749 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4776 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z1217 96),(R Z5836 u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2239 u99 99),Z7392,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3489⟩,⟨⟨Z267,(R Z4922 u78 78),Z267,Z267⟩,⟨Z1424,(R Z6813 u104 104),Z1424,Z1424⟩,⟨(R u121 Z2548 121),Z7783,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3754⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z5127 u20 20) u84 84),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1755,Z6922,Z1755,Z1755⟩,(R u126 Z2812 126),(R Z4084 u78 78)⟩,⟨⟨(R Z938 u20 20),(R Z5396 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1971 u104 104),(R Z7147 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3071,Z4478⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4807 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1288,(R Z6394 u116 116),Z1288,Z1288⟩,⟨Z2271,Z7599,Z2271,Z2271⟩,Z3546⟩,⟨⟨(R u71 Z332 71),(R Z5018 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1533 126),Z6857,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2612 u116 116),(R (R (R Z7825 u99 99) u104 104) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3833⟩,⟨⟨Z620,(R (R Z5149 u20 20) u84 84),Z620,Z620⟩,⟨Z1788,Z6995,Z1788,Z1788⟩,Z2888,(R (R Z4146 u20 20) u84 84)⟩,⟨⟨Z1060,Z5497,Z1060,Z1060⟩,⟨Z2036,Z7185,Z2036,Z2036⟩,(R u64 Z3221 64),(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4857 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1346,Z6717,Z1346,Z1346⟩,⟨(R Z2342 u125 125),(R Z7673 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3606⟩,⟨⟨(R u65 Z424 65),(R (R Z5067 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1637 96),(R (R Z6876 u104 104) u116 116),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2667,Z3939⟩,⟨⟨(R u7 Z725 7),(R (R Z5181 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1831,Z7044,Z1831,Z1831⟩,(R u121 Z2949 121),Z4224⟩,⟨⟨Z1119,Z5700,Z1119,Z1119⟩,⟨(R u121 Z2123 121),(R Z7265 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3352,(R (R (R (R Z4733 u20 20) u76 76) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4901 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1386,(R Z6746 u116 116),Z1386,Z1386⟩,⟨(R u112 Z2429 112),(R Z7721 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3656⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z5088 u20 20) u84 84),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u65 Z1695 65),Z6897,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u117 Z2752 117),(R Z4020 u76 76)⟩,⟨⟨(R Z887 u20 20),Z5301,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1871,Z7092,Z1871,Z1871⟩,(R u57 Z3019 57),Z4332⟩,⟨⟨(R u71 Z1158 71),(R Z5760 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2183,Z7314,Z2183,Z2183⟩,Z3413,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4782 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1239 57),(R Z6010 u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2244,Z7516,Z2244,Z2244⟩,Z3501⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4949 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1447,Z6823,Z1447,Z1447⟩,⟨Z2576,(R (R Z7798 u99 99) u104 104),Z2576,Z2576⟩,Z3776⟩,⟨⟨Z554,(R (R Z5132 u20 20) u84 84),Z554,Z554⟩,⟨Z1761,Z6929,Z1761,Z1761⟩,(R u126 Z2818 126),(R Z4102 u78 78)⟩,⟨⟨Z943,Z5415,Z943,Z943⟩,⟨(R u7 Z1981 7),(R (R Z7153 u99 99) u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3107,Z4518⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4812 u76 76) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6514 u104 104),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u112 Z2280 112),(R (R Z7616 u99 99) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3563⟩,⟨⟨(R u7 Z338 7),(R Z5027 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1544 126),(R Z6863 u99 99),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2629,(R Z7834 u104 104),Z2629,Z2629⟩,Z3841⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5155 u20 20) u84 84),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1819,Z7010,Z1819,Z1819⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z4166 u20 20) u84 84)⟩,⟨⟨Z1076,(R Z5507 u127 127),Z1076,Z1076⟩,⟨(R Z2055 u48 48),Z7211,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u64 (R u62 Z3266 62) 64),Z4610⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4865 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1358,(R Z6724 u99 99),Z1358,Z1358⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7677,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3611⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z6884,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,Z2672,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,Z7049,Z1836,Z1836⟩,(R u121 Z2955 121),Z4266⟩,⟨⟨Z1128,(R Z5707 u127 127),Z1128,Z1128⟩,⟨Z2151,(R Z7272 u99 99),Z2151,Z2151⟩,Z3359,(R (R Z4739 u76 76) u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4905 u20 20) u78 78) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1390,(R Z6757 u99 99),Z1390,Z1390⟩,⟨(R u112 (R u80 Z2484 80) 112),Z7742,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,Z3691⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z5093 u20 20) u84 84),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨Z1723,Z6901,Z1723,Z1723⟩,(R u117 Z2761 117),(R (R Z4046 u76 76) u127 127)⟩,⟨⟨Z899,(R Z5312 u127 127),Z899,Z899⟩,⟨(R u117 Z1911 117),Z7112,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z3030 57),Z4364⟩,⟨⟨(R u71 Z1167 71),(R Z5778 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,Z7337,Z2188,Z2188⟩,Z3427,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4765 u20 20) u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1175 71),Z5790,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,Z7371,Z2212,Z2212⟩,Z3441⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4912 u20 20) u78 78) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1397,(R Z6772 u99 99),Z1397,Z1397⟩,⟨(R u57 Z2521 57),(R Z7754 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3712⟩,⟨⟨Z515,(R (R Z5100 u20 20) u84 84),Z515,Z515⟩,⟨Z1740,Z6911,Z1740,Z1740⟩,(R (R u117 Z2770 117) u125 125),(R Z4060 u78 78)⟩,⟨⟨(R Z911 u84 84),Z5371,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1931,(R Z7132 u104 104),Z1931,Z1931⟩,(R u121 Z3046 121),Z4386⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4797 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1270 121),Z6114,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2252,(R Z7544 u116 116),Z2252,Z2252⟩,Z3521⟩,⟨⟨(R u7 Z315 7),(R Z4958 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1485,Z6842,Z1485,Z1485⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7809 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3789⟩,⟨⟨Z562,(R (R Z5138 u20 20) u84 84),Z562,Z562⟩,⟨Z1768,Z6965,Z1768,Z1768⟩,(R u117 Z2854 117),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R Z968 u84 84),(R Z5463 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1992 7),(R Z7163 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3204 126),Z4554⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4848 u76 76) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1331,(R (R Z6634 u99 99) u104 104),Z1331,Z1331⟩,⟨Z2310,(R Z7628 u116 116),Z2310,Z2310⟩,Z3570⟩,⟨⟨(R u1 Z389 1),(R (R Z5055 u78 78) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1578 u32 32),(R Z6868 u99 99),(R Z1578 u32 32),(R Z1578 u32 32)⟩,Z2657,Z3863⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5163 u20 20) u84 84),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1824,Z7024,Z1824,Z1824⟩,(R u57 Z2939 57),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5661,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z7242,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3321,Z4642⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4875 u76 76) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1370,Z6738,Z1370,Z1370⟩,⟨(R u126 Z2391 126),Z7706,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3642⟩,⟨⟨Z456,(R (R Z5079 u20 20) u84 84),Z456,Z456⟩,⟨(R u1 Z1663 1),Z6890,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2683,(R Z3996 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5207 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1859,Z7083,Z1859,Z1859⟩,(R u121 Z2963 121),Z4304⟩,⟨⟨(R u7 Z1139 7),Z5741,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2166,Z7279,Z2166,Z2166⟩,Z3382,(R (R Z4745 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4772 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1205 u20 20),Z5814,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2222,Z7384,Z2222,Z2222⟩,Z3454⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1415 u20 20) u32 32),Z6800,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u121 Z2542 121),(R (R Z7777 u99 99) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3718⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z5112 u20 20) u84 84),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1752,Z6919,Z1752,Z1752⟩,(R u126 (R u117 Z2806 117) 126),(R Z4076 u78 78)⟩,⟨⟨Z915,Z5388,Z915,Z915⟩,⟨Z1957,Z7139,Z1957,Z1957⟩,(R u121 Z3059 121),(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4803 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1277 121),Z6362,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,Z7572,Z2262,Z2262⟩,Z3528⟩,⟨⟨(R u71 Z326 71),(R Z4992 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1497 u125 125),(R Z6849 u99 99),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2608 u116 116),(R Z7820 u99 99),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3824⟩,⟨⟨Z602,(R (R Z5146 u20 20) u84 84),Z602,Z602⟩,⟨Z1776,Z6986,Z1776,Z1776⟩,(R Z2876 u127 127),(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R Z1047 u53 53),Z5473,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2018 71),Z7180,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3208 126),Z4570⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4853 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1339,(R (R Z6682 u104 104) u116 116),Z1339,Z1339⟩,⟨Z2325,Z7654,Z2325,Z2325⟩,Z3589⟩,⟨⟨(R u65 Z418 65),(R (R Z5061 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1584 96),(R Z6872 u116 116),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R Z2663 u99 99) u116 116),Z3880⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1828,Z7040,Z1828,Z1828⟩,(R u57 Z2946 57),Z4196⟩,⟨⟨Z1114,(R Z5679 u127 127),Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R Z7252 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3337,Z4702⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4893 u76 76) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1381,Z6742,Z1381,Z1381⟩,⟨(R Z2423 u48 48),(R Z7718 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3649⟩,⟨⟨Z464,(R (R Z5085 u20 20) u84 84),Z464,Z464⟩,⟨Z1680,(R Z6894 u99 99),Z1680,Z1680⟩,(R u117 Z2746 117),(R Z4010 u76 76)⟩,⟨⟨Z882,(R Z5267 u127 127),Z882,Z882⟩,⟨(R (R Z1868 u99 99) u116 116),Z7087,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R u126 (R u121 Z2997 121) 126),Z4316⟩,⟨⟨(R u7 Z1146 7),(R Z5752 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2175,Z7308,Z2175,Z2175⟩,Z3388,(R (R (R Z4750 u76 76) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4778 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z1223 96),(R Z5861 u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2240 u99 99),Z7495,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3491⟩,⟨⟨Z268,(R Z4927 u78 78),Z268,Z268⟩,⟨(R u96 Z1427 96),(R Z6816 u116 116),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7784,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3755⟩,⟨⟨Z548,(R (R Z5128 u20 20) u84 84),Z548,Z548⟩,⟨Z1758,Z6923,Z1758,Z1758⟩,(R u126 Z2813 126),(R Z4086 u78 78)⟩,⟨⟨(R Z940 u20 20),Z5406,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1974 u104 104),Z7148,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u64 Z3088 64),Z4492⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4808 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1302,Z6426,Z1302,Z1302⟩,⟨(R u112 Z2273 112),(R Z7610 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3547⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R Z5019 u78 78),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R u126 Z1535 126),(R Z6858 u104 104),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2613,(R (R Z7828 u99 99) u116 116),Z2613,Z2613⟩,Z3837⟩,⟨⟨Z621,(R (R Z5151 u20 20) u84 84),Z621,Z621⟩,⟨Z1790,(R Z6996 u104 104),Z1790,Z1790⟩,(R u64 Z2895 64),(R (R Z4148 u20 20) u84 84)⟩,⟨⟨(R u117 Z1064 117),Z5501,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2042,Z7203,Z2042,Z2042⟩,Z3231,(R Z4588 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4858 u76 76) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1347,Z6719,Z1347,Z1347⟩,⟨(R Z2344 u125 125),Z7674,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3608⟩,⟨⟨(R u65 Z427 65),(R (R Z5068 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z6879 u116 116),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,Z2668,(R (R Z3974 u76 76) u78 78)⟩,⟨⟨Z811,(R (R (R Z5182 u20 20) u84 84) u127 127),Z811,Z811⟩,⟨Z1833,Z7045,Z1833,Z1833⟩,(R u121 Z2951 121),Z4248⟩,⟨⟨Z1124,(R Z5701 u127 127),Z1124,Z1124⟩,⟨(R u121 Z2125 121),Z7266,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3353,(R (R Z4734 u76 76) u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4902 u76 76) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1387,Z6748,Z1387,Z1387⟩,⟨(R u112 Z2432 112),Z7722,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3670⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z5090 u20 20) u84 84),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1712,Z6898,Z1712,Z1712⟩,(R u117 Z2755 117),(R Z4030 u76 76)⟩,⟨⟨(R Z888 u20 20),(R Z5306 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1897 u53 53),(R Z7093 u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z3020 57),Z4336⟩,⟨⟨(R u71 Z1161 71),Z5766,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,Z7326,Z2185,Z2185⟩,Z3415,(R (R (R Z4754 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4783 u76 76) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1242 57),(R Z6022 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,(R Z7520 u116 116),Z2245,Z2245⟩,Z3503⟩,⟨⟨(R Z296 u72 72),(R Z4950 u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1461,(R Z6827 u116 116),Z1461,Z1461⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7799 u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3778⟩,⟨⟨Z555,(R (R Z5133 u20 20) u84 84),Z555,Z555⟩,⟨Z1762,(R Z6930 u116 116),Z1762,Z1762⟩,Z2825,(R Z4114 u78 78)⟩,⟨⟨Z958,(R Z5416 u127 127),Z958,Z958⟩,⟨(R u7 Z1984 7),(R Z7154 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3118 u116 116) u128 128),Z4520⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4838 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6526 u116 116),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2282,(R Z7618 u104 104),Z2282,Z2282⟩,Z3564⟩,⟨⟨(R u7 Z340 7),(R Z5034 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1553,(R (R Z6864 u99 99) u104 104),Z1553,Z1553⟩,⟨Z2632,(R (R Z7844 u104 104) u116 116),Z2632,Z2632⟩,Z3854⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z5156 u20 20) u84 84) u127 127),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1820,(R Z7016 u99 99),Z1820,Z1820⟩,(R (R Z2926 u116 116) u128 128),(R (R Z4168 u20 20) u84 84)⟩,⟨⟨Z1077,Z5530,Z1077,Z1077⟩,⟨Z2083,Z7221,Z2083,Z2083⟩,(R u64 (R u62 Z3275 62) 64),Z4614⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4866 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1361,Z6725,Z1361,Z1361⟩,⟨(R u126 Z2380 126),(R Z7683 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3613⟩,⟨⟨Z436,(R (R Z5073 u20 20) u84 84),Z436,Z436⟩,⟨(R u96 (R u80 Z1646 80) 96),Z6885,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,Z2674,(R Z3984 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z5190 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1837,(R Z7051 u116 116),Z1837,Z1837⟩,(R u121 Z2956 121),Z4274⟩,⟨⟨Z1129,Z5715,Z1129,Z1129⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7273 u99 99) u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3372,(R (R Z4740 u76 76) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z4906 u20 20) u78 78) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1391,Z6758,Z1391,Z1391⟩,⟨(R u112 (R u80 Z2487 80) 112),(R Z7743 u104 104),(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,Z3696⟩,⟨⟨Z493,(R (R Z5094 u20 20) u84 84),Z493,Z493⟩,⟨Z1724,Z6903,Z1724,Z1724⟩,(R u117 Z2764 117),(R (R Z4048 u76 76) u127 127)⟩,⟨⟨Z907,Z5321,Z907,Z907⟩,⟨Z1919,Z7122,Z1919,Z1919⟩,(R u57 Z3031 57),(R Z4366 u127 127)⟩,⟨⟨(R u71 Z1169 71),Z5781,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,Z7347,Z2189,Z2189⟩,Z3428,(R (R (R Z4759 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1177,Z5793,Z1177,Z1177⟩,⟨Z2213,(R Z7377 u99 99),Z2213,Z2213⟩,Z3446⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4913 u20 20) u78 78) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1398,Z6773,Z1398,Z1398⟩,⟨(R u121 Z2535 121),(R (R Z7761 u104 104) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3713⟩,⟨⟨Z517,(R (R (R Z5101 u20 20) u84 84) u127 127),Z517,Z517⟩,⟨Z1741,(R Z6912 u104 104),Z1741,Z1741⟩,(R (R u117 Z2771 117) u125 125),(R Z4064 u78 78)⟩,⟨⟨(R Z912 u84 84),Z5379,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1937,Z7133,Z1937,Z1937⟩,(R u121 Z3047 121),Z4414⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4798 u76 76) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1271 121),Z6130,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2256,(R Z7546 u99 99),Z2256,Z2256⟩,Z3522⟩,⟨⟨(R u7 Z316 7),(R Z4964 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1487,(R Z6843 u104 104),Z1487,Z1487⟩,⟨Z2596,(R (R Z7810 u104 104) u116 116),Z2596,Z2596⟩,Z3799⟩,⟨⟨Z566,(R (R Z5139 u20 20) u84 84),Z566,Z566⟩,⟨Z1770,Z6972,Z1770,Z1770⟩,(R u117 Z2855 117),(R (R Z4126 u20 20) u84 84)⟩,⟨⟨Z969,Z5464,Z969,Z969⟩,⟨(R u7 Z1995 7),(R (R Z7165 u104 104) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3205 126),Z4556⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4849 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1336,(R (R Z6646 u99 99) u116 116),Z1336,Z1336⟩,⟨(R (R Z2316 u46 46) u61 61),Z7637,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3572⟩,⟨⟨(R u1 Z392 1),(R (R Z5056 u78 78) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1579,(R Z6869 u104 104),Z1579,Z1579⟩,(R (R Z2660 u99 99) u116 116),Z3866⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z5164 u20 20) u84 84) u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1825,(R Z7025 u116 116),Z1825,Z1825⟩,(R u57 Z2940 57),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5663,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2100 57),Z7244,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3322,Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4881 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1372,Z6739,Z1372,Z1372⟩,⟨Z2401,(R Z7712 u99 99),Z2401,Z2401⟩,Z3644⟩,⟨⟨Z459,(R (R Z5080 u20 20) u84 84),Z459,Z459⟩,⟨(R u1 Z1672 1),Z6891,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2689 u20 20),(R Z4002 u76 76)⟩,⟨⟨(R u65 Z851 65),Z5220,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z7084,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,(R (R u121 Z2964 121) u125 125),Z4308⟩,⟨⟨(R u7 Z1141 7),(R Z5746 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2167,Z7280,Z2167,Z2167⟩,Z3384,(R (R Z4746 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4774 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5815 u127 127),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2236 u99 99),Z7385,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3456⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z4920 u20 20) u78 78) u84 84) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z6811 u99 99),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7780 u99 99) u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3733⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5113 u20 20) u84 84),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1753,Z6920,Z1753,Z1753⟩,(R u126 (R u117 Z2807 117) 126),(R Z4080 u78 78)⟩,⟨⟨(R Z916 u84 84),(R Z5389 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1968,Z7141,Z1968,Z1968⟩,(R u121 Z3060 121),Z4472⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4804 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1279 121),Z6378,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2269 112),Z7582,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3531⟩,⟨⟨(R u71 Z328 71),(R Z5000 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1498 u125 125),Z6850,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2610 u116 116),(R (R Z7823 u99 99) u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3825⟩,⟨⟨Z609,(R (R (R Z5147 u20 20) u84 84) u127 127),Z609,Z609⟩,⟨Z1777,(R Z6990 u116 116),Z1777,Z1777⟩,Z2878,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R Z1049 u53 53),Z5479,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2019 71),Z7182,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3209 126),Z4582⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4854 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1340,Z6713,Z1340,Z1340⟩,⟨Z2334,Z7661,Z2334,Z2334⟩,Z3593⟩,⟨⟨(R u65 Z421 65),(R (R Z5063 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z6874 u104 104),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R (R Z2664 u99 99) u116 116),Z3881⟩,⟨⟨(R u7 Z722 7),(R (R Z5178 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1829,Z7041,Z1829,Z1829⟩,(R u57 Z2947 57),Z4216⟩,⟨⟨Z1116,Z5685,Z1116,Z1116⟩,⟨(R u121 Z2119 121),Z7253,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3339,(R Z4728 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4895 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1384,(R Z6743 u104 104),Z1384,Z1384⟩,⟨Z2427,Z7719,Z2427,Z2427⟩,Z3651⟩,⟨⟨Z476,(R (R Z5086 u20 20) u84 84),Z476,Z476⟩,⟨(R u65 Z1692 65),Z6895,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2748 117),(R Z4012 u76 76)⟩,⟨⟨Z884,Z5275,Z884,Z884⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z7089,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,(R u126 (R u121 Z2998 121) 126),Z4322⟩,⟨⟨(R u7 Z1148 7),Z5753,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,Z7309,Z2177,Z2177⟩,Z3390,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4779 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z6002 u99 99),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R Z2241 u99 99),Z7506,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3498⟩,⟨⟨Z269,(R (R Z4936 u78 78) u127 127),Z269,Z269⟩,⟨(R u96 Z1433 96),Z6818,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7785 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3756⟩,⟨⟨Z549,(R (R Z5129 u20 20) u84 84),Z549,Z549⟩,⟨Z1759,Z6924,Z1759,Z1759⟩,(R u126 Z2815 126),(R Z4088 u78 78)⟩,⟨⟨(R Z941 u20 20),Z5410,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1976 u104 104),Z7149,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u64 Z3089 64),Z4506⟩⟩,⟨⟨⟨Z35,(R Z4810 u76 76),Z35,Z35⟩,⟨(R (R Z1310 u30 30) u58 58),Z6470,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u112 Z2274 112),(R Z7612 u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3550⟩,⟨⟨(R u7 Z335 7),(R (R Z5020 u78 78) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6859,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2619,(R (R Z7830 u99 99) u116 116),Z2619,Z2619⟩,Z3839⟩,⟨⟨Z625,(R (R Z5152 u20 20) u84 84),Z625,Z625⟩,⟨Z1791,Z7001,Z1791,Z1791⟩,Z2897,(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R u117 Z1067 117),(R Z5502 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2052 u48 48),Z7204,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R Z3237 u61 61),Z4590⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4859 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1349,Z6720,Z1349,Z1349⟩,⟨(R Z2345 u125 125),Z7675,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3609⟩,⟨⟨(R u65 Z428 65),(R (R Z5070 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z6881 u116 116),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,Z2669,(R (R Z3976 u76 76) u78 78)⟩,⟨⟨(R u1 Z814 1),(R (R Z5184 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,Z7047,Z1834,Z1834⟩,(R u121 Z2952 121),(R Z4252 u127 127)⟩,⟨⟨Z1126,Z5705,Z1126,Z1126⟩,⟨(R u121 Z2128 121),(R Z7267 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355,(R (R Z4736 u76 76) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4903 u76 76) u127 127),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1388,Z6754,Z1388,Z1388⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z7728 u116 116),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3689⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R (R Z5091 u20 20) u84 84),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1717,(R Z6899 u116 116),Z1717,Z1717⟩,(R u117 Z2757 117),(R Z4038 u76 76)⟩,⟨⟨Z895,Z5310,Z895,Z895⟩,⟨(R u117 Z1900 117),Z7094,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z3021 57),Z4340⟩,⟨⟨(R u71 Z1163 71),(R Z5767 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2186,Z7329,Z2186,Z2186⟩,Z3422,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4787 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),Z6030,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2246,Z7525,Z2246,Z2246⟩,Z3505⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4951 u78 78) u127 127),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1464,(R Z6832 u99 99),Z1464,Z1464⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7800 u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3780⟩,⟨⟨Z556,(R (R Z5135 u20 20) u84 84),Z556,Z556⟩,⟨Z1763,Z6949,Z1763,Z1763⟩,Z2843,(R Z4116 u78 78)⟩,⟨⟨(R Z964 u84 84),(R Z5417 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1986 7),(R (R Z7156 u99 99) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3119 u116 116) u128 128),Z4524⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4839 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1322,Z6546,Z1322,Z1322⟩,⟨(R u112 Z2285 112),Z7619,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3566⟩,⟨⟨(R u7 Z341 7),(R Z5045 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1565,(R Z6865 u99 99),Z1565,Z1565⟩,⟨Z2634,(R (R Z7846 u104 104) u116 116),Z2634,Z2634⟩,Z3858⟩,⟨⟨(R Z651 u79 79),(R (R Z5159 u20 20) u84 84),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1821,(R Z7018 u99 99),Z1821,Z1821⟩,(R (R Z2928 u104 104) u128 128),(R (R Z4170 u20 20) u84 84)⟩,⟨⟨Z1079,(R Z5550 u127 127),Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z7223,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3317,(R Z4618 u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z4867 u76 76) u127 127),Z88,Z88⟩,⟨Z1363,(R Z6726 u104 104),Z1363,Z1363⟩,⟨(R u126 Z2382 126),Z7691,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3620⟩,⟨⟨Z440,(R (R Z5076 u20 20) u84 84),Z440,Z440⟩,⟨(R u96 (R u80 Z1649 80) 96),Z6887,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,Z2677,(R Z3986 u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1838,Z7054,Z1838,Z1838⟩,(R u121 Z2957 121),Z4276⟩,⟨⟨(R u7 Z1132 7),(R Z5716 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7274 u99 99),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3373,(R (R Z4741 u76 76) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z4907 u20 20) u78 78) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1392,(R Z6759 u104 104),Z1392,Z1392⟩,⟨(R u112 (R u80 Z2493 80) 112),(R Z7746 u116 116),(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,Z3707⟩,⟨⟨Z500,(R (R Z5096 u20 20) u84 84),Z500,Z500⟩,⟨Z1726,Z6905,Z1726,Z1726⟩,(R (R u117 Z2766 117) u125 125),(R (R (R Z4052 u20 20) u78 78) u84 84)⟩,⟨⟨Z908,(R Z5326 u127 127),Z908,Z908⟩,⟨Z1924,Z7129,Z1924,Z1924⟩,(R u57 Z3032 57),(R Z4368 u127 127)⟩,⟨⟨(R u71 Z1171 71),Z5786,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,Z7356,Z2198,Z2198⟩,Z3430,(R (R (R Z4760 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1182,Z5805,Z1182,Z1182⟩,⟨Z2215,(R Z7380 u99 99),Z2215,Z2215⟩,Z3447⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4915 u20 20) u78 78) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1404,Z6794,Z1404,Z1404⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7764 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3715⟩,⟨⟨Z519,(R (R Z5103 u20 20) u84 84),Z519,Z519⟩,⟨Z1746,Z6913,Z1746,Z1746⟩,(R u126 (R u117 Z2800 117) 126),(R Z4068 u78 78)⟩,⟨⟨(R Z913 u84 84),Z5380,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1955,Z7134,Z1955,Z1955⟩,(R u121 Z3048 121),Z4416⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4801 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1274 121),Z6146,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2257,(R (R Z7550 u99 99) u116 116),Z2257,Z2257⟩,Z3524⟩,⟨⟨(R u7 Z317 7),(R (R Z4965 u78 78) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1495 u125 125),Z6844,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2605,(R Z7813 u116 116),Z2605,Z2605⟩,Z3800⟩,⟨⟨(R Z569 u16 16),(R (R Z5142 u20 20) u84 84),(R Z569 u16 16),(R Z569 u16 16)⟩,⟨Z1771,Z6976,Z1771,Z1771⟩,(R u117 Z2863 117),(R (R Z4128 u20 20) u84 84)⟩,⟨⟨Z1023,Z5471,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z7167,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3206 126),Z4558⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4850 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1337,(R Z6654 u104 104),Z1337,Z1337⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7641 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3579⟩,⟨⟨(R u1 Z398 1),(R (R Z5057 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1580 96),Z6870,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R Z2661 u116 116),Z3868⟩,⟨⟨(R u7 Z716 7),(R (R Z5169 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1826,(R Z7032 u116 116),Z1826,Z1826⟩,(R u57 Z2941 57),(R (R (R Z4186 u20 20) u84 84) u127 127)⟩,⟨⟨Z1103,Z5670,Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z7249,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3325,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4891 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1373,Z6740,Z1373,Z1373⟩,⟨Z2413,(R (R Z7713 u99 99) u104 104),Z2413,Z2413⟩,Z3645⟩,⟨⟨Z461,(R (R Z5082 u20 20) u84 84),Z461,Z461⟩,⟨(R u1 Z1674 1),Z6892,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z2690 u20 20),(R Z4006 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5234 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1866 u99 99) u104 104),Z7085,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4310 u127 127)⟩,⟨⟨(R u7 Z1143 7),Z5750,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,(R (R Z7285 u104 104) u116 116),Z2171,Z2171⟩,Z3385,(R (R Z4748 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4775 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z1210 96),Z5826,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2237 u99 99),(R Z7386 u116 116),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3458⟩,⟨⟨Z247,(R Z4921 u78 78),Z247,Z247⟩,⟨(R u96 Z1421 96),Z6812,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u121 Z2547 121),(R Z7782 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3739⟩,⟨⟨(R Z543 u76 76),(R (R (R Z5114 u20 20) u84 84) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1754,Z6921,Z1754,Z1754⟩,(R u126 Z2809 126),(R Z4082 u78 78)⟩,⟨⟨Z917,Z5395,Z917,Z917⟩,⟨Z1969,(R Z7145 u99 99),Z1969,Z1969⟩,(R Z3069 u127 127),Z4474⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4805 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1280 121),(R Z6382 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2270,Z7591,Z2270,Z2270⟩,Z3545⟩,⟨⟨(R u71 Z329 71),(R (R Z5011 u78 78) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z6856 u99 99),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2611,(R (R Z7824 u99 99) u104 104),Z2611,Z2611⟩,Z3830⟩,⟨⟨Z611,(R (R Z5148 u20 20) u84 84),Z611,Z611⟩,⟨Z1787,Z6993,Z1787,Z1787⟩,Z2884,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨(R u117 Z1058 117),(R Z5480 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2023 71),(R Z7183 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),Z4584⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4856 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1341,Z6714,Z1341,Z1341⟩,⟨Z2336,(R Z7667 u99 99),Z2336,Z2336⟩,Z3595⟩,⟨⟨(R u65 Z422 65),(R (R Z5064 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z6875 u104 104),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,(R Z2665 u99 99),Z3915⟩,⟨⟨(R u7 Z723 7),(R (R Z5180 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1830,Z7043,Z1830,Z1830⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4220⟩,⟨⟨Z1118,Z5696,Z1118,Z1118⟩,⟨(R u121 Z2121 121),Z7259,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3351,(R Z4732 u127 127)⟩⟩,⟨⟨⟨Z163,(R (R Z4897 u76 76) u127 127),Z163,Z163⟩,⟨Z1385,Z6744,Z1385,Z1385⟩,⟨(R u112 Z2428 112),Z7720,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3653⟩,⟨⟨Z486,(R (R (R Z5087 u20 20) u84 84) u127 127),Z486,Z486⟩,⟨(R u65 Z1694 65),(R Z6896 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2749 117),(R Z4014 u76 76)⟩,⟨⟨(R Z885 u20 20),(R Z5276 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1870 u104 104) u116 116),Z7091,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,Z3018,Z4328⟩,⟨⟨(R u7 Z1149 7),Z5759,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,Z7310,Z2180,Z2180⟩,Z3412,(R (R (R Z4752 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4781 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1235,Z6006,Z1235,Z1235⟩,⟨Z2242,(R Z7510 u116 116),Z2242,Z2242⟩,Z3500⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4940 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z6822 u99 99),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2560,(R Z7792 u116 116),Z2560,Z2560⟩,Z3763⟩,⟨⟨Z550,(R (R Z5130 u20 20) u84 84),Z550,Z550⟩,⟨Z1760,Z6926,Z1760,Z1760⟩,(R u126 Z2816 126),(R Z4100 u78 78)⟩,⟨⟨(R Z942 u20 20),(R Z5411 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1977,(R Z7152 u99 99),Z1977,Z1977⟩,(R Z3095 u58 58),(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4811 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6510,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u112 Z2279 112),(R (R Z7613 u99 99) u104 104),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3551⟩,⟨⟨(R u7 Z337 7),(R Z5021 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6861 u116 116),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2623,(R Z7833 u104 104),Z2623,Z2623⟩,Z3840⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5154 u20 20) u84 84),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1818,Z7003,Z1818,Z1818⟩,(R u64 Z2898 64),(R (R Z4156 u20 20) u84 84)⟩,⟨⟨Z1070,Z5506,Z1070,Z1070⟩,⟨Z2053,Z7209,Z2053,Z2053⟩,(R u64 (R u62 Z3265 62) 64),Z4592⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4862 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1355,Z6723,Z1355,Z1355⟩,⟨(R Z2346 u125 125),(R Z7676 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3610⟩,⟨⟨(R u65 Z430 65),(R (R Z5071 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1643 96),(R Z6883 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2671,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5185 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1835,(R Z7048 u104 104),Z1835,Z1835⟩,(R u121 Z2953 121),Z4256⟩,⟨⟨Z1127,(R Z5706 u127 127),Z1127,Z1127⟩,⟨Z2136,(R Z7270 u116 116),Z2136,Z2136⟩,Z3357,(R (R Z4737 u76 76) u78 78)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z4904 u20 20) u78 78) u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1389,Z6756,Z1389,Z1389⟩,⟨(R u112 Z2481 112),Z7735,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3690⟩,⟨⟨(R Z490 u76 76),(R (R Z5092 u20 20) u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1720,Z6900,Z1720,Z1720⟩,(R u117 Z2758 117),(R Z4042 u76 76)⟩,⟨⟨Z897,(R Z5311 u127 127),Z897,Z897⟩,⟨(R u117 Z1905 117),Z7101,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3022 57),Z4348⟩,⟨⟨(R u71 Z1165 71),Z5777,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,Z7333,Z2187,Z2187⟩,Z3425,(R (R (R Z4757 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4793 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1265 121),Z6078,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2250,(R Z7529 u116 116),Z2250,Z2250⟩,Z3517⟩,⟨⟨(R u7 Z304 7),(R Z4952 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6833,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2584 u58 58),(R (R Z7801 u99 99) u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3782⟩,⟨⟨Z560,(R (R Z5136 u20 20) u84 84),Z560,Z560⟩,⟨Z1764,Z6953,Z1764,Z1764⟩,(R Z2848 u53 53),(R (R Z4118 u78 78) u127 127)⟩,⟨⟨(R Z966 u84 84),Z5452,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1987 7),(R Z7158 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3120 u128 128),Z4548⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4840 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1326,(R Z6562 u116 116),Z1326,Z1326⟩,⟨(R Z2292 u76 76),Z7620,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3568⟩,⟨⟨(R u7 Z344 7),(R (R Z5050 u78 78) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1566,(R Z6866 u99 99),Z1566,Z1566⟩,Z2637,Z3859⟩,⟨⟨Z657,(R (R Z5160 u20 20) u84 84),Z657,Z657⟩,⟨Z1822,(R Z7022 u104 104),Z1822,Z1822⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z4178 u20 20) u84 84)⟩,⟨⟨Z1082,Z5575,Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z7227,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3318,(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4873 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1364,(R Z6729 u116 116),Z1364,Z1364⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7698 u99 99),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3627⟩,⟨⟨Z452,(R (R Z5077 u20 20) u84 84),Z452,Z452⟩,⟨(R (R u96 Z1654 96) u128 128),Z6888,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2678,(R Z3988 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1839,Z7055,Z1839,Z1839⟩,(R u121 Z2961 121),Z4280⟩,⟨⟨(R u7 Z1135 7),(R Z5724 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7276 u99 99) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3375,(R (R Z4742 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4909 u20 20) u78 78) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1393,Z6760,Z1393,Z1393⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R Z7749 u99 99) u104 104),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,Z3708⟩,⟨⟨Z503,(R (R Z5097 u20 20) u84 84),Z503,Z503⟩,⟨Z1729,Z6906,Z1729,Z1729⟩,(R (R u117 Z2767 117) u125 125),(R Z4056 u78 78)⟩,⟨⟨Z909,Z5353,Z909,Z909⟩,⟨Z1925,(R Z7130 u99 99),Z1925,Z1925⟩,(R u57 Z3033 57),Z4382⟩,⟨⟨(R u71 Z1172 71),(R Z5787 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z7359,Z2207,Z2207⟩,Z3433,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20008 ok20008)

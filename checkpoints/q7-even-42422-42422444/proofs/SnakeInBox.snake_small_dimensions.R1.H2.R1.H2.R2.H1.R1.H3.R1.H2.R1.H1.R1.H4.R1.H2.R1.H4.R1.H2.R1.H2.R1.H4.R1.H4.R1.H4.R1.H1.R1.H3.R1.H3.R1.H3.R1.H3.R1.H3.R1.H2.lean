import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s17969 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126451354222664) (lf 57349) (lf 57349)) (node (lf 4228243495) (lf 8560027915313891016712) (lf 4228243495) (lf 4228243495)) (lf 1603338648727339076) (lf 3260783)) (node (node (lf 3288473609) (lf 1053962168028708954) (lf 3288473609) (lf 3288473609)) (node (lf 1515701) (lf 8560262104693537964044) (lf 1515701) (lf 1515701)) (lf 62129856929895) (lf 119854284357643)) (node (node (lf 18143888236565) (lf 1103509461450686476) (lf 18143888236565) (lf 18143888236565)) (node (lf 58829979623499) (lf 882806687000985656) (lf 58829979623499) (lf 58829979623499)) (lf 2007261) (lf 7896161321232462676012)) (node (node (lf 12215181474) (lf 1130507971215212582) (lf 12215181474) (lf 12215181474)) (lf 66526426882121) (lf 3473717) (lf 9150539923744552026166))) (node (node (node (lf 4630618117) (lf 9150611993433217990732) (lf 4630618117) (lf 4630618117)) (node (lf 12282388643) (lf 972852292611670024) (lf 12282388643) (lf 12282388643)) (lf 61029942616135) (lf 3219847)) (node (node (lf 46732801187861) (lf 1035953266137808996) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732412989545260630046) (lf 882790193923620890) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 2023669) (lf 8456634379)) (node (node (lf 4228112411) (lf 1130496975025029142) (lf 4228112411) (lf 4228112411)) (node (lf 1843405) (lf 1044936276002537528) (lf 1843405) (lf 1843405)) (lf 3219847) (lf 7896026217641687826484)) (node (node (lf 7046733833) (lf 138000521216048) (lf 7046733833) (lf 7046733833)) (lf 16711950553) (lf 3350935) (lf 1053942375879884854))) (node (node (node (lf 1122313) (lf 9150611997831264501844) (lf 1122313) (lf 1122313)) (node (lf 1098979476296204436) (lf 666609715630997516) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 62129454243913) (lf 954862082686615563)) (node (node (lf 12282159251) (lf 1130484879457419272) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 7231952429390097743908) (lf 1613893) (lf 1613893)) (lf 2040053) (lf 8043744272225569259548)) (node (node (lf 11476967587) (lf 137999044821018) (lf 11476967587) (lf 11476967587)) (lf 14698569875) (lf 3293455) (lf 8634040095779488186420)) (node (node (lf 102266125508770) (lf 138001460871230) (lf 102266125508770) (lf 102266125508770)) (lf 15101305037) (lf 3539277) (lf 1008908578629353530))) (node (node (node (lf 95118293049477) (lf 1008923971792142422) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925158) (lf 6789140486433576091660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16644907236) (lf 954875276826345483)) (node (node (lf 118757323341960) (lf 137997836861448) (lf 118757323341960) (lf 118757323341960)) (node (lf 1026937276964839556) (lf 828753595599355942) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16577781975) (lf 1116978477951549468)) (node (node (lf 125906229436579) (lf 1130494776941264932) (lf 125906229436579) (lf 125906229436579)) (lf 48934106488855) (lf 3227943) (lf 1053941276368257076)) (node (node (lf 130304007577771) (lf 5682227753418909384712) (lf 130304007577771) (lf 130304007577771)) (lf 15101296856) (lf 3539291) (lf 116556688949320)))) (node (node (node (node (lf 1204357) (lf 1117021358502264904) (lf 1204357) (lf 1204357)) (node (lf 7583703085) (lf 8560036922513145774088) (lf 7583703085) (lf 7583703085)) (lf 1603338648727093284) (lf 3482023)) (node (node (lf 1812111379) (lf 8634103170363527299168) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 693635711173345300) (lf 1531963) (lf 1531963)) (lf 69826438324327) (lf 123152819290123)) (node (node (lf 1279039888305635348) (lf 1130493676355878932) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1679437) (lf 882806689416904760) (lf 1679437) (lf 1679437)) (lf 8523735103) (lf 963864885774172204)) (node (node (lf 3825524773) (lf 1103509463195516966) (lf 3825524773) (lf 3825524773)) (lf 66526963769417) (lf 3408183) (lf 963870384271835190))) (node (node (node (lf 11074084997) (lf 1117004866230616140) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 1044909887723470856) (lf 1482805) (lf 1482805)) (lf 128108608643239) (lf 85766739034123)) (node (node (lf 10537312389) (lf 1117018060370149476) (lf 10537312389) (lf 10537312389)) (node (lf 12819316918) (lf 7231952423892539605018) (lf 12819316918) (lf 12819316918)) (lf 2007219) (lf 8412490002516081475612)) (node (node (lf 6375858207) (lf 137998776221718) (lf 6375858207) (lf 6375858207)) (node (lf 6107603027) (lf 1044953867785797702) (lf 6107603027) (lf 6107603027)) (lf 3318163) (lf 9150404814656219037748)) (node (node (lf 10920940896786848202788) (lf 1130507972423172152) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 1558297154224275530) (lf 3211591) (lf 100064014762038))) (node (node (node (lf 1122436) (lf 1117009263874408532) (lf 1122436) (lf 1122436)) (node (lf 34638307581975) (lf 666609718046916620) (lf 34638307581975) (lf 34638307581975)) (lf 62129454227529) (lf 98964502642699)) (node (node (lf 117659959222418) (lf 1130493675550572552) (lf 117659959222418) (lf 117659959222418)) (node (lf 55531042086981) (lf 8560172045895129923620) (lf 55531042086981) (lf 55531042086981)) (lf 8523817079) (lf 8634058096983858167836)) (node (node (lf 12013854883) (lf 137999849668640) (lf 12013854883) (lf 12013854883)) (lf 1531272257522516036) (lf 3227927) (lf 8265123228703135580212)) (node (node (lf 128655344099490) (lf 16844931142) (lf 128655344099490) (lf 128655344099490)) (lf 14832738461) (lf 3473749) (lf 1035930177333149754))) (node (node (node (lf 94568470126724) (lf 1035945570495938646) (lf 94568470126724) (lf 94568470126724)) (node (lf 1515577) (lf 765688907433328652) (lf 1515577) (lf 1515577)) (lf 1630361895557480490) (lf 1026932871938015243)) (node (node (lf 1269787) (lf 1103463281961631756) (lf 1269787) (lf 1269787)) (node (lf 12027736550504384708614) (lf 8560118003799113007142) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13872496543862660726840) (lf 810742499382820908)) (node (node (lf 125906229436549) (lf 1130504672546062372) (lf 125906229436549) (lf 125906229436549)) (lf 135254427492562) (lf 3244331) (lf 98964503134260)) (node (node (lf 130304007577741) (lf 5682263782215928414216) (lf 130304007577741) (lf 130304007577741)) (lf 7181492323) (lf 3375461) (lf 1117010363385823304)))) (node (node (node (node (lf 1597587) (lf 136347898544200) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 7969822176946659196936) (lf 3691421747) (lf 3691421747)) (lf 130307766132901) (lf 3539315)) (node (node (lf 12013707411) (lf 1035951067114553440) (lf 12013707411) (lf 12013707411)) (node (lf 1414162721943142426) (lf 81368558338068) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1657386792662138928) (lf 125351842578443)) (node (node (lf 120956816408724) (lf 1103500665894404116) (lf 120956816408724) (lf 120956816408724)) (node (lf 1495237412451287052) (lf 1044936275599605816) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1040505) (lf 1008900882047959084)) (node (node (lf 7046832167) (lf 1130507971483648042) (lf 7046832167) (lf 7046832167)) (lf 136903762043093) (lf 3277113) (lf 8412724203990356328502))) (node (node (node (lf 13221601413) (lf 963886876946251860) (lf 13221601413) (lf 13221601413)) (node (lf 11363446580124630417428) (lf 6051198665889813790732) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1108013067185963174) (lf 85770362912779)) (node (node (lf 14295408773) (lf 126452293828710) (lf 14295408773) (lf 14295408773)) (node (lf 1556656) (lf 1044942872669356064) (lf 1556656) (lf 1556656)) (lf 2023603) (lf 9150395794262824747036)) (node (node (lf 1297089471455674396) (lf 1130493676758532122) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 14430150867) (lf 3260681) (lf 98963563282484)) (node (node (lf 58827831894059) (lf 138001058086968) (lf 58827831894059) (lf 58827831894059)) (lf 137453719216338) (lf 3408201) (lf 918836586081779770))) (node (node (node (lf 614411) (lf 8486484176279750525014) (lf 614411) (lf 614411)) (node (lf 105015777091751) (lf 693631313126834188) (lf 105015777091751) (lf 105015777091751)) (lf 8121098345) (lf 963872580610506763)) (node (node (lf 12416376969) (lf 1130504670667014152) (lf 12416376969) (lf 12416376969)) (node (lf 125908377247941) (lf 8560262117887677497380) (lf 125908377247941) (lf 125908377247941)) (lf 8523800663) (lf 9150593952646429409308)) (node (node (lf 8338730055520019054755) (lf 138001057775648) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 121510330785989) (lf 3277083) (lf 8412724202890844700724)) (node (node (lf 24741897609229) (lf 16845094986) (lf 24741897609229) (lf 24741897609229)) (lf 69825498701911) (lf 3424599) (lf 102263038017594))) (node (node (node (lf 918828892453707908) (lf 1117010363788755030) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120639541) (lf 855760899980902412) (lf 8120639541) (lf 8120639541)) (lf 137454725906602) (lf 112158642372619)) (node (node (lf 85232590831888008332066826) (lf 1130494775330652172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933166964745) (lf 1044926379995152422) (lf 48933166964745) (lf 48933166964745)) (lf 1121531563521802424) (lf 8633913990591875072044)) (node (node (lf 1026919682161262724) (lf 1103500666968145956) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 135254427492502) (lf 3440941) (lf 1008906378532159542)) (node (node (lf 1062944631225090188) (lf 675614715594063880) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15369789603) (lf 3506533) (lf 1053965465221333064)))) (node (node (node (node (lf 2483101701) (lf 9150548943038434689100) (lf 2483101701) (lf 2483101701)) (node (lf 12550840499) (lf 7969876220142187741192) (lf 12550840499) (lf 12550840499)) (lf 9003074085041039229092) (lf 3449251)) (node (node (lf 14161207443) (lf 1117015860944175200) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078618) (lf 972858889681436692) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 811091) (lf 128650377510923)) (node (node (lf 2214846487) (lf 1130488178931875862) (lf 2214846487) (lf 2214846487)) (node (lf 13758931085) (lf 8560262128882793775160) (lf 13758931085) (lf 13758931085)) (lf 991329) (lf 1026915281496997932)) (node (node (lf 3288637449) (lf 138000118693930) (lf 3288637449) (lf 3288637449)) (lf 16711885015) (lf 3506491) (lf 1026920778115612726))) (node (node (node (lf 73735) (lf 1008922872280514644) (lf 73735) (lf 73735)) (node (lf 101716973625493) (lf 6789068428839538032652) (lf 101716973625493) (lf 101716973625493)) (lf 62129454243941) (lf 1053936877918584843)) (node (node (lf 10256632915856606773254) (lf 1117021358905032810) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4765294659) (lf 8560036937906308562980) (lf 4765294659) (lf 4765294659)) (lf 1859795) (lf 819740902544556060)) (node (node (lf 1335331) (lf 1130504671874973722) (lf 1335331) (lf 1335331)) (lf 14698602707) (lf 3162383) (lf 918833288486420532)) (node (node (lf 90068884532267569981440010) (lf 138001460576318) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14832853205) (lf 3260747) (lf 963872582355566650))) (node (node (node (lf 42334217805837) (lf 981902374967394390) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642841255) (lf 882782497342226444) (lf 105015642841255) (lf 105015642841255)) (lf 136355080093924) (lf 123151745351691)) (node (node (lf 14563844233) (lf 134699301781512) (lf 14563844233) (lf 14563844233)) (node (lf 954875284410613892) (lf 6789194543922755797030) (lf 954875284410613892) (lf 954875284410613892)) (lf 7986667575) (lf 9150638988642703196188)) (node (node (lf 6778429477) (lf 134704670638112) (lf 6778429477) (lf 6778429477)) (lf 9003002017000365523092) (lf 3178785) (lf 1008905281033994292)) (node (node (lf 1351104630041640972) (lf 16845226078) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1843297) (lf 3359067) (lf 963886874261880904))) (node (node (node (lf 1140957193) (lf 1008926171754922074) (lf 1140957193) (lf 1140957193)) (node (lf 136901614297269) (lf 76970780573708) (lf 136901614297269) (lf 136901614297269)) (lf 15906676941) (lf 116556688949259)) (node (node (lf 119859250954395) (lf 1130507969470382092) (lf 119859250954395) (lf 119859250954395)) (node (lf 57730333745161) (lf 8560118005998136262698) (lf 57730333745161) (lf 57730333745161)) (lf 2056379) (lf 94565516771372)) (node (node (lf 3691307043) (lf 1130496976098770982) (lf 3691307043) (lf 3691307043)) (lf 48934106603593) (lf 3309873) (lf 918834387058524214)) (node (node (lf 7449485359) (lf 6125057697579801018376) (lf 7449485359) (lf 7449485359)) (lf 15772442787) (lf 3441003) (lf 125351842578504))))) (node (node (node (node (node (lf 155653) (lf 1117019159478976584) (lf 155653) (lf 155653)) (node (lf 7449468967) (lf 6494001586253917896712) (lf 7449468967) (lf 7449468967)) (lf 1603338648727339044) (lf 3285391)) (node (node (lf 3288604689) (lf 1117012562409291866) (lf 3288604689) (lf 3288604689)) (node (lf 16711622837) (lf 76973196689420) (lf 16711622837) (lf 16711622837)) (lf 69826572574827) (lf 119855223881739)) (node (node (lf 18143888236557) (lf 137998105427980) (lf 18143888236557) (lf 18143888236557)) (node (lf 12175256454401242972170) (lf 7969876246530466807864) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 1941725) (lf 954857686519414828)) (node (node (lf 15436406946) (lf 137999849930790) (lf 15436406946) (lf 15436406946)) (lf 53332287332425) (lf 3506485) (lf 8265105215404137693238))) (node (node (node (lf 4630683653) (lf 1053954471447314508) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 8560262102494514708488) (lf 12282388627) (lf 12282388627)) (lf 57731273252903) (lf 3416479)) (node (node (lf 10182981046450943836164) (lf 1053967664647323748) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11732696719070832476190) (lf 84667093221402) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 2056437) (lf 136347898544135)) (node (node (lf 6375596059) (lf 1130504671606538262) (lf 6375596059) (lf 6375596059)) (node (lf 1835212) (lf 972885277557702724) (lf 1835212) (lf 1835212)) (lf 3227907) (lf 8043600170231632674868)) (node (node (lf 3825606665) (lf 1103509463866605616) (lf 3825606665) (lf 3825606665)) (lf 1117015867454570708) (lf 3547567) (lf 9150639002936354357302))) (node (node (node (lf 4899020805) (lf 1026937271729553492) (lf 4899020805) (lf 4899020805)) (node (lf 1499191) (lf 7969660049559096819724) (lf 1499191) (lf 1499191)) (lf 7584161895) (lf 963869282075574283)) (node (node (lf 14429642899) (lf 1130485978969063432) (lf 14429642899) (lf 14429642899)) (node (lf 46734412161093) (lf 8560118002699601379364) (lf 46734412161093) (lf 46734412161093)) (lf 2007269) (lf 8265105201110486532124)) (node (node (lf 12013838499) (lf 1103509462390210586) (lf 12013838499) (lf 12013838499)) (lf 8043744303020015894674) (lf 3195157) (lf 963869283820683316)) (node (node (lf 128654404575394) (lf 134703328313412) (lf 128654404575394) (lf 128654404575394)) (lf 15101304989) (lf 3375445) (lf 1008908579568877626))) (node (node (node (lf 112710479093893) (lf 9150593984532266614870) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 8560027917512914272268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1925227) (lf 963882476215304203)) (node (node (lf 118759605059732) (lf 1103509461182251016) (lf 118759605059732) (lf 118759605059732)) (node (lf 56630687899719) (lf 828753595867791398) (lf 56630687899719) (lf 56630687899719)) (lf 16577781943) (lf 8264952087519248678956)) (node (node (lf 99517413499013) (lf 1130496975964553252) (lf 99517413499013) (lf 99517413499013)) (lf 52232641372183) (lf 3408169) (lf 9150639001836842729524)) (node (node (lf 95119232770189) (lf 630578716770140168) (lf 95119232770189) (lf 95119232770189)) (lf 6913040483) (lf 3277151) (lf 981902372551442504)))) (node (node (node (node (lf 1335429) (lf 128651317035080) (lf 1335429) (lf 1335429)) (node (lf 11216124826914795126800) (lf 765686708410073096) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 128108474425541) (lf 3359091)) (node (node (lf 1812127763) (lf 1026943867859796064) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 7969687075554907602964) (lf 34638576050203) (lf 34638576050203)) (lf 69826438324271) (lf 1117015860944044043)) (node (node (lf 1279038238836817932) (lf 1130494775867523092) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 42336231399437) (lf 101160036384824) (lf 42336231399437) (lf 42336231399437)) (lf 8523604031) (lf 9150548925446248644652)) (node (node (lf 2617548809) (lf 137999850258470) (lf 2617548809) (lf 2617548809)) (lf 12691792317210438565960) (lf 3424567) (lf 8265123229802647207990))) (node (node (node (lf 13221568645) (lf 8265105231896812109908) (lf 13221568645) (lf 13221568645)) (node (lf 31339638464533) (lf 5534689831825006821388) (lf 31339638464533) (lf 31339638464533)) (lf 135255501365474) (lf 963856087935844363)) (node (node (lf 12147990677) (lf 1053968764158951526) (lf 12147990677) (lf 12147990677)) (node (lf 12819308721) (lf 828746998529589274) (lf 12819308721) (lf 12819308721)) (lf 2056439) (lf 774704905331245084)) (node (node (lf 53328528777233) (lf 137998776385558) (lf 53328528777233) (lf 53328528777233)) (node (lf 6107619411) (lf 7382745158) (lf 6107619411) (lf 6107619411)) (lf 3178761) (lf 819754096684089396)) (node (node (lf 10920940892388130586632) (lf 138001057890360) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 1558297154224275482) (lf 3227975) (lf 1116992771602710582))) (node (node (node (lf 106507) (lf 116556689178708) (lf 106507) (lf 106507)) (node (lf 93696104730989123407855654) (lf 6272586616372495335436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7584161893) (lf 1008906378532012043)) (node (node (lf 10134659209) (lf 1130494775062216712) (lf 10134659209) (lf 10134659209)) (node (lf 97926090784102505085681668) (lf 1044925280483328036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8121147479) (lf 8412724189696705167388)) (node (node (lf 15235080355) (lf 138000118136864) (lf 15235080355) (lf 15235080355)) (lf 1531272257522515988) (lf 3277079) (lf 8634058110177997701172)) (node (node (lf 1417261) (lf 16845094982) (lf 1417261) (lf 1417261)) (lf 8265136760400524181660) (lf 3490133) (lf 9150639005135377612858))) (node (node (node (lf 112160656171140) (lf 1053959969005453398) (lf 112160656171140) (lf 112160656171140)) (node (lf 3825655861) (lf 765688908775505932) (lf 3825655861) (lf 3825655861)) (lf 137454793089250) (lf 1053954470104891403)) (node (node (lf 50029725442067) (lf 1130484879725854732) (lf 50029725442067) (lf 50029725442067)) (node (lf 48933166964805) (lf 828753598283710502) (lf 48933166964805) (lf 48933166964805)) (lf 136905775456473) (lf 819749698637578284)) (node (node (lf 810742502000967812) (lf 1130507971080994852) (lf 810742502000967812) (lf 810742502000967812)) (lf 118761685926038) (lf 3309867) (lf 1116991672091082804)) (node (node (lf 130303739076749) (lf 666607513789169672) (lf 130303739076749) (lf 130303739076749)) (lf 15504023779) (lf 3391845) (lf 117656200593480)))) (node (node (node (node (lf 1597603) (lf 9150539935839179931724) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 828737104535552008) (lf 3959857203) (lf 3959857203)) (lf 128108474179749) (lf 3252619)) (node (node (lf 14161191059) (lf 1035951068054077536) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276699) (lf 972858889278324756) (lf 105015911276699) (lf 105015911276699)) (lf 974947) (lf 125352782102539)) (node (node (lf 120956816408716) (lf 1103509461987557396) (lf 120956816408716) (lf 120956816408716)) (node (lf 182524098150412) (lf 101162452303928) (lf 182524098150412) (lf 182524098150412)) (lf 1040497) (lf 9150593961442522431532)) (node (node (lf 3825524745) (lf 138000118366250) (lf 3825524745) (lf 3825524745)) (lf 14564384981) (lf 3359035) (lf 1008906379606097974))) (node (node (node (lf 11074183301) (lf 9150566961834990714964) (lf 11074183301) (lf 11074183301)) (node (lf 1387137825643986964) (lf 6124985642184786214924) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 135255501365414) (lf 819749693805658123)) (node (node (lf 14295670933) (lf 1117019159881777254) (lf 14295670933) (lf 14295670933)) (node (lf 12752191664) (lf 6494001601647080685604) (lf 12752191664) (lf 12752191664)) (lf 2056419) (lf 810733703289798684)) (node (node (lf 10625756950164884652048) (lf 1130494776270176282) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14698586323) (lf 3178765) (lf 1116991671688036404)) (node (node (lf 58827831861283) (lf 1103509464403476536) (lf 58827831861283) (lf 58827831861283)) (lf 137453719216282) (lf 3490121) (lf 918836587021303866))) (node (node (node (lf 1155085) (lf 8634058128869695373398) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 693631313395269644) (lf 105015777091735) (lf 105015777091735)) (lf 7584161865) (lf 1026922976333217803)) (node (node (lf 14563860617) (lf 1130507969201946632) (lf 14563860617) (lf 14563860617)) (node (lf 125907840311429) (lf 1044925280483524644) (lf 125907840311429) (lf 125907840311429)) (lf 8523800631) (lf 1008892086894460956)) (node (node (lf 1351717) (lf 138001460477984) (lf 1351717) (lf 1351717)) (lf 119311307415701) (lf 3440925) (lf 8634085131775761973300)) (node (node (lf 26941055082509) (lf 16845226058) (lf 26941055082509) (lf 26941055082509)) (lf 69825364451415) (lf 3473751) (lf 1116994970625966138))) (node (node (node (lf 253969) (lf 8486511200076538052698) (lf 253969) (lf 253969)) (node (lf 1405189058262908980) (lf 882782497476739084) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 15906726117) (lf 963886874261880843)) (node (node (lf 120409073885339) (lf 1130496974353940492) (lf 120409073885339) (lf 120409073885339)) (node (lf 57729259986953) (lf 1044926380397887526) (lf 57729259986953) (lf 57729259986953)) (lf 1121530463204868280) (lf 837764097147093036)) (node (node (lf 8412526040113556504708) (lf 137999715909668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 135254360342678) (lf 3457325) (lf 100063074910262)) (node (node (lf 1062946280693858444) (lf 693629111553441800) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15772475619) (lf 3539301) (lf 123152819290184)))) (node (node (node (node (lf 4630585349) (lf 8412724216084984234060) (lf 4630585349) (lf 4630585349)) (node (lf 12148170915) (lf 8560172030501967134728) (lf 12148170915) (lf 12148170915)) (lf 9003074083391570215076) (lf 3473785)) (node (node (lf 12013756563) (lf 123153758945376) (lf 12013756563) (lf 12013756563)) (node (lf 1126002723126591642) (lf 8560027923010472411158) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 811059) (lf 1117021358502264843)) (node (node (lf 4228128799) (lf 137998775877654) (lf 4228128799) (lf 4228128799)) (node (lf 15906480269) (lf 972878681964478520) (lf 15906480269) (lf 15906480269)) (lf 925793) (lf 1116987273641852972)) (node (node (lf 7046832165) (lf 1130507971886301232) (lf 7046832165) (lf 7046832165)) (lf 136904298930389) (lf 3522875) (lf 1026920779055136822))) (node (node (node (lf 188423) (lf 9150593983432754987092) (lf 188423) (lf 188423)) (node (lf 1098979476296319140) (lf 7010429357724455305228) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 66527500755045) (lf 94565516541963)) (node (node (lf 10256777031044682629126) (lf 136347898544240) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033746499) (lf 6789167521225479897124) (lf 5033746499) (lf 5033746499)) (lf 1859763) (lf 837755300114546716)) (node (node (lf 2885984291) (lf 1130507970409906202) (lf 2885984291) (lf 2885984291)) (lf 14430134467) (lf 3211535) (lf 954862085505450036)) (node (node (lf 102815948431523) (lf 138001460740158) (lf 102815948431523) (lf 102815948431523)) (lf 14832853197) (lf 3440973) (lf 8486484160886587736122))) (node (node (node (lf 80999653353768227677749252) (lf 8412724221582542372950) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015642841239) (lf 76970511826956) (lf 105015642841239) (lf 105015642841239)) (lf 15638249700) (lf 128649974579211)) (node (node (lf 14564139157) (lf 137997836664840) (lf 14564139157) (lf 14564139157)) (node (lf 1026932878448541828) (lf 8560081975002093977638) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16712130791) (lf 1053928083168247836)) (node (node (lf 55528894341157) (lf 16845094944) (lf 55528894341157) (lf 55528894341157)) (lf 9003002018649834291348) (lf 3211553) (lf 9150611980239078457396)) (node (node (lf 1351106279510409228) (lf 134705744560232) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 53332690018337) (lf 3440987) (lf 1008922871206674504))) (node (node (node (lf 2214731789) (lf 8634112174264247173210) (lf 2214731789) (lf 2214731789)) (node (lf 1515703) (lf 1044912086343794700) (lf 1515703) (lf 1515703)) (lf 15906676909) (lf 1008923970718318603)) (node (node (lf 981886983818403986) (lf 134699570216972) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12101532535098123534404) (lf 8560262121186212380714) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 2056429) (lf 94566456295468)) (node (node (lf 6912663591) (lf 1130500274633703462) (lf 6912663591) (lf 6912663591)) (lf 66526426882133) (lf 3375413) (lf 9150503894947532996662)) (node (node (lf 3154468903) (lf 6493992579054663139336) (lf 3154468903) (lf 3154468903)) (lf 1876069) (lf 3457387) (lf 1117018059967332424))))) (node (node (node (node (node (lf 548883) (lf 126452293746760) (lf 548883) (lf 548883)) (node (lf 7449600047) (lf 6789149491433807593480) (lf 7449600047) (lf 7449600047)) (lf 13134550210374361710628) (lf 3309935)) (node (node (lf 1204243) (lf 119855224062042) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 6789095454835348815892) (lf 16711622837) (lf 16711622837)) (lf 69826572574823) (lf 1026943867054456843)) (node (node (lf 15944730714125) (lf 1130488178797658132) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175328511995280900106) (lf 882806688343162936) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 137455329968348) (lf 954857687458938924)) (node (node (lf 15436529831) (lf 137999849963558) (lf 15436529831) (lf 15436529831)) (lf 66526963769429) (lf 3522869) (lf 963870383332311094))) (node (node (node (lf 9463472261) (lf 1117004865827897420) (lf 9463472261) (lf 9463472261)) (node (lf 12550824099) (lf 1044909887320735752) (lf 12550824099) (lf 12550824099)) (lf 61029808136231) (lf 3383707)) (node (node (lf 12147925139) (lf 1117018059967430756) (lf 12147925139) (lf 12147925139)) (node (lf 11732696719070564040734) (lf 972862187813208090) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 2007267) (lf 136347898544139)) (node (node (lf 4228112407) (lf 1130507970141470742) (lf 4228112407) (lf 4228112407)) (node (lf 1728595) (lf 1044942872669372484) (lf 1728595) (lf 1728595)) (lf 3252619) (lf 8412535051706494795828)) (node (node (lf 7046832137) (lf 1130531061630828592) (lf 7046832137) (lf 7046832137)) (lf 1794139) (lf 3195205) (lf 1053942376819408950))) (node (node (node (lf 4899086345) (lf 1035944470044786772) (lf 4899086345) (lf 4899086345)) (node (lf 34638441930791) (lf 666609716973174796) (lf 34638441930791) (lf 34638441930791)) (lf 8121032807) (lf 1026919677798285323)) (node (node (lf 14429905047) (lf 1130488177992351752) (lf 14429905047) (lf 14429905047)) (node (lf 55530505183301) (lf 882795691616272420) (lf 55530505183301) (lf 55530505183301)) (lf 2007253) (lf 9150548916650155622428)) (node (node (lf 15235063971) (lf 137999044952090) (lf 15235063971) (lf 15235063971)) (lf 1744981) (lf 3227925) (lf 9150548929844295155764)) (node (node (lf 128655344107691) (lf 1103509465208782916) (lf 128655344107691) (lf 128655344107691)) (lf 14832804045) (lf 3391829) (lf 1026922977138868282))) (node (node (node (lf 112711552835717) (lf 1008923972731666518) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076626847213796245654) (lf 6789149493632830849036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 61030076604459) (lf 981896874993221643)) (node (node (lf 118759605059720) (lf 1130531058946473992) (lf 118759605059720) (lf 118759605059720)) (node (lf 12027664485213765386246) (lf 7969822193439333613606) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16577650871) (lf 8633886968994110799916)) (node (node (lf 125906229502117) (lf 1130500274499485732) (lf 125906229502117) (lf 125906229502117)) (lf 65426780905495) (lf 3522857) (lf 1053941277307781172)) (node (node (lf 97318390243469) (lf 630578719588712456) (lf 97318390243469) (lf 97318390243469)) (lf 7181475939) (lf 3318163) (lf 1008923970718318664)))) (node (node (node (node (lf 1597573) (lf 136347495825480) (lf 1597573) (lf 1597573)) (node (lf 1450156) (lf 8560081958509419560968) (lf 1450156) (lf 1450156)) (lf 128108474425509) (lf 3424627)) (node (node (lf 10134659219) (lf 1026943868799320160) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814629418) (lf 828743699054985236) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 13503584176538450182190) (lf 123153758814219)) (node (node (lf 86322065875085) (lf 1103483073708097556) (lf 86322065875085) (lf 86322065875085)) (node (lf 182524098199620) (lf 972878680487936056) (lf 182524098199620) (lf 182524098199620)) (lf 69826438225983) (lf 8634058105779951190060)) (node (node (lf 7046750245) (lf 1130500274902138922) (lf 7046750245) (lf 7046750245)) (lf 12691900407449987498056) (lf 3178809) (lf 981884781841825846))) (node (node (node (lf 10000375941) (lf 963886876006727764) (lf 10000375941) (lf 10000375941)) (node (lf 1387139475112869924) (lf 5682263784414951669772) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1108013067185963174) (lf 1008892084880637963)) (node (node (lf 14295474325) (lf 9150639029324633423974) (lf 14295474325) (lf 14295474325)) (node (lf 12752191664) (lf 1044925280483049504) (lf 12752191664) (lf 12752191664)) (lf 2023651) (lf 774704906270769180)) (node (node (lf 1297054836638056464) (lf 137998776516630) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 6107586627) (lf 1044953867785797706) (lf 6107586627) (lf 6107586627)) (lf 3211529) (lf 837768494254080052)) (node (node (lf 1400875) (lf 138001057923128) (lf 1400875) (lf 1400875)) (lf 1558295504352788506) (lf 3260743) (lf 981886979388538938))) (node (node (node (lf 221195) (lf 1117009264277127252) (lf 221195) (lf 221195)) (node (lf 93696104703966975552176150) (lf 6789095450437302304780) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 8121032805) (lf 102259413696523)) (node (node (lf 12416376981) (lf 1130496974085505032) (lf 12416376981) (lf 12416376981)) (node (lf 125907840311491) (lf 1044925280483360804) (lf 125907840311491) (lf 125907840311491)) (lf 8121147447) (lf 8634085118581622439964)) (node (node (lf 12013887651) (lf 138000520839200) (lf 12013887651) (lf 12013887651)) (lf 1531270608053633044) (lf 3326231) (lf 9150566944242804670516)) (node (node (lf 26941055131685) (lf 134705744511046) (lf 26941055131685) (lf 26941055131685)) (lf 53332690034775) (lf 3539285) (lf 1053944575842664506))) (node (node (node (lf 112161729912964) (lf 1117010363386036310) (lf 112161729912964) (lf 112161729912964)) (node (lf 66524279136309) (lf 6789194529629104635916) (lf 66524279136309) (lf 66524279136309)) (lf 137454793089194) (lf 112157702848523)) (node (node (lf 50031738724379) (lf 1130488178260787212) (lf 50031738724379) (lf 50031738724379)) (node (lf 57729259987013) (lf 972868785286086694) (lf 57729259987013) (lf 57729259987013)) (lf 136904835801273) (lf 7822257251347178405932)) (node (node (lf 1026919682631049378) (lf 137999715713060) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1108004270019068054) (lf 3375405) (lf 8633913996089433210934)) (node (node (lf 1062946280693907620) (lf 5682272789415183171592) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 15772459235) (lf 3424613) (lf 1008926169741606984)))) (node (node (node (node (lf 106663500726404) (lf 954875279644983372) (lf 106663500726404) (lf 106663500726404)) (node (lf 3959873587) (lf 8560117987306438590472) (lf 3959873587) (lf 3959873587)) (lf 130307497435301) (lf 3375481)) (node (node (lf 10403111059) (lf 1053965465624068192) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 8560027921910960783380) (lf 105015911211163) (lf 105015911211163)) (lf 974931) (lf 126451354222603)) (node (node (lf 120956816359564) (lf 1130531059751780372) (lf 120956816359564) (lf 120956816359564)) (node (lf 14832738501) (lf 101161378594872) (lf 14832738501) (lf 14832738501)) (lf 1040481) (lf 1008900882987483180)) (node (node (lf 7046897703) (lf 138000118399018) (lf 7046897703) (lf 7046897703)) (lf 136904298930391) (lf 3440955) (lf 9150593966940080570422))) (node (node (node (lf 13221666949) (lf 8412724220483030745172) (lf 13221666949) (lf 13221666949)) (node (lf 1387139475112755220) (lf 6272559594774731063308) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 135255434215590) (lf 918828887084204043)) (node (node (lf 7822230220957683957892) (lf 1117021358502314090) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1507504) (lf 6789149506826970382372) (lf 1507504) (lf 1507504)) (lf 2056403) (lf 819740901605031964)) (node (node (lf 1297089471455674384) (lf 1130496975293464602) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 14295916739) (lf 3195149) (lf 98964502806580)) (node (node (lf 90067113590792198824411146) (lf 138001058218040) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1126020867820241050) (lf 3195211) (lf 954865383100809274))) (node (node (node (lf 42333143965709) (lf 981902374027870294) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107859607) (lf 7969687071156861091852) (lf 101717107859607) (lf 101717107859607)) (lf 8121032777) (lf 102262098051083)) (node (node (lf 14564139159) (lf 1103489669972656136) (lf 14564139159) (lf 14564139159)) (node (lf 125908377182341) (lf 1044925280886259748) (lf 125908377182341) (lf 125908377182341)) (lf 7986798679) (lf 1026906485403975708)) (node (node (lf 3557138469) (lf 16844898336) (lf 3557138469) (lf 3557138469)) (lf 9003002018649834406084) (lf 3490077) (lf 1008905280094470196)) (node (node (lf 1351106279510458404) (lf 1103509466550960216) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 12913288357932669026334) (lf 3178841) (lf 1117004865827602504))) (node (node (node (lf 385041) (lf 8634085152666482901082) (lf 385041) (lf 385041)) (node (lf 12416639157) (lf 882782497745174540) (lf 12416639157) (lf 12416639157)) (lf 15906726093) (lf 1053958868151468043)) (node (node (lf 102265051635858) (lf 1103483073171226636) (lf 102265051635858) (lf 102265051635858)) (node (lf 48933166948361) (lf 6789194546121779052586) (lf 48933166948361) (lf 48933166948361)) (lf 2056427) (lf 954857684640268332)) (node (node (lf 1026919682631049348) (lf 1103509463061299236) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1777753) (lf 3506477) (lf 1116992771199664182)) (node (node (lf 3288719403) (lf 6789095448238279049224) (lf 3288719403) (lf 3288719403)) (lf 15504007363) (lf 3457383) (lf 1117015860944044104)))) (node (node (node (node (lf 1409392645) (lf 1008918474234003532) (lf 1409392645) (lf 1409392645)) (node (lf 12148170899) (lf 972852292208869384) (lf 12148170899) (lf 12148170899)) (lf 9003074085041038983332) (lf 3539321)) (node (node (lf 14161240211) (lf 1117015861346893920) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 6789149499130388987926) (lf 1564735) (lf 1564735)) (lf 679987) (lf 128651317035019)) (node (node (lf 6375612447) (lf 1130493676490096662) (lf 6375612447) (lf 6375612447)) (node (lf 121509793800333) (lf 1044936275599802424) (lf 121509793800333) (lf 121509793800333)) (lf 3187075) (lf 94566456623148)) (node (node (lf 3825508361) (lf 138000521019440) (lf 3825508361) (lf 3825508361)) (lf 15101272277) (lf 3277119) (lf 1035927977370370102))) (node (node (node (lf 319495) (lf 1008922873220038740) (lf 319495) (lf 319495)) (node (lf 1098979476296319124) (lf 7231790286609372577804) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 57731273498697) (lf 94566456066059)) (node (node (lf 10256777044239291965446) (lf 1103458883646619656) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14161584323) (lf 6789194542823244169252) (lf 14161584323) (lf 14161584323)) (lf 1728691) (lf 837755301054070812)) (node (node (lf 2886000675) (lf 137999044624410) (lf 2886000675) (lf 2886000675)) (lf 14430134419) (lf 3244303) (lf 8043744285419708792884)) (node (node (lf 129205167038635) (lf 1103509464806129726) (lf 129205167038635) (lf 129205167038635)) (lf 14832853149) (lf 3457357) (lf 8634058113476532584506))) (node (node (node (lf 81000833945388945089052676) (lf 8486511197877514797142) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015642742935) (lf 76970780262412) (lf 105015642742935) (lf 105015642742935)) (lf 136355080093924) (lf 7516782603)) (node (node (lf 14564139145) (lf 137997836697608) (lf 14564139145) (lf 14564139145)) (node (lf 1026937276495052932) (lf 7010591501604692099110) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16712130775) (lf 1116978477548830748)) (node (node (lf 99517413499043) (lf 134705744511008) (lf 99517413499043) (lf 99517413499043)) (lf 1761367) (lf 3244321) (lf 1026919679543509044)) (node (node (lf 97318390292645) (lf 138004279443560) (lf 97318390292645) (lf 97318390292645)) (lf 6510338081) (lf 3473755) (lf 116555749425224))) (node (node (node (lf 3288473613) (lf 1035947768579670106) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 972854491232157708) (lf 16711622839) (lf 16711622839)) (lf 15906480301) (lf 1008926169741606923)) (node (node (lf 119859250946194) (lf 1103500665357533196) (lf 119859250946194) (lf 119859250946194)) (node (lf 12101532535098123517960) (lf 8560172052492199690288) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 2056413) (lf 9150503889449974857772)) (node (node (lf 88859811120685952352403462) (lf 1103483074916057126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 53332287348809) (lf 3391797) (lf 918834387998048310)) (node (node (lf 4228243499) (lf 6789140484234552836104) (lf 4228243499) (lf 4228243499)) (lf 57731139264581) (lf 3506539) (lf 125352782102600))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 128650377510984) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 747672311242735624) (lf 1450033) (lf 1450033)) (lf 1603336999258325028) (lf 3408241)) (node (node (lf 1543675923) (lf 1117012562812010586) (lf 1543675923) (lf 1543675923)) (node (lf 2039993) (lf 7231817312605183361044) (lf 2039993) (lf 2039993)) (lf 62129856897071) (lf 1053965465221333003)) (node (node (lf 18143888187405) (lf 137998641659924) (lf 18143888187405) (lf 18143888187405)) (node (lf 12175328519691862294538) (lf 8560172056890246201400) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8523800671) (lf 8412679162496524402732)) (node (node (lf 3288653861) (lf 137999850127398) (lf 3288653861) (lf 3288653861)) (lf 66526426865737) (lf 3359031) (lf 9150548930943806783542))) (node (node (node (lf 10000343173) (lf 112158642667596) (lf 10000343173) (lf 10000343173)) (node (lf 12550824083) (lf 74774173433864) (lf 12550824083) (lf 12550824083)) (lf 108203214755541699262988326) (lf 3441023)) (node (node (lf 14295408787) (lf 125352782200932) (lf 14295408787) (lf 14295408787)) (node (lf 12819325111) (lf 6789149501329412243482) (lf 12819325111) (lf 12819325111)) (lf 2007251) (lf 6641602571436743295004)) (node (node (lf 6375596055) (lf 137998776188950) (lf 6375596055) (lf 6375596055)) (node (lf 5839167571) (lf 8560262135479863541828) (lf 5839167571) (lf 5839167571)) (lf 3285391) (lf 819754095744565300)) (node (node (lf 7046897673) (lf 138000521347120) (lf 7046897673) (lf 7046897673)) (lf 52232909840411) (lf 3162439) (lf 1116992771199991862))) (node (node (node (lf 9740205138888510980100) (lf 9150639019429028773972) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339772698647) (lf 8559955859918876213260) (lf 31339772698647) (lf 31339772698647)) (lf 7047274569) (lf 98963563118603)) (node (node (lf 118209782145171) (lf 137997836353544) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042054213) (lf 7969876235535350530084) (lf 55531042054213) (lf 55531042054213)) (lf 2007221) (lf 8265123215508996046876)) (node (node (lf 11476983971) (lf 137999715434528) (lf 11476983971) (lf 11476983971)) (lf 48933972254741) (lf 3162391) (lf 963869284760207412)) (node (node (lf 1053944578930204834) (lf 1130531062973005892) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14832803997) (lf 3424597) (lf 8634112156672061128762))) (node (node (node (lf 112711552966797) (lf 1026938370301657174) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653868811560468630) (lf 6789167508031340363788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1630363545428901930) (lf 1008918473160097803)) (node (node (lf 118759605043336) (lf 137997836992520) (lf 118759605043336) (lf 118759605043336)) (node (lf 12027736542807803314182) (lf 828753597209968678) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2039929) (lf 9150395803058917769260)) (node (node (lf 125905692565637) (lf 1103483074781839396) (lf 125905692565637) (lf 125905692565637)) (lf 103367511432038939215151174) (lf 3195179) (lf 1116991671688364084)) (node (node (lf 130304007577765) (lf 8559919828922833928200) (lf 130304007577765) (lf 130304007577765)) (lf 6778806307) (lf 3514795) (lf 117655261069384)))) (node (node (node (node (lf 1335443) (lf 8456634440) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 828737103193374728) (lf 1466419) (lf 1466419)) (lf 130307766132933) (lf 3506547)) (node (node (lf 10403094675) (lf 8634112177562782056544) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629402) (lf 882786895388737556) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 7584210993) (lf 1053967664244621323)) (node (node (lf 86321998758028) (lf 1130504671472320532) (lf 86321998758028) (lf 86321998758028)) (node (lf 182524098199564) (lf 101161378562104) (lf 182524098199564) (lf 182524098199564)) (lf 14093884494345342271550) (lf 8412724198492798189612)) (node (node (lf 3288653833) (lf 1130504672948715562) (lf 3288653833) (lf 3288653833)) (lf 123709622509781) (lf 3211577) (lf 9150566945342316298294))) (node (node (node (lf 11074117765) (lf 9150548947436481200212) (lf 11074117765) (lf 11074117765)) (node (lf 1387139475112869908) (lf 666609712812425228) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 127558852821158) (lf 1026906483658555403)) (node (node (lf 12147925125) (lf 1117019159479058534) (lf 12147925125) (lf 12147925125)) (node (lf 1556664) (lf 828753594659684384) (lf 1556664) (lf 1556664)) (lf 2023635) (lf 8412526031313100505116)) (node (node (lf 10625756950164884652048) (lf 137999044313114) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6107586579) (lf 1044953868188581976) (lf 6107586579) (lf 6107586579)) (lf 3227913) (lf 837768495193604148)) (node (node (lf 58827831877675) (lf 1130522266074546232) (lf 58827831877675) (lf 58827831877675)) (lf 12765570287405265141786) (lf 3342663) (lf 102262098165818))) (node (node (node (lf 352267) (lf 8265123247394833252438) (lf 352267) (lf 352267)) (node (lf 101717107957927) (lf 7231817308207136849932) (lf 101717107957927) (lf 101717107957927)) (lf 7047258185) (lf 954865381221548043)) (node (node (lf 14563860629) (lf 1130500272620437512) (lf 14563860629) (lf 14563860629)) (node (lf 125908377182403) (lf 972867685774458916) (lf 125908377182403) (lf 125908377182403)) (lf 8523800679) (lf 1008892085954936860)) (node (node (lf 15235113123) (lf 134702522892320) (lf 15235113123) (lf 15235113123)) (lf 1531272257522401300) (lf 3195163) (lf 981883683269722164)) (node (node (lf 26941055131661) (lf 16845226054) (lf 26941055131661) (lf 26941055131661)) (lf 69825498701915) (lf 3359063) (lf 1116994970223247418))) (node (node (node (lf 112161730035853) (lf 117656200806486) (lf 112161730035853) (lf 112161730035853)) (node (lf 8120639543) (lf 828739304632549388) (lf 8120639543) (lf 8120639543)) (lf 1126029664987136170) (lf 1117004865827602443)) (node (node (lf 50031738740763) (lf 137998104789004) (lf 50031738740763) (lf 50031738740763)) (node (lf 40136939708425) (lf 8560262118987189125158) (lf 40136939708425) (lf 40136939708425)) (lf 1121531563521933496) (lf 7896044227642150830124)) (node (node (lf 1026915284114751620) (lf 137999715745828) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1108004270019068054) (lf 3391789) (lf 837769593765707830)) (node (node (lf 1062946280693907596) (lf 675614713043927048) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15369789635) (lf 3457381) (lf 119855223881800)))) (node (node (node (node (lf 872488965) (lf 8412679180088710447180) (lf 872488965) (lf 872488965)) (node (lf 12282405043) (lf 828737105609293832) (lf 12282405043) (lf 12282405043)) (lf 9003074085041039229124) (lf 3408249)) (node (node (lf 12013723795) (lf 1053965466563592288) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078634) (lf 6789149498030877360148) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 974899) (lf 126452293746699)) (node (node (lf 2214846491) (lf 137998642298900) (lf 2214846491) (lf 2214846491)) (node (lf 15906480325) (lf 1044936275599638584) (lf 15906480325) (lf 15906480325)) (lf 991345) (lf 9150611975841031946284)) (node (node (lf 7046750217) (lf 138000118562858) (lf 7046750217) (lf 7046750217)) (lf 15101272279) (lf 3473723) (lf 1008906380545622070))) (node (node (node (lf 13221798021) (lf 8634085149367948017748) (lf 13221798021) (lf 13221798021)) (node (lf 99517816152213) (lf 6493920523659648335884) (lf 99517816152213) (lf 99517816152213)) (lf 1908841) (lf 1026915279751708683)) (node (node (lf 1237015) (lf 128651317084266) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 747687704405524516) (lf 1597507) (lf 1597507)) (lf 2056371) (lf 9150404801462079504412)) (node (node (lf 1297089471455658000) (lf 1130500273828397082) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 14295916691) (lf 3244301) (lf 9150503893848021368884)) (node (node (lf 90068884478223274941366282) (lf 138001460543550) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15101305051) (lf 3244363) (lf 954865384040333370))) (node (node (node (lf 42333143932933) (lf 9150566962934502342742) (lf 42333143932933) (lf 42333143932933)) (node (lf 135802102669479) (lf 828739301008474124) (lf 135802102669479) (lf 135802102669479)) (lf 136904835916005) (lf 112155286896651)) (node (node (lf 12416360585) (lf 1130511267736879112) (lf 12416360585) (lf 12416360585)) (node (lf 1026937276964839618) (lf 6789167522324991524902) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7986798647) (lf 1035913683719208988)) (node (node (lf 6778363941) (lf 16844931104) (lf 6778363941) (lf 6778363941)) (lf 9003002018649834406036) (lf 3522845) (lf 9150593965840568942644)) (node (node (lf 1351106279510458380) (lf 134705744511070) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 12913288357382577635358) (lf 3277145) (lf 112158642372680))) (node (node (node (lf 9961448981879765155846) (lf 1008926170815397978) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 12416639157) (lf 8560172032700990390284) (lf 12416639157) (lf 12416639157)) (lf 15906726061) (lf 116555749425163)) (node (node (lf 119857237680274) (lf 1130504670935449612) (lf 119857237680274) (lf 119857237680274)) (node (lf 57729259970569) (lf 828755796233224234) (lf 57729259970569) (lf 57729259970569)) (lf 2056411) (lf 963864884029227052)) (node (node (lf 1368103) (lf 137999716040740) (lf 1368103) (lf 1368103)) (lf 53332287348821) (lf 3522861) (lf 100064014434358)) (node (node (lf 3288719399) (lf 74771757006856) (lf 3288719399) (lf 3288719399)) (lf 15504007331) (lf 3359083) (lf 123153758814280)))) (node (node (node (node (lf 2483134469) (lf 1008918475173527628) (lf 2483134469) (lf 2483134469)) (node (lf 12550856883) (lf 74774173270024) (lf 12550856883) (lf 12550856883)) (lf 1892455) (lf 3187075)) (node (node (lf 1220629) (lf 8634112179761805312100) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 828746997589868570) (lf 69823216705591) (lf 69823216705591)) (lf 1666396739890462770) (lf 136347495825419)) (node (node (lf 2080595991) (lf 1130494776001740822) (lf 2080595991) (lf 2080595991)) (node (lf 1062970472097415308) (lf 101162452500536) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3195139) (lf 1116987274044571692)) (node (node (lf 7046897701) (lf 138000521052208) (lf 7046897701) (lf 7046897701)) (lf 16711885013) (lf 3309887) (lf 1035927978309894198))) (node (node (node (lf 581639) (lf 1026937270790029396) (lf 581639) (lf 581639)) (node (lf 1098977826827436180) (lf 666609715362562060) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7047274597) (lf 98960878764043)) (node (node (lf 84023517546408279781031942) (lf 1130480481410842632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235326147) (lf 8560081973902582349860) (lf 15235326147) (lf 15235326147)) (lf 9224480056518695862450) (lf 918820094346887196)) (node (node (lf 11208532131) (lf 137999044657178) (lf 11208532131) (lf 11208532131)) (lf 14698569923) (lf 3260687) (lf 8265105214304626065460)) (node (node (lf 129205167022243) (lf 1130531062570352702) (lf 129205167022243) (lf 129205167022243)) (lf 15101305045) (lf 3490125) (lf 981886981804605498))) (node (node (node (lf 81000834017446539126980612) (lf 8634085150467459645526) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802505322647) (lf 972854491231813644) (lf 135802505322647) (lf 135802505322647)) (lf 16644907238) (lf 8456306699)) (node (node (lf 101165137297544) (lf 1130522262853320712) (lf 101165137297544) (lf 101165137297544)) (node (lf 8412670172895966150788) (lf 7231952430489609371686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16712130743) (lf 85770363600924)) (node (node (lf 125905692565667) (lf 16845226016) (lf 125905692565667) (lf 125905692565667)) (lf 52232775721031) (lf 3277089) (lf 1035926877858742324)) (node (node (lf 97318390292621) (lf 5460866824533992112136) (lf 97318390292621) (lf 97318390292621)) (lf 15101305049) (lf 3490139) (lf 1117009263874179144))) (node (node (node (lf 2214731785) (lf 1035947769519194202) (lf 2214731785) (lf 2214731785)) (node (lf 16711622839) (lf 76972122783756) (lf 16711622839) (lf 16711622839)) (lf 1067481769849749676) (lf 1053962166686400523)) (node (node (lf 1286173) (lf 137998105296908) (lf 1286173) (lf 1286173)) (node (lf 50032947060803) (lf 8560262124484747264048) (lf 50032947060803) (lf 50032947060803)) (lf 2007277) (lf 918828890439909420)) (node (node (lf 127005875298467) (lf 1130504672680280102) (lf 127005875298467) (lf 127005875298467)) (lf 66526963769431) (lf 3424565) (lf 954863184077553718)) (node (node (lf 7449468971) (lf 7231862342004387381256) (lf 7449468971) (lf 7449468971)) (lf 57731139018789) (lf 3539307) (lf 1053968763756265544))))))
set_option maxRecDepth 524288 in
private def p17969 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e427e800f0012023c3a9816a9147081c158475383ca0452292c52512f50a3e25184b7051e0a0411d4593814a02ac07d428f920e0a3c2c5c4a3095613d4134826f04d61d8c27883a10a2a1d4a147c90709a6085427a851112120a3c2c985950c4a18642bd858b045a092c0ac818d030e05ec45185131169228e25184ab09ea144c45184ef137e0aac4d248a39156115c4514909920e13d42898760920f13d448386f18de222e2483c4f509ee220425184b7095613e4483826904d613c43b28399074208f44358897014a02ac1e680fb1281241e27c8287055226a22a0c54100ed23ce49181751271171631185c491db084c117470d84260a3a378c517116d1b96109822c8c6713dc27c808f021a03ea294c215053e0a3a293c93508ca24fa290cb3d118901f603e8207056907de0fa81f712f1094e0478b7280fb081c03e852481df03bc12988eb020223b2129c10702062412077c907125e0414477407d80fa094c293817501de00045c5820b841611944ab8119125103be129807d09ee13d427c870d0de2061c07785210a4f03445d1452189f213d43788269053a128c25b8b73001e00240478521047e1b941098bbe8a430a040b5425380fa13e41298ba316e6003c00482a904ea05ac5dd425380fa05d448f81171215082e4a58117023224d40ba892080fb063c0c38b8b128e01f429088cc80fb061c4a3807d04a607dc01e8b8b01ae082c4b1891d1212013c0438527179d082e03e8b8b0416013c025863311e609dc5c7420b830e251c03e825303ee00f45c5820b12422ea4294420b830e251c5e3820b00012f3e01e8bb98a7e01da105c13d0415251e5dc80830052251a03ecbc700020a0403e417988ca255a03ecb8b030e063c0bc807d041623345e6c02912c5082e0fb803d009e082c2418bcb836e2f2603b8b830acd082e02781f7007a082a03ec07d1772020c4778b8f128d2f1e143871d8e3a1c7a290c03d000207e402780770a7614842b3813d036e119446e4bc58c2615825e1c0b912412eee0c3818f1191094e27c8253055114be309852e923f063c462490b831e231a292c00103f2245c5dd8bc30a4a05d44998949022e034406688cb121600e40808b9a8a4b245c5e18bbb123e149408c8948978713e427a804d009e24cc5d789789777020c4a44525922e247c01d800103f201dc29e85250a922eec01d80bb130e0d8c4c14bc1807601dc2bc80be977702140458bba977f08b45b0828e977b18942c94bbb96e624ca5dcc0830102231a5c6c985084a272229ac6210a691f2e28887ca8bd3127c5c685e880d300bc0344bb7804a01a25dac53d00ed16ae30985aa976704e40e44bb185760d8c1744baf96e62eb600781c8975700ec2944ba9810a022c5b98934805300a4024420b841601da5d3c08b0a5314a403b4ba58c2615222bcc5490c2614f2294c5270a7d082e2a0820b0a5215e25d1cba31282049c48c4ba3823e048c4954b978c3e151a5bbc251030115463018550922f13e448b451d89f213d45c4400189f613e427a8b770a3a152c00081ed1713051c0e440018a3a0aac4da8977000206745cb454b8a3a25dc000898b03162e5a293c5270a9602e248bc2a904a20ad2481c11f017114760008b7703ca13e4154800384f60ad2000cb7712be240c0e584f90552090c00080ff02062e4c4a2400180f62e24025812d0ab2156c28e85210a8e14d402d80010006007400b80b9122e239c065892c974314d45cfc5210ab604b25cec4fb09f213d40f781f3173305040e445a78c3e169a5c1c6210a752dde4af8b83171626645c88b7704ba262c0fd803d12be2e240278b99173704b45c2c077170a15625cccb7712be13f403d807f1206239c012817500d2032c0884b779722090c4af8b89125a00ec5bb80b90a8e14742ac8b83025a01ec03f8903172f239c5cac02500912e0e07f8b93170625125c9c4f909ee03e25c8c4f905512e3e01784fd02d601a400780d716e604422a1c6210a852e36312860a971713e427a81c496ef02140458b7682eb13e427b8b8682db05b40058174971313e427b8117023225144968b87812a03f25c2c61f0a712e0e07f81010206245c4818b81805a01a25bfc13f03012df609f818296eb2dec5ba402b805601225bdc5110e3b145c38e402b89f612cc25180290056106a5bcc02b00912dde5b9894496eb1c7c289871a96e713e427b80fc96c32d842c94b71898a0e44278414b8292052c25f4b6f818a0992084c0ed02112db630b857d8c4615f25b5c4c716d5135626a82e306cd2dae10b823c96d3137c260827d09e105160a2801496cf02ac5b245878c4a161a5b2c4c104320a1411e4b63898a0cc41c983c7015a0d5a5b0c6250af52d7e194834a8c1b183424f4b5d8aa6171e30c85c696b7170c2ecc6250bb12d661b385c30b9f18942e74b578aa615fe30c857e96ab0a1c1574b5386560eaa5a8c379169f0c9c1a44b4d8012004416c4b4b853605040e1429b89f20a6a5a4c5ad168f180c2a54b45843208ea0a2c143028a12fa5a1c4f90fa52d0623e850489e713042794b3f89ea13e43e64371814a057400a436b86e212bc1b54b3d91ba0e9c470416982d2058400a4b3b896a129c59cc3c90a0917ae31185ea966f0f042824b3586020eb2599c09d01ed0cde19a833700292cc61e6832b07511dc61bf83810ee1) (ReplayFast.packedGroup 6 0xa8e09180eb09ee13e402287ac8247048c15185af122e14922d7c12305610a8e09180eb0546267448b897b134e13dc25984ab09ea109421a887b031616bc232899e8547048c4ce8123133604840268039134e081403b853b0c4216d407587bf0a3a263415188748a4b068c0c7852512fd1efe25584b3086a13dc4cd897b134e268429fc50d084a21fa151c99b05fe269a0fbc1f703f625ea091c1230546048448442a38246147427c82a30a7e0aa4121825d009a00e44c989cf03fe01dc29e86130a921f2a29fc2a302461474075848b9326273c4db89cb05ff13dc27c828b0a1a1efa151c2ff024613e4154825d0486147407580010a7e0a8c25584b506e6122a29fc2ff024613e4154825d0a3a03ac0268039124207fc49480770ac2256c29d448b809a13dc27a808b06c6214c42c848b17810bfe091851d009a00e417f890700ee14ec31085b50246147443a42ff82461474075804d0072241c03b853b0c4216d417f89910b3a15844dc42ff809a00e403b80eb09ee13e44b7853f0c06178c091851d01d60bfc28683d507ba252a43ac0eb009a27644cb856113a11f2e36689268ac30aec4b042a38546265a1ebc88110ea0f44429412382460f5c15585611356064c4c1456187ae0004155856112fe261415d87cb03fe242a2b0c3d70ac2000243ec2ab032625423e5c3d712920004075804d007201dc5cd853b0206188447885b5115625844bc456187ae0aac0268039040601dc29c81930316187c4a889690ab21f2c0964123824626921ebc3d7130203ac27b84b3095613d44db84350b3a109443d887f090621f21ebc93912620484026803900ee14fc30185e301d613dc25984ab086a15844c3898b0a1a0f5c43f82e30fdd1586090804d007201dc29e86130ac203ac27b84f509f225cc21287bb10fe0a2c14f850d132e2ecc0be497381d613dc27c89d905fe25be145850b0f7d25b62d4895b8c4216d21ebc50d07ad24c607584f709f2272c4c189cf0a1a1efc1458993038e062c4b648f991f222ac4c8490981d213e408b8ba312a623fe12e82a88f8f255c25189288acf252c45588ee85ff266428e898b03162422151c9d903fe013401c84f900ee14f4309854905fe261c154824304ba1b3449540eb854603ac03f895a8373261c4ec84b3095613d427c89cb086a10943e340eb854627644e8804d01d200e427c80eb137606e44cb81ff0ace261c154824304ba2e8c5d389728acf0a8c17fc2ff0556064c4d841b989ea13e428e8931130d03ae15189d901d61474284899681d70a8c4ec804d024200e410280770a7618842b3898701d6265c232828b027a06e2075c2a3130e276402681210072081403b80eb05ff063c4d040eb8a76188428f85390c3e14cc151804d007213d427c88ab038a072447f81cb0272005c02f805b05fe03ac003459d8002270202fc01700bd0a8e1d389d312de26540ff8123009a00e4151807700fe255a151c3a712de2654091803909f214f43098549054625dc4dc42a38a7e180c2ce82a313a51f264e984b3095613e43e4496f874e25ba3e4c435171a1f22151c1ff02460a8a4b7c4f509f225ba4bbc2a9048626a44bb89849353064c0c789ad0556267a4b7c51d039226140a0818b12dd269608b895a92ef097436689728a9f2e7c2a74509851613d427c850892e724ac1d38928920f241c4c881ff138125962c989638a4e25124b0c465060d241e0fe89068a13119428487cc928f14e403b49399272080c10289809273262c10089c0926307240a0818b12e5248e0e3818b1261247e27b8991132a14341d3887e8547143414582a2923b0a74158490b92f2071c0ce8960921326640e38976920f08144cc42a58a1a0a92482c6030b3923de00380771706147a2b5c5e50ad516be27a84f912ca2e644c641c78282071a0f7c14103dd16862d085ae915713d427c81df0389228e29d807690d72e4c5d147cb81fe040c03488f6838f13d427c81dd038d1e9609f8b768edb1444453474b806604fc0b547418a5e14da366c08b017106d614581b48d932dcc04781148b270a3c09a858b808209ec129c17504a6037a251c03900fe046409680b9174a157209ac135094624142c9858b1189164e1478135126e068c13d89388b17035c15a41358946241409a8547804e012209ac28f048613dc25584f5096a231401c858b055624e4497819300fe24cc12e8919174624f44a0837306c602f442985470c3e156443583cf0269162e14784b70956162c13d82628b17128c2c9890489470a3c13d82b509fa027c2c5893904e2128c088822b126213dc27a87410742250403480ef0db61b241e786cc8e8313f408884f50db203bc034c1e500d1128e04f84fd094612ac27a84b506ae13c442380a102221b622c5c09f096e128c11e84f50b161d8c28887648b1713dc27a874b0eca128c25584f107321d041e98940851f0a3c2c5876d053e0a7415784f5050e1bc23d1c009004a045407d476d851e0a7415784f50f4504ce5c281328b270334157458b89ea13e459f828f053a1e94157428f89ea13e41478b3f0eda164c2c58b91135213d427c8b3f0f4b0a1c3e54593894612dc140823d0b262e4449d459389f213dc2c9428f97220abc27a828f0f471e9428882870f450a3e1478b91055d0a3e27c82a905020a3c49d88a313361d4e27b84f901fa)) (q (ReplayFast.packedGroup 6 0x7ae0f585048ad3161c2bd45618ad22e942c54371815e0dc20dac04f0369148602885608173046405c405f8096017a075c0eb0a4117b60758b3c808f00e402341b7809e06da078c04d01e10b9e01f82e680b7012c02d430580a20c12172c03f05c90ba601f82e882fb00f40be40bf807602fa05dc03b017502f601d80bc86070144181405d80960172183c051060d179e30c860c8ba318642e845e58c3217b22b7c6230add001e30980068a8b184c2a245a38c3e251a2cdc5a30b3516162d185848aef168c2bb45658b4615922abc5a30aad177e2f385de8b97179c2e545bf8bce16fa2d9c5e70b6515562f385548bc718242fd45d78c1217d22dec6090b7916de30485ee8a47189429145b58c4a17da2d7c5e50c09169630185e28b3f180c2eb45918c0616422afc6030abd167631085a4893f184424f45938c1e127a291c60b093d001e291800685170a2c09081fd0541162e045803b120515e626e8b708833130c20c423f898e08fa14cc4f905310d5e262835688df13d423743b389ee0eca1dac4f707690ec627b83b0882f130c20b441d8986107220dc4c308350d6e262835a86ab13141aa4359898a0d62236c4f508d911c627a847088d713d4235423d898e08f2120c4c7048108ee263823a89df130427744f1898213c214bc4f9052d15ce2638b448acf03ac473455981d623822a5c0eb11bd152607588dc8a7f03ac46d453d81d6235a29dc0eb11a114e607588ce8a4f03ac466451f81d6232a28ec0eb1191142607588c6894703ac461448b81d62302211c0eb117d0bfe07588c4854703ac472428f88ea14120e3c58102f318242b9412988f21412077c5e50b3d000601584b7095600040ba82a2800300ac5c8800101de07dc10540ef800212ac25b825104ca2e5409484fd022613d406580ef0db6144436c80d316d104a60158251000205e44bc898f03122f32000c25101d623444658001038e06244644001825200ac00080eb119613dc25984ab09ea148446d84350acd0946155802a82f311942a5412981d605e205cc087017100ae1578129005609ec0918180841713d427c81c882f3233423288e6825300ac0ba84b70956099c0948049004e13f427b84f90f4504e63bd85110ef904a6074828f01d613d427c88dd11ce11945d788cc8247003c5b9402b825200ac28e8122825304a4158412d827e05ba094c02b01d604b409488d2825b00ac075812d02522372096c02b0252147407588e70a122332094c51d09f60abc0948b9503e20832094c27b16fd01de1cb83e080570ac40158945126624ec25b84b3095610d449e842500ee099c48c82490f3e14344a04077805605e449d402b805606b409688f9038e25ac00f8981007a26e4026893909f213d40e48139136e0aec09489250116047c003851f0c4214ec03b807b12a504a607588d3005613e427a8129039104b627c802b09ea072409681f7801601220dcc517110905e627c802b09ea0724094812d895612cc21a80eb09ee232c47388db0a4214fc4704129801e12dc25584b501a2098406480d306d100ae015812392c604d2015c123025212cc2558435005604b44dc89d113a60a2c28687c8825b04b44dd89d9051611940dc412d895612cc21a83a7091604b42d784650b3904b627b84f905160bfc3dd898b08462772015c02b08b504a607584f709ea13e446988dd11ce0a2c23285210f79048e49a8999096612ac4c985b7132e10d448f40eb81d6048c27c858b055103ae09180eb09f20aa412e8ba3025103ae27b84f509f2128c07e800f0392128c0ba8123000204a4075820b0b2504a6091812909f20aa4128851d02f201041294129824612dc255812d03ee05d409482a397220aac13241f780fe03ac497412d824613dc25b84ab09ea13e409682a90486149c0ba8b9301fa099407f800f010a0aac0e481f70545149e075893304062512096c4a309ee13e407e8085001e2e4c07f8175024600e427a82a90392090c151804f00ee14e429e861f0c2615642a4812d0172246a251c4a301d624dc0c789328947048c07584b7095613e415482ab04ca02dc0ba88f3032624ca091c123056104a603f80811299048e0758593024616740948465137104a60948123824614740bc817509ee13e407e800f010a2e4c07f8181048603ac2c982a3094611943e344a3925a128c4af42a39242128c4a5417981d62592091c0eb0b2613dc27a84f90246273c49e80fd001e07244c984651391048e07581231272164c27b84b7095613d427c852702ea03f4133800f010a0724151807f0af205e44af4579895612cc21a89970b6e16d2293c0eb0b26251449989230a4d0a8e075859300720a8c02780770a7a184c2a4857908ca261436689288af300e449686cd13150a8e01c82a312f22484028824900ee15e45e146cd849202e22dbc999084a25e22dac99912f2248428682490f3d14962d3852a825303ac27b84f509f224ec0948990854703ac27b84f509f224fc4ca8129975a03f2091c125025224ac0ba894081d7048c03f8081129a0a8c091807900fe01cc075804d007213e4154895711de090c455894b12aa00042b085b70c26152443e894904ba1b3448d42a382460a8c03f89528547149414582a28b5f26042ce84f7096612ac27a8435136e159e212887a8a4b048c040807f129a048c03c807f0acd) (ReplayFast.packedGroup 6 0xeb4429832506b219da1eec3dd025d15de07983b2861f0c3c2b64575809a013c43d42e18096013c0bc82e086231454350430f80a2012c23d869110b217f42df8311058a19720ecc64703b20c3c289869c83b311cc23b86470aea17042bb851303b115d632388750ad90766025804f0c7a1a4c0ad81d8891f056c2ba81d8861f15b41878051009e123c42c88cd0c7a11ec349448f8ada0c3c2fc85e50a2618f423d869308cf0f94330430f80a2012c027848f08ce0c3c2fe448f8096013c2bf848f03ad15fe028804b0aeb15d4187c5bf061d15b6028804f0ada11cc23d84790cd619b431a857f119a19c22bfc04b009e17fc2bb85b48adb15fc025804f0cd211f423a86370d221a3c2b685b58412075a2b6c051009e15b42da88cd0d2515fe025804f0afe18e433684750d3218ec42c815b115617fa31cc47d0cd915fe2bf863908ee11f4337866a8aff15fc025804f02b607642b685b510b2195c23a865a8c7318d423a86390cdf21641f285f90bca1982332c21f04c119860ac89548aff15fc330847708ea18d2330c57f0892199423e86610cd5199631c866190b20f942fc85e502b2100a2bfc449009a0144025804f02b607642b8856d0afe17942ec85b50806102442c849909360b1c1d682330a2e146c04f866108ea1a6c33a867f11be1a1a330c6650cc2199c46f866e8c8f191c289864894bf003c004817094bb0fb4239841894ab12f41324a518c26039a0bec13d02f9283601980b493ef2c5c590846515f127661648926927b276449e8aa4900b0efc1ab48038ffe2014240880a8fff121424187fe88871144221880293d70a6c0ee8b4a876b114c22887fa86670ccc1da43f787ee0052357c29b05511aa60a381c28d4f1abc35381590d511abe0aa81570d5d07b60de81ec93d30f2408a49e386520d22308c01d0c21187e03d861e93c32d241744343868612fa4ecc107020229524e9c3df0a09274658f8b1508ca2bda4e1c12706c602ea17bc2f71385273e083807b00b9184608386108147007403d80a2939712e41ac49c987d6105a17cc9c916460be459249c985ea0bdc59449c185de0bcc1788b26937f08d44ddc96308110006000854893730fac20c49a7934e2822219c46108be0fac20d442f886612b421740a3820e028a4dbc9b71546041452d49b7820e0404528430385760c0a2a2c54513d6277c08189e88a8b15144f1810513e51516083810113c1028e02e8545014526c619384d4935b0eec4a249ab89be09f427749a988f614123d6c2b90f59269e0c38a0c934b0ef428249a1929623b234bc47b02ca1a5c11d443187d610c24cfc3bd0229267615c82eb05c9266e08d8b9a9333052c0c0417d83f605f24cbc1130f76265604780fc87fb15ec2c285230c3a0ff4274499389f2141219ac4e5097d0b6e19a82da93230b1c4c7c3e50801125624a849712a109de13b8b6a931b056411885810b0616dc2e5840309320d2a4c5c03100e1261e5848a1705de2c4a4c2ca0515be0bbc570498387ca100c470c8e10be526061cf84f092f7055c204497989b613ba4bbc395127d25ce1d084f092df164c4b5c5cb069125a65468a85020628e24a0c9410b05259620189638b6e16024b0c211045d0e3e1df838f11ad2476103891c92bf055c4abc3e508052556225840292a70c041d4495186962536117894b8b0a17324a4c5b70801251e14082ae928b131c28249418b960d2a3a0c017008e1d0402f493f89ba13c249ec10514bd24ee26e839909e124e60a38182926f00c4036414d829a053c25f430785760ba44b68306926b0aec21282e892670a5407a493183ba05040e0492f8a22145c458492d8a2e24ae288880e92530ce4463492787ca101a2fdc0230bf5249601b80149247106c23c847b00e1248604a80c8923f137c13c84f092370a9c10f829692330f240338114850b0a1411e490b87c6100a484c32706ee0d2a483c3a112070f0c1f048f9815608f2479c0b3050208f2478c3bf0a0923be04780f491cf0ccc1aa48df8736237a472c28709e10b860aa81d885af0b5c00682e091c3161411646978976106a34ac6970a261a5246fc3b906660d5a46ec5c50bd6100424c8348875f0f4c1d748db850209021b9c0c509ca0dca131c4e504c50af625c8419082e00dc15e82d891af0cc41ab48d385a2106a468cb6111d9233e27280c504c52336241846691970fb423548c987760ec21b6c4e5018a0e4c1b648c781e60ed2462c3f10029230e1f883ef002923060568356917f028408548ab8aee0762440c0db022121f60de829690f7084c148487580a2012c187485980a2013c234c3e508d1214e19483ac8f970a5415447c9801205aa3e3c03100d502fe01d836317622d2405f4533972e14ca3dfc4c7098605c23dec3f308d51eee1e181148f5b006c17782e70a4a011a3d1c7a313ee01e452e47a380fe01ec4f2479f86720ec23bdc09501e91b6e23e831e8db30ce41db83b08d9b05b40b7821b0479182e239860a813b03d407c809d076117d60f485f48c4b176c1d4462382f20752310c2170475187e5d0805a8c330ae41724613811a0322308c12f00ba14d42ad460f857e0b72306c25f04b612fa305c3ed08dd15162a285368c13084c146460580260b6a301c4c10a0917ee1a380a28bef0f1428245f5863601b22f7c31900d90afe15f82bd097d))) (q (q (ReplayFast.packedGroup 6 0x189429185c30696027c18d89e88b270984258871088d3144c39a430d92de1774323830d12de17742c984690dfa1f541638157103d164e186896f0b26177418788750bcd11fe23f8504861b164c4b785dd061e211c409883306021f7c162830d0b761794227898e931b1c6c0ad876692df0c84130496b9022144c40648e190ea221a40fcba913c5188e19487928bcf221c23488288bbb09841e184f908fe180a2c9c81f0c8e216447086250b26144c436459387ca09841e184d107a6232c289871b11f218e40ad85930f4e246c4e482a7035a03a415883ab040e188c2ee45938bce08442ed85930756172c0748b710695238624788758a26220a42cc871109a22ec1938793102120be26884d30f0d207e48382608f270b1c224896a8e230e844724627858e1f52312c329065620ba2f4c2c50fed15c6470840287ef138425f83f587ea0fda287c27b055d0ff626683fc87ff004c0b7426184c221d4130885887fb0844136852312de0ff430a822d07fe13a2130c261165618d41308b2b093f145428d88a684c310e413043a98f2e144c3c9426183b209821bbc94b06990986130837707522d9c5d387e90c2222745c783e50652127c289881d10c21e4c1808624893f0f9443287150f2e207c26c815b042217a44ec43a986ee09841e48611113a0f942478b8f06522d9c3ec8287055e0ad414e8207093e144c38888610f26056c26c83d30bce15c42ed862703aa0ea4232850e893f219438a8797131a13640ad82110ae2127c0ed858500a608cc04f811486ef10e41bb47ff82b62e8a1bbc1d904c22d9c28d85150fb21ffc437884b0f5208441f284d906ee0c9c4b782c7101d2eb61618b510b7a0c4a312c3d30c492ea634d8926974f130459583bd08fe264a312c5e70c4926363cb8865131a1d62031c06313d12dde163896e8cff19fc5bb889a88730f1c21c498d8656179e10884d90bcd178e225898c887310e425785e2974705643744855879e0f4442a45e3815a0e7c1ab446986020b244f186770b9203a42f1846905352e861c18990973f0b244f18b9b8d3610225ccc21911f12e4604f837506952e3e43c851310ed2546108832912a12e3620b803702d52e16193896e91f30a0447c45438a8616a259fc5d9167d2c561088b1497070ddc1c181d90fcd2c560aa8b1496ef12044494b71813e04425b0c2c316a116f62de85c8969309ec5a2c2a7055d2cfe1948b34967b002c00982d890c7207c16187f690570b3420d47f5879211e403182d3063d1f6e10481d48b7f0844266824a86ff1f6c2df837f16791f6e3ed88630fe91f6e415883b07021f6a431c37b070e1f923fac7f506f2218a59ec82f06fa1f7a39ec73d0e9e0f343a3473d87a20f3c39e4227844a089c00a4b2b96460c8a594c45712f12c9e153827b0cc92c960aa822c9647130c23c86b291c3125c470490b92c6242a3c4c797079a1e2214bc4bb052d2c7e27084be962f259411a496b92d6263a4c8c2c7132225ae4b585f090af0c9c42b4b1584d608b2584c383058e0d22359c4f916711ac635886b295f3204428a87f491bb0b2446e442b894212942154469835a11a24a6c94d069d270605089c1124d098610f891b054e137c13e86a904c12bde00581808e6f1ce4288873692830c9c4a048c5883a106416988c4954b08441164aa392c608d2546c02f00e12a1616287e08d6314443584a71864e0d2a389c71f0a2a1c4a534c2c70fad294e260899294a314642cb49cf8a2a1b2a4e4c21f054e0a624e0c5f10be616142e58233093a0d32335c57d0cd5265e256841692ab0564485493785922d3a494c4e10855237e26d8434919b233428d85171075233641c85191091232e45585130a222122455c84b0a2e213244ec89d0a26145441c489d9096146c41e489790b221d643a85130a22226243ac8591136145c44e48598a2a146c28c88ba8c2318443ffc5150a3622da3ecc7d90fd31d5428987588fb3145428d87688de300340b8460996c2182234ec34d0d37172c2f84699829e050420c4385870a0e1c3f94369897212b41b44693812a03da348c6170afa1714117849d06951a2622b83eb0d111a3e22b89c88d0f0f4c343468989b610aa343c2e316551a062418489100119fe241848911210dfe1bf83890fb10cf619e84be8cef0ca44298b5b069119d61e9885c8ce32944072466f858e2d42336c7ff100d19ae13689608cbb0b4c32dc1670835195636e80a11091191e37885130a2222d231ec5110a2e1da231dc5130ecd18e62fc86378a26145c3b540e18092038231ac88d0a26222a308c8970a2622522ffc6dd0bfb144436f45f98ed214443b345c1811e02d22dfc383070a0ddc3f445b58a36212a2cbc5110eb115fe28a851b0dbd15de1e189968adb01ec308412780fe04ba05fc127017d07b623b81ec85f3270417c43af86560eba0dac1fd0369142e01f8bb0891f0ef42bb401d803a273a21cc28713010d6621c890a861f0ef449440b9807602e202fc07900bd0b8623988ca83b30a1c49d406f80de076423986910c8e15b40258051009e11dc247863a80df0764323804d00a2012c027869900de29fc5348a53061e18ec17085970aea195414a8a710a161a82037c64703b201ba188c3110d1101be34c830f0ada0c24281804d00a224dc037806d005a18ec17085970bba15d432a85770d02) (ReplayFast.packedGroup 6 0x5f414c8245036a28e40e580d113be062c51882810f910a6602681c11791080e14c81c882fb048401e804d02fa2f145da41c3818224920e0ca490406070c007820503fe28ec51a818103061ef423b82a70381249600781808407070c0078181038629240ff8a35171208141538a3a838728cc0c3c203149102f652480bd146628fc5178a45023a27ec5158363030d02f60148a311406249413d8a3f145602f451c41b783fe06da0a0c14103ba070a504c083145d278613d8a3893370774106496984860602492c25504ba0aba05eca2f023206245198b791406012451e824300160ae40c1841f148a0d8c4f080bc920b0d741b18a0885430aac51c418796f228f40148a31147e06240c38969147228dc2d682ab168e2f3c51d428b8236013c0fe8bb91336241407f828b054228b414480f4860f064c5194149857e24920a3c147027e07c42818149053628d40bf841f001e045407b83a5148a29043cf80c9149228ac2328363060d28260648a2a94072bdc024418f830e063c518802913bd27f603f8a2e93f700a451880d1031228e24b4c42505720ba2468c8d10e191c560f285ee820b04144b447138e26144428c871484c7207c13149f9810e2eaa3a0c0790e81269e01680b485cb00d405a41a592722df40f84005800a0b920c6c18d15862ba40c58a14831b06940cb818d13f9069655a81a11409066e0cd8ab9034e27e20cdc19d033e282204dc09b01e906464d3819b034a06444d3819b034a27ea0cdc9a7033606840c68a02832306444fc4a4380162a4a49ec93d148526de23e8b388627016418941a5832e06940d08ab2838f231c0e381d4914326dc4504bd5820604ba462c4791189272e23c841685a30f1416889cb11a5196e23d82d50cb52ede0de806b03e12a262b989bb00662a2239ac5110e692d660ef8bb68ea314443b446e38ea2055c371470f82b205543874adb8a2a1eaa55fc49b04592a8628988388d4f041c3534a9f898613042304a9380260b72292c52517192136289884c8adb04742b6483b86321f1a368c6d1014220ea545c5131151099e27182668523084c0d78290951306f40df816e9333056413582111305096621a899904b212fa4f8c1bb05351816005860493df11ec20c424b878a0b441aa421582f6085412549a793de269c50049ef93de063c0c58abe93df2ae40cc8ada807700e401d803f13e107d608f811713dd020601c808103ea2ee21dcc4c509ee0ee42824a59876e0f0c07b4a4f804a01b21b6c33106d911165a7832716b10a3614f8215051904165278445020a2a7a52bc4790839293e0838444949b2934082810114b129365278107154122864508a3e9487290c54581031525228654881031511111652b81011499110e22284428eb705540ab875a888b111422684511141110e2218bd3901a113c452444388a6110a11cc2390569006600c804696db28041788aca8177144428b86de8117022c05d44cb8702132c22a827109d22db45924173882605ca5e8c4e708c12f3e12480bc97272e4c17f4bcd86c20e2a5e3c017008d2f0e1df8aba9497013c0268a4a9783144c3704bbf87d6115c20c4bb3828e06025d8c16d025a09d610b8275006608f25d7c0a112c115c606280e48927124c2b84173806e05ca5d4c4f508ea180a159c27b05652e9e13a8620935b13dc4d64b8d85760b920e2c089022e03c20a7c1c50382053c235412787b6047409340b9803a14cc05c433387720cca2d8c5c50b612e2e5b788ec96e325845b7c94b121123061e388c096cf084c2914b5787720ec232ec47d0cb9234e23c88d293c711ec4f148e78772239a4b9c4df04fe25ca4c7c119131d2cae00d804695eb0284476410982122d5c4764805873a201255dc39d07c1299e0e481f09433246c15381dd056120ce17c8a191066288a063c0c704c92876060826493d3107420c83ef05b1278e1f8815f08311a6634c81c883ab06bc0ea407d8a7201f421149d98b0a1874274433d89c20cf20e9caf51576074c533433586720cd2364c6c90a0901f65c5807d039e149a0a1c4bb02862e324ddc21904791f2600787c88d931b24089498f810e02ea0dbc465036d21d6017806c90af21d438f483385da2872312c62510ae20ca4b7c4e3103e12fa463c1550dc902661328099097d21d645c81af0fa5216620c84bb0475211e10d821d0029207e110881e8bdf00c42f7482f86721c4240fc22300291f9e2728b6e8fab02ac1204767907221841bc87f28123024404984be8ec711dc27a85048e230ef41d847018a221f4237ec1bd07da1bde23b846e8deb11dc27a862387861412186c2610786188c18646278786188e1ba83e08bcf179c1c3837b0ded179e38083810de917963f385130fd517764dd822c87fb145c3d4430d861a0ff4481826089931324265886e8b77132426687a887fb0e74130430d87fa0c342c9c4e70c8d123e30b84e887fb0c3428b851107fa11fe5a487a887fb0c3427388cb0a2e144413083c308fe12f410c876907fa231c194888488ff0c3427388cb0a2e144447c848f0ed2221419483fd87ca0ff2187c2c90c4d0c361868593095209841e184f908fe08642dd88cb0c8e0c3c2ee88e1065225ac1638793103e056c38d45dd8ec61d9c3a686230e6516ee10f84a9041e12f413083c309f2141446588c70c8e0f9442c882f10ea)) (q (ReplayFast.packedGroup 6 0x114422a892a8c3f140c1f043898712187a402c3370b7220124cec4bb1339050e25d8142933b12b44ce4143828610624cec5af04c904fe1c9813e9303038c4b6c54701c9062e10f82a71392246c349818a92d7000403e4969898a0cdc4b74963844628723b6c5170ed91fb619380a10fda0d2a1fbc37104750cee19d83f692970ca41bb88ec8fcb17741e783d30fc9252603383c9022524ee28a87f2924b0f044924937925a25aa1e3c3c7157524d63878af8924b11f44a248dd8a420a6418645a383fe168a387c5170e1d123e46e848e921711f4301490587922ea23fdc9730fe51f8e48f8b9104891f7e076805902150a5e1d387e2837b06f414b80be80e301c44c5802f02410c3e3ef830f0ff50b2e1dd828e85730ae4165485982ca11ec42c413188f204c209bc47502630f044a24073826e01cc09848f3864e1e4a285c2c707c6142a44cc05903b51d263bd8b2712411c3e28c87f28ad30a0405988db06ae2dac4798393012e00a406f4357816623cc25e8357078a2014191435b878e0d6a126c56904991b8e38786e28e7f08ac39ec73d0e7e1d22235c46b14cd112e06280e2876b112c22683b508aa1fe2225cbd308960ed230fc899070a20e20e6c1cd14c108e611c827680430084081861e91d722a4474c51311491ec628b87b091af144428b8826919f13dc25f834186820cfc00a48c990de144443648c1941a0b9420d427f84fe137c4c0431d863a1f1a45cc88b10ce0f4445341f583ea27cc08c89ec916b19fc44a42938526026a39fc75907a61cfa456c3cf079a1faa2fbc4c50bed055e0ab8ba2902320441bc887090e71b8428986dc891b21b41dec51310e1043e246810e81fb043c08a83bd01f912364cf8b8688e31234238485180fe01e452d47b7860625b45c645b186f22d442d882fa8e5f0cc41c98354801b004400680b48d7b1cbc35e80a10f6d1ffe5a682e48e5b26845af414b8976052a35dc7b50d760284396452981d214a23f6c94b0465025e04b80c88b73029c0588014823f045c08f4081853216e2027c04f01010c361fd830c83fb0f040fe47bd88fa26b20efc1df041901f65ce807c8ecb01e45e341c586be2672080c10103891d860258a4a8133088c04c460184521ffa19ac4f7066916fe13685be8bbb1f8c3f783d10fd915e61988b6316ae03da0a2c0330289047e03d8bd48117047c04544af895e2952150c391054215e22dcc26108fa1aca10ac4d7042916be0c18b7d07e210622d2c17903b5142e285866e8ad70e74460455189b623922a0c7610a261d92290c47d132514360bd8aea8a1725242e444a188ae26aa246c48d115e122445a448d890612144564471916622ec24088b888430f141aa4403809e2f2a200c7c9141906fe1f58b1e82a306fc0a843ed95460d621eac159154619821b7c159087e242c11a414b8296099219cc283060f08ec25884f0854b05645cf42a18662235c066836e853311d4359428b854e087c467412188e6048213cc339119109d60ad85eb0afa2afc201420384fe24ea0c6c18d0405095e0ec889684ab139c44b424f823204ba125c2130bb9073e02981cf03a50926140823a811f023c07b4247805a01aa122c27916d5066e0ac844d162d06360c681950335080e0c6819b0326062450041fd894212ac5a0418f82b2063c11a41c388ee06f40f841c1908e08fa0dac2c90801068613a8ba6831f258c202418b8d52099a0c3c3cd10dd05f642883d110e5052643b88551109051e26189a8827f0cc4125412b8726235a092c47b083503d60d7828c81e30dec49b40bf88ee06f423740bd88ea1ef2042c085017e021450480bd13be00e45208051147e06640d18a31147229245be87a516fe09540fc841f147628ac0928bb50b56142c5224085810a28da077c25d01bd021651f80f5029204ac51980bd13be28bc03f8039010a061c5248a45148204740288bb50a8216ac07789350a16241451580f113c104ae1068503027e052452381a5025605f40a38a2e82fb2ecc5bf81f0828f02f44ef807f0a0602140bf87ad147a0c541918a59077e272416b841314cd03d651f820d017a277c01c80850396063c0f081e7146a28c4027813b031606745198a39055628bc08a8a3b00fe046c0be81fd0a8206140c0856b028e06d407a418f91d623a42824149829228cc1228a488293107c09f8a4716fa24e410681f108f6116a09fc13f147e1084524413f817a277c04288eb11d2065c0d081a7146628c451c8b7f027e095c12789fd029228f43d68a3e8297052c0c140f581ea28b20bec07f048600e4042828a82570fcc10687bd03c211c2090c3ed083503c6183824304ba0a9451d40bf831e28ca042c0bf1466003c0788085083e060a078c0bf024228ca05fc0f1145604ac12480bf147504ae51f8a49084a021205fc18f146e03c451582470541021651f80f11456021452280bf14810486007896881e303c451d81c31466063c51b812113f6277a090c193054103c604a8a2d02420a740e18a33012e0704042800f149205f451f8a451482109428683a701e218042dc848d0a42118c1018a3481e3291452083a70aa2169407883d5025628ba0beca49012a28b402681c10242070c519803d0a8216bc522817d048b109451f417d8a1a07042468463012a28b4090829d038628cc01e80970382003c1018a35027a) (q (ReplayFast.packedGroup 6 0xab62b98621101508f615680f7041f0c7423040f780d609a410780f709de12c411d823d135613cc183825993520ad419182a9041a27ac3de808e841f00a41074245841a0ad207bc06b04d203dc1208339135209a43108573055106ae3f285dd115a1fda0b4c7e10ffa1f5c5cf87ee81ef01ac134838309b613c407b89a9047a091412c40f7855a01ac1c18457086e05a4134809702a608dc0348207133608340ae830704d2025c05780a5013e136c2788375083e131c114801507ea233c15b80f711be1abc0bb824304e616342c885a70a620b9c29f860f097e0c941de856303561d944288b2b14e505a6156820d02c6079c0ae899b00d609a404b80a50706136c27880cf046e027c034845702a610dc1148169048628641328273052610a42c7858d0a6a2e5c1e582ff081b162c25143cb82ee072c103830709b613c41ba84c7128a12fc19284c7119e0f2c18483bd0ac6181c0d5805f081a052453f8a8308ca29aa206c51b087a12421dec5eb0b8a255c1a5883f0a3620d20b4c20d02c62dfc000826909b60fd40b44097847a025c06f4383855a0dc622d831d82ca0832156c06b04d20ad2098c803026101f603e82ac849300d401b8240841f0ce406c824083af144c414418790da220c1e988ba8293061c0a441c18a261eaa0b0c5130eed04c6340880e80d705841838249126e251c14082b5060e083c18e81d7109a0de443886c5090611044da80a5015e04c403588c3103229bc0e080590e15075e14082b5128e0c1c107831d040e26bc3088b1b02620fac241884d0dc221c4220809f0382075a18ec8cb06e20de41de420f928e0a0415a83070dba21b442488bb08820c9c1bc84d1013e029405789af0c220d2c2e485c30b6e05e45de820e84930584183893702c209241ba8307063a0dc41f58bc106ea0c1c4a38281056a081c220809f01b214ec098884d03820ef40ebc327069617240bc81d70ae6054c289882911321c7a0ebc34b0b9205e428988290e3e215c02c81d686e3232c1b8879315150dc619383bc863b0a04238845308be2c82124c375060e251c14082b5101a1b74436884908820c9c04f80a5015e03641a5853b0b92170c2db8179177a22ec2688383041f083c45283f505020ad445d820703821c6c1248ba7168a054c0ea87ce84931c6c14087a701ea1f3c10c857316962dfc52c842f082225120e0c2810d2e11ec0b281c1028e0c7459e857308d5083e1638371124e083c0a98248870721b44068471115e0b8c5894307850225cc1d0850b060d05860b0889686e30f945bb41618502058419c855100520dc433f8b1b142e1d9c20682f116250dc60b0851b05020ce42a884f306e2203c3ee868117062c6a1b8c28106e220dc209845a86e30e0c1be882c82c30a04263837502c22e9c13b81a1042e137c4d5815301b2033c21b82b50a760994103817716fa10a425084bf0c1e0c941b884bd081a261c21ec483087912f63f988391322222a1b8c51b0352158c2f585c512ae1f8c41f41978a261b4a0b0c28106e20a040b084db098e065c154443d90ca2234479883c8293218444d83d302910dc64d4823d0482096610e8894832f13e45b282190ae6029405783f5056a12fc4f580f7067e0dc4106418790aa061c0a44169898e10d412c8b7f097a08ea0b0c1690cfe065c0b08b54832f0a042778b210962092411e80d9142e2dfc0cb8aea82c30a041548b65043215cc05280af056a27ac0b080f6881b144c3fb41698502202c5b282190ae6029405789a9056a27ac3e580f702c2146c3f8840d02d20c8a206c9f713a222e421e85151161058626384eb08b6058420688ce908f0aa44d4480b850216c23f8c515101d0d5e1ab85408c2311c458d435786ae191c1ba81d916d20ce4285c02908930a04338435786ae191a220c9bb04820a4c034810486af11041cf835688830a0430884f307420ad44238449088221641064449901614543f844418502184427983a112f2076428584490882227a308c2810c22154419c8b1b08b6104c3368837960600a450882ef1619142e28d885f106e223c28588888c230e8430849a5858e2e6c33748958052032406f4847912a145445b482b8a361fc2336c66d101516c615482ae87130b0c1c2c2e30b610d6e1c283890fb90b6e27b8846815b02b416d40e196c60382168c2d111a6029c05888c2838307040b28697047602bc1ad423f89320d320e0c16508fa08fc0e084bb105507060b2823f038212ec32e442187260cc4210484788f6130c4d2456b89ee26921adc2cd108d05a612d816909b90b6e1e1811500c224642b5839d05b60d6a16ac4790866295a070c3c3015a0e74088835b12420b5407049ed845a125c27449a18866107246ec2ef142923161e488dc859713dc16544dd84b6231209bc4f5026d096e1f789a0812f096c04b42a189ba0a820cdc2710335073e10381ce92a711dc5db46ef969e1bba418c47908311fae0328035063d0e26273838886f7144441887eb06f61f82418c381070e20c23b7c1e500d919d6108876e87ef08641fb89ba82fb05f41e7867491df0ca44a94293852623bc11e49e18932101a395c5110e5516e628887a8825716e409549df872e240a4e5c4e7119926b610887ec8f2f144428c87969353036c15749a1859a272a4cfc02f00660452495c4e711950d061a083b088a3) (ReplayFast.packedGroup 6 0x14120e4c18b08f606941f581250f8e07c407082e10076114459e81c9168a09a41334091812223020c5c4e7112e069417084c301c20fac0c58265043d099e28884e704cd087e070803b05ce087a19ac4e7061f09c431c42e7818a0b9c1cb896c834b0a0c17080e109ce0c7423d830f08be07c40d289ef0d3212b4593431d841a0be2133c5170c72232c16586de837713e40dd8968843f139c28885170c722dec49b886f0fa2084c265418b89c6087c153891b1392062c35483350e92099a057c0d9015d0c3e22f89a1006227a2183c99d08310c165bc80de85f3000c07042e7872e112a16ec5110a321c3c1c088648527039c1d180c501bd099613d80e1807609b414984e704ca0b74070889685bb145c16e837504ca240c1ad42dd84ca0b7423d84c30536114426684e90c2a161c173862304a90b9e259802b024a0a745bc85bf0a762eec155853885bb0954132829b08a22dec3138284856f11cc27a84c30c45099616e82b70076099216ec26f056d0b2e05084950d2213a215fc3870e690ade28b85b9050624ac01d85170ea2145c2fe8451099a2ebc2c2861d09d20e1c49642ad81420ddc5d7429b807618f2149c51107f9096628b84e7119624dc31c838704b10a3e2d28580850b13344ec8b1485072f0c12a4273807609b6137826584e21caa12cc51104b21b7c3d48617014219aa12fc0a10d71096628884e90f5209b43b442578a2e0d6a124c5171096123c46b42418a2e1f42107c479041d0876161844481fb0b3416a402f91f202ac14088db043a0ad407e802f0edd08f628d877e846f06b4305421b86520c9c36042178a2e1ed2107c20f083505f60be830e836b0ca40da420f857e0d0a0b2c47502c906d6164869d036907d626384f913a502be527811480fb02bc03e417d82fa210416182c7104105f616282c7102505a627a828e82cb13d42fb412d926211b2057c17d10fe0f34434407d82fa224a01dc28102d201f401d89df015e01f40558919064501f6140803b03ea25dc10784b704760594140820f096e08ec096820d00f9083e10781f5050200ec1cb8570841f0a0415a828103ea083c05781dd03ce25141db82af042e26ec1544217846e07d414082af00760e5c07286930d5d083e14085730b6105960b281a388c2068a0fac2570075068e1da82a282c722842a282ef149a02140b18103150d05be19e833b0029058e54782ef1521025e00882dc807700ec14080970052090201dc0ab0075025e01d80ab012d00ee2b4803a82bb2ecc30541358a22209a098c1c10f4d04b603482b480d704c4336403b80d600ea07bcb1d144a064c578403b81ee04b418e815d026a00ec14089bb043213d42638a890536246c338808f07460edc282847704890576140813502ba00ec4dd831d15120c1c26382190536023c1658322826b0a0415a8135007624c423684750c3e0c8a09ac13502c600ec2638245074613d423b89d282c726ac14185b082bb0a0c15a413585020ad401d8931026a05742a88370826b24c401d813502bb182c230413592620a0401d84eb06e2115c0b183f30ded025e1408097055d029620980a480d70a040b4403b850200ec1738029007701ac01d8281123e19c2035c06b0c8d00ee01d80f785020ab201dc06b0076191a052c3ff05b900ee07b82810076092403584c70826116c23082d705ba004c008816f014a1ef407d8135042e08dc44a41358742136c30781350bda0f5c2ac403b80d6191c01d80f785020e844d584ef09620964142403b80d6164c035803b1012201c1d0882a80770a0407b803b08220a043478371056900ee01d846108b6136c0ae83a10502068c5b2821904b1068e140846108b6136c0b1c5b102bb0a0413b82171762033c132403b82ca116c230803b014b136c0b18281098e13e45b28219014a0fdc1fa84bf056a0cfc59989ea80770594230845b00762dfc26d8847050a12ec21a403b8742136c0b1815d039608a403583570502090c13b821704e6033c4d4858f0b1a099450c82b50526256c29a8b8900d209dc052806b00761d841918309002a0adc18287a3034607d450585a3143d068e02f8a7505de29e20d0cb4f0e1105a601482e680d701ac14082e7005201aa096c281056901ae140806b055903de10782b480d701ac0b280af85020912035c06b08a22f441518281098e03dc07280e7046e00cc09682b5128e112412f860f041a0a0415a845117a20a8c0a9892503ce25141db837b106602ba096c28101ee039c019806b17a21144273837f1632288c0b4812d034105a6035845117a2139c1bf8a2305022c640b481a315fd05a6035845117a2139c1bf81dd15f62cb42328b2e82830c2419140f780d60a0415a820d0502139c1d182b508a22f4417c40af88a214440b4406b80d609a407b8241015e012403580f7047a09a4310823b043606040c640f7847a01ac13480f710b2091207bc0f7076a08f4035802902822df42388af3032628a20d0c19315dd05060358269056a08f407b83b500d601a40a081a10892083417cc2a3098e0e0a0d0c269067105061da82a304d2131c11482430342085c27182730282183c2c8891b0a620be44a383bd01ca23fc21743bd8546085c26381a109c609dc0678265025a0e0e0f389d285f30dfc1d18a8114460be43b24339874619c2173c547048108f60358269047a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec201400f801e225a04cc4c30251003e0f681e10986003c25089ab16d210dc1ba82db0872026405a80c110ca224c3fb883d10c60e12060caa10a2620740a4889110c21fcc267821c816b14542da851b101e209c458838910dd026623e806707921b22031c221048223a2008c2cd05a60992007c01100c609640f081ed001e2cf412b400f801e09a40c180c5095e0dca031c00f04b209a40f681e100c605fc06280630132018c1f5865d094211ec4d080b5001a012414940b588f60fac062865d0986207c13187e702de13f448b81e5063d02661f5865d083e0d742618243043205bc02485491726128c2c5854d0a7e168415d82e880c70a2c0ec806508be278c12d80c6801f003c008c1e10942225a007c1e1001e004422f825b0645004619181e1001e0fbc0f6847b059a106c014826903da078423d800f07de0b3420d8259001a2da412580df00222d1407d83090396034c15a81e5025a018c0d5806b15061d04513406382c615fc10f86d2801f09640f681e108f609a4007845f016a00c416c8997013100c622f89e308f6059c4d08a5d0832060c01884ad00c6299a05ac45f074611ec05a80c1060e00a407240b593c600540b384dc801f0964007832281330b64136400f84d2137c5a281ed03c2019404c80b5001e083a032c47b0016059c169806504bd026626f826903da207c04c826d84ae099600a820f8306258a04cc24b135609a42098b790132122c2ac873f0a3902664d5840b0826137c2618099041d097e0908a66818f00540c180c684b309fc44b425788f60fc40af841a84430884454424b89ee0eec48540c789ca031a10ec2e3043909261df839d100a0cdc167835483af075c41242418a220882111c2710b2d0886138875c82530f24094420b8daa082c3ae421f8a2a144c3f98b8f112222d4343886084330b34169881e8417028442141e18386127c31a41c3807605940e181e10c761daa0f0c1e1038605941fd82691786232c0ac83b5126e0b9c4d2848c83db09a412241e1912e070e4b9803b040609fc4d58437038622740f685130fee1d640f0886483db21843aa87f303c305644d241c3935610dc44e851b0a2a1da44078159134a146c437409989be13040078183013106f63e985130f9d031e11180c683771f0428987c2836f0fcc21a417f844205fc3f3416580760cd2055c3c30aee1b2425381bc80c70a9c332402f82ca051401783fb02ca051405582810faa018c48c86cc828b114413681b702ca0f1c12a40a980260512031c0a900c506de273889702ca06dc27383fb0376246448180d908c2068c4db80db136506ee27381bb034a24b20ddc63d0376185c13a8b7a8377144427484cd03da1baa0dbc4e7112e06dc1ba890302c906de27381b7112d004e00986f0836f0fec0db863d0a22145c0e185bb037609220dbc16d00490596226803b02ca118c28881c30c790596273864703c205940db41ed82b6124a0f0c5170b7609620dbc3fb0076235c228826d0a2202fc31e81b702a614643cb8aa50b0216dc2f48408836f02fc0db816d0376070a0e4c2130ce9070e28b84e70f52266432341b7817e054c0e140ad844a02b20cdc2c9069905461388a50817f009405f8ba7066903c6138826f0e4902fe1398024805f2e6401740ad87f2054204dc21901350096228825501e204ec0cd80ad004a06dc28880bf053500960db80250a220a6c27385170c8e266423f419b853614440788025036e066c0e484e702b2090410989830c8d07261df84c51326139c28b864713321ea448d82a703c20aca0cdc1b7004a144414d819b02b2070e27381c31195066e35f8815104602841f2819a838708a416484090be61614552825704be08d2012c255036e144414d80f10376009405fc24111ae139c0ac824b0592232a012c0f1017e00920dec3c3076102fe37a84a5017d00965a4813b09ce254c0e1800b004a060423081ed037a06320ddc4c5037506f615581bc837713d423b88f081e3139c44b81bb174e082c2888bc308a203c430081c9102a087c2f985850dca2d243d9421f94d210220e4c0f10c0211440e489cb0a320b241258b490f85072610f80f10c02114413282750c2e07242f98585045a125c31384e884cb114438282c904962d24379421f81e2114410f88150d7e0b2c1c387d6843f1144300821f04ae16042db81c884af1b9411a8b490d7907260e4897a843f1c1435682c9014226fa078c4510e761ba439c8157059225ec2f885cb01e21d1c228873b0e7214643ac86d90e9e0afc5cf420b8a2204ec0dd8ba70e321d740aa845109ce09ec2308ac28377114412a8bc3037506de288813b036d06ee01d8511027606ec0ab821f0276139c16b820b03921184564421f8dd61bfc38284cd091e0e1c37d420b8efa1ce440a87d7070e0a120e4c2c9150906ee3ae879b0e32210c14283870ff906de28b88a6834b0e1c465418b895a258c461414b895a130c0a580c11185052e25c84b3029504ee12a8bc30276095c09d80e106f6053613d82e68277139c44b8bc309ce053417c80e104860c7423d89a116f22cf45a6889708f6072c26183c30c46264c28e820b0a4e00ac2a4800102762dcc47f82ff0ace128c2b081b6829b0be417080e1034a0fac0c581250f8e2de40e4847b03e20fac09284e30986196c16781bb14ce2e24000814d06a2) (ReplayFast.packedGroup 6 0x4cc1ec80810645023e575820503fe062c56e407f95c22de40458aa7011e2b8c5bc8a0500fe00e401a8ae7023a014409988a307b2256c0a08302811f02540028aeb03f208140ff8ad915ba2b5c14a893303be043a045ca0500fe001454b803515c62b9c08e83a70a9e040201ac005152e03fc083803480f301fc03d8a0500d72e54532405f8a4a011a02ec119000a2a5c083898f174a15740a58ae6805b263c54e401b838a150c2fd401986be0d8c1078ae4800b2b840528adf005a2b9402f83d905d601741a28019153a2f342ea800515cd006602f805d014a00b4473834515be2b94175801907b21a4c5578aa70196281400d807f008e14b4298859d0abe0ae408f83090125017600c805f12fe01740358a65170201e454e808d124a269a03cc02d15ca029456f82eb06c2179401680b706d501ae0168ae5014a2b7c175806b153a0d841b585e480d7017402f80a500a60f040168ae515be0bac0658a05063e01e423a87ad083e01aa02ec02d15ca00641238a6515c6022c54e80cb00b9022e5718019048e29940528adf061600b457282eb06c218643db85ad074a2d1c045808f154d02960168ae500322b8441d8a6515c608dc02eca050432087a01ac83b14c900b6570805f0032036450283df155e2b9c0168adf006a20ec1a98a65019e0e5c1d08a9d06c6179402e82f305ae2d343ff8b3d15d2103c1a0817f03ea02fc07d82150d8900b65578ae701b2281403f8ae105de006c02381f10a55006600c8adf014a2994557810d154e045c02f80ff07b200b4502801b00fe04bc2ae852f009f2614023402d81b22b9400c8adf014a29940868aa700be0f0c57082eb15c6032c57383b306d60d7c14b4019814a2994557810d154e045c01680ff00be00645bc8a0480332b841ec897d12fe01fc097855d0abe14bc0278ab5003206641788ad915ca17d44e9404f8bde1c540f18ad9009e2b5a052caaf02c228140528adf00be25f44bf812715ca0d4c4e9831705ae103c20a818c824f03fc57082f10eca14c4573855f024d0586052823715bd0296052807b155d029602f816115ca029454e80d9058203fc1ec8a05155e093c2ae852f130a1d92052c0a502c3189c02f40a5819e2b92049c24714c9017e04980d900be02941cc80cf153a2b844c285e506c62b9a052c09301b224d402f89848127017c56f8ae50a8e281417a893515ce139c5728aaf00be2b7c1ed816115c1017e1918317062a088202eca0506322994571821d05e62ba415d805d05d2107c22f405d940a01e400b8309006a16a429a805f00ba072c07f8103014a024c5534237806a0122035c06b15d508864be897f0a09087e178821d8a4a1d9210cc35f15cd08560818aa6841f034c54e41f1800a033c54e418b852a2b5a078c91512261412041c00d028a03c2034c37913610006259865d08f600044f7841706320124007c02b12d62dfc3d2800d0a75000627e800f0002104c0f186da800313e427a800f171212dc25984ab096a11ec0c58b79063200040f9400f89661974101847b001e07c418c8922801f13f420986db0406072c034802900562e4c29385390a12152408b80830ace245c232800f0a3d080e1e484c300ce11ec36441fd95ea15ec5de81fb846e21ea0f6c329174107861048b1502aa0a3a0e1c407036f172c11f4131801a04c20d5c8af0a2622ca099c07f0265062e261841b09f612fa0bfc41305ad05861af816082df09c4390416384d609bc3a2416185d607142d6859f0719052e03d83dc82931e9c0a28798827b05b40948974825b267c0b5412982521d6c0ac86e682531d6c38b40fd89ce03f409d412585c21502077c03b01de11a406040ef818209ac0068160818f182447640c1926e203c49d80c107420a1c2a8845b09e5031613e8b448183203c0638125101e1dcc07787af050e00ec3988b29100204a447284ad018a16242be8aa512c2231c0a9809f0df2030407341298252203a092c1250ee503be3b980ef024b00ec135873081df04943b9803b0e6203bc37c8287165220040aa817b030a2ad2094c3a1127504960ec8287101e14543f983a1005219c2077c287165204a45bf80ef0ee60a1c344812515d504a623d8773050e2efc40080ef030a1432092c17b100103be37e806a81cb08440bd824d1629031e28a87fa818b0a7c10a40c196f2049205dc49b0cc102d6418813a815700343ba826b0e65026e0b3815f002900fe01f80511769025e5078a13074e27d2010c4c30041024e2e0809b047500165cb85a706c600144e140638ff2144c3fe40318012025a010c479166d004605d8872801f00f405a400d807607b4031847b001e130c13482af056a2d241ec8243001a03fc0558623172a1424129807300020bfc2ae825d174a1032006c1ed00c611ec0078269055e2f0c00884e307d60c8400689b9082e00a421887ff01dd003613481ed001e018c157847b1692004419083eb09c60ad45e18973039600c4219816700520794006825d086900361f584c301be0034460809312de2e4c284853d084621ac010403189c611ec2098b3d16f21f1c3ff8a6701be09740db401188f6130c15a82af178625cc22f85af006203044f1818b009227bc0f28011057a1ffc06f896b0c1900460fe801080c7003c4b981c300c5003e44b8203001d030623d841d082e059c0a540b5827a)) (q (ReplayFast.packedGroup 6 0x1c9a01ac00d006a0ea20a2c63904d6003413881c1012504c656d801880fb003403e8399072e054400c813104d6003456d413180fa0e641cb8151001a051203ec07d061e061c03e8130828b051400c418780fa09ac31c40f7801a088c3ca407d812a003413483a112f2061c07b807d0e7a00143c483cf07a61e0a07bc18f032a062407b8ad2831f2bc40cf81a7156e00a4503418784d225e40068184812b061c135826f0076025400d83a10fd2063628a817e8317144c0bf4187801a061c3c7800d00361e341d0851b0f15061e006827100761c8a07bc269005203da0bfc17f110a146c028887882ff06e4443416f86ea006a0b1c1d3039e074455e41418052268206ccb6f046902ae1be80aa812b00343c7826b0e99024e04985f88103058c06c406f812a1f3c48183c317862e641cb88490bf2050443680c100de220c312809f0f76044404080e91326130c0c388a507562d6c33740959786058448183c3109201bc04f87bb022203a41cb886d01820c9c04080950e1a16542cc85c70bbe2d844128b3b0e2205bc4414095853a143c3d3829f11750206029831b175a2092037c84912060dd404082af04d205fc3e7806f11da1cb43d3857b11062ef404a8529117505fe424808113be21b448183750282220c5af85c702fe176c3d389c9030e03a45a9417f855e09a44a8414181e60252040c9df10da05043e78321104a03045b085cd0b0a024c040416f830e0eaa040c2a7010105060a08161807617e20a0c90302820e74424414180de240c1ba81411106024c396414185120a7404a80e911a209a42d8409587860eca040c9610f4d01be1e18077001a23b42c185cb10da2f0c42480c106422d8441240698a2617e2031c0670f75017e21f895480af05543ed404d89ea12ac25982a308a210b423885668097012c28885170d41012e025804d00a30e8400d404d82de1a7a025c057012a058401d804b0a2a1a0a025c01b073e01bc14381d906ea13040268051009605fc2f085570b3601a42ba818f00c619cc33b88bf00be1acc315406380360e7c0c683cd06560a1c0ec801b073e05fc2f0859b0aea063c2ab85db0ba2171c1ba804d00a2012c33b88bf0582018c34a84d50a2a197a031c4c10d1e020431480630282195a040cb0916c218bc040866880d305fc2ed85d10b8e190c31f864106560f345848069031619120c7c17f0bb617442e3864f0ca2193419483cd161201a4329818b96521a520bfc04d00a2214c5988672812b015c02680510d1619f40ec867b0656025401d87e900de0eb452985e10376166c2ba409583b219ec195804d00a200ec1d687e90bc2166c2ba81bb0d1a0314325809503b219ea04ac4d30a06006c1ba804d00a20cac1e983af0bb6171c2e8839f06ce196444e82e316a219bc34a82c10d1e1a1202bc04d00960584260801b00ae00ec04a87e903b20e7c33d8659113a01bc529856b077618b433388bf16ba2d8204ac0570076130404a817f0ad61454318409580de294c1dc83bb031602540c6c5150cf1025600d8375009a012c05088bf0aa6171c1a7890900bf076402f866280af00ec18880950622130402b806f0ad606340c587e8831b013402585750b32155445f85130c61015e02b801a83171454324417f807601ba0b7c5130d49058635285150d15055e006802e829707bc0f941458a2a1daa099c015044e27c2097c0490a75049e486890f0a09006e143801a81cb135c072411f82b20b2411885810b0616dc0e1410782b2041a08ec3170645045e1bc8a708217082444c40e381c6039c490810a821f145442e401b927e2da400d8670821b1454367410b972a24f2084c2dd17860dea083c1550e0d040628d879881f7146c3c240d9801a05bc3c340d3801a09f429d40cf814203260ac8235031e06dc2c140bf8786051a052c27b051502661d083e080c713e4462809900c5015e1cf889c80ab03b408488d111da046c2bd85830bb22ef42aa8b3510f6042c196832f036206cc02b805511ed025628d81ba8127003413587a6811f0614002c26b02f60012045c8e30113273417789c480ff234c09d4079877e0a8203ac3c10a4101ae22782a480bf0b0c2f240018002051a02ec0ed03f9013e26181be808f055c38c81550eb900fe006803b0e5100d60068515005b146c3d44023801a051200dc93f0092002401380c901c500663ab826b0f290016557804f003600d4573811d15c6001454b8ae100f200fc0118ba50031008e00d8005152e00d456f802315ce04745718079007e16ac2978047171a01745024019930a034c00c802c809f2b9402785d5000a2a5c573803515be0d1c1ed805f07160bac570405f86be2b82027c03515be2b9c2d381c515c1006e00d804f140a2b8402ec01915cd013e0208035130a00d456f8ae100ea1eb457584870181006e03a8005152e00d456f802315c6006c5028ae1130a017a00dc04f153a00d456f8005152e006c0448aa7011e2e1c3bd8ae1105e1794175807e8037006c56b81ff15d5006e0278a9d00ba2b6401a8adf15ce001454b8ae100d6006c03fc0d315c901ae0028a9701fe041c5ac8a6480bb07e4575404f800a2a5c4c7804f140a0174035404f968e14c403a8005152e00d456f80230082013a01ac005060a00d45718ae7023a01444be8b79140a00e40458aa700fe0e943498b87011e) (ReplayFast.packedGroup 6 0x49c560807901ba03441b54079817e113c0ac82c5024e2b2418483fb00f21182093c159017e113c162830907f62de403c8461026202fa03cc323017e01e41ca82d7024d04c65648b6d15a20e4c16b4127824e27fa096cb0516020e9c554412982b608d2093cac505e22b1a048c2c706f22e12005c00b012102a600580a8824b002c0b4411b8016188a08ac00b0531043e00585208207002c4db40fd80161b22078c00b1325038600581ea81af002c28240c380161d8a04cc00b0c46019a04ac08902ca01a405f841508220252044c0e100d101d62288165007602fc033c4e7034a099a031c3bb0025009e00583c30dea11f403a8063136e019c4a487eb024605c453340138112004c483802681170b1405f4027804e004e00988e080eb002c03a4027804e02260c5818d10ed009e4b9818b004d020e0b3815f0491017e16489e10335009e01380131105009e00d83a1031a00d40ec80bf00761fa4363878b113a213c10880a1022e17342c28019045d004e288817e8017004c5bc84c309822a7c1da80bf0016271417589cc8017004c01480130016140426184ff098e2e5402481f3004e022406e805f12e223f404189588113006427f800b03e6140426184c712ce049c47a894f01070454353405f8026037406b8910808f263c299801c806f10940d5402385e202fa009c0470026002c26184c1004611844d1819912e9008e26184c108c2238a009c013017e2a7c0454013806e002c26184c509fe131c0b680130f7e0b7c18c814a8017008c05f84c30982131c02f845d0886238c4ed8b790092271400581831312273421282eb0356275404180dd1365017e54f842a8047010405f80230a02130c26084c509fe2a7c04482d706320064184805f008e27344d982f113aa0e8c1ec80db13ae25742b680f08113010404c80888117022c04cc09905ee236204cc2ed05e6235202fc90111f60bcc45e4023898613042308023094a24a2023c4c309820ed201ec2c7017d008e01184c109861162011c4c30982110c01180c3039600644d9895d055626f408d8501094a12a427f805f08de21f43cf893903be011c4c4890101fa25d401e8201003e01ec07c8099128614d4081805a8187130c26084c70279017e260847113b5008e011892e808f130c26381dd02d9008e261876d0876276c02f80230c2e038c0174023887613fc252846f004607744ba85170982131c0ac85f8804717ac21d80230982131c02385f904ea2dd2023c4c3098e121402383588047131c011405f88a2276c49784c3098e030c2448481114e1da401780e30c2e17ac02f40c38982191a060c0c3025102fe49b801b017e0302047c41f011d02fe28d851307421fda015c02b017d042e45286dd131a1fb2080c1d302c6073453640fd8226265408a40f783ca0092077c2510a75039e434810f00a206ac288886881871444023407f96920424077847907d60a6c00680e30c2e15f406186e502a6106c16080e7040601fc2e281550a2e068438140c38536039c077820308f201fc1f580e30c2e1714061815308360b040aa86ef0dd9030e03f821701c6185c2be800d0536171407380ef040608b424e84790986139c1a482c105aa030c1e480e30c2e15f40068235013e08a404840ef8536038c30b857d001a03bc09d81530dca1ec2077c29b001a038c30b857d0276054c372807f0b8a145c3da87b916c20302073c07f053608a407186170afa0034077813b02a6039a077c07f0536139c07780f706fe055400085e681ef0a6c03f80ef01ee03f428b81550e0600061e0800081fb139c07b807f119903de23c83eb01de054c20d82d3058203f414d80e30c2e1714228800d05960fac2618349064a086c27b896e81df01fc14d8229001a038c30b857d01cf1b9411a85170d7501fe14d83eb00fe003407186170afa054c37285170e01038e27388970a2e11440068bc3029a13241bd84e8818714640dd40918c460444091812c80ab130c048404b80960152055c04b13f1026602588a2800f012c0034095960e237458840818592056400c811f09361274203869b033501f65de80ed03f5006603e802d007600641db80990c7101f6016803b0fb101ae092801a80d300bc3b6402d84e201a4035826b001a00b428a806b803609ac00683a1075101a6135800d0f5608a42898092807f05540854035873e006a00cc03500360064137826b0ed6006401a801b04d601a200cc0350036003401f8019026100fe01a801b0032146407b4019806a006c00c8081001a00fc04187ab001a144c0a4403f84d2277c00d8bc307c2140c4c080c306d223040738b790281006601a801b001a09a41ae8019007e240c19a86b701c6184c4c0403f806a006c07b8519012a00d400d80f7079a0064006803f00d628840ce8193159e2dfc576406b809200a40138acf04562a6200cc01b001a01ac3b880ab003101ae00d800d01de0e041bc8bc30f0100d604a800d06ea01f40a281d9073e0e8401a817b075210dc00680ef01f60544080823d02b2146c16381ed0cde01ac3d085c90ef224142db86b5080a126c3f6417b828a09ac092c3a10fb100d60a283a100fa076421b8375012a03bc01a826b0fd2049428d8742824b09ac1348b29024a146c3af412589b20f34195817b05c613542e985d7084e0fa40924035828a0e8401a41518a36))) (q (q (ReplayFast.packedGroup 6 0x1cbc209841501660cc40758b63027e050c3a58a8d0726013402780d501f204444f38a81004629ea00ac01507260daa00acb63019a023407f836d01621cbc167802b002a0574056402b811a15e4075864701fe0db4066872f059e02c406580b307260b4427c808d016e0cc408b82250266013c4c580d50056046408d80590d620394030411b8e6e039409c40598602016453e89e5004629e208cc0eb17861c4a08bc72f059e04aa07fc3c5077e0c8a066c0cd06da16c207ac38f112d03ae1c8801a81b70a44323404b8012012c04f40c1818211cc06140d78032055411a88cb167e15ea061c4f90236225a060c897008a2e64060816d07860f84004820d056a0ed423080db1529028e022847500bd021620081110109027e07f810301ad010604f83c108b2110c020801d0186028c4ee40dd807618e204fc0d101be035404f8569003200241b78638813f037c22c844300820064004809f0c72037408180c301460a0459040dd81aa0f8c00481b51195027e04088ca808300ec00480df01aa0f8c22180c10032010431b83e307da0106044809f0bf100de01d80090082144c31c8037064e072403a834b01ba170c5de828d01ea06b4075411180e6004204fc15b12ca04a2039cb7500b20342033c0730142019a036c8ef0c8d00265e18051001201b405088ca80db00ec02886388013002402880108013027c1e187bb002e044408b8b7300120c840364117920e027c3dd806f0786005c08b8053007609ec289871d00e6078403d4117856a035c0f4824482172f0c44b410981be056431c40bf85de02fa07cc447017d03ce1d280f8802703cc0094103876e004a07fc4f7002503de00c811e81e300641ea40e580320392077c019164900b601685e28153297c05440eb8c16191a071c2e3017d03860418073010222aa005c00b0da1037e00588ea81bb002c085406f801601ba049c00b0125035600581aa81a3002c0eb40b9801606f205ac00b131902be00586548157002c40840a3801611c204cc00b10ad02560058b428123002c351408b80162092044c00b0e35021e00588ba8107002c414407f801621c203dc00b0f5501d600587ce80e7002c3b5406980161e9a033c00b0dc1018600586b680bf002c1868b2311d50106005848c804b0f04092400f878203c2005c02509ce225c05f84550506002c239803b09ea059404c400b84aa00ec007802500821fd4005800f00b70f0403b400b8082016c00783c1004a11e4084800b0112046c078802902d616c42a581231101002e005805b004a003c23c84e700fe117c05f828308a205943e480b509660262005c4e7004a016c03f80e30c72003c22f86170afa11e41e0804102ca13740a98235013e002a02dc00f00020092007c0250276003c041801700e9003e273800f00b62dd2007c0410786009409d899f00c2017c20880d700da003a030c3c3015e240a02fc041004a04ec22889030546046c04a80db10ea1eea02dc0250a2204ec07186170afa15bc0a9816509ce145c3238b490fa2231c0ea85f9040e08e2020c45102ca02fc01d828300cd0096012876c8007000c081402f84f2004a012c157005e0104012805b08a2038c30b85eb02a6022c204405b8a2e010409a4045802e225a020c04509f20102022c02f01c6185c2be829b008a0564372404585360564017845101c6185c02285eb12ae14443e64047972a07dc533404589ea0106020801d04a9010e1e4812480832dec0178451001a038c30b827504aa17142f584e70a22145c2fc8ba704ee054c04f895f116e04dc413856900be212a015c3330025007e16180be800713e400184f700260104075801f172a00aa020c01f00562e540ba863301be09a4077402b89fa13ec27a84f914ce048c089401f89fa12dc47c801f03ca1d4c089401f89f2000e00182a90561005e1e18907178600ac013801702fa00640348025000603dc0f380fc802f00ac5e1802705ae241c1e183d9039603fc1da84611562271c03980d70ab614d40208a7700f6016c00f8017159200a450d4041938e2e5407081e914362b240cc8afc80570f0c23d814705b603c42bb802b00c20aa4006827b025d00e62c185cb022e02fa01bc379017d009e01d8026803b11f41e080d6800f056405f844f155a056405f844f00822b445bc8a01008600e400c8ac3006e0fec00382d7073a0c8a003cacb017e0c645668a630576036c06a8a95153600740438047017214dc051800706ca08441f3809080832de405f844f02b22db201bc0bf089e0564162803700822b245bc8a0080830fec23080bf089e056416284090be216cc01b816f05f900de0ac80bf089e0c2416284090b6e186c2f985850aca00641fd80dd05e227b40688041035200dc02284ed158204c416b404587f6056405f844f06120b1420480dd0be616142db861b00320bc44f680d1008215940d48461006f05dc56482d7073e2b542178036808303440ac80bf089e0b1400c804500820c241fd8207024e2b0c564819105ae18141a98a9515aa07e406a8aad153604640c082430155049e0688159017e0b1400c83fb024e2b042768460824f0fec18482d701a2049c098c39b0645049e1fd846081a302fc06e82f102b2113c1fd80d115a1037605f8159089e0b1420485f10b660fec56582fb06ea034600d846080f3056405f82c50032) (ReplayFast.packedGroup 5 0xec03540158a261ab2008c0110259004e05d802c8023025c05f803e801f00d4000400782b21f12000c10b0076000431b800e8003225c000800f0a26025400480070106008401280df0c8e0f940784007801e232c2898015000202e4003807f064e2dd40098011001202ac1a585bd00550056000800f0a26025400480130452007406880e11196004405c80df00322d2423d807b013e0ca400f82ac80030064007851300260004465889700222dd457a858102f200cc1e0802700ee01fa000c8cb002608a444b801115ea16042db8015004a000432380df02120ed44ab4015801e225c00985130452008c048801101a2038406f847b013e012c02e864680270114114800f112e144c5ba8009078600640aa8209046a16040bc805703b6014c08980fd00260264239802501c2037a009c0e9112e002406080a30026191c06b80d0801f225c00a801700de11e40078001007617e41e088cb0bfe00bc00680690112232c0438077006d00be23c800f00ea0004044800911da15ec01388c9005e2ef4076807d01b5009e004803911d9005e00a803b0bf20f0446580df00b6005c2ff802700ea003c0878475016a191c01e89c0804f232406f85f901260c9c00488ed0b06172c01e834c802f037c2fc8009004e013c00c8043011202d403a8647035e071c48e80c6802b00ec02c88970012232c04585f9002a005c23d85ff0126027c194801f00820ab402f4015802a126c24c80890bf2225c00488cb011603bc2c185cb003e0d3200ac0890bf205542fc80150426084402fc075169201a200ac08b119602242fc8059112e002404382330af6160c2ec855500be2324003801500ea0ca43ef8b670022141c15b806c80bf0c9c268852280b3225c06f80090116232c0408160809f045402f404d81c60d9a020c01f129500fe5878aab074e2c2a005c063021d001e00380c3018209842818076800f02940058069112e021c26980071196005419480dd042217fc057822909f200fc323809312c20ab42bd852307ca037c010801f01a100fe003800b1196225c00a8329014a01a406e802501a208442ff88cb015e08a404982ad01ee0b0406f812100e20212005cb4901ba13e400585130e3a0064289807b0022225c4b0858102f200fc32389610b0216dc0f0846700e6008406f403f912e0094019c03f01a100ae00f83128017037400380090a36002a011c067115500560818076800f03ac44b8007002a03ac198838f007601042708029034602a2003c03b01d6005406f80070c7201e4068400781d6005406f84210c721184003401581d603d400a80ff014e1cbc167809b002a00cc024801501fe)) (q (ReplayFast.packedGroup 4 0xf40674007800207640008009002a25e421b8b290016006400b800710ce00f406440078002006400b8b8b16e203640ac8007018a1e62005c00f07b22272004c00d00022ca400180170076003c009815900160024105801f0142273a00fc00f1139002e0008013001e146c0118001002e05640628b29001601443c8400b8002006400b8159165213e400d8375007608444b08951129a160c00f85cb06960c9c01086e30016206a010c001002e05644bb8103020e242c40b40138a3600040628b290006005c00d8375001e004c0ec8051113a1e4442d89ad0d95004e0108019002e2a8c0008021002e006c1ba800f0026008e028889c804300044bc84371652000c00b801b06ea003c004851b113a02840ec86cb0d8600f45cd8b4e802b1454008c003002e003c42580a10dbd003600080510b620004001832300220c5401080d3121626ac26f800d063204740a7809d041a000c01d800f0046104c205810100aa041400a4023800600ec007803114860b940b9810502020052010cb790023000400882b50b6226ac01483230092083423e8065008e02f422d401180020c8c15a820d08fa00442d880d30c050046191800300c616c4079800d0021005600a86aa803b133c26880e68007000c00e832280070ad4001820c803b014400040178002) (q (ReplayFast.packedGroup 3 0xc006878280070004002800b00a2000c1d44005800200440048019001e01440ec8007002e006c1ba800501ce22744a089608023002c0038184801b00040ec80fa8007146c000800900a2003c00185830b96242444e4003801600240038185002200040ec80070006005c00d837512120c9c2e185cf001a1ea43ce801d07a20132006c019175e004a005c001018a0032004c001001601440018009032e002c28d8009800201440044013800a1b5a005c001001e014400580168023001c0078845002e023c3bf400b81422272004c003021a0042003c0010006005c0078b2912f210dc0048019000e014444e86cf1116) (ReplayFast.packedGroup 0 0x8287000201440ec800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17969 : (runProg 6 (evenMask 217) (s17969,get4 s17969 0) p17969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h94 h96 h100 h103 h104 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s17969 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5699 u100 100) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z1146 7),Z6804,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2581 u54 54) u58 58),Z3822⟩,⟨⟨(R u7 Z340 7),(R Z5834 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z7032,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,Z2826,(R Z4639 u120 120)⟩,⟨⟨Z653,Z6094,Z653,Z653⟩,⟨Z1879,(R Z7742 u101 101),Z1879,Z1879⟩,(R u126 Z3205 126),Z5268⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z6416,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,Z2250,Z3568,Z5471⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5741,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1276 121),(R Z6878 u111 111),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2619,Z3868⟩,⟨⟨Z459,(R Z5854 u120 120),Z459,Z459⟩,⟨(R Z1574 u32 32),(R Z7299 u80 80),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u121 Z2949 121),(R (R Z4727 u120 120) u127 127)⟩,⟨⟨(R u7 Z719 7),Z6188,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z7768 u119 119),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z3320,Z5318⟩,⟨⟨(R u20 Z986 20),(R Z6524 u111 111),(R u20 Z986 20),(R u20 Z986 20)⟩,(R u76 Z2287 76),Z3613,(R Z5503 u120 120)⟩⟩,⟨⟨⟨Z141,Z5777,Z141,Z141⟩,⟨(R Z1340 u94 94),(R Z6895 u101 101),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2672,Z4275⟩,⟨⟨(R u76 Z522 76),Z5960,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1712,Z7523,Z1712,Z1712⟩,(R u126 (R u121 Z2992 121) 126),Z5021⟩,⟨⟨(R u65 Z843 65),(R Z6284 u111 111),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2128 121),Z3388,Z5386⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z6600 u119 119),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u126 Z2388 126),Z3679,(R Z5569 u120 120)⟩⟩,⟨⟨⟨Z290,(R Z5799 u120 120),Z290,Z290⟩,⟨Z1389,Z6949,Z1389,Z1389⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),Z4515⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z6020 u111 111),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1764 u100 100),(R Z7590 u99 99),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z3058 121),(R Z5056 u127 127)⟩,⟨⟨Z899,Z6352,Z899,Z899⟩,Z2198,Z3501,(R Z5412 u120 120)⟩,⟨⟨Z1106,Z6715,Z1106,Z1106⟩,(R (R (R Z2503 u80 80) u111 111) u128 128),Z3741,(R (R Z5671 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5703 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1195 20),Z6816,(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R (R Z2586 u54 54) u58 58),Z3830⟩,⟨⟨(R u1 Z392 1),Z5839,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R Z7061 u99 99),Z1447,Z1447⟩,Z2836,(R Z4663 u120 120)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6116,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1924,(R Z7747 u119 119),Z1924,Z1924⟩,(R u64 Z3220 64),(R Z5282 u120 120)⟩,⟨⟨(R u20 Z972 20),Z6442,(R u20 Z972 20),(R u20 Z972 20)⟩,Z2259,Z3574,(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5752 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1288,(R Z6883 u119 119),Z1288,Z1288⟩,Z2643,(R Z4075 u100 100)⟩,⟨⟨(R u76 Z477 76),(R Z5862 u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z7354,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,(R u121 Z2953 121),Z4931⟩,⟨⟨(R u7 Z725 7),(R Z6212 u101 101),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u57 Z2089 57),(R Z7828 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326,Z5325⟩,⟨⟨(R u20 Z992 20),Z6536,(R u20 Z992 20),(R u20 Z992 20)⟩,(R (R Z2316 u46 46) u61 61),Z3644,(R (R Z5507 u120 120) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z5786 u120 120),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1358,(R Z6900 u119 119),Z1358,Z1358⟩,Z2678,(R Z4311 u127 127)⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5976,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1729,Z7544,Z1729,Z1729⟩,(R u57 Z3019 57),Z5032⟩,⟨⟨(R u65 Z851 65),(R Z6300 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2157 u46 46) u58 58),Z3425,Z5390⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R Z6632 u99 99) u101 101),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R u126 Z2394 126),Z3712,(R Z5580 u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5810 u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1394,(R Z6976 u101 101),Z1394,Z1394⟩,(R (R Z2744 u54 54) u61 61),Z4531⟩,⟨⟨Z599,Z6030,Z599,Z599⟩,⟨(R Z1791 u39 39),Z7595,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R Z3095 u58 58),(R Z5207 u127 127)⟩,⟨⟨Z910,Z6364,Z910,Z910⟩,(R (R Z2236 u99 99) u111 111),Z3521,(R (R Z5416 u120 120) u127 127)⟩,⟨⟨Z1118,Z6732,Z1118,Z1118⟩,(R u57 Z2518 57),Z3775,(R Z5678 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5707 u100 100) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1239 57),Z6844,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2599,Z3841⟩,⟨⟨(R u65 Z421 65),(R Z5844 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7075 u80 80) u99 99),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2901 u40 40) u54 54),(R Z4683 u120 120)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z6154,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7752 u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u64 (R u62 Z3265 62) 64),(R Z5295 u120 120)⟩,⟨⟨(R u20 Z977 20),Z6460,(R u20 Z977 20),(R u20 Z977 20)⟩,Z2271,Z3585,Z5488⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5760 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1312 u58 58),Z6887,(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R Z2663 u99 99),(R Z4119 u127 127)⟩,⟨⟨(R u76 Z481 76),(R (R Z5867 u120 120) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z7466 u80 80),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,(R u121 Z2957 121),Z4950⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z6240,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,(R u121 Z2112 121),Z3355,(R (R Z5360 u100 100) u120 120)⟩,⟨⟨Z1038,(R Z6560 u111 111),Z1038,Z1038⟩,(R (R Z2342 u101 101) u111 111),Z3653,(R Z5539 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5791,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1372,(R Z6925 u99 99),Z1372,Z1372⟩,(R u20 Z2684 20),Z4387⟩,⟨⟨(R u76 Z580 76),Z5992,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1755,Z7562,Z1755,Z1755⟩,(R u57 Z3030 57),Z5040⟩,⟨⟨Z859,(R Z6312 u80 80),Z859,Z859⟩,Z2167,Z3446,Z5397⟩,⟨⟨Z1082,(R (R Z6664 u101 101) u111 111),Z1082,Z1082⟩,Z2407,Z3719,(R (R Z5585 u120 120) u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5816 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u20 Z1409 20),(R Z7003 u101 101),(R u20 Z1409 20),(R u20 Z1409 20)⟩,(R (R Z2771 u101 101) u119 119),(R Z4551 u127 127)⟩,⟨⟨Z621,Z6052,Z621,Z621⟩,⟨Z1827,(R Z7630 u111 111),Z1827,Z1827⟩,(R Z3120 u128 128),Z5231⟩,⟨⟨(R Z914 u84 84),Z6386,(R Z914 u84 84),(R Z914 u84 84)⟩,(R (R Z2240 u99 99) u111 111),Z3530,(R Z5447 u100 100)⟩,⟨⟨(R Z1127 u94 94),(R Z6757 u99 99),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u121 Z2542 121),Z3782,(R Z5689 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5723,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1268 121),Z6859,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2608,Z3861⟩,⟨⟨(R u65 Z428 65),(R Z5850 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1496 u94 94),(R Z7167 u111 111),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u57 Z2945 57),(R Z4711 u120 120)⟩,⟨⟨(R u7 Z710 7),Z6172,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 Z1963 104),Z7764,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u64 (R u62 Z3276 62) 64),(R Z5302 u127 127)⟩,⟨⟨(R u20 Z982 20),(R Z6492 u119 119),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u76 Z2278 76),Z3595,(R Z5496 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5771 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1328,Z6891,Z1328,Z1328⟩,Z2667,Z4239⟩,⟨⟨(R Z514 u12 12),(R Z5871 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1663 1),Z7499,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2961 121),(R Z4965 u127 127)⟩,⟨⟨Z811,Z6256,Z811,Z811⟩,(R u121 Z2121 121),Z3382,(R Z5372 u127 127)⟩,⟨⟨Z1049,(R Z6580 u101 101),Z1049,Z1049⟩,(R u126 Z2380 126),Z3666,(R Z5556 u120 120)⟩⟩,⟨⟨⟨Z267,(R Z5795 u127 127),Z267,Z267⟩,⟨Z1378,(R Z6938 u80 80),Z1378,Z1378⟩,(R (R Z2714 u84 84) u120 120),(R Z4487 u100 100)⟩,⟨⟨(R u76 Z587 76),(R Z6002 u99 99),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1760 u100 100),Z7578,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z3034 57),Z5052⟩,⟨⟨(R u20 Z879 20),(R Z6334 u80 80),(R u20 Z879 20),(R u20 Z879 20)⟩,Z2187,Z3469,(R Z5402 u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z6708 u111 111) u119 119),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2454,Z3733,(R Z5663 u100 100)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5822 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1424,(R (R Z7016 u99 99) u101 101),Z1424,Z1424⟩,(R u126 Z2815 126),(R Z4587 u127 127)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z6068,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1838,Z7650,Z1838,Z1838⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5255 u100 100) u120 120)⟩,⟨⟨(R u20 Z919 20),Z6404,(R u20 Z919 20),(R u20 Z919 20)⟩,Z2244,Z3550,(R Z5461 u120 120)⟩,⟨⟨(R u7 Z1139 7),Z6793,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2551 121),Z3805,(R (R Z5695 u100 100) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5700 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1148 7),Z6807,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2582 u54 54) u58 58),Z3823⟩,⟨⟨(R u7 Z342 7),(R Z5835 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1433 96),(R (R Z7035 u111 111) u119 119),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2827,(R Z4647 u127 127)⟩,⟨⟨Z654,(R Z6100 u119 119),Z654,Z654⟩,⟨(R Z1893 u39 39),Z7744,(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u126 Z3207 126),(R Z5274 u120 120)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z6424 u99 99),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,Z2253,Z3569,Z5474⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5749 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1277 121),Z6879,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2623,Z3875⟩,⟨⟨(R Z462 u12 12),(R Z5857 u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1577 u32 32),(R (R Z7300 u80 80) u99 99),(R Z1577 u32 32),(R Z1577 u32 32)⟩,(R u121 Z2950 121),(R Z4729 u127 127)⟩,⟨⟨(R u7 Z720 7),Z6196,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R Z7799 u99 99),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120)⟩,Z3321,Z5319⟩,⟨⟨(R u20 Z987 20),Z6526,(R u20 Z987 20),(R u20 Z987 20)⟩,(R Z2289 u100 100),Z3620,Z5504⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z5778 u127 127),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1341,Z6897,Z1341,Z1341⟩,(R u20 Z2673 20),Z4279⟩,⟨⟨(R u76 Z523 76),Z5964,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1723,Z7529,Z1723,Z1723⟩,(R u126 (R u121 Z2996 121) 126),Z5022⟩,⟨⟨(R u65 Z845 65),Z6286,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2131,Z3413,(R Z5387 u120 120)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z6602 u99 99),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R u126 Z2390 126),Z3707,(R Z5571 u127 127)⟩⟩,⟨⟨⟨Z291,Z5800,Z291,Z291⟩,⟨Z1390,Z6957,Z1390,Z1390⟩,Z2719,Z4519⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z6022,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1773,(R Z7591 u101 101),Z1773,Z1773⟩,(R u121 Z3059 121),Z5201⟩,⟨⟨Z907,Z6356,Z907,Z907⟩,Z2207,Z3509,Z5413⟩,⟨⟨Z1108,(R Z6716 u80 80),Z1108,Z1108⟩,(R u57 Z2509 57),Z3754,(R Z5672 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5704 u100 100) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1206 u32 32),(R Z6823 u101 101),(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2589,Z3833⟩,⟨⟨(R u1 Z398 1),(R Z5840 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z7064,Z1461,Z1461⟩,Z2840,Z4667⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6120,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1931,(R (R Z7748 u99 99) u101 101),Z1931,Z1931⟩,(R u64 Z3221 64),Z5283⟩,⟨⟨(R u20 Z973 20),(R Z6448 u119 119),(R u20 Z973 20),(R u20 Z973 20)⟩,(R Z2264 u12 12),Z3575,Z5481⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5754,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1302,Z6884,Z1302,Z1302⟩,(R (R Z2660 u99 99) u119 119),Z4087⟩,⟨⟨(R u76 Z478 76),(R Z5863 u120 120),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u96 Z1637 96),(R Z7355 u99 99),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u121 Z2954 121),(R Z4934 u120 120)⟩,⟨⟨Z773,(R Z6224 u111 111),Z773,Z773⟩,⟨(R u57 Z2095 57),(R (R (R Z7831 u99 99) u111 111) u119 119),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3351,(R Z5326 u127 127)⟩,⟨⟨(R u20 Z993 20),(R Z6544 u99 99),(R u20 Z993 20),(R u20 Z993 20)⟩,(R (R Z2318 u46 46) u61 61),Z3645,(R Z5508 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5787 u120 120) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1363,Z6920,Z1363,Z1363⟩,(R u20 Z2679 20),Z4343⟩,⟨⟨(R u76 Z574 76),Z5980,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1734,(R Z7550 u99 99),Z1734,Z1734⟩,(R u57 Z3021 57),Z5036⟩,⟨⟨(R u65 Z853 65),(R Z6304 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z2159 u46 46) u58 58),Z3427,Z5393⟩,⟨⟨Z1076,(R (R Z6644 u99 99) u111 111),Z1076,Z1076⟩,Z2396,Z3713,Z5582⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5813 u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u20 Z1396 20),(R Z6979 u111 111),(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R (R Z2766 u101 101) u119 119),Z4539⟩,⟨⟨Z606,Z6032,Z606,Z606⟩,⟨Z1820,(R Z7596 u119 119),Z1820,Z1820⟩,Z3105,(R Z5221 u127 127)⟩,⟨⟨(R Z911 u84 84),Z6368,(R Z911 u84 84),(R Z911 u84 84)⟩,(R (R Z2237 u99 99) u111 111),Z3524,(R Z5417 u127 127)⟩,⟨⟨Z1121,(R Z6733 u80 80),Z1121,Z1121⟩,(R u121 Z2535 121),Z3776,(R (R Z5679 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5715,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),(R Z6845 u111 111),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2602,Z3854⟩,⟨⟨(R u65 Z422 65),(R Z5846 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1485,(R Z7078 u80 80),Z1485,Z1485⟩,(R u57 Z2939 57),(R Z4691 u127 127)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z6162,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z7753 u99 99) u119 119),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u64 (R u62 Z3266 62) 64),Z5296⟩,⟨⟨(R u20 Z978 20),(R Z6468 u99 99),(R u20 Z978 20),(R u20 Z978 20)⟩,(R u76 Z2272 76),Z3589,(R Z5491 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5766,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6888,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2664 u99 99) u119 119),Z4195⟩,⟨⟨(R u76 Z482 76),(R Z5868 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z7490,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,(R u121 Z2958 121),(R Z4951 u127 127)⟩,⟨⟨(R Z782 u32 32),Z6244,(R Z782 u32 32),(R Z782 u32 32)⟩,(R u121 Z2115 121),Z3372,(R Z5361 u100 100)⟩,⟨⟨Z1041,Z6562,Z1041,Z1041⟩,(R (R Z2345 u101 101) u111 111),Z3658,(R Z5541 u127 127)⟩⟩,⟨⟨⟨Z247,Z5792,Z247,Z247⟩,⟨Z1373,(R Z6926 u101 101),Z1373,Z1373⟩,(R u20 Z2685 20),Z4399⟩,⟨⟨(R u76 Z581 76),Z5996,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1757,(R Z7564 u111 111),Z1757,Z1757⟩,(R u57 Z3031 57),(R Z5041 u127 127)⟩,⟨⟨Z864,(R Z6316 u80 80),Z864,Z864⟩,Z2177,Z3454,Z5399⟩,⟨⟨Z1088,(R (R Z6672 u101 101) u119 119),Z1088,Z1088⟩,Z2413,Z3721,(R Z5586 u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5818,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1417 u12 12) u32 32),(R Z7009 u99 99),(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,(R u126 Z2803 126),Z4555⟩,⟨⟨Z635,Z6056,Z635,Z635⟩,⟨Z1828,(R Z7632 u119 119),Z1828,Z1828⟩,(R Z3123 u128 128),(R Z5234 u127 127)⟩,⟨⟨Z915,(R Z6392 u111 111),Z915,Z915⟩,(R (R Z2241 u99 99) u111 111),Z3531,(R (R Z5451 u100 100) u120 120)⟩,⟨⟨(R Z1128 u94 94),(R Z6764 u80 80),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u121 Z2544 121),Z3783,(R (R Z5690 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5732,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1270 121),Z6861,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2611,Z3862⟩,⟨⟨(R u65 Z430 65),(R (R Z5851 u120 120) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1498 u94 94),Z7213,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u57 Z2946 57),Z4715⟩,⟨⟨(R u7 Z713 7),(R Z6176 u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 Z1966 104),(R Z7765 u119 119),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u64 (R u62 Z3278 62) 64),(R Z5310 u120 120)⟩,⟨⟨(R u20 Z983 20),Z6500,(R u20 Z983 20),(R u20 Z983 20)⟩,Z2280,Z3596,(R Z5498 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5772,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1336 u94 94),Z6892,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2668,(R Z4243 u120 120)⟩,⟨⟨(R Z515 u12 12),(R (R Z5872 u120 120) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1672 1),Z7502,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2962 121),(R Z4976 u120 120)⟩,⟨⟨(R u1 Z817 1),Z6260,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2123 121),Z3384,(R Z5381 u127 127)⟩,⟨⟨Z1054,(R Z6592 u111 111),Z1054,Z1054⟩,(R u126 Z2382 126),Z3674,Z5561⟩⟩,⟨⟨⟨Z268,Z5796,Z268,Z268⟩,⟨Z1379,(R (R Z6939 u80 80) u99 99),Z1379,Z1379⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z4499 u100 100)⟩,⟨⟨(R u76 Z588 76),(R Z6004 u99 99),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1761 u100 100),Z7586,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z3046 121),(R Z5053 u127 127)⟩,⟨⟨Z882,(R (R Z6340 u80 80) u111 111),Z882,Z882⟩,Z2188,Z3470,Z5406⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z6710 u119 119),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2461,Z3737,(R Z5665 u100 100)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5828,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z7020 u99 99),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,(R u126 Z2816 126),Z4595⟩,⟨⟨(R Z650 u69 69),(R Z6074 u99 99),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1839 u40 40),Z7683,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u126 Z3197 126),(R (R Z5257 u100 100) u127 127)⟩,⟨⟨(R u20 Z926 20),Z6408,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2245,Z3563,Z5462⟩,⟨⟨(R u7 Z1141 7),Z6795,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2560,Z3806,(R Z5696 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5701 u100 100) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1149 7),Z6808,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2584 u58 58),Z3824⟩,⟨⟨Z387,(R (R Z5836 u120 120) u127 127),Z387,Z387⟩,⟨(R u76 Z1436 76),Z7058,(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2830,Z4651⟩,⟨⟨Z657,Z6108,Z657,Z657⟩,⟨(R Z1894 u39 39),(R Z7745 u111 111),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5276 u127 127)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z6428 u101 101),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,Z2254,Z3570,(R Z5478 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5750 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1279 121),(R Z6881 u111 111),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2632,Z3881⟩,⟨⟨(R u76 Z469 76),(R Z5860 u120 120),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1578 u32 32),(R Z7303 u80 80),(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u121 Z2951 121),(R Z4731 u127 127)⟩,⟨⟨(R u7 Z722 7),Z6200,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2083,(R Z7801 u99 99),Z2083,Z2083⟩,Z3322,Z5321⟩,⟨⟨(R u20 Z989 20),Z6528,(R u20 Z989 20),(R u20 Z989 20)⟩,Z2295,Z3633,(R Z5505 u127 127)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5780 u120 120),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1346,(R Z6898 u111 111),Z1346,Z1346⟩,(R u20 Z2675 20),Z4291⟩,⟨⟨(R u76 Z529 76),Z5968,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1724,(R Z7539 u99 99),Z1724,Z1724⟩,(R u126 (R u121 Z2997 121) 126),Z5027⟩,⟨⟨(R u65 Z847 65),(R Z6292 u119 119),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2136,Z3415,Z5388⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z6622,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R u126 Z2391 126),Z3708,(R Z5574 u120 120)⟩⟩,⟨⟨⟨Z292,(R Z5801 u127 127),Z292,Z292⟩,⟨Z1391,Z6961,Z1391,Z1391⟩,Z2735,Z4523⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z6024,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1787 u39 39),Z7593,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u121 Z3060 121),Z5204⟩,⟨⟨Z908,Z6360,Z908,Z908⟩,Z2209,Z3515,(R Z5414 u127 127)⟩,⟨⟨Z1114,(R Z6725 u101 101),Z1114,Z1114⟩,(R u57 Z2512 57),Z3756,(R Z5673 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5705 u100 100) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),Z6837,(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,Z2590,Z3837⟩,⟨⟨(R u65 Z415 65),(R Z5842 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7072 u80 80),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2851 u39 39),(R Z4671 u127 127)⟩,⟨⟨Z683,Z6130,Z683,Z683⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z7750 u99 99),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3231,Z5288⟩,⟨⟨(R u20 Z974 20),Z6452,(R u20 Z974 20),(R u20 Z974 20)⟩,(R Z2267 u12 12),Z3581,(R Z5485 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5758 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6885,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R Z2661 u119 119),Z4095⟩,⟨⟨(R u76 Z479 76),Z5864,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z7409 u80 80),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,(R u121 Z2955 121),(R Z4936 u127 127)⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z6232 u119 119),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u57 Z2100 57),(R Z7838 u101 101),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3352,(R Z5337 u120 120)⟩,⟨⟨Z1023,(R Z6548 u101 101),Z1023,Z1023⟩,(R (R Z2320 u46 46) u61 61),Z3647,(R Z5524 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5788 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1365,Z6922,Z1365,Z1365⟩,(R u20 Z2681 20),(R Z4375 u100 100)⟩,⟨⟨(R u76 Z575 76),Z5984,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1744,(R Z7555 u101 101),Z1744,Z1744⟩,(R u57 Z3022 57),Z5038⟩,⟨⟨(R u65 Z854 65),(R Z6308 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2161 u46 46) u58 58),Z3430,Z5395⟩,⟨⟨Z1077,(R Z6646 u99 99),Z1077,Z1077⟩,Z2402,Z3715,(R Z5583 u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5814 u120 120),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1398,Z6982,Z1398,Z1398⟩,(R (R Z2769 u101 101) u119 119),(R Z4543 u120 120)⟩,⟨⟨Z609,Z6040,Z609,Z609⟩,⟨Z1821,(R Z7627 u111 111),Z1821,Z1821⟩,Z3117,Z5225⟩,⟨⟨(R Z912 u84 84),(R Z6376 u99 99),(R Z912 u84 84),(R Z912 u84 84)⟩,(R Z2238 u111 111),Z3527,Z5427⟩,⟨⟨(R Z1124 u94 94),Z6748,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u121 Z2538 121),Z3778,(R Z5680 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5716 u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1248 57),Z6846,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2605,Z3858⟩,⟨⟨(R u65 Z424 65),(R Z5847 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,Z7093,Z1487,Z1487⟩,(R u57 Z2940 57),(R Z4699 u120 120)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z6164,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u104 Z1961 104),(R (R Z7756 u101 101) u111 111),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u64 (R u62 Z3267 62) 64),(R Z5297 u127 127)⟩,⟨⟨(R u20 Z979 20),(R Z6472 u101 101),(R u20 Z979 20),(R u20 Z979 20)⟩,Z2274,Z3593,Z5492⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5768,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6889,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R (R Z2665 u99 99) u119 119),Z4211⟩,⟨⟨Z491,(R Z5869 u120 120),Z491,Z491⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z7491,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,(R u121 Z2959 121),(R Z4963 u120 120)⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z6248,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,(R u121 Z2117 121),Z3373,(R (R Z5362 u100 100) u127 127)⟩,⟨⟨Z1044,(R Z6568 u119 119),Z1044,Z1044⟩,(R Z2346 u101 101),Z3663,(R Z5548 u120 120)⟩⟩,⟨⟨⟨Z262,(R Z5793 u120 120),Z262,Z262⟩,⟨Z1375,Z6928,Z1375,Z1375⟩,(R u20 Z2686 20),(R Z4411 u120 120)⟩,⟨⟨(R u76 Z582 76),Z5998,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1758,(R Z7566 u119 119),Z1758,Z1758⟩,(R u57 Z3032 57),(R Z5046 u127 127)⟩,⟨⟨(R u20 Z875 20),(R (R Z6324 u80 80) u99 99),(R u20 Z875 20),(R u20 Z875 20)⟩,Z2183,Z3456,(R Z5400 u120 120)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6694,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R Z2425 u39 39),Z3725,(R Z5661 u100 100)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5819,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u96 Z1421 96),(R Z7010 u101 101),(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u126 Z2806 126),Z4575⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z6062,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1833,Z7633,Z1833,Z1833⟩,(R u126 (R u121 Z3155 121) 126),(R Z5248 u100 100)⟩,⟨⟨(R Z916 u84 84),Z6394,(R Z916 u84 84),(R Z916 u84 84)⟩,Z2242,Z3533,(R Z5452 u100 100)⟩,⟨⟨(R u7 Z1132 7),Z6769,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2547 121),Z3789,(R Z5691 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5735 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1271 121),(R Z6865 u99 99),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2612,Z3864⟩,⟨⟨(R u65 Z431 65),(R Z5852 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,Z7217,Z1553,Z1553⟩,(R u57 Z2947 57),(R Z4719 u127 127)⟩,⟨⟨(R u7 Z714 7),Z6180,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1968,(R Z7766 u111 111),Z1968,Z1968⟩,Z3318,(R (R Z5311 u120 120) u127 127)⟩,⟨⟨(R u20 Z984 20),(R Z6508 u99 99),(R u20 Z984 20),(R u20 Z984 20)⟩,(R u76 Z2281 76),Z3610,(R Z5500 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5773 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1337 u94 94),Z6893,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2669,(R Z4251 u127 127)⟩,⟨⟨(R Z518 u12 12),Z5954,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1694 65),Z7512,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2963 121),(R Z4978 u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z6268 u99 99),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2125 121),Z3385,Z5382⟩,⟨⟨Z1058,Z6594,Z1058,Z1058⟩,(R u126 Z2384 126),Z3675,Z5562⟩⟩,⟨⟨⟨Z269,Z5797,Z269,Z269⟩,⟨Z1384,(R (R Z6940 u80 80) u101 101),Z1384,Z1384⟩,(R (R Z2716 u84 84) u100 100),(R (R Z4503 u100 100) u120 120)⟩,⟨⟨(R u76 Z592 76),(R Z6008 u101 101),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1762 u100 100),Z7588,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z3047 121),(R Z5054 u120 120)⟩,⟨⟨Z895,(R Z6342 u80 80),Z895,Z895⟩,Z2189,Z3471,(R Z5407 u127 127)⟩,⟨⟨Z1103,(R Z6712 u119 119),Z1103,Z1103⟩,(R u64 Z2464 64),Z3738,(R (R Z5669 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5829 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1427 96),(R Z7023 u101 101),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u126 Z2818 126),Z4623⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z6086,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1844 u40 40),Z7710,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u126 Z3198 126),Z5266⟩,⟨⟨Z943,Z6410,Z943,Z943⟩,Z2247,Z3564,(R Z5463 u127 127)⟩,⟨⟨(R u7 Z1143 7),Z6796,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2563,Z3808,(R (R Z5697 u100 100) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5702 u100 100) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,(R Z6815 u111 111),Z1182,Z1182⟩,(R (R Z2585 u54 54) u58 58),Z3827⟩,⟨⟨(R u1 Z389 1),(R Z5837 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z7060,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,Z2832,Z4659⟩,⟨⟨Z663,(R Z6112 u80 80),Z663,Z663⟩,⟨(R Z1897 u39 39),Z7746,(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u64 Z3217 64),Z5279⟩,⟨⟨(R u20 Z971 20),(R Z6440 u111 111),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2256,Z3572,Z5479⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5751 u120 120) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1280 121),(R (R Z6882 u111 111) u119 119),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2637,Z3883⟩,⟨⟨(R u76 Z470 76),(R (R Z5861 u120 120) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 Z1580 96),Z7322,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u121 Z2952 121),Z4921⟩,⟨⟨(R u7 Z723 7),(R Z6208 u99 99),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z2086 57),Z7813,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3324,(R Z5324 u120 120)⟩,⟨⟨(R u20 Z990 20),(R Z6532 u119 119),(R u20 Z990 20),(R u20 Z990 20)⟩,Z2310,Z3642,(R Z5506 u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5784,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1349,Z6899,Z1349,Z1349⟩,(R u20 Z2676 20),(R Z4303 u120 120)⟩,⟨⟨Z535,(R Z5972 u80 80),Z535,Z535⟩,⟨Z1726,Z7542,Z1726,Z1726⟩,(R u126 (R u121 Z2998 121) 126),Z5029⟩,⟨⟨(R u65 Z849 65),(R Z6296 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2151,Z3422,(R Z5389 u127 127)⟩,⟨⟨(R Z1074 u69 69),Z6624,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u126 Z2393 126),Z3710,Z5577⟩⟩,⟨⟨⟨Z293,(R Z5804 u120 120),Z293,Z293⟩,⟨Z1393,Z6972,Z1393,Z1393⟩,(R (R Z2743 u54 54) u61 61),Z4527⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z6028 u119 119),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1788 u39 39),(R Z7594 u111 111),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3071,Z5206⟩,⟨⟨Z909,Z6362,Z909,Z909⟩,Z2210,Z3519,(R Z5415 u120 120)⟩,⟨⟨Z1115,Z6729,Z1115,Z1115⟩,(R u57 Z2516 57),Z3763,(R (R Z5677 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5706 u100 100) u120 120) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,(R Z6842 u101 101),Z1235,Z1235⟩,Z2598,Z3840⟩,⟨⟨(R u65 Z418 65),Z5843,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7074 u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u64 Z2887 64),Z4679⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6132,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z7751 u99 99) u111 111),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R Z3237 u61 61),Z5292⟩,⟨⟨(R u20 Z976 20),Z6456,(R u20 Z976 20),(R u20 Z976 20)⟩,Z2269,Z3582,Z5486⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6886 u80 80),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R (R Z2662 u99 99) u119 119),Z4099⟩,⟨⟨(R u76 Z480 76),(R Z5866 u120 120),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z7413 u80 80),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,(R u121 Z2956 121),Z4946⟩,⟨⟨(R Z780 u12 12),(R Z6236 u80 80),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u57 Z2102 57),(R Z7851 u119 119),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3353,(R Z5339 u127 127)⟩,⟨⟨Z1032,Z6556,Z1032,Z1032⟩,(R Z2321 u61 61),Z3651,(R (R Z5529 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5789,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1369,Z6924,Z1369,Z1369⟩,(R u20 Z2682 20),Z4383⟩,⟨⟨(R u76 Z576 76),Z5988,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1746,(R Z7561 u111 111),Z1746,Z1746⟩,(R u57 Z3029 57),(R Z5039 u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z6310 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2162 u46 46) u58 58),Z3443,(R Z5396 u127 127)⟩,⟨⟨Z1079,(R (R Z6652 u99 99) u119 119),Z1079,Z1079⟩,Z2404,Z3716,(R Z5584 u120 120)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5815 u120 120) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u20 Z1403 20),(R Z7000 u119 119),(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R Z2770 u101 101),Z4547⟩,⟨⟨Z615,(R Z6044 u80 80),Z615,Z615⟩,⟨Z1822,Z7628,Z1822,Z1822⟩,(R Z3119 u128 128),Z5226⟩,⟨⟨(R Z913 u84 84),(R Z6380 u101 101),(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2239 u99 99),Z3528,(R Z5428 u120 120)⟩,⟨⟨(R Z1126 u94 94),(R Z6749 u80 80),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u121 Z2541 121),Z3780,(R (R Z5686 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1265 121),(R Z6847 u119 119),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2607,Z3859⟩,⟨⟨(R u65 Z427 65),(R Z5849 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u94 94),Z7097,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u57 Z2941 57),(R Z4707 u127 127)⟩,⟨⟨(R u7 Z707 7),(R Z6168 u119 119),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 Z1962 104),(R Z7757 u101 101),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u64 (R u62 Z3275 62) 64),Z5301⟩,⟨⟨(R u20 Z980 20),(R Z6484 u111 111),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u76 Z2275 76),Z3594,(R Z5493 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5770,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,Z6890,Z1322,Z1322⟩,Z2666,Z4231⟩,⟨⟨Z493,(R (R Z5870 u120 120) u127 127),Z493,Z493⟩,⟨Z1659,(R Z7498 u111 111),Z1659,Z1659⟩,(R u121 Z2960 121),Z4964⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z6252,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,(R u121 Z2119 121),Z3375,Z5371⟩,⟨⟨Z1046,(R Z6576 u99 99),Z1046,Z1046⟩,(R u126 Z2377 126),Z3665,(R Z5550 u127 127)⟩⟩,⟨⟨⟨Z265,Z5794,Z265,Z265⟩,⟨Z1376,(R Z6936 u80 80),Z1376,Z1376⟩,Z2694,(R Z4471 u100 100)⟩,⟨⟨(R u76 Z586 76),Z6000,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1759 u100 100),Z7568,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 Z3033 57),(R Z5048 u120 120)⟩,⟨⟨(R u20 Z877 20),(R (R Z6328 u80 80) u101 101),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2185,Z3458,Z5401⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z6702 u111 111),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R Z2427 u39 39),Z3729,(R (R Z5662 u100 100) u127 127)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R Z5820 u120 120),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u76 Z1423 76),Z7014,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u126 Z2807 126),(R Z4579 u120 120)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z6064,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1834,(R Z7649 u111 111),Z1834,Z1834⟩,(R u126 (R u121 Z3156 121) 126),(R Z5249 u100 100)⟩,⟨⟨Z917,(R Z6400 u119 119),Z917,Z917⟩,Z2243,Z3534,(R (R Z5453 u100 100) u127 127)⟩,⟨⟨(R u7 Z1135 7),(R (R Z6787 u80 80) u101 101),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2548 121),Z3801,(R (R Z5692 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5737 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1274 121),(R (R Z6873 u101 101) u119 119),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2613,Z3866⟩,⟨⟨Z440,Z5853,Z440,Z440⟩,⟨Z1566,(R Z7297 u80 80),Z1566,Z1566⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4723 u120 120)⟩,⟨⟨(R u7 Z716 7),Z6184,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1975 u101 101),(R (R Z7767 u111 111) u119 119),(R Z1975 u101 101),(R Z1975 u101 101)⟩,Z3319,(R Z5312 u127 127)⟩,⟨⟨(R u20 Z985 20),(R Z6512 u101 101),(R u20 Z985 20),(R u20 Z985 20)⟩,(R u76 Z2284 76),Z3611,(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5776 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1339 u94 94),(R Z6894 u99 99),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u20 Z2670 20),(R Z4267 u100 100)⟩,⟨⟨Z519,Z5956,Z519,Z519⟩,⟨(R u65 Z1695 65),Z7520,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2964 121),(R Z5011 u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z6272 u101 101),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2126 121),Z3386,Z5383⟩,⟨⟨Z1067,Z6596,Z1067,Z1067⟩,(R u126 Z2386 126),Z3677,(R Z5565 u127 127)⟩⟩,⟨⟨⟨Z270,Z5798,Z270,Z270⟩,⟨Z1386,(R Z6942 u80 80),Z1386,Z1386⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z4511 u100 100) u127 127)⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z6016,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1763,Z7589,Z1763,Z1763⟩,(R u121 Z3048 121),(R (R Z5055 u120 120) u127 127)⟩,⟨⟨Z897,(R (R Z6348 u80 80) u119 119),Z897,Z897⟩,Z2194,Z3472,(R Z5409 u120 120)⟩,⟨⟨Z1105,Z6713,Z1105,Z1105⟩,(R u104 Z2491 104),Z3739,(R Z5670 u100 100)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5831 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u76 Z1430 76),(R (R Z7024 u101 101) u111 111),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2821 u120 120),Z4635⟩,⟨⟨Z652,(R Z6092 u111 111),Z652,Z652⟩,⟨Z1876,Z7728,Z1876,Z1876⟩,(R u126 Z3204 126),(R Z5267 u127 127)⟩,⟨⟨Z958,Z6412,Z958,Z958⟩,Z2248,Z3566,(R Z5470 u120 120)⟩,⟨⟨(R u7 Z1145 7),Z6798,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2576,Z3809,(R Z5698 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17969 ok17969)

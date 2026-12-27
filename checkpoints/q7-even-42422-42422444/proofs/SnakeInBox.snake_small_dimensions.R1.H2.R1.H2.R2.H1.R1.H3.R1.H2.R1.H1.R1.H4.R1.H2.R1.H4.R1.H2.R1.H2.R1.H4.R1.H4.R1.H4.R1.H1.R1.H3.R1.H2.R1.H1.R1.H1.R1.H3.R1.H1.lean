import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s43343 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 6789194534027151147028) (lf 90117)) (node (lf 2885984291) (lf 136351522422836) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389089) (lf 864791191127326774) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853149) (lf 1130511269615927332) (lf 14832853149) (lf 14832853149))) (node (node (lf 79791760605864921497911300) (lf 3359083) (lf 7305658335394219212826) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 136353804124246) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 105561572851776) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 138004682096734) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187981) (lf 94560953106443) (lf 7305739406784581795878) (lf 1187981)) (node (lf 106114751766673) (lf 1116978477951549468) (lf 106114751766673) (lf 106114751766673)) (node (lf 13758931085) (lf 1117012562812010586) (lf 13758931085) (lf 13758931085)) (node (lf 2023543) (lf 7969741112153366380552) (lf 2023543) (lf 2023543))) (node (node (lf 120409073885339) (lf 126453166243942) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651826838) (lf 6715425585324827770924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834291348) (lf 1130512367516958732) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326221) (lf 6789122472035066576908) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335429) (lf 3211591) (lf 6272586621870053474326) (lf 1335429)) (node (lf 29140078370853) (lf 112162668904506) (lf 29140078370853) (lf 29140078370853)) (node (lf 13356277955) (lf 1035927977370370102) (lf 13356277955) (lf 13356277955)) (node (lf 105785658223678075989245982) (lf 137999850127398) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1400971) (lf 1105931) (lf 6494001599448057430048) (lf 1400971)) (node (lf 1417261) (lf 15301853284) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 1008916275210747976) (lf 13490512069) (lf 13490512069)) (node (lf 62129856929895) (lf 6493920521460625080328) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013723795) (lf 981879282806915079) (lf 7969786166841337839658) (lf 12013723795)) (node (lf 12282388643) (lf 918834384642424872) (lf 12282388643) (lf 12282388643)) (node (lf 13893198023) (lf 126451354255462) (lf 13893198023) (lf 13893198023)) (node (lf 16712130745) (lf 7010591485112017682440) (lf 16712130745) (lf 16712130745))) (node (node (lf 86322065875085) (lf 116558702215196) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565532897460) (lf 864785693569187884) (lf 105565532897460) (lf 105565532897460)) (node (lf 1108004270019068054) (lf 1130514567077117972) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162395) (lf 7969786150348663422988) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 7231871356900223533078) (lf 2483101701)) (node (lf 1026919682161262724) (lf 136352327729216) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 55531042086981) (lf 918836587021303866) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 1130514568956166192) (lf 15504007363) (lf 15504007363))) (node (node (lf 139271) (lf 12886040640) (lf 6789149506826970382372) (lf 139271)) (node (lf 792728653582860428) (lf 7084324429206577840156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1663051) (lf 963886876946251860) (lf 1663051) (lf 1663051)) (node (lf 16040902862) (lf 675614717204676616) (lf 16040902862) (lf 16040902862))) (node (node (lf 810733704834072708) (lf 981886982408585274) (lf 7969885249331675054128) (lf 810733704834072708)) (node (lf 1098979476296319140) (lf 1116998268757737512) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1728595) (lf 1130491476527284232) (lf 1728595) (lf 1728595)) (node (lf 1040449) (lf 8781623031379431981064) (lf 1040449) (lf 1040449))) (node (node (lf 6375596059) (lf 14362001448) (lf 6375596059) (lf 6375596059)) (node (lf 9224227823600260169882) (lf 94565517049900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691900407449987498068) (lf 1130534358420930582) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3260711) (lf 7231817312605183361044) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3244383) (lf 7453376400973216923670) (lf 13221798021)) (node (lf 1035927981061849222) (lf 13691240524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 102262098444346) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1130534361105285182) (lf 1892455) (lf 1892455))) (node (node (lf 1302667) (lf 1106032) (lf 882795693226885156) (lf 1302667)) (node (lf 26941189365801) (lf 864776898818342940) (lf 26941189365801) (lf 26941189365801)) (node (lf 927853687049044106) (lf 1008923971792142422) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007219) (lf 6272631650169745866760) (lf 2007219) (lf 2007219))) (node (node (lf 963857191810515078) (lf 117657073172566) (lf 8781623057767711047736) (lf 963857191810515078)) (node (lf 93696104703966975552176150) (lf 1035947767908483112) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1531272257522516036) (lf 134699301978120) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3318163) (lf 8781316788803793485836) (lf 3318163) (lf 3318163))) (node (node (lf 87046201075363972919820304) (lf 126455380754476) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015911309471) (lf 1026919679543509044) (lf 105015911309471) (lf 105015911309471)) (node (lf 1117015867454570696) (lf 1130494776672829472) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3244337) (lf 6493992585651732906004) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286727) (lf 3211583) (lf 7453313349478921994260) (lf 286727)) (node (lf 11208532131) (lf 109963377180726) (lf 11208532131) (lf 11208532131)) (node (lf 106115624272032) (lf 918834387998048310) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832804045) (lf 137999715909668) (lf 14832804045) (lf 14832804045))) (node (node (lf 900799099506311300) (lf 3457393) (lf 7010528444612839030810) (lf 900799099506311300)) (node (lf 58827831877675) (lf 14630649946) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486466154191170060422) (lf 918844282663174216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711999689) (lf 6051162634893771505672) (lf 16711999689) (lf 16711999689))) (node (node (lf 11879587985) (lf 109960223064104) (lf 8781478932684030279718) (lf 11879587985)) (node (lf 105564995944592) (lf 1008900880973791272) (lf 105564995944592) (lf 105564995944592)) (node (lf 130305886822541) (lf 1035951067114553440) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798679) (lf 6789167505832317108232) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618172539944263818) (lf 9329049706) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35737953558569) (lf 810742498443296812) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106488855) (lf 1130485979774369812) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 7453205258689818394636) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3342663) (lf 7305631311597431685142) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 126456320278586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 100064014762038) (lf 13624729795) (lf 13624729795)) (node (lf 15101305049) (lf 1130507971483648042) (lf 15101305049) (lf 15101305049))) (node (node (lf 80999653353768227677749252) (lf 1105960) (lf 7305676353091263610912) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 917610) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 1035937872975020104) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574823) (lf 7305577260705321746440) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7748434236364146507923) (lf 94567329038380) (lf 828755796233224234) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 100064014286888) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101190349) (lf 126452293828710) (lf 15101190349) (lf 15101190349)) (node (lf 2056379) (lf 7969822176946659196936) (lf 2056379) (lf 2056379))) (node (node (lf 720662262378037388) (lf 125354795368476) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1531963) (lf 8043744281021662281772) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 1130491477466808342) (lf 1777753) (lf 1777753)) (node (lf 3293467) (lf 7969885229540465754124) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 7231916392896497319958) (lf 4630618117)) (node (lf 30239321546787) (lf 117661166649416) (lf 30239321546787) (lf 30239321546787)) (node (lf 125907840311491) (lf 963872581952913466) (lf 125907840311491) (lf 125907840311491)) (node (lf 195719848542276) (lf 1130507972423172152) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 253963) (lf 14228217940) (lf 7305676355290286866468) (lf 253963)) (node (lf 1062946280693858444) (lf 774704904928591900) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 58829979623499) (lf 1026937271729553492) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902862) (lf 6493947543058389352456) (lf 16040902862) (lf 16040902862))) (node (node (lf 7822230220957683957892) (lf 954868683179196480) (lf 7305793459875714990136) (lf 7822230220957683957892)) (node (lf 1098979476296204436) (lf 1026930672914726952) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14430150867) (lf 1130496974085505032) (lf 14430150867) (lf 14430150867)) (node (lf 925793) (lf 5903624713299868942348) (lf 925793) (lf 925793))) (node (node (lf 10805829787) (lf 868392) (lf 10805829787) (lf 10805829787)) (node (lf 35738356211759) (lf 94566456623148) (lf 35738356211759) (lf 35738356211759)) (node (lf 119311441764553) (lf 1130496975293464602) (lf 119311441764553) (lf 119311441764553)) (node (lf 3457321) (lf 693635712783958036) (lf 3457321) (lf 3457321)))) (node (node (node (lf 188423) (lf 3342687) (lf 6051252716781923729434) (lf 188423)) (node (lf 31338833174565) (lf 125358553464916) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 1116994970625966138) (lf 1630279) (lf 1630279)) (node (lf 13208400238163494748198) (lf 138001863393348) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695903) (lf 16644137080) (lf 8781623046772594769956) (lf 1695903)) (node (lf 26941055115281) (lf 8043744272225569259548) (lf 26941055115281) (lf 26941055115281)) (node (lf 1679437) (lf 1117010363385987158) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 7231862342004387381256) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1035947770123173978) (lf 7969885260326791331908) (lf 1269787)) (node (lf 105015777091735) (lf 1026943867054456872) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531272257522401300) (lf 1130484879725854732) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3547567) (lf 7969669056758351577100) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454623) (lf 11543756844) (lf 123708011454623) (lf 123708011454623)) (node (lf 105565935550622) (lf 98964503134260) (lf 105565935550622) (lf 105565935550622)) (node (lf 1558297154224275530) (lf 1130507970812559392) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391797) (lf 7969732111551181389844) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 7969876226739257507860) (lf 548875)) (node (lf 11476983971) (lf 123157516910646) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 8486484158687564480566) (lf 1597507) (lf 1597507)) (node (lf 69825498701915) (lf 1103483074916057126) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 109960827576452) (lf 3252619) (lf 828747000140202010) (lf 109960827576452)) (node (lf 90068884532267570048622602) (lf 15033253984) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933166964805) (lf 8043744296414825070664) (lf 48933166964805) (lf 48933166964805)) (node (lf 16644882632) (lf 7231754255613330292744) (lf 16644882632) (lf 16644882632))) (node (node (lf 1543675923) (lf 119856096297000) (lf 7305793449980110340134) (lf 1543675923)) (node (lf 3691421747) (lf 1116987273641295912) (lf 3691421747) (lf 3691421747)) (node (lf 6375989323) (lf 1117015860944175200) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 6789194527430081380360) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888236565) (lf 9329164400) (lf 18143888236565) (lf 18143888236565)) (node (lf 66524279119913) (lf 8043600165833586163756) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441748167) (lf 1130494775867523092) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195157) (lf 7969732107153134878732) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3195211) (lf 6272631657866327261206) (lf 1597579)) (node (lf 125906229436579) (lf 109964048269376) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 8265006138411358617658) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709823844512) (lf 1130522265135022122) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 112710479126669) (lf 11543085067) (lf 7305739403486046912544) (lf 112710479126669)) (node (lf 130304007577771) (lf 1032304) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646789) (lf 1117002667207360584) (lf 1646789) (lf 1646789)) (node (lf 69826438324327) (lf 5682272789415183171592) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10182981046450943836164) (lf 98965375500340) (lf 7305739412282139934768) (lf 10182981046450943836164)) (node (lf 1387139475112869908) (lf 102261695397928) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 15101173905) (lf 136347898544234) (lf 15101173905) (lf 15101173905)) (node (lf 137455329968348) (lf 7969876220142187741192) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 990879889489035404) (lf 136349911810076) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1414162721943142426) (lf 8486484153190006341676) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287348809) (lf 1130500273559961622) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211553) (lf 7231799298206673846292) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000343173) (lf 3277145) (lf 7231952421693516349462) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 13422690376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377215173) (lf 981886980462428218) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676963) (lf 1130522266074546232) (lf 15906676963) (lf 15906676963))) (node (node (lf 385055) (lf 14630871130) (lf 7305703376888051138596) (lf 385055)) (node (lf 7449485359) (lf 810733702350274588) (lf 7449485359) (lf 7449485359)) (node (lf 99740291179273090748661770) (lf 116555749605460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 693629115714191368) (lf 974899) (lf 974899))) (node (node (lf 10256777031044682629126) (lf 109960491827272) (lf 8781532985775163473976) (lf 10256777031044682629126)) (node (lf 31339772698647) (lf 1026932871938015272) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698602707) (lf 1130507969201946632) (lf 14698602707) (lf 14698602707)) (node (lf 3187075) (lf 6493920523659648335884) (lf 3187075) (lf 3187075))) (node (node (lf 12819095707) (lf 98967589650476) (lf 12819095707) (lf 12819095707)) (node (lf 69823216705583) (lf 837768494254080052) (lf 69823216705583) (lf 69823216705583)) (node (lf 136903762043081) (lf 1130511268944838682) (lf 136903762043081) (lf 136903762043081)) (node (lf 3244331) (lf 7010483405318030360596) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1237127) (lf 3457381) (lf 7231844337501482516506) (lf 1237127)) (node (lf 31338833174537) (lf 136353669906516) (lf 31338833174537) (lf 31338833174537)) (node (lf 56630687899719) (lf 981890278997311552) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911047) (lf 134703462727750) (lf 16040911047) (lf 16040911047))) (node (node (lf 2214731789) (lf 810733704162213916) (lf 8781415882289246978086) (lf 2214731789)) (node (lf 62125695672337) (lf 8412724189696705167388) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832738507) (lf 1008926171754922074) (lf 14832738507) (lf 14832738507)) (node (lf 1859795) (lf 738665111987978248) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 119856096477274) (lf 1071965570348073030) (lf 50031738724379)) (node (lf 100617327796375) (lf 125352782102568) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510599237829) (lf 1130493675819008012) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260681) (lf 6789095450437302304780) (lf 3260681) (lf 3260681))) (node (node (lf 123708011454609) (lf 116560312827956) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356228129) (lf 8043618185729653817398) (lf 35738356228129) (lf 35738356228129)) (node (lf 1126020867820241098) (lf 1130514567882424352) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3359031) (lf 6789149498030877360148) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 909808494898135060) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 12214730806) (lf 15235113123) (lf 15235113123)) (node (lf 5570617411) (lf 1008906379606097974) (lf 5570617411) (lf 5570617411)) (node (lf 69825364451359) (lf 1103490771497566246) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 352267) (lf 3187075) (lf 1071941381092261914) (lf 352267)) (node (lf 94569476931722) (lf 126459138850916) (lf 94569476931722) (lf 94569476931722)) (node (lf 1477229061188665412) (lf 963880279876485192) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 15906676941) (lf 5682263782215928414216) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 837764092583575559) (lf 7969885243834116915238) (lf 10403094675)) (node (lf 12550840499) (lf 98963563118632) (lf 12550840499) (lf 12550840499)) (node (lf 7449862223) (lf 125351842627684) (lf 7449862223) (lf 7449862223)) (node (lf 16577650871) (lf 7453277314084833198088) (lf 16577650871) (lf 16577650871))) (node (node (lf 1279038238836817932) (lf 98966515908636) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115288719541) (lf 8043618180232095678508) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415255) (lf 1130507970007253012) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227927) (lf 6789167508031340363788) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7969732112650693017622) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 125357211287616) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 864793391492759610) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 1130507971886301232) (lf 7181492323) (lf 7181492323))) (node (node (lf 7526974222789667537028) (lf 12214919222) (lf 7305793446681575456800) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 918820090991149084) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777865) (lf 8412724216084984234060) (lf 1777865) (lf 1777865)) (node (lf 69826438324271) (lf 6789077433839769534472) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516339626117) (lf 100064887128118) (lf 7969849220534656024624) (lf 99516339626117)) (node (lf 101716973740197) (lf 981890277923356712) (lf 101716973740197) (lf 101716973740197)) (node (lf 113263389507728) (lf 1130484879457419272) (lf 113263389507728) (lf 113263389507728)) (node (lf 69826438225983) (lf 891787499318853640) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228128799) (lf 12482723880) (lf 4228128799) (lf 4228128799)) (node (lf 1126004372998078634) (lf 1026915281496997932) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66526963769429) (lf 1103490770423824406) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195173) (lf 6051225691885624573972) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 855766398881218582) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 117661435084876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311429) (lf 1026922978078392378) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 1130512370872401982) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187979) (lf 15436177510) (lf 7231952429390097743908) (lf 1187979)) (node (lf 4228243495) (lf 7527109337371195686940) (lf 4228243495) (lf 4228243495)) (node (lf 120410416455883) (lf 981902373625217110) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023669) (lf 6789122469836043321352) (lf 2023669) (lf 2023669))) (node (node (lf 100615985488019) (lf 116557293158484) (lf 8781541992974418231352) (lf 100615985488019)) (node (lf 65425170161703) (lf 116556688949288) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569875) (lf 1130512367248523272) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 7305577262904345001996) (lf 3252619) (lf 3252619))) (node (node (lf 53328528777233) (lf 116559775957036) (lf 53328528777233) (lf 53328528777233)) (node (lf 96114251522628260181950494) (lf 981883682330198068) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 136904298930377) (lf 1130522264061280282) (lf 136904298930377) (lf 136904298930377)) (node (lf 3375405) (lf 7969714097152671875092) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40134925950981) (lf 3408231) (lf 7231862351899992031258) (lf 40134925950981)) (node (lf 31339370061833) (lf 125358687682646) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821735768226848774) (lf 1035933474525855808) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15503777959) (lf 138002266046538) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288604689) (lf 85769020735495) (lf 7969786164642314584102) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 1035913684658733084) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121509793849485) (lf 119854284488794) (lf 121509793849485) (lf 121509793849485)) (node (lf 2040053) (lf 7010510420318724866056) (lf 2040053) (lf 2040053))) (node (node (lf 85232590831888008332066826) (lf 123154631360608) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7010591510958326464662) (lf 7517061160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 1130504670935449612) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195149) (lf 7453178237092054122508) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880453079184) (lf 125356405981236) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35737953509409) (lf 837769594705231926) (lf 35737953509409) (lf 35737953509409)) (node (lf 1126020317460381850) (lf 1130496975964553252) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522871) (lf 7969741118750436147220) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 7969786154746709934100) (lf 155653)) (node (lf 2886000675) (lf 12080627764) (lf 2886000675) (lf 2886000675)) (node (lf 106115691323553) (lf 864791192469504054) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305045) (lf 1103490771363348516) (lf 15101305045) (lf 15101305045))) (node (node (lf 9740205152082650513412) (lf 3285391) (lf 7969741122048971030554) (lf 9740205152082650513412)) (node (lf 32438747504683) (lf 14362329174) (lf 32438747504683) (lf 32438747504683)) (node (lf 127008023109831) (lf 1116998268758130752) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 5460866824533992112136) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715081) (lf 94567328481320) (lf 7453313359374526644262) (lf 10805715081)) (node (lf 105564995944592) (lf 810742494416699432) (lf 105564995944592) (lf 105564995944592)) (node (lf 14832738445) (lf 1026943867859796064) (lf 14832738445) (lf 14832738445)) (node (lf 8121147479) (lf 747672311242735624) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868947) (lf 1117019160754192486) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653868811560468630) (lf 6862999537914772619308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 1130514566540247052) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 7010483400919983849484) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597573) (lf 3227975) (lf 7010456384819777716246) (lf 1597573)) (node (lf 55528357437477) (lf 116560715481146) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624713411) (lf 1035927978309894198) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1130534359494672422) (lf 1843297) (lf 1843297))) (node (node (lf 1663115) (lf 112159246352395) (lf 6789149504627947126816) (lf 1663115)) (node (lf 26941055131685) (lf 15435956326) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 9150593976835685220424) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574827) (lf 6789068426640514777096) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161207443) (lf 981879286095626284) (lf 7231952432688632627242) (lf 14161207443)) (node (lf 12282388627) (lf 981884780365135912) (lf 12282388627) (lf 12282388627)) (node (lf 16040714443) (lf 1117019159479009382) (lf 16040714443) (lf 16040714443)) (node (lf 16711884985) (lf 7231952413996934955016) (lf 16711884985) (lf 16711884985))) (node (node (lf 88521223348365) (lf 117658213859356) (lf 88521223348365) (lf 88521223348365)) (node (lf 1116998273120780468) (lf 9150449846254446313516) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9076770979996205891734) (lf 137998642167828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195163) (lf 7231952416195958210572) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 7305658333195195957270) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 12885934144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 8043735281518988918842) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 1130522265537675312) (lf 15504007331) (lf 15504007331))) (node (node (lf 253969) (lf 13422878792) (lf 7305658340891777351716) (lf 253969)) (node (lf 1062946280693907620) (lf 7527046286976412385308) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 50033081294923) (lf 1008922872280514644) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958118) (lf 5903651732698609958920) (lf 1958118) (lf 1958118))) (node (node (lf 954848892909928580) (lf 981886982677020730) (lf 891809489551409200) (lf 954848892909928580)) (node (lf 1098979476296319124) (lf 105561572507688) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5839167571) (lf 1130493675550572552) (lf 5839167571) (lf 5839167571)) (node (lf 991345) (lf 1071931485487611912) (lf 991345) (lf 991345))) (node (node (lf 4228112407) (lf 15033172008) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 1116987273641803820) (lf 1564735) (lf 1564735)) (node (lf 12691900403601495457864) (lf 1130491477735243802) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3309863) (lf 7305604288900155785236) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3277151) (lf 7969885235038023893014) (lf 7231862348606289805445)) (node (lf 126456052375686) (lf 117661971955796) (lf 126456052375686) (lf 126456052375686)) (node (lf 8412670170696942895236) (lf 102263037968442) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 1103490773510832196) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695883) (lf 917515) (lf 7969885242734605287460) (lf 1695883)) (node (lf 35737416622121) (lf 900805695837372444) (lf 35737416622121) (lf 35737416622121)) (node (lf 981897982156300426) (lf 9150593984532266614870) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056439) (lf 6493992579054663139336) (lf 2056439) (lf 2056439))) (node (node (lf 963870385950048390) (lf 117656804786262) (lf 1071957873766678584) (lf 963870385950048390)) (node (lf 93696104730989123407757334) (lf 119853881704488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1531272257522515988) (lf 137997836861448) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3350935) (lf 6051207673089068548108) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225552) (lf 11543593004) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 864796144299327646) (lf 98963563561012) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1117015867454554312) (lf 1130496975696117792) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260721) (lf 6789140490831622602772) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548871) (lf 3244351) (lf 828743701605318676) (lf 548871)) (node (lf 11476967587) (lf 112162400469046) (lf 11476967587) (lf 11476967587)) (node (lf 106115624206496) (lf 954863184077553718) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832803997) (lf 1130534359360454692) (lf 14832803997) (lf 14832803997))) (node (node (lf 900799099506311300) (lf 3482023) (lf 8781415875692177211418) (lf 900799099506311300)) (node (lf 58827831894059) (lf 14630764634) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486466157489772093574) (lf 8265096218100487585864) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16711983305) (lf 6272523563778688778248) (lf 16711983305) (lf 16711983305))) (node (node (lf 1319057) (lf 109960491499560) (lf 7305766428382346068006) (lf 1319057)) (node (lf 12886352016) (lf 1035922479140667432) (lf 12886352016) (lf 12886352016)) (node (lf 8707854107422429315212) (lf 1035951068054077536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798647) (lf 7305676339897124077576) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618171440365453450) (lf 136348770959466) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279136297) (lf 810742499382820908) (lf 66524279136297) (lf 66524279136297)) (node (lf 47834326425623) (lf 1130488178797658132) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293455) (lf 7969714092754625363980) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3408201) (lf 7969714098252183502870) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 12483117114) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 7527136375461634375738) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 1130511270018580522) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 81000833945388945089052676) (lf 327691) (lf 7305703374689027883040) (lf 81000833945388945089052676)) (node (lf 1351106279510458404) (lf 16643981418) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14564270279) (lf 1035937873914544200) (lf 14564270279) (lf 14564270279)) (node (lf 62129856897103) (lf 7969660047360073564168) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1220629) (lf 1116987274916986924) (lf 882798991761768490) (lf 1220629)) (node (lf 1482805) (lf 864793387331960872) (lf 1482805) (lf 1482805)) (node (lf 15101190345) (lf 1117019159881777254) (lf 15101190345) (lf 15101190345)) (node (lf 2056429) (lf 828737104535552008) (lf 2056429) (lf 2056429))) (node (node (lf 990879889489084564) (lf 126454307012636) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34638576050203) (lf 8412679162496524402732) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 1130493676490096662) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326235) (lf 5682272796012252938260) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 7305703369191469744150) (lf 4630683653)) (node (lf 30239724216359) (lf 123158724870216) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377182403) (lf 963872583295090746) (lf 125908377182403) (lf 125908377182403)) (node (lf 195719848542244) (lf 1103489673193881656) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 385035) (lf 14362402902) (lf 7969759141945038684196) (lf 385035)) (node (lf 3288719403) (lf 774704905331245084) (lf 3288719403) (lf 3288719403)) (node (lf 58829979639883) (lf 1035944469642133588) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040902862) (lf 6789095448238279049224) (lf 16040902862) (lf 16040902862))) (node (node (lf 954862087519248516) (lf 963875882433953856) (lf 7453367412465659838520) (lf 954862087519248516)) (node (lf 1499191) (lf 109958679560232) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 1130500272620437512) (lf 14698586323) (lf 14698586323)) (node (lf 925761) (lf 6051198665889813790732) (lf 925761) (lf 925761))) (node (node (lf 10805829783) (lf 917544) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956087) (lf 1116987274044571692) (lf 69823350956087) (lf 69823350956087)) (node (lf 136903762043093) (lf 1130500273828397082) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522857) (lf 6051252713483388846100) (lf 3522857) (lf 3522857)))) (node (node (node (lf 319495) (lf 3514795) (lf 6125039693076896153626) (lf 319495)) (node (lf 22542605918217) (lf 126458065109076) (lf 22542605918217) (lf 22542605918217)) (node (lf 47833655337027) (lf 954868681635692608) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040911075) (lf 1130534361507938372) (lf 16040911075) (lf 16040911075))) (node (node (lf 927828394321723526) (lf 1106046) (lf 1071946878650400804) (lf 927828394321723526)) (node (lf 62125695672361) (lf 8486484144393913319452) (lf 62125695672361) (lf 62125695672361)) (node (lf 42336231399437) (lf 117656200757334) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 7305649318299359805448) (lf 2056419) (lf 2056419))) (node (node (lf 32437673631771) (lf 1035947770391609434) (lf 891820484667686980) (lf 32437673631771)) (node (lf 101717107859607) (lf 123153758814248) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530437) (lf 1130485979237498892) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178761) (lf 6051225687487578062860) (lf 3178761) (lf 3178761))) (node (node (lf 106113677893777) (lf 100067638165556) (lf 106113677893777) (lf 106113677893777)) (node (lf 105015844192414) (lf 7084387493895012302902) (lf 105015844192414) (lf 105015844192414)) (node (lf 1558297154224275482) (lf 1130511269347491872) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473717) (lf 738671709057744916) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 882786897133862932) (lf 286739)) (node (lf 12013854883) (lf 125356540198966) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 981884781439172662) (lf 4765294659) (lf 4765294659)) (node (lf 53332690001999) (lf 1130504672680280102) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1138699) (lf 3375481) (lf 855768597904474138) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 15033303136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 40136939708425) (lf 8265105225299742343240) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644866248) (lf 7305541231908302716936) (lf 16644866248) (lf 16644866248))) (node (node (lf 1812111379) (lf 126450682626059) (lf 7969876236634862157862) (lf 1812111379)) (node (lf 3959857203) (lf 94566456066088) (lf 3959857203) (lf 3959857203)) (node (lf 7449731147) (lf 123153758945376) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 7010555456314998652936) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236557) (lf 136348771008632) (lf 18143888236557) (lf 18143888236557)) (node (lf 66524816023593) (lf 8412535047308448284716) (lf 66524816023593) (lf 66524816023593)) (node (lf 119311441748119) (lf 1130496974890811412) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227925) (lf 6789149493632830849036) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3244363) (lf 6493992586751244533782) (lf 1335443)) (node (lf 99517413499013) (lf 116561118134336) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 8486367067296275890234) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 138000118562858) (lf 1859683) (lf 1859683))) (node (node (lf 112711552835717) (lf 11543863340) (lf 7969822190140798730272) (lf 112711552835717)) (node (lf 95119232770189) (lf 16644030584) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490495625) (lf 954875278302806092) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833871) (lf 6051207670890045292552) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 99516339626131) (lf 98965375549492) (lf 7453313364872084783152) (lf 99516339626131)) (node (lf 11363446580124630417428) (lf 102262098051112) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15101141137) (lf 136347898544240) (lf 15101141137) (lf 15101141137)) (node (lf 8523735135) (lf 882780300064096264) (lf 8523735135) (lf 8523735135))) (node (node (lf 1302559) (lf 10470015004) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 981879283881033772) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769431) (lf 1130504671606538262) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244321) (lf 7305586274501646270484) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074084997) (lf 3342681) (lf 7305739397988488773654) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 136352864600136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 981886980865081402) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789637) (lf 138001058086968) (lf 15369789637) (lf 15369789637))) (node (node (lf 647199) (lf 15033491552) (lf 7453277329477995986980) (lf 647199)) (node (lf 3154468903) (lf 7084369465202851627036) (lf 3154468903) (lf 3154468903)) (node (lf 99740291233317385855918090) (lf 116556689129556) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 6051252706886319079432) (lf 811091) (lf 811091))) (node (node (lf 10256777044238822162438) (lf 981896878281670732) (lf 7453376419664914595896) (lf 10256777044238822162438)) (node (lf 34638307680295) (lf 112157702848552) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430134467) (lf 1103489669972656136) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 6789068428839538032652) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 102266124582956) (lf 12819095703) (lf 12819095703)) (node (lf 96111964126363120197550110) (lf 864790091615698996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709622493385) (lf 1103490770692259866) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260715) (lf 7231844334202947633172) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1368199) (lf 3506533) (lf 7305631313796454940698) (lf 1368199)) (node (lf 31339370061861) (lf 14228111444) (lf 31339370061861) (lf 31339370061861)) (node (lf 98530627489893313900199942) (lf 981890280339488832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 138001997611078) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473613) (lf 837755301926486044) (lf 6789194543922755797030) (lf 3288473613)) (node (lf 35737416572945) (lf 1026906485403975708) (lf 35737416572945) (lf 35737416572945)) (node (lf 15906480331) (lf 1035947768177016922) (lf 15906480331) (lf 15906480331)) (node (lf 1859763) (lf 6272640657369000624136) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 1117012563684425818) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 126450951569448) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510599237781) (lf 1130494775330652172) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293449) (lf 7010456379322219577356) (lf 3293449) (lf 3293449))) (node (node (lf 864779649745649808) (lf 117659824472116) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738356162593) (lf 8412553067204515938358) (lf 35738356162593) (lf 35738356162593)) (node (lf 1126020867820241050) (lf 137999447474208) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3408183) (lf 7010510426915794632724) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 972858889681436692) (lf 1106053)) (node (lf 8338730055520019054755) (lf 136351656640566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6644359235) (lf 1026920778115612726) (lf 6644359235) (lf 6644359235)) (node (lf 105784551419033653416149022) (lf 1130512369261789222) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 614411) (lf 3219847) (lf 6125057710773940551712) (lf 614411)) (node (lf 102266125508746) (lf 15301689444) (lf 102266125508746) (lf 102266125508746)) (node (lf 1477229061188665352) (lf 8486484168583169130568) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 15906676909) (lf 5903624711100845686792) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 864785690750451719) (lf 891803991993270310) (lf 12013707411)) (node (lf 12148170915) (lf 98964502642728) (lf 12148170915) (lf 12148170915)) (node (lf 1695947) (lf 1117018059967430756) (lf 1695947) (lf 1695947)) (node (lf 2039929) (lf 7969786148149640167432) (lf 2039929) (lf 2039929))) (node (node (lf 1279039888305586188) (lf 100066027552796) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 136901614297269) (lf 837764095804915756) (lf 136901614297269) (lf 136901614297269)) (node (lf 118211661586583) (lf 1103489670777962516) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 7453250294686092181516) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3457357) (lf 6494001593950499291158) (lf 1089541)) (node (lf 810742502000967812) (lf 126456722931776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55530505183301) (lf 900822188511789114) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 1130511270421233712) (lf 15504023779) (lf 15504023779))) (node (node (lf 7527046280383705464964) (lf 12214951990) (lf 882793494203629600) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 981870486713860124) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564270217) (lf 112158642667596) (lf 14564270217) (lf 14564270217)) (node (lf 69826438291535) (lf 7231799291609604079624) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108525670533) (lf 100064887177270) (lf 7305793455477668479024) (lf 117108525670533)) (node (lf 101716973740181) (lf 1026926274868150312) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159128408208) (lf 1103464381204840456) (lf 123159128408208) (lf 123159128408208)) (node (lf 1040505) (lf 7969903241739952013320) (lf 1040505) (lf 1040505))) (node (node (lf 6375612447) (lf 12885426216) (lf 6375612447) (lf 6375612447)) (node (lf 1126004372998078618) (lf 1035922479409578028) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66526426865737) (lf 1130512368188047382) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162407) (lf 6125012668180596998164) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 7305793441184017317910) (lf 13221601413)) (node (lf 127005875298467) (lf 125358016593996) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377182341) (lf 1035930175990972474) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676901) (lf 1130514569895690302) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187975) (lf 1106026) (lf 7305739405685070168100) (lf 1187975)) (node (lf 7449468967) (lf 8043618171436002656284) (lf 7449468967) (lf 7449468967)) (node (lf 120410282221763) (lf 981902374027870294) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056437) (lf 7305631303900850290696) (lf 2056437) (lf 2056437))) (node (node (lf 118209782145171) (lf 116557561593940) (lf 7969903268128231079992) (lf 118209782145171)) (node (lf 65424633159703) (lf 117654858416168) (lf 65424633159703) (lf 65424633159703)) (node (lf 8043744303020015894674) (lf 1130514566271811592) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260675) (lf 7453151215494289850380) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293661) (lf 117659287601196) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405495) (lf 8412724202890844700724) (lf 106115691405495) (lf 106115691405495)) (node (lf 9150593986187843240136) (lf 137999044821018) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3457325) (lf 720657310548230164) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134926016521) (lf 3424615) (lf 6272640667264605274138) (lf 40134926016521)) (node (lf 10920724719606218145828) (lf 126458199326806) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98531217821735768159698950) (lf 1035933474928508992) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 1130534361910591562) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9731940489) (lf 85771235967004) (lf 8781442903887011250214) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 85769424027676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 130305886871693) (lf 119855224012890) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007269) (lf 7231871349203642138632) (lf 2007269) (lf 2007269))) (node (node (lf 85232590957989897477251082) (lf 1117015862219309152) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653869361651925158) (lf 8456585256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 1130507969470382092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244301) (lf 7969687071156861091852) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453062800) (lf 126455917625396) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4362477601) (lf 7527136373262611120182) (lf 4362477601) (lf 4362477601)) (node (lf 15101305051) (lf 1130500274499485732) (lf 15101305051) (lf 15101305051)) (node (lf 3178809) (lf 747678908312502292) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 7231952420594004721684) (lf 286725)) (node (lf 3422871587) (lf 102266795671606) (lf 3422871587) (lf 3422871587)) (node (lf 106115288670369) (lf 8412634131997808754742) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305037) (lf 1130512369127571492) (lf 15101305037) (lf 15101305037))) (node (node (lf 9740205152083120300038) (lf 3309935) (lf 747682206847385626) (lf 9740205152083120300038)) (node (lf 58827026571307) (lf 123159932829786) (lf 58827026571307) (lf 58827026571307)) (node (lf 7896134315035445444742) (lf 105561572900928) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711999717) (lf 5682227753418909384712) (lf 16711999717) (lf 16711999717))) (node (node (lf 11879456905) (lf 100059182333963) (lf 7969822193439333613606) (lf 11879456905)) (node (lf 12886352044) (lf 819749693805658152) (lf 12886352044) (lf 12886352044)) (node (lf 15906480269) (lf 9150612004428334268512) (lf 15906480269) (lf 15906480269)) (node (lf 8523800663) (lf 8781397851398063046664) (lf 8523800663) (lf 8523800663))) (node (node (lf 6862900449933387776138) (lf 126452897923174) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515577) (lf 8043591158634331406380) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 137998105296908) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 7231844329804901122060) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138823) (lf 3260743) (lf 693636812295585814) (lf 1138823)) (node (lf 55528894308389) (lf 117660227125306) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161584323) (lf 100063075188790) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 1130500274902138922) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155085) (lf 10470088732) (lf 7305658338692754096160) (lf 1155085)) (node (lf 26941055131661) (lf 136354877866086) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270279) (lf 1008916276150272072) (lf 14564270279) (lf 14564270279)) (node (lf 62129856929871) (lf 7010429355525432049672) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013756563) (lf 1026915282100977708) (lf 7305739408983605051434) (lf 12013756563)) (node (lf 12550824099) (lf 1026920777309929512) (lf 12550824099) (lf 12550824099)) (node (lf 16040714439) (lf 126452293779558) (lf 16040714439) (lf 16040714439)) (node (lf 1121531563521802424) (lf 7305739390291907379208) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 121506840682637) (lf 119857237147676) (lf 121506840682637) (lf 121506840682637)) (node (lf 136351858475188) (lf 864785694911365164) (lf 136351858475188) (lf 136351858475188)) (node (lf 1108004270018969750) (lf 1130534358286712852) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3244315) (lf 7305739392490930634764) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 7969741119849947774998) (lf 1409392645)) (node (lf 1026919682631049348) (lf 112163608428616) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111478853827) (lf 954865382698156090) (lf 117111478853827) (lf 117111478853827)) (node (lf 1035953273856082082) (lf 138000521216048) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 385041) (lf 13422362635) (lf 7969741127546529169444) (lf 385041)) (node (lf 1062946280693907596) (lf 7895981168451274506268) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 50032947060803) (lf 9150593983432754987092) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040902862) (lf 6051225685288554807304) (lf 16040902862) (lf 16040902862))) (node (node (lf 954862087519248530) (lf 102263642112058) (lf 972874282844225584) (lf 954862087519248530)) (node (lf 9002839869819446395028) (lf 918844280247222312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107603027) (lf 1103473177297993736) (lf 6107603027) (lf 6107603027)) (node (lf 991329) (lf 5534689831825006821388) (lf 991329) (lf 991329))) (node (node (lf 6375596055) (lf 15301640232) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244535) (lf 94566456573996) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691900407449987498056) (lf 1130493676758532122) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326247) (lf 7453178241490100633620) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3293535) (lf 891795195900248086) (lf 1105927)) (node (lf 1035927981061849222) (lf 119860995244116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172895966150788) (lf 1116994970223247418) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012121219142) (lf 1103500669115629636) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1302663) (lf 1138800) (lf 891802892481642532) (lf 1302663)) (node (lf 62125695688745) (lf 7896161312436369653788) (lf 62125695688745) (lf 62125695688745)) (node (lf 981896882577490058) (lf 1008923972731666518) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023651) (lf 6789140484234552836104) (lf 2023651) (lf 2023651))) (node (node (lf 963870386419851398) (lf 117656200593419) (lf 882809986878046270) (lf 963870386419851398)) (node (lf 101717107957927) (lf 119854284357672) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544182333624451366932) (lf 1130534357481406472) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3416479) (lf 6272568601973985820684) (lf 3416479) (lf 3416479))) (node (node (lf 106113677910173) (lf 11543642156) (lf 106113677910173) (lf 106113677910173)) (node (lf 105565935583414) (lf 1116991671688314932) (lf 105565935583414) (lf 105565935583414)) (node (lf 1794139) (lf 1130500274231050272) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 7010501419716539875348) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3277119) (lf 8781478922788425629716) (lf 155659)) (node (lf 12013838499) (lf 116560447045686) (lf 12013838499) (lf 12013838499)) (node (lf 869299194036617376) (lf 963870384271835190) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14832738461) (lf 1130496976098770982) (lf 14832738461) (lf 14832738461))) (node (node (lf 109960357789828) (lf 3359091) (lf 7231952423892539605018) (lf 109960357789828)) (node (lf 90067113590792198824411146) (lf 125359358771296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486466157489704943750) (lf 954873079682203720) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16644882660) (lf 6493884492663606050824) (lf 16644882660) (lf 16644882660))) (node (node (lf 1450129) (lf 112159514787880) (lf 7969849215037097885734) (lf 1450129)) (node (lf 105564995944592) (lf 94565113888808) (lf 105564995944592) (lf 105564995944592)) (node (lf 1695823) (lf 123152819372128) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 7969759126551875895304) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618172539877081226) (lf 9329164394) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35737953542185) (lf 6863008545114027376684) (lf 35737953542185) (lf 35737953542185)) (node (lf 52232641372183) (lf 1130491477332590612) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 6493992581253686394892) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3457353) (lf 720658410059857942) (lf 1204363)) (node (lf 99517413499043) (lf 12483166266) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235342531) (lf 7896071256936496496698) (lf 15235342531) (lf 15235342531)) (node (lf 15101304993) (lf 1130512369530224682) (lf 15101304993) (lf 15101304993))) (node (node (lf 81000834017446539126980612) (lf 1138728) (lf 7969786161343779700768) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 1032298) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502125705) (lf 109959619362888) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856897071) (lf 666607517949919240) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801187861) (lf 918833289358835764) (lf 7969885246033140170794) (lf 46732801187861)) (node (lf 31339638464533) (lf 981886979388424232) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101173961) (lf 136347495825514) (lf 15101173961) (lf 15101173961)) (node (lf 2056413) (lf 8781478916191355863048) (lf 2056413) (lf 2056413))) (node (node (lf 990879889489084556) (lf 10469851164) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1414164371814629418) (lf 963864886713696300) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 48934106603593) (lf 1130494776001740822) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490077) (lf 6051207677487115059220) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3178841) (lf 7969786155846221561878) (lf 4630814725)) (node (lf 56628540153895) (lf 125357748158536) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111747322053) (lf 8265123232001670463546) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603336999258325028) (lf 1130512370469748792) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 253959) (lf 14362435670) (lf 6789194542823244169252) (lf 253959)) (node (lf 3288719399) (lf 774704906270769180) (lf 3288719399) (lf 3288719399)) (node (lf 58829979607107) (lf 1035944470044786772) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584210993) (lf 7010456377123196321800) (lf 7584210993) (lf 7584210993))) (node (node (lf 1237015) (lf 105561572507659) (lf 7969876246530466807864) (lf 1237015)) (node (lf 34638441930791) (lf 109959619084328) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916739) (lf 1103483072902791176) (lf 14295916739) (lf 14295916739)) (node (lf 794689) (lf 6124985642184786214924) (lf 794689) (lf 794689))) (node (node (lf 12819112095) (lf 16643981352) (lf 12819112095) (lf 12819112095)) (node (lf 69823350956079) (lf 8412535051706494795828) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709622509769) (lf 1130504671874973722) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162411) (lf 6125039689778361270292) (lf 3162411) (lf 3162411)))) (node (node (node (lf 581639) (lf 3375461) (lf 6789122479731647971354) (lf 581639)) (node (lf 31339370061863) (lf 14227947604) (lf 31339370061863) (lf 31339370061863)) (node (lf 47834058006599) (lf 954868682575216704) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007367) (lf 1130514570432561222) (lf 15504007367) (lf 15504007367))) (node (node (lf 1187857) (lf 1032203) (lf 6494019617145101828134) (lf 1187857)) (node (lf 35737416605713) (lf 981870487788011548) (lf 35737416605713) (lf 35737416605713)) (node (lf 182524098199620) (lf 117656200806486) (lf 182524098199620) (lf 182524098199620)) (node (lf 2056403) (lf 7453223270889304653832) (lf 2056403) (lf 2056403))) (node (node (lf 32437539397651) (lf 119853881704455) (lf 972885277960503364) (lf 32437539397651)) (node (lf 135802102669479) (lf 125351842578472) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530389) (lf 1130488178260787212) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211529) (lf 6125012663782550487052) (lf 3211529) (lf 3211529))) (node (node (lf 123705863938193) (lf 105565196386356) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581121) (lf 7527109351664846848054) (lf 1581121) (lf 1581121)) (node (lf 1558295504352788506) (lf 1103490771094913056) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506485) (lf 6272640663966070390804) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 7969885233938512265236) (lf 548883)) (node (lf 15235080355) (lf 126456051843126) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 981884782781349942) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701911) (lf 1130507971215212582) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 106507) (lf 3449251) (lf 882790195668746266) (lf 106507)) (node (lf 102815948431523) (lf 136354475212896) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166964745) (lf 963880278936961096) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 7969624018563054534664) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812127763) (lf 9329049640) (lf 882796792738512934) (lf 1812127763)) (node (lf 3959873587) (lf 819754091852234792) (lf 3959873587) (lf 3959873587)) (node (lf 6375989319) (lf 1117015861346893920) (lf 6375989319) (lf 6375989319)) (node (lf 16577781975) (lf 7231916385199915925512) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 10469310492) (lf 15944730714125) (lf 15944730714125)) (node (lf 11511056563710617616424) (lf 819749698637578284) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 135804250415303) (lf 1130500273425743892) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162391) (lf 7305658327697637818380) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3260747) (lf 7231862349700968775702) (lf 1597587)) (node (lf 125906229502117) (lf 117660629778496) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336097181763) (lf 864793390150582330) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913040483) (lf 1130534359763107882) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552966797) (lf 12080701492) (lf 7305766425083811184672) (lf 112711552966797)) (node (lf 130303739125925) (lf 774704900767809564) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564270277) (lf 954875278705459276) (lf 14564270277) (lf 14564270277)) (node (lf 61030076833839) (lf 6124994647185017716744) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 117108525670547) (lf 1116991672963498036) (lf 7969822198936891752496) (lf 117108525670547)) (node (lf 1387137825643986964) (lf 102263037575208) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123159128408264) (lf 1130480481410842632) (lf 123159128408264) (lf 123159128408264)) (node (lf 8523735103) (lf 7453376393276635529224) (lf 8523735103) (lf 8523735103))) (node (node (lf 2214846491) (lf 11543085096) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 8412724198492798189612) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882121) (lf 1130507970141470742) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277089) (lf 7969669061156398088212) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 7969822184643240591382) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 13422805064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 981886981804605498) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789605) (lf 1130534360702631992) (lf 15369789605) (lf 15369789605))) (node (node (lf 647215) (lf 15033524320) (lf 7969786163542802956324) (lf 647215)) (node (lf 4228243499) (lf 819740901202378780) (lf 4228243499) (lf 4228243499)) (node (lf 99740291233317385788735498) (lf 116556689178708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 6125039683181291503624) (lf 811059) (lf 811059))) (node (node (lf 10256777044239291965446) (lf 112159515082828) (lf 7969885253729721565240) (lf 10256777044239291965446)) (node (lf 30239992635415) (lf 1026937269984591912) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 1130511267736879112) (lf 14430134419) (lf 14430134419)) (node (lf 3219847) (lf 7010429357724455305228) (lf 3219847) (lf 3219847))) (node (node (lf 855771900802187414) (lf 105564659515436) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 96114251527134608856825886) (lf 900818889976905780) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 136904298930389) (lf 1130512368456482842) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309867) (lf 7305631310497920057364) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3539301) (lf 7453205266386399789082) (lf 1630343)) (node (lf 26940786647049) (lf 119861129461846) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217785703672605851654) (lf 8412724209487914467392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 1130534361642156102) (lf 16577781959) (lf 16577781959))) (node (node (lf 2214731785) (lf 918820095219302428) (lf 7305703377987562766374) (lf 2214731785)) (node (lf 62126769446953) (lf 1035913683316555804) (lf 62126769446953) (lf 62126769446953)) (node (lf 13758980237) (lf 1035947768579670106) (lf 13758980237) (lf 13758980237)) (node (lf 1728691) (lf 6494001586253917896712) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 119855828156506) (lf 50031738707987) (lf 50031738707987)) (node (lf 135802505322663) (lf 126451354222632) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307415701) (lf 1130496974353940492) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 7231817308207136849932) (lf 3326217) (lf 3326217))) (node (node (lf 1008894837821505680) (lf 119858847760436) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4362592305) (lf 8486340043499488362550) (lf 4362592305) (lf 4362592305)) (node (lf 1126020867820175514) (lf 1130534359092019232) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3424567) (lf 7231871355800711905300) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 6051225692985136201750) (lf 1138821)) (node (lf 1351717) (lf 12214845494) (lf 1351717) (lf 1351717)) (node (lf 5570650179) (lf 1026920779055136822) (lf 5570650179) (lf 5570650179)) (node (lf 105785658228184424664121374) (lf 1130514568285077542) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1155211) (lf 3416479) (lf 6493992592248802672672) (lf 1155211)) (node (lf 837764100167843978) (lf 15301738596) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1477229061188648968) (lf 981894677043822664) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 15906480301) (lf 6051198663690790535176) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 954857688062918700) (lf 8781623047872106397734) (lf 14161191059)) (node (lf 12148170899) (lf 837769590141796392) (lf 12148170899) (lf 12148170899)) (node (lf 1695943) (lf 125352782200932) (lf 1695943) (lf 1695943)) (node (lf 1693419988264353848) (lf 792708307516522504) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 88521223397525) (lf 105563585773596) (lf 88521223397525) (lf 88521223397525)) (node (lf 136902151184567) (lf 837764097147093036) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108004270019068102) (lf 1103490770289606676) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3293463) (lf 7969759128750899150860) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3375445) (lf 6789149499130388987926) (lf 872488965)) (node (lf 1026919682631049378) (lf 12885770304) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55531042054213) (lf 8486421110491804434490) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 1103490772168654896) (lf 15369789635) (lf 15369789635))) (node (node (lf 7527046286980976582794) (lf 12483387450) (lf 7453376406470775062560) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 85769423487004) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646729) (lf 8265105231896812109908) (lf 1646729) (lf 1646729)) (node (lf 110620845065368920025317422) (lf 7305586267904576503816) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136348821) (lf 1116992772475125814) (lf 7969876242132420296752) (lf 117110136348821)) (node (lf 99517816152213) (lf 105560230330408) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159128375440) (lf 1130485978969063432) (lf 123159128375440) (lf 123159128375440)) (node (lf 1040497) (lf 909801897828368392) (lf 1040497) (lf 1040497))) (node (node (lf 2080595991) (lf 13422362664) (lf 2080595991) (lf 2080595991)) (node (lf 1126004372998013082) (lf 1035922479812231212) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66526963769417) (lf 1130514567211335702) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211559) (lf 6789095454835348815892) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3162463) (lf 7969876227838769135638) (lf 11074183301)) (node (lf 100066766635142) (lf 126457528238156) (lf 100066766635142) (lf 100066766635142)) (node (lf 8412670172896167502018) (lf 1035930176393625658) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 1130522266477199422) (lf 15369543845) (lf 15369543845))) (node (node (lf 1302673) (lf 868363) (lf 7305793448880598712356) (lf 1302673)) (node (lf 7449600047) (lf 837755299711893532) (lf 7449600047) (lf 7449600047)) (node (lf 120410416439491) (lf 981902374967394390) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007267) (lf 720650713478463496) (lf 2007267) (lf 2007267))) (node (node (lf 118209782210711) (lf 981902375571374166) (lf 909828286107435064) (lf 118209782210711)) (node (lf 93694038668630720082395158) (lf 117655261069352) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 1103500665089097736) (lf 1744981) (lf 1744981)) (node (lf 3285391) (lf 7969660049559096819724) (lf 3285391) (lf 3285391))) (node (node (lf 10625612834976808796176) (lf 119858310889516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691405471) (lf 1008905280094470196) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008925627905638600) (lf 1130534358689366042) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3178801) (lf 6125057704176870785044) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061023700435124228) (lf 3457383) (lf 6789149501329412243482) (lf 9740061023700435124228)) (node (lf 10920724715757726105608) (lf 14362165334) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 118210990497987) (lf 105560633327680) (lf 118210990497987) (lf 118210990497987)) (node (lf 127008828350631) (lf 138003205570648) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715085) (lf 85771236016156) (lf 7010591501604692099110) (lf 10805715085)) (node (lf 91882494649641645491191824) (lf 85770363551772) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14832738501) (lf 1117012562409291866) (lf 14832738501) (lf 14832738501)) (node (lf 2007253) (lf 7305658325498614562824) (lf 2007253) (lf 2007253))) (node (node (lf 85232590957989897410068490) (lf 125353654616164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925142) (lf 136347495825448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 1130511268005314572) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260685) (lf 6051252709085342334988) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 12080463924) (lf 1335331) (lf 1335331)) (node (lf 11806208975238511067168) (lf 8043645207327418089526) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 14832853205) (lf 1130504672546062372) (lf 14832853205) (lf 14832853205)) (node (lf 3277113) (lf 6494019607249497178132) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548869) (lf 3162431) (lf 7305739396888977145876) (lf 548869)) (node (lf 6644097059) (lf 105565330604086) (lf 6644097059) (lf 6644097059)) (node (lf 106115624272048) (lf 8486421108292781178934) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101304989) (lf 1130514568150859812) (lf 15101304989) (lf 15101304989))) (node (node (lf 79174032212100) (lf 3342703) (lf 6789167515727921758234) (lf 79174032212100)) (node (lf 58826892337187) (lf 14630600794) (lf 58826892337187) (lf 58826892337187)) (node (lf 8486430125394151096454) (lf 1116998269160849472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504023753) (lf 5903588682303826657288) (lf 15504023753) (lf 15504023753))) (node (node (lf 1187977) (lf 102263909990440) (lf 828753597209968678) (lf 1187977)) (node (lf 11879678096) (lf 981879282806915112) (lf 11879678096) (lf 11879678096)) (node (lf 121509793800333) (lf 1026943868799320160) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800631) (lf 6494019600652427411464) (lf 8523800631) (lf 8523800631))) (node (node (lf 8043492070650799079562) (lf 126452293746699) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 31339772813353) (lf 8264952087519248678956) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232775720983) (lf 1130534357749841932) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 7305631306099873546252) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3293511) (lf 7231844335302459260950) (lf 1204359)) (node (lf 55528894341157) (lf 119859250413626) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 100064014712886) (lf 15235326147) (lf 15235326147)) (node (lf 6510338081) (lf 1130504672948715562) (lf 6510338081) (lf 6510338081))) (node (node (lf 42334217805837) (lf 10470121500) (lf 7969741125347505913888) (lf 42334217805837)) (node (lf 24741897609229) (lf 15436071014) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646791) (lf 1035937872572366920) (lf 1646791) (lf 1646791)) (node (lf 62129856929839) (lf 7231790284410349322248) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161240211) (lf 94567328989228) (lf 7453313361573549899818) (lf 14161240211)) (node (lf 12550824083) (lf 100062672109608) (lf 12550824083) (lf 12550824083)) (node (lf 13893214409) (lf 1117019159479058534) (lf 13893214409) (lf 13893214409)) (node (lf 2056411) (lf 7453313342881852227592) (lf 2056411) (lf 2056411))) (node (node (lf 121506572181645) (lf 123155772080156) (lf 121506572181645) (lf 121506572181645)) (node (lf 136352328261814) (lf 918828889097732140) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108003719927611542) (lf 1130488178931875862) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277083) (lf 7305793435686459179020) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 6494019608349008805910) (lf 2483134469)) (node (lf 1368103) (lf 116561655005256) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 8043744288718243676218) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 1130534360165761072) (lf 1876069) (lf 1876069))) (node (node (lf 647185) (lf 14228185172) (lf 6789167521225479897124) (lf 647185)) (node (lf 1062944631225090188) (lf 8043555121041219354652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 58829040083011) (lf 1008922873220038740) (lf 58829040083011) (lf 58829040083011)) (node (lf 1958094) (lf 6125012661583527231496) (lf 1958094) (lf 1958094))) (node (node (lf 954862087049461892) (lf 102263910547514) (lf 1071953475720167472) (lf 954862087049461892)) (node (lf 1098977826827436180) (lf 954873077803057192) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6107619411) (lf 1130494775062216712) (lf 6107619411) (lf 6107619411)) (node (lf 991297) (lf 5682263784414951669772) (lf 991297) (lf 991297))) (node (node (lf 6375858207) (lf 15435874344) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956091) (lf 1116987273641852972) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709622509781) (lf 1130494776270176282) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408169) (lf 7969687075554907602964) (lf 3408169) (lf 3408169)))) (node (node (node (lf 73735) (lf 3318163) (lf 1071939182069006358) (lf 73735)) (node (lf 26940786663461) (lf 123159530176596) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172896167501956) (lf 102263038017594) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13208400242012121219110) (lf 134703328510020) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695879) (lf 16644104312) (lf 7969903257133114802212) (lf 1695879)) (node (lf 35737416605737) (lf 8043735265026314502172) (lf 35737416605737) (lf 35737416605737)) (node (lf 981897982089117834) (lf 1035945569556414550) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023635) (lf 7010501413119470108680) (lf 2023635) (lf 2023635))) (node (node (lf 7896026205551422750854) (lf 117657073336406) (lf 7969885257028256448574) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 119855223881768) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531270608053633044) (lf 1103463281961631756) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3482023) (lf 6493929530858903093260) (lf 3482023) (lf 3482023))) (node (node (lf 123705863954589) (lf 136350985551916) (lf 123705863954589) (lf 123705863954589)) (node (lf 105565935583390) (lf 98964503085108) (lf 105565935583390) (lf 105565935583390)) (node (lf 52232909840411) (lf 1130504672277626912) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375413) (lf 7305649324896429572116) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286731) (lf 3309887) (lf 7305793440084505690132) (lf 286731)) (node (lf 15235063971) (lf 117659958689846) (lf 15235063971) (lf 15235063971)) (node (lf 106115221553312) (lf 8265123229802647207990) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690034775) (lf 1130500274633703462) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 109960827576454) (lf 3391859) (lf 7305739400187512029210) (lf 109960827576454)) (node (lf 90068884478223274941366282) (lf 126458870415456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 954873080621727816) (lf 1646665) (lf 1646665)) (node (lf 15436906696) (lf 6789032397843495747592) (lf 15436906696) (lf 15436906696))) (node (node (lf 1204243) (lf 117656804573224) (lf 8781505954281794551846) (lf 1204243)) (node (lf 1466419) (lf 94565516541992) (lf 1466419) (lf 1466419)) (node (lf 5302214727) (lf 123153758896224) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 765686709752250376) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 136348770959472) (lf 1286173) (lf 1286173)) (node (lf 66524816023605) (lf 7084369473998944649260) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038939215151174) (lf 1130493676355878932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178773) (lf 6789140486433576091660) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3162443) (lf 6125057705276382412822) (lf 1335435)) (node (lf 125905692565667) (lf 12483280954) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 8043645209526441345082) (lf 14161633475) (lf 14161633475)) (node (lf 15101272225) (lf 1130514568553513002) (lf 15101272225) (lf 15101272225))) (node (node (lf 81000834017453136196747268) (lf 11543830572) (lf 7231952427191074488352) (lf 81000834017453136196747268)) (node (lf 97318390292621) (lf 16643981424) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270277) (lf 109959619412040) (lf 14564270277) (lf 14564270277)) (node (lf 69826572574799) (lf 8781316786604770230280) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10182836931262867980292) (lf 981883684142137396) (lf 7231952435987167510576) (lf 10182836931262867980292)) (node (lf 1387139475112869924) (lf 1035930175722176552) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 13758963857) (lf 8456634474) (lf 13758963857) (lf 13758963857)) (node (lf 1941725) (lf 7305793433487435923464) (lf 1941725) (lf 1941725))) (node (node (lf 990878240020267148) (lf 10469900316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1414164371814629402) (lf 8412697176895033917484) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426882133) (lf 1130496975025029142) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178785) (lf 6789077440436839301140) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9463472261) (lf 3227993) (lf 792716004097916950) (lf 9463472261)) (node (lf 30239724199971) (lf 13422641224) (lf 30239724199971) (lf 30239724199971)) (node (lf 125907840344261) (lf 8486484160886587736122) (lf 125907840344261) (lf 125907840344261)) (node (lf 195719848296484) (lf 1130514569493037112) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 385031) (lf 14630838362) (lf 7231916400593078714404) (lf 385031)) (node (lf 4228259887) (lf 7527082315773431414812) (lf 4228259887) (lf 4228259887)) (node (lf 99739700883462732043010058) (lf 1035944470984310868) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 202317723713584) (lf 7231817306008113594376) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10256632915856606773254) (lf 109960491778120) (lf 882806688343162936) (lf 10256632915856606773254)) (node (lf 34638441930775) (lf 954875276826345512) (lf 34638441930775) (lf 34638441930775)) (node (lf 14295916691) (lf 1130504670667014152) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 6272559594774731063308) (lf 3162371) (lf 3162371))) (node (node (lf 10671579287) (lf 1032232) (lf 10671579287) (lf 10671579287)) (node (lf 69823216705591) (lf 819754095744565300) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904298930391) (lf 1130507970409906202) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195179) (lf 6789122476433113088020) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122439) (lf 3391845) (lf 7010483408616565243930) (lf 1122439)) (node (lf 26940786663433) (lf 14227996756) (lf 26940786663433) (lf 26940786663433)) (node (lf 56630151028807) (lf 8043744292016778559552) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007335) (lf 1103500669249847366) (lf 15504007335) (lf 15504007335))) (node (node (lf 1140957193) (lf 85771235426332) (lf 6789167522324991524902) (lf 1140957193)) (node (lf 62126769446957) (lf 981870489130188828) (lf 62126769446957) (lf 62126769446957)) (node (lf 13758980293) (lf 1008926170815397978) (lf 13758980293) (lf 13758980293)) (node (lf 2056371) (lf 7969732104954111623176) (lf 2056371) (lf 2056371))) (node (node (lf 50029725442067) (lf 119856096428122) (lf 972886377472131142) (lf 50029725442067)) (node (lf 105015642841255) (lf 1117018059967332392) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112149942421) (lf 1130491476795719692) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 6272586616372495335436) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454621) (lf 109963242962996) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356228145) (lf 7896044233139708969014) (lf 35738356228145) (lf 35738356228145)) (node (lf 120410684874907) (lf 1130512368859136032) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522869) (lf 6494001592850987663380) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548899) (lf 3178821) (lf 891794096388620308) (lf 548899)) (node (lf 12013887651) (lf 12214681654) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 8412724203990356328502) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451415) (lf 1130511269750145062) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 221195) (lf 3473785) (lf 891797394923503642) (lf 221195)) (node (lf 837764100167843978) (lf 15033417824) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48933166948361) (lf 9150548940839411433544) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098538) (lf 630578720930889736) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10134659219) (lf 136348770959400) (lf 8781532975879558823974) (lf 10134659219)) (node (lf 12282405043) (lf 1008905279020367912) (lf 12282405043) (lf 12282405043)) (node (lf 7449731143) (lf 1035953267077333092) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 7305703361494888349704) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 94568469331996) (lf 18143888187405) (lf 18143888187405)) (node (lf 11511308769138242404392) (lf 7084387488397454164012) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 119311441649815) (lf 1130504671472320532) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211543) (lf 7969741114352389636108) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3293515) (lf 7305649325995941199894) (lf 1597603)) (node (lf 125905692565637) (lf 123158187999296) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734143692867) (lf 864793390553235514) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181475939) (lf 1130504673351368752) (lf 7181475939) (lf 7181475939))) (node (node (lf 6346382602072256233604) (lf 12080734260) (lf 7969849211738563002400) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 810733698323644444) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 8412679180088710447180) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438324303) (lf 6493929528659879837704) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117110136283283) (lf 864791188308672523) (lf 8781478938181588418608) (lf 117110136283283)) (node (lf 1387139475112755220) (lf 900825483422728232) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1008919579920498832) (lf 1103463281693196296) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8523604031) (lf 7969885227341442498568) (lf 8523604031) (lf 8523604031))) (node (node (lf 2214846487) (lf 12080021544) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 1008900882987483180) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332425) (lf 1130511268676403222) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178789) (lf 675621314274443284) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 8781478923887937257494) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 116561923440716) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 117111747289221) (lf 1008908579568877626) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 1130511271360757822) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81605370723245044590002182) (lf 15301927012) (lf 792723700679311396) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 819740901605031964) (lf 7449468971) (lf 7449468971)) (node (lf 113813212455107) (lf 1117009264277127252) (lf 113813212455107) (lf 113813212455107)) (node (lf 1666396739890462770) (lf 6493974564656153624584) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517546408279781031942) (lf 1117004867103031372) (lf 891813887597920312) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 116555749425192) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 1103490769484300296) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 7231790286609372577804) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 109962706092076) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608588390430) (lf 963869283820683316) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 136903762026697) (lf 1130514567479771162) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326251) (lf 7453205263087864905748) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3359079) (lf 7969714100451206758426) (lf 1122313)) (node (lf 31338833158153) (lf 123159664394326) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821732469624815622) (lf 1026926275673751616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 1130522267282505802) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288473609) (lf 981870490002604060) (lf 7453277330577507614758) (lf 3288473609)) (node (lf 62125695639569) (lf 1035913683719208988) (lf 62125695639569) (lf 62125695639569)) (node (lf 112713566560397) (lf 1035947769519194202) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 6789149491433807593480) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85231410240267290920763402) (lf 119856096591962) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135801968320663) (lf 126452293746728) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 1130500272888872972) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 7305604284502109274124) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453079196) (lf 123157382692916) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592289) (lf 837769593363054646) (lf 4362592289) (lf 4362592289)) (node (lf 9224362949183415074970) (lf 1130494776941264932) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473719) (lf 7305658332095684329492) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 6125012669280108625942) (lf 1204357)) (node (lf 29139809902627) (lf 105565599039546) (lf 29139809902627) (lf 29139809902627)) (node (lf 6644392003) (lf 1035927976967716918) (lf 6644392003) (lf 6644392003)) (node (lf 105785658228184424395685918) (lf 1130522264866586662) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1269899) (lf 3383707) (lf 7305649331493499338784) (lf 1269899)) (node (lf 102266058326154) (lf 136354743648356) (lf 102266058326154) (lf 102266058326154)) (node (lf 13490512069) (lf 981894678385999944) (lf 13490512069) (lf 13490512069)) (node (lf 130307430383788) (lf 6124985639985762959368) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10403111059) (lf 963864887317676076) (lf 6789194546121779052586) (lf 10403111059)) (node (lf 12550856883) (lf 864791188308672552) (lf 12550856883) (lf 12550856883)) (node (lf 1958095) (lf 1117018060370149476) (lf 1958095) (lf 1958095)) (node (lf 16712130777) (lf 8781442887394336833544) (lf 16712130777) (lf 16712130777))) (node (node (lf 88521223397517) (lf 109961632350236) (lf 88521223397517) (lf 88521223397517)) (node (lf 136902151184565) (lf 8486367059599694495788) (lf 136902151184565) (lf 136902151184565)) (node (lf 972895731106496662) (lf 1130512368053829652) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326231) (lf 6789194529629104635916) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 7010510428015306260502) (lf 1409359877)) (node (lf 1026915284114751620) (lf 12885819456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734143692805) (lf 918836585679126586) (lf 46734143692805) (lf 46734143692805)) (node (lf 15369789603) (lf 1130512369932877872) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046286980775231620) (lf 12886007872) (lf 6494001601647080685604) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 85770363011100) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564270217) (lf 963886876006727764) (lf 14564270217) (lf 14564270217)) (node (lf 110621361578709332299202606) (lf 7969669054559328321544) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117110136283269) (lf 864793387331960843) (lf 882802290296651824) (lf 117110136283269)) (node (lf 101716973625493) (lf 105560632983592) (lf 101716973625493) (lf 101716973625493)) (node (lf 123158994157712) (lf 1130488177992351752) (lf 123158994157712) (lf 123158994157712)) (node (lf 1040481) (lf 972852292611670024) (lf 1040481) (lf 1040481))) (node (node (lf 4228112411) (lf 14227767336) (lf 4228112411) (lf 4228112411)) (node (lf 1126002723126591642) (lf 1035922480751755308) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12691792317210438565960) (lf 137998776385558) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227943) (lf 7010456383720266088468) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3211615) (lf 882787996645490710) (lf 13221666949)) (node (lf 126455045701766) (lf 13691125836) (lf 126455045701766) (lf 126455045701766)) (node (lf 7822338331541218279556) (lf 1035930177333149754) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074083391570215076) (lf 138001460740158) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695889) (lf 1138794) (lf 7969876235535350530084) (lf 1695889)) (node (lf 1450033) (lf 8043645193033766928412) (lf 1450033) (lf 1450033)) (node (lf 8043708269824413548682) (lf 1008923971389489238) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007251) (lf 6125057697579801018376) (lf 2007251) (lf 2007251))) (node (node (lf 819742003734659206) (lf 1035945568885194763) (lf 972878680890736696) (lf 819742003734659206)) (node (lf 93696104730989123407855654) (lf 117656200593448) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 1130522262853320712) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 666609716973174796) (lf 3293443) (lf 3293443))) (node (node (lf 10625756950164884652048) (lf 125355869110316) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691372703) (lf 1008905281033994292) (lf 106115691372703) (lf 106115691372703)) (node (lf 1117012018962530504) (lf 1130493677161185312) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3211569) (lf 6272631656766815633428) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205138888510980100) (lf 3539303) (lf 7231871359099246788634) (lf 9740205138888510980100)) (node (lf 10920724719606218129416) (lf 14362214486) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 127008023060679) (lf 1116998268758081600) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726941383) (lf 1130534362850115672) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879456909) (lf 1116978478823964700) (lf 7231952430489609371686) (lf 11879456909)) (node (lf 91882494649641645491159056) (lf 1116978477548830748) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15906480325) (lf 119855224062042) (lf 15906480325) (lf 15906480325)) (node (lf 2007221) (lf 7453232278088559411208) (lf 2007221) (lf 2007221))) (node (node (lf 120407194837147) (lf 126451354222603) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076626847213796245654) (lf 8456634408) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 1103490769752735756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293453) (lf 6125039685380314759180) (lf 3293453) (lf 3293453))) (node (node (lf 2617548835) (lf 12080513076) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389105) (lf 8265006136212335362102) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853197) (lf 1130507971080994852) (lf 14832853197) (lf 14832853197)) (node (lf 3359035) (lf 7969759133148945661972) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p43343 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9a925d2411c6a03341518e0b054a361c02c809d05961ca43938df5246249646b2925b031e02dc06e921503120d2c1b483671bba370471181150406492a92dc06701f248c4165809924b6074c0e88e811b82377490e925f822a035c92ec7830f0a1e1c3a887550eb21ebc3d1879903be05e43078150a4b70b2c04c872907d60f9c1b383ed1c46080c928525980b2495e07d8086a4ab07448fc5253822e057a928c26f01f248c403581dd0f5e1ecc3a887590f061eec3b780d704a6021403e866108de010c73a91911cd5493e03582510f761d443b580f72462492c001807ca49b021c6b2524b80d609bc0a7825124931e6c44187c0a48f03dc911c14f00fa47fe3ca8bad91321daa5d4c7b113af226c3c840cd8e5203345d48bad13ae0e641f549d797522eb41ff8e47019a26d44eb8729047a382c1338e2306ce0faa5d6c9b513ae39545d6823d1c1609dc1398d6523fe391a5d6ce55136a275c37786db06820d0c02e823f0412388c13682711aca476c7234ba9819a2b1639483e6819b03345628bac9247014c04340cd8e4e248c06686ed0dc603740e981d1039a3a046e08ddd022a488c73d91d5175149160b28089095216725d4ce750b4e16345d45243913e22325d6c7270dda1b8c0e981d11d0237046ee85e71cf6475473a85a70b1a2eb2920c729247f028414d523d89ea138a901c10f022a480a91dc79d040648e612892358ec21f0a562c72d0e4e1bb437180dd01c203a40e981d1039a3a046ee8df50c2e179c9108e7b23aa138c2d38ac509ea06b2919c04f010d48ae1b4815e970b03fc1834b838f86035c3b0878a852f1ca4393922a819b1ca406680d1036648d46ee81bd1b822e0c91983eb0fba0d2c1b987511c461eec128922d03fa38d44818296970748c46fa92351bba06f46e092371caa01c40d989d713be2e145c1815f06e6388c13482711c16359402e91fc97071bbc36d8b83068608f611e8021048948de394836908020f925c1c7290e4e1bbc36d8b82970b06f46e087290e4e1bbc36d801f0066045c11f8b839c160d1c1128b8502e62e0a91ad2311bea06cc06480c313ae277c3948727013e06240c6819d031e067c00f8033021e36946c3804501521de43bd87550eb21f7c3c99233047e382c112812ea46748c46fa81b301a2030c39483e707da100c17c8e46a46306cc3948727036a06dc6ee8dc1245f027c915522d81a20334909c20304a1275e4eb9217242548ae08f818ca4530be4913c0d70fba489644c8782a44737746fa9221243a025c39687270bce2b1c0bc81ad03561e9c02b80bb0eba13a441a84cf082a14047355221831e06440c98da51b0e487e02b80b6a43b1c9c28a8511243739d48ea8e7aa42f1ca407283eaa427275c90a872907ca485c6b289b5242639541ff8e4704de09d47119219a412382a90bd201010d485639480dd07d5484e13b82711c16388c908c0732413082412e51d784de26d2046c06f0119275e4eb92091aca01bc90091d6a41f15d40a35209a412275c39186851caa483c587873d1625483e13882771c46382c444c0730412097a3b3c767111148360829207881e0f9a900c72b0dd61b6c02980550cbd47ce8c68d6493af48248fa92010dc61b6c392839b0d0a0da44eb8e7f0e561bac36d92071cea01d48c891f30cbe482e01180370475481e24a8491240e3592904d1f51795481e735920580aa4632901d1f91bb948063458bcb97961cf45e351ff820a0c1a4edc9db0b6a275a8fec103010d47ee4f4873d13c947e6394872723ef027c0c651f58e761d0c5e451f38dda1b8c2d084888ff31bf422686090af11da63b487f8a3cb47943ff51f18dfa172c39251ef8426085437b453f8c1a14fa3f4c89d0fd147ae37f91eaa3db1c24238858ea3d70c5c1a151e98e261be41ce8724a3cf083401c47f1913e1fc28f2c89f0fcd216e2a2856290832254420480590b621ac4024855913e2152424c89f109102c630680b103da06b229fc1eb016206b229ac53501be14fa8f1c5ad0a8615828f0c01f006a117a8efc3bf23bb02841058298a3b701bc0828086a3b301bc8ebc4bf0119169621485a4a3ab028c290842909cd474e33686f6a3a305040198240a39f0bec8e6c7bb11321f721dfc729077d201e44c8806a397037c07481f4a39301d424387150909471e03781030111471641291c391061e6a8e0c487237f19b433a86f6a37b0c641a0420f81c6039c01c420d841a083c37b51bb80ea148424251b9867e05028dbc7230bc546d6037810b236712ec04451b18206072c0f951af8dca1bc42d051ada0363edc2c49016a357072c0fa51a98206469225bc10300de12dc04451a7867e052a42ec89910b907ee08b814283ef07ec06e81f6a34b01bc25e808aa3471a7439851a18e52318a8cfc6930d1e1c3c392519d80de0414045518b80de462a8cdc1092333101418545a58146148426f459f8b4a1b9c2cf51978c5a1cc28cacd5b0bce358a8c9c5a10b3e1c548c851898146108c8c451918a3a463e03a849f0842121a8c2c51d230946360378107231712cc044518989de146c26f51878a3a12a42425185895214f28c1c5530aaa1bd436f8341230308e41188038a2ff1834398517d84220a5a437c89d10dd45ee37686df0d3a181439851798a5614cc0755177824e061a8bac54d0a9e00e28b9c21104c9) (q (ReplayFast.packedGroup 6 0x496e0b58e0b1c4607fc035828b013a49f4012872924b6391c1578e3501320b4c948929307d60f9c1a583ff04a21efc448924b0f0e03ac28680d6a527009414582af1c6a0b4c04c806b0e52074c7408dc1243a035c3c387590f7e484c1a5835107ca0ffc72a52918516496c72382831bea49f407a92899aca013c8d2525b82d6382c71181ff0516027493e802505421cac39486ef0dda1b8c16f82c3053e0084014803324aa377404b927b249a03e407b8df51aca073492c91b507d603ac1bf851d0b3a0582926c2cd00d61ca406b92290f0e0fb43ac83e50f7e0d2c128416b851649f401282a10e520acc15c80591c6a391c04c82cb02d603940d981d3039a3a046e08df5243a01a407c80d70f0e1d643df925b1c4649349149213250b0fb41a583e4a49b09bc926525b82d606cc1458025056638d404c82b91c8e0b2c740921d03a6370403481cd1bea03e406b87870eb21e640e88ddd022a0394104924f84ba2ade1a5814e82d70a2c01282b91c8e0acc71a82cb01320a84394925b031e499c6ee8ab702d60fac1f3837307da37049428069037a359407b928e82d7496c0c7927d02d6493c6fa840103e5493e14580250572391c9428d6501ee0acc71a8e23040601ac55b925b031e499c6ee805924fa027405c82cb01320a84394924f07ca0fb417c87dd0ea2140427a874f0f9a39ac73d828d008610540b6801882d74a146b28e2302d637d4927926282d7395414580250572391c9428d65056638d4711820300d62adc92d927d054205aa5d6cbad0f7505ae07b818f24ce3774165809903e64a241f687510f9a0a340b5928fa4f648a255bc28b004a0ae4723805924fa4a3c711826f156d4a3e14580250572391c039820904ba0d9c72a8279250a3592946c1bd029d496e39483e70516496c6fa928b1bba498c1a580250572391c9428d6501ee019c1598e350596026404e927d05420fb42008e55249609e494480eb0ea214343dd9229242606f471183731b814a2e0cf9266a51309e407b80670ed61f7417c83ed03e6068c6d29287807e01f2942c28b00b201bc942524f8516009415c8e4704de0acc71a820300d603e416582a10696094492787bb1b821d441b487dd1caa0fe417c5285a4fa021a941c2f9239a094293bc8990f75496e0eb828b004a0ae472382b31c6a016493e872907ce103c92d8ab7a34a3592145c28b01c24a0a145cd87004a49fc1418df501e202543968ab71c6a49dc94180e503a607447408dc11bba06b40c9811500d24874918923901ae0b4c711825d0696053c3ca87970ea21d543d787a303be05e40bb861105162bf2941c02524fe0a0c6fa8d8705421ca41f383ed2506063c0c992671bb94a0e0789231012a07743d887550ef202a401d803d23b6359293bc72b004a2adc1638e351b0e49fc1418df501e248c404a927d005200cc10492551c46377403582d3032649c46c3802524fe0a0c6fa803324aa37740c98ab71c6a1cac16382091c460b4c035803701e248c404a872701d2074c2738e811b8239ec90e81150bce49da940c89b0f452ade6c3802524fe0a0c6fa80f12462025415087290e4e0ab414f8e0b004200cc01b8211008e388c92a8ddd032602a43bb87510f422adc1f380e903a6139c7408dc11cf604542f38178956f4954705802524fe0a0c37786db07fe39541a082691b0e37d43968ddd035a064c55b832d0282369293fc72b0e520b1416480cd8142033293ec0250e561ca406c80dd07ce0c0408082c524d70b24066c20b053d00969208e35019a00941418e47054a361c07e92411c6a00941418e47019a0a946c3809d0546382c02c80b7033e37740c7926aa4f74874740526b819a490471a80250506391c1528d87013a0a8c7058059016e02ec93584f51cf6179c74052799132207a935ce47054a361c93584f51cf549de0bc927581ae1e8c939c89b0f0949ae72382a51b0e068c6d28113013249aa005c1790f461e9c3aa875d0f0a20d406b800b099d49ae27485011d0239ac90e81c124d50a0e0e6872908060f9a012c0cd248238d404c8df52462009406e80e103a607447408dc11bba48749108115050603c407a8d871aca013c05d84e909ea140473d8e6b0bce49ae20a8179099e49a63d3888310690a0e08a806901321ca4393923901ae0a0c1428c6302ee31443d086110ea249763d781dea4730454034925c91e7026416583f901f249ba012cdf5004a1ca44799269240d483691c878aa4071ca490648f3a48238d4012926324060dcc71182d3040601ac1a58df52462395439488f301da0f9c1f6840f03ba04143d78d650ea209c43dd825091e7490471a80cd11e60094931920306e6388c169806b1bea48c4925809924d649c2479c72d0e52027404f81ad11f60a2447952718e520f9c07583ed0a1a49be0ee80d724db48943d7526b9bea009492580f101ea361c6b2809d009e03ac05d85270111480e0129263069637d491887291b8201a41f383ed081e480c0a787950ea21ebc93481dd01da0c1a934c18f24ce3774910819301fe361a933c7290e4e499604f8188a44348840c9809d1b0d498e39483eaa4971bbc371807100e60dfc90b4025a48238d4394924b004a009c03780db01ca47e46b283e724b237741ff8df52442496c723524b8e5249649258e4707fe0f9c930c0dd0605496639481cd0802) (ReplayFast.packedGroup 6 0x1a408a92b501ee09e406b8e4d0f0e1d643cc81570b1a394a95ac7270dda1b8c6ac8d490a3646546ad85a71ac61a542c68cd885fb1e2c17e87e58ec21f92959cdcd1b9609e40438d3ea55f4acc04392ab037a373413c8d3ea55736cc13c8d3c8ff71fec952d2471bb607146d35247837a07046df47fb86961c9c9238dcb1c4a36c408a87fb23aa39049528e44a533001c23a47fb9c7e01a471b820900e6021c6a5814f0f2a1d443b587fb072a0cac120865d1c76010c2498082a48f2c0c286800901ee491c8d28d48a48f03dc0398727010e34fc28d91951ab61a545b1400985a21c9c17c92290fba0024034806d0ea236bc6dd87cd23aa0a3c34a8dbc9607025c04c8dc88ecb082402c86ef0db64ab4060c3430475002e04e816b00e6009439587290dde1bb436d82c3001603041f383eb07da0d2c1b383730682481c20780eb25161d949568129248e4a6458192af065a389c6d98e371b9a0b5c95552af8dde1bb40948d951b12362c16892ab837a025c286809d0dda1bac0348115245203dc95a92ab255e353a95ac09d0dda1bac69c92af809e146c28e80bb041e140421852999b8a4abc94c5247a48e4abc95882a32567372c0de8db0a56337240de8daea55f36ac0de8dc4a48f1cac161840f255a1bbc36d834107da4abc9238dc52533025c94c52af9b9637ec6d88e371b2a045495552ad813a068c90f52ab80d20cb41ca814f2537363c3fd5247813a0a8c6e48daf1c4e01a408a929b016e00ec02792471a914a6e0d18d93065a27f44ff86a314054a66286872b0586027437786ed1bf636ac6e28df900d2045494c80bb016e13a40d18129041e104426b814f1c0e1e5c34a87551062134294cc0690076013c9238d429b1f22643ca47658e520fac1b3929b009e4a62060c00b0e5602740b582c300e6009406e81b303a607440e6876501320b5c6c780c104ba0d9c9199292a55337341398dca9b1f37ec6d58dc51bbe382407c851924be02740c78191016e015c6c740c1804a02740b5800b0eca0b5c04c81cd03a606cc06e80c11bca36c4722851924fa352c953c04f25454a9634a85e716c5497e034925ea54701cc043527d80d2010407a922580fa246e06b92250ed50306012809d02d6002c3b28201039a07440e981b301d21cac161807305460a2c0608729081e0f941a5891a8183027439380c101f24a7491e8df092370b5c04c87271236370c6d48df3022a01a428c929d01ae37c43c391d50eb237bc3cc8ab78b1a055a48dc2d701322adc3ee87510f061f34147926907f2246c5d286b701ad49a66d98e5300d2146406b4ab785ae027439382f907f236cc034929d247a393a3b2c1cd03a2074c0d987291c4a37246d78e331bc60b4404b811500d2146407c80d70f0e1d643cc8765081e2adc1f2476580e60a2e1b3825c80171cac04e816b058600943938021006600dc92a87652536037407481b3039a02ec05b84e709d2063c00581d30515002e019925503fa0084395816b058601cc04c82d724fa01a400592a11b96391472081150a32179c34a84d324d205e23d3c8830f4d4a8613a82a3253a4a7e0438d5aa53b0b5c04c87270a261a545d9828f0f9e1d543c280d701f2370c2f38df2801737ec6e28ddf1c12381c08a80f900154a6e039872907d60d9c903808725334a4c6fd8dfd04f2350a949d2931a9609dc71b529384ea09cc6a7527d8e5605ac161872924620fac1b383731b6636c41398daaa46300cc92a80370e4e03a40e984e71b6236ac6d38dbd1b7e0a8c34a85e717650a2e1458dae8ecb0084395809d02d60b0c01287290dde1b6c3b2836706e6096c1a0892124622c9c6fc8daf1c4e481c05d80b709d249f407483e7081e068c6c9832d136d481e39480dd01fa481a93ec09d006e1c9c273803324aa05ac6e481bd004201cc05b80eb031e0734145523196e62dec3548b789c0338046a184931c092c9e3948289166a1ac45974921961a2c4c3588b0a8ecb00cc92a803700421cac04e816b0586091c394872707860f9490a83eb07da02ec05b80e90366074c0e684e9031e139c20783850eca36c46d78da91b7e36ac6d38dbd05a2026407c85190bce0a8c49092288ecb1cac1618069051647cc34a8765164d47ce16b80991c82381c6f88e79054603e428c92288ecb1ca43938695161a2cc45b18b7b062a1c1c1af87f30eca20041d785e71c120a8c722428b9bc638946e48e331c5e03e41688097022a002e28c85e7001505ae3949230804b1cac3948025051602740b5925b23e60b0c918c211053d47ce92d807305160274394872724fa47cc1f580e903a209747408ddd006e139c73d85e716ca1cf45b351f3804a0a84145816b1c160abc71a820124b64a2472a927d06960dcc6e08069050637d49189293029e1e543a887b725361e5c3aa87530132027494c929d009a01048f98e6aa53b1c9c11580190c8e10442728e7b082a105c7358e75093e118294dc03b00ae08a41968da4a533080404c850109ea39ac73d804d082a006294bc66108f54a561f681dca527043c08a92551bb949f60b5925b251239540398e0b051649f413b92331ac94a2639483ff06ce0f9292dc16b1c160a2c93e8e2324b609ac944525b82d6382c71181ff00d60094150872924b6030c06881b3246237d41418e4707d60f9c948c34b07da4a0a8e6d1cd05f1))) (q (ReplayFast.packedGroup 6 0x161c66c52f7854635c2612cc27184a1aa460f52f58e521bbc37181cd24b20dfc1f552f39c3a198c73652f191361de2913d22705f54bbe1a59212a5db1c9c6e38dd70cc647546ea52438dae490c43647338e6633ea975c059016d4b8604d92e100d638cc39481c125d6035c914878707da1d641f287bf0696095a970c07101da03dc0798d4925c235d2975c1d31c66070404d806b052e0a8497380d701da03dc0798d491aea4b5c974c4a925a54b9e03587290f0e1d643df825706960faa972c09900d6080c960828f0f7a4b8e44d87cea5c3013c96fc4a9011131be63787bea5bb07bc20752b380d64b028e7c729256634825dfc6a319ed2eee70e8d5b258203dc8e7475d97762efc351875ca5b706d40c980d701564b663c188990eed4b5e04e804f016d4b563948c5f0d46316a969c07101124b46396804f00a206ba91ec51b24794a6628985171cd91d8e41480d70ec61e323b0c7bb0f861d443b0876b104e4a62967c759259b1e1c06b52cb81ae1e0c3c387510eb21dac4119299a5320202964c89110454b1e3e18867104d4b16035806d1c354b0e0fe829ea583080c129523d813a1c9c91e52b38512317294ec7290dde1b8c1bf840f07c949a620b8e378b1a11ea5e4d1f9178300cc14f4bbda51637925adc7270a26145c5a1ce4123aa38fa481c695082e179c26a4297813e0a5a3aecbbd17821ac45e4428b81320a94079800881834754739400b801649fc9208073004a1ca437786db051603047128d751c4e0b4404a80f30eba07341f383eb06960dcc6d787fb12062b0495891f924ce067471b801f00660d0c154823b1bf12b060348b5a9207146471947fb821e045492a8dc88ebb3894079809505a21ca42078de307ca0f9c1b981b303a236bc719875d1b910306012800b051649fc396872901320b5c06087fb081e0f941f3834b06e606cc0e881ad12060a945a1851924d203cc152929d1b52369c1fc8ac0968737cc6ed8b431583064c560529d80d20b5c04c80d70f0e1d643cc814f253a04546ed529d80d21c9c0a78155002604542c6929d1baa47546eb49039ade35ac6c28d6d01f201a428c92bc8ff7030401282d70132002c145927f00e61ca40e683e707d60d2c1b987fb1af235ac48182a3256635c295fcb7905122cca491c10312454ace0858d850a32071495489271a694aa603480f704f2035c3c187870ea21d643b58799253f01f4001814e9207042c4818279253e34d2481c903161a03ac34a851b1b054a7e1398d71124f014c8d242fd85fa035a3fdc2a50ff648c46d98073255609cc08189231b551fee15282d7013201cc3fd81bd022a48c49548279021603cc15282d701324acc075801d0146249c34a929ea56704540de80690a1a2d6a954c06901e60a9416b80992552042c075850d01ae1e1c3ac879902ae1474729858d1c994aa605189270d2a393a3fdc3ed00e61bbc36d92a91b9a47e4933819d003e00cc0c781eb0686021c11d87fb1bf94aa60398e37246209e49548d3f1b8a040c02992b2a4632c3458986a3161d38de1f686ef0db647e4933819d003e00cc0c781eb0686021c11d87fb1a8609e44da47fb81e6011c94980a905f21de43efc89b0fbd030601282d70132002c145927f00e61ca437786db1aee1fec0e683e707d60d2c1b98db11c8a38dc28c82a7246237ec6e5820923f2499c0ce801f01814af608a8b5aa5731e640a74e379b6238dc16b80990dde1b6c72285192462372c8fc9267033a007c01981eb0686021c11d8d4b1bf609dc4da5231838a01a408a92b90f3248c43ac81950f0e365406b80ed01de352c95dc051010d4ae60e292af80d2053a950c051238d48c63cb87990eaa1d643d1878702f2035c2f380ed1c82481e05191f38a3603aa3fdc2d701321ca42078de507ca0f9c0788373036607446d88e451b961d7628c819324bd0a2e93f924100e61cb4394872706ce49641f2921507d609741f680e101d206cc0e88021006e07f410481ad09ce0a2c3ae8de51b9635dc6fd8e251c8a39040c985e7054e2b1a3aec0690eba1fec94e82a3054a35c23fdc0691c0e4a848f9475d8e5a06b43938d751bf237246f18e2f1c660aa40c985e7158d0a2e0e980e1248248c46d7400b80e6002c104828b0016009439492070eba06cc0e981d1039a103c1f2834b0ff531ee95a80d696b74abc06b4b3f91221e62479cc8518fa1ac463d47fb91e6103c04e816b04120164039825f0ff619e437686e30b4e2cf459f8b4316b616346d483f91b652d6e6f783f91c992d0e6f983f91ca52cfe5ad8b5f0d462d7259ecb3d16861a8c59f52b79392272c35189cea4d30b446d98de71b9a01a408a80f9029e49a495ac79918df22443c348f3881e02740b5820900b201cc12f87fb0cf2021c37686e30b4e2c0c3948727255601a495a8d411a7e35646a78d491ac60fe428b858d185a31bc0b888f2a56b01a416880f704f237349348115255f1e248e1814e8ff72c0c6f28dcb1c4a36c472282d700d2045428c814f0f321d643c380d701ea1d968d28d4a8ebb481c005820900b202740b58073004a1ca41f383eb01d60fb4207834b06e61434945876505422c0c3fd825f0cc24abc95992b51c4a36c416b8069022a19e40438e3f1a96053c3cc879b0eb21d743c3882501ae01ec23a851b082e390295ac2d10a1a01cc33c80872556) (q (ReplayFast.packedGroup 6 0x4dcc0e9829706d2057c08b8d8aa6e7369c4f38d88a6e336cc14b8dcc907f227441f536f86260cc29b6c313075d4dae08292baa6cf139c72d51a1853e38a2600c3ed0e5230049b391a0a6d31ca46008c34984f01ac394921304a24b0c6e44c0198020f141e78c809803309c1e38c00a6cf0f2c5fb536583de102a9b1d2c10d831984360536186260cba9afd3051cb54d7672d85131cc14d6e04f872905354d6639d8aaaa6af07441f553558502101494591cf1aee0a9c6fd535383924a2a9a8d231081d0a5e0e78296a55b027c393872925594d3e04f87270e5200f401f8d7b1b324ab608c81a1031548c607e92ac8f231e4444d876c848b4d2c01282452461480e6e486951bad091616f934b001609149a7826d04e609e46fb92031a8d4d3e16f934b00160914709826704de37f46a79203924e03740819202a32b465469f534d9ca609b4710534b8a3e1b1a30cc1730c32376a9a4c6730d854d0e28f80eaa6330b2c1668e0c956f01a47198e2d0ff6071455b524d8e5248ae99683eaa43f14542889318a3af09d46fb4bb381f64b5a122c24505be2f2428f824505be27a63638bc893cf046492a49d381ba038490f49219242274c6b481911ad9274e0cb81931b1524866c68dc3032a35ba122c2451242279c00f9255136a099c4e949e780de021c4eec0df0d8d274e39489d30e4e277402992d11b8a05c44cb42459766248492c92410e5a4c0c122801f24aa2c0c8eb924d04de4cbc6a0805900ba06b469a8d39032e265a480c07103a648aa122d24112024954581892124b24c0c5d991d7249a09bc9978d3f0e5a1b6c39387290dda27a44ee89d30e7605c44f389970e4606ac19f8147048a19742bc51d7a3ae3522926c203239a4932480c92112024cb607486c6a45b0cfc11d49018066248492c930317660b34035872907d60f9c1f6839904764cbc4809229239b14343634bb3a4b20b34920872d0e4e1ca40d980c326860fac1f3834b06d20fb41cc9347013e47e40c48033004e007c08c81b10476495c99791cd2459248697b81b3124201bc99691f9003e47f497b8921265a06cc8fc8119003e027c3938729031201bc3968bb2a65b01bc0d9932d003e4b449a4922b268d4d26200810303e54cb603791a9268e0da490a8086a6230c4c9884bb3a4ae06c2490d2f70e4e24845d98b0d178a09bc30c8d6292434bdc0d98025059a091c03592410e4e1bac371872924b24d0c34a8921268e47e4019801f07d60f9c1cc823b265e4cb29a3d2fb1b4e06d46d44921804a490497b925926861a540d9829712424d160e081b51be5248612387270dd61b8c69f8dd704de47543418920a68706cc6f181b5036e372414b8daea65b248458986610d061a8c8ea8bbaa5ef0b7c3a846bb80d61e243e080d70d7609628ecc28f01ae49cc3e747cd91321f328e7d32d25ee35d23a8c8ab0ea12ad602991d8915701bc083875d897a023a3aac06f020e12a40474751956a00945e487510eaa144c28b93228eab00945e48ab50ea203e403582d1001622ac6a4809901ae4cfc3c287550f9e4d0c168875d05d6473c6ad86951551473e39386eb0dc613048ea93230d06198c8e7475d8406026439386eb0dc60a3c34a8d5b2646475433186830eb94d0e101809905a20a8493f828f0d2a48f46ad48ab8e52028414d829f054249fc159803303fa4cbc92a924d012e34fa3a8c26f11561d444e786b713911d663938e2f23aa38b23a8c26f01f201ac16880d70f061e1c3a887590ed61efc03e89cf139200143588252a67f01ac16880d70f0e1d643df87830ea21f7439482032582484c926866106962c9c1f28b7b07da1aa417f4ab5979201ac01282d100161c9c37586e3156a49649818d4104de4cfc6f891d50d0637bc28b866312262dcc5bb93410d46378c5939226a67f01ac168809b0a26035c3c187870ea21d643ee87bf267e378c9a0c0a10e520a6c14f82a103fa493299fc06b05a21ca434a921325822dec1a586a907ca0fb417f533d8e4e138c98284e9007a02aa99dc2030cc6096299cc06b2426095c3318e2ca66f035c6379212a66b22443df5333829e36ba998c0f701e634d2997c26704de350a996c2a9054a37e255ac06f156a0734200810303e6021c968801f23f12ad60378ab52657041c0434ab58e5a007c027805300a2495493f8d6f035a377c6c68dc3032a0aa41338ab4a62b1ca498a53298f664c9e448876ea64b1a544e453238e4e356c8ea8d58a63b01ac137928697931ca45e4931583a60da41f552b78bce38825e4c00b01264c546d692b7038a3882049c7290126025c04c8dc71c1a07445e4531581da03dc6a3806f26294ade95b800b1b5a01a4012931b05a2035c3c187870ea21d643d78799263a383499092591bc14c8698480690e521c9c0a7815106960f941f681e31c42163430786151c3633ec8ea931f8d2a387298ec72901420a6c14f927f004200a41058df704ea495c6a3531b8e4e144c28b93199c3a475470d52b7a56e009298bc06901ae4ad40ab531581ee03cc6a392331ae54c26087811526114c4e2c68e20a6230cbc8f283aea61f227c3ff530d821618bc0fc530b81ee03cc91e8d34a61349546e3530781d20faa982c7270146475427184f51b014c0e07c80f71a814c0663c88f30d52320297fc5e71c654bf629681f8a5f706dc0de8dc2a5f3) (ReplayFast.packedGroup 6 0x96433086b30d9649ea186c0ed01ea03bc6e18d6d080a0c329e3c72926ad4f160bb8bc527872cfc3d252738032035c9398752a7831e2c14687d590ce1f52066c7291bf6033471253bf86d21c1a9dec20327760f4c1eb83ab26ff1ce49bf53bb9016203c44888670f7e1e2c12c93b981ae198428c86c924394ed69da8ddca527082c94953b789ce381a9dac3ab1c694ece2738e409037224440d4829902220a29d8c0ff275a383416a8e15275f0ffc18553ad813a1ca4157829aa5b34b6406b539f80b20acc105823aa72b1e1406b535381ea03bc6f093531ae54e4e08981111b8e0a5c6d653918366499c9a3536b9c4a0eac71c5359814205aa9aac18f03264e646bc52938e520284156829ca34f4ca40ee4c7f86ce102a5f3c06701de02a403f8bd3a64e1dea5e2c115029d2e861d5828c947b1ca40e883e69393026414648dd93920e9446d88dd052e027c37786e30e560724945937706fa0e0c0b5919b0589062604f872d0e4e1ca418180dd01fe0624515d1f9023206c24e4ca3d1742236c14b83a513921bbc37188dd14560df46fe828304f237ea515cba1147a23741c286db0dde236c04f87270e5207240c4819d068e4d6c6fc89fd13c64d545154a3d955a236c04f83a50db61c9c377872917862f1411d8a3d11ba07240c4819d06864e441cd8c7e978b0a5c37786e30066082492a83829787027c39687270e52007c02e8059031606340e481b09743236c04f89c90db61c9c3778729043a2e8446e81c9031247e4945819d00660d1c5f28be704422f125d0c73b1392087446d8297013e0e9403b86db0e4e1bbc39488dd039206248fc928b033a00cc1a391a717a608845f28bc517861d041ce8ba097cb1cac394829f058d2f4e1d28be717ca0e743a08bd2a34f1bbc371837d05064a4a63fc74118fd34866f98ceb8e722f8e3638df4947b1cec55648dd874a28f49c988dc900322744004aab80ce03d40db81dd029e2cfc3d948dd947a236c14b809f074a1cb436d87270dde1b8c394840f06fa279c0e88343031234840d880ff0dde1b8c46d8297074a0df4925837f13924954019825f006a007c04f87270e5207440c486db13ce0d0c03b8aad13fa1cec55586890d0a19e45278a9b060e089405a84611c01236e1d289c911ba372c5f188db1a7e09e41378dcd1b8e0d9c6e7840b2729236e46d8d8b00de01449954be391b6362c5f18d3f19d301bc02891fc97c723746e583a513921b8c376827904de37346e3836b17c616844e488dd1b9609e46e687230ffd2f8e46e8dcb139209e46e68be30e46469c674873b19d5469e3938aad150e185c6ed4be391ba372c4e482751b8a236c6c5805d04de371c10482791b9a0cfc120865d074a2f8c6e7872d0db61bb46ec8579234e29b49ca8a7d03de16ac54848dd91b6362c46e806f26d523761d289c91a7e019c9cf83ed26b20ffc1418dcd2496370c13b827101ea37146e3820906e6097c9a386790ce637546ee85170e4e2ab446e8a8711be05ac6e482d701ae1e0c44c87af03c618446ed5359a73e0e9437786e326b24e4c1be5359a73e01c46e783a513922ab49ac836b1b9a09dc6e2820904be19cc6ee87391bb54d6655683a50dde1b8c1bd839d26b14eae07f93a985720c1a9d3c10906154e9630b8aaca73f1ca49cf93a387ce4e8606e830aa73f373c9cac72927294e766e2939b81fe0c325f1c36705062f8a9ccc09d01fe0ae497553978506372a46dc8db147b2ab43a08a3c861b0ae41864a2b8e522ab45158a3d078e4c429cacaad14560f1c51e48db874a236c9c9c39d0ffd2f8e6e3826f1b9526b64fe8a6d025a26b246dc3a502564e444e48dcd17c60e4419688db155637148f48ab51a7e09c46e3820904be1a1433c8689048237545278061092637429c8c6db0dde0e641a1538f8faa00649c6c8670ebd4df614b937ca71736fc39c8dc0a71309ec9c3c7eb0f93222c3e45385803e013c66fc1b103151fd639686310dc61bb42d08dad1bc2388470f85870c4a337a1d2c7f5074a285c1e78aaca707037407292baa6ff1b1c6ee537d81d236fc39c93758d8e370268cc2751b892f2639680dd0392346418147f58e5228aa383c72907fe0f921d2c7291456285c9bf8a3d0e0e1b6c39386ef0e520e945e48dcf1c92102404f81c90fea063408c8342a5f707341f55263839a0a0c36d86ef13ce495494583430066007c93f823a9793485c93181d103a637346d383512412371a1d2c72925f60fac97d8bc903a2074c6ed937d07494bee5e4937925f60e92690c09f0e4e1ca40c68d2103114bee0a6937d1cbd34863968033003e046411d8d19857206c25e4c39f0fff4d6455647519792383a383caad26fe272436d86ef0e0e0d041a3812b0ffe346420089e7242e0ffc9ba92fb1b8a372c13387511b8e19cc1314d198dde1b6c1a389c90e4e1b8c39486ed26f2373c6ff814d013e04640c591f90272039406e80871cbe3544543861704d629f470a85a70cf2098a3ffc3a7073e28f2383c7070feb27241c389fc8e0f2ab4383831513921cec5f183af0ffe200c44f88950fce1fd4197835f044a093468c873d1a59346639e8d210d0a34625f1caad0e7a2f8a9c0c4a70a714df639386e30dda2ab454386110c2e2a449be8a7ca6ff1d04556537d8b9e16829bdc78b01ad4de66e782971b694dde141927ea6eb)))) (q (q (ReplayFast.packedGroup 6 0x38a49e582d7179239829f2d3b9104622443c39359039206cc03393f11bc603d49f2809b1792035c9f9c2dd1c694fc69dc882311221e1c0b488dd039206cc074806701320b5406b80f527ca4fbe34a8be2a7db38a41a78e26a7d7396c1a78e4ea7d303a4070806700ee1c9c70391d509ce381420884230b1a380423953e7a6b248246fc53b9a7724f9294bc0e901ca03843938e5b23aa139c72c80370822163494b8264a7cb4d641a58ceb0392074414b81b301d2039407080670e4e1b8c39486ed04ba098c01980370316139c0c78df11cb638bc07a809905aa035c3c188990f5e19e40ee8e6d0b4e0f2c1e293e38b1a312a9dcd359069633ac0b488dd01ca019c9dc869504c6198433c92691c5948260729208a7730d2c9dc8ceaa4330d2c0729218a773039403382630cc249a45e486791ce933ae065816911ba07240e882970366019c6d68da91b6a36fc9ac80f5279e36bc04c82d501ae1e1c448882319d60d2c9f18dbd0d2a4ee29f1c0e901ca0384033872723aa139c6dd80370822108c1328db70cc24f862498474a7a7198412f4ceb852e36fc9e781d11b6a032c6d693591b5e0b540e48da901ea06cc033809901ae1e24441880d19d636c41f983d70e724ee65e48dc099d70a5c6df93cf03a236d40658dad26b236bc16a81c91b5203d40d980670132035c3c48883101a03946758dab0412097c9be86731b814df60d980dd0e720f5c71bc3ed061533ae14b8dbf279e07446da80cb1b5a4d646d782d5039236a407a81b300ce026406b8789110620340b488dd01d2037407087270e561ca410e8bc91b821ce434a83d71b7a0fb427184e7060600d416380b503152f2607484c78ce61b2a065c16911ba07240e88297036603a407080670e4e1bbc3718729048e0e0c0658ceb1b5236d46df80f505b24f3c71b93d31792035c6b587830f0a1e1c01e8899113622443bb87530f7e4df41358dab252636bc10184c704b2062c330818f0d9602a46e082890e722fe29bec0e10e52484c12892c31b5d38de14b81d119d636d416c81c91b5203d406586ef0dc6091c1c1816911ba019c2058db104de0fcc49b937c99d7072403b8ceb1c6e49ee07a93031bc938de67580cb052e074437786e3048e0e0c0b488dd039206cc07480671c6e09bc1358e391c8a3794066927b11061e6c3da93bb27b624fa71bc0cb036638dc16c8d20a4470384394921304a24b0c6f14d2180ce4a7c43387c304a2004c002922299d7032c0d980e100ce1ca46908e3705b24ee4675929f10ce1f0c9098251258638ca94fc0670ee61e7494f53b99a4238dc16c80cb039206cc03380f501de35bc95693ad1b1a378c08892132492053a675cd211c6e0b6406581b301d2019c67588830f121f041288257001e4ee29efc519243933ae6908e3701960a5c0e886ef0dc6091c1c193df277633ac5944c6f98de095a675c1c901d233aa9efcd2101960a5c0e886ef0dc6091c1c18727164538de065829703a21bbc3718247070607240d980e100ce1c9c394934f1bd2397c07a807d0ed61dbc3b888991122220c3ca87b32776053c0aa8c15021e185471b53db8e4e1ca460a83c717e14eee3da879b0366038403387270e52053c0aa810f0c1e38de0c5818f03bd348606e830b039209ac9d480cb036603a407080670e520fb471b82d91a424f6c6fc8e09275a0a7c6b881fd0d8e02549dd8e0b27bb1ce41eb53dba52638cc94981b301d2037418386c7057238d46ba85190e7202549ecc0d707ae4f5e3c493cd910620326efcde32526377a9d4c0dd01ea03bc6ef93a91add348616c80cb02d223740e481b301d2019c93d88830f361ed440683d71a4224fe0d980e100ce1c9c394893e9c6f032c0b488dd039207440d980e901c2019c39387291bd237fc07a92931c5249ec441879b0f6a24fe0a781dd021e4f32065c16911ba07240e881b301d203840338727127e0d5c0658de91cbe09bc135824b049a03d471c8dff252638a404c86c71cc2146434a80d71cb61e1c8ea84e71122396420888231c6d49b606b926d03c524fe0b488dd0392074414b80670e5236a46da80f505b24f5c205929504de0fcc9be893f079e25329bec297039236a40e88db507e636fc9e781b30e5248a4150935b1b5e0a249be8c38a7af0a5c5e48d6b007a36fc9e781d11b6a0b640e48da901ea06cc03393d301ae1e1444d87530f0622643d7876b0eee05a446e80dd01c21c9c394807d0492131c0c5818f03ba02a41f693d585420c0a263c297039236a407480e10e4e00d4087811909ce00646c48dbd098e065c0554bc9852e36fc9e781d11b6a0b640e48da901ea06cc03393d301ae1e0c44c87af0ed64ab46c4803f00fa09ac6d58bc927314f4e04c80951b5e4f469d68d6aa79f1c9c28885151b7a47546dd40cb8392074407080670e4e1ca41ab934f1bd203d403e876b0eda226444d87830f2a1de49e580cb059a0b4c71c8e2926b64eb414f82a11af600cc05493cd831e062a9e5c1d1039237a407a8e5f0366019c39393cb1b3204440a8858d1cb2475472d809b0a22035a9e5c1d1039237a407a8e5f036603a407080670e4e1ca495681191af6062c04a818f01ae144428a933d1cb54a5671c83571b612f260c781c9052e06cc6d58da9252a2f229e4c1b301ba1cac1638ddf252a0c0a93dc2d3040602643c487c101ae) (q (ReplayFast.packedGroup 6 0x19c3838dcd1ca6025c08a83c91bfa01040ff8d790ed622643a787950032054420885830b1a161c7268e51094a12121e4c0cb1b9a025c07a81b301d20384033929326aa389c0ee923905a61ed406b88830a2214543be933d1c9d095607a80cb036638041e482551b9637149498dc905a634841388dcd07fe24fa1e4c1b31c0203d40338097022a2f1455587950f36063c0c98899110624fc3b587890f8235e41e483ff178535e6033826b008201f25e1c0f503662f0c6b88d79252609c46ba82d31a412f0e9cc8bc304e237f29b5cc230d4630829a9c3ab07a54d3e99387e083131ca41f6818906960f9491652b981ba038401d803d008635ec6758e56a343038439481fd04064682916c1d7029a032c0ea4ceb8a0202e20c4c3ed01ea032c0d980dd00ce062449f8dc7012e2f143ca879b1132220c3bb876b0f1248b406b92b91bee010403e827504ee383c709830327620a846758d72a57303d406e80e100ce4ae403e803b007a35cc9cc80b71c1e0acc98c52b98196371c04b83ed01ea03741718e0f27320c0c6b982a124f700f4675522da43e388249fc0cb03660374700893f0616372a12ac0f5019606cc074806704d607fc690929f05b6219c6ee87c304a924fe0d98e01127e03d40338097178a1e543cd889911061dac3c487c1274235dc1e4803d04d601f2700c0f504de0b3469042558d820952675c19301512f9e71a92931c1524fe07a81b301ba019c49f8097178a1e543cd889911061dac3c487c1178609bc135830b079306cc07480cd04060b4c06b825916b619843658e4683130fb40eb80cb0e5a06b40c4893f012e1cb40eb80cb035a019c0d9893f178a1e5444c876b0f36220c3e08bc304d609bc3cc88910f4a04540c783c902f2179c722939b1c112f0e07a81b301d2019c690807d059a0b4c16d80050082033412a93ad0cc21b2c71a493f81ea032c0d9893f1a420b341698dcb275a372249fc0cb04de09ac49f43c9819606cc03387270792220c3cd8bc502aa375c8ea8dd50d0316346ed43c98e5a075c06581ad031e03d40a681b300ce1dc4340807d04de09ac49f83c9022a4f1249fd39d1b951a063e0872d03ae032c0d6923d00820014703893f04de1a0249fc0f5036603a40338d2104aa0b6416d86611cb61b2c92d43c98e5a032c0d681ab00ce01dc03e807f04de09ac1e48e070d034e6c72043c980ae03a407087270e52475427184e709ee380405a803727360a6c916929d26d5062639681d7019606b40c781b300ce371c04b8115178a1e6444887a502f24adc91e8e1c819706cc07480e10e4e1bbc3718729052e07440e480cb19d60f240c4838326a638547108de127e24f94706935b053e0a8401980370316139c0c78e1d01361a041f993db1c1e4eec9d688831ae61df40544681a7e24d4c0ee8aab0f6a4e4c4418d910efa4ab40548d7283134d649fd868127960622340c099012a026c6ba8285a47a38ba0c4d359079233ac0e481d10366019c0c48e291bc603d434080d70f0e0a14448800325711a069ac80e905ba1b1c71a428599d607249ac8de301ea074471483c90366037407080670e4e1ca43c18787113222443bb87af0f32053c49f810f07da0fcc0c58e25031e0c0c5e182a10151062614283c919d607440d980670312000c9a7814f05aa31ea0c4c28527f60f2467581d1036603a407280e100ce1c9c3948189031600cc01a810f09ce053c3cd88830f12209406b82d505ae097c72d8e610cc21a049348e58850b03bc1424189839201dc0c4927b03a206249f7818f27f60f24675816911ba07240d9806701ae1e0c3c3878917862264448888317ce1ebc3cc880d054a0a240aa8de51c72077c30a83d8a7df0b541658e388313063c0e881b301d2019c0c482851786035c16a82d727931b1c7304bc3879233ac0e481b300ce1e0c3c3889911221ebc3cc814f02222f0c49f8d8d8e9a077a5e1cd6f255a3632142c16911ba072407480f51ade48f49f78df08313063c9ac816911ba07240e881b300ce1cb405280ef03622f9c1508285054e035c3c188990f5e06249e4840904122f0c9164be781de4fec1e48ceb03a206cc07480e500ce02a45f3877b0ef2123c448889b0f321e140aa80d70b06163416a82d71cb23984340848aa7f74d641e48ceb039207440d980dd01c2019c39387291cbe37cc71980f501320b549fd80d70f061e1c44c88910eee1ebc3cc893f029e0fb41f9810f00060444722818b1b460c0c0c792ad054202a46c253fb81d21c9c9fc8e7923aa39cc28b86c71d014fe6074850f0a2639cc74093f78d021b2a1e4c3c90696032c71093591c6605a446e80e901ca0384393825d006e2f242738e8127731a5473c43c9819607240e881b301d2038403387270e524ee49a98e151bc2487c9f893e51c1a4d6c14f82a1006600dc105818b09ce37dc0c78e1d01360f2444d8779015235cc9d68e0f07e60b3c9fac27524510f263c287b101ae0f240ee53e58196487c67581d11c2a4d4c0b488dd036603a4033809905aa035c3c3889110464f9470e86951c461b2c33092690ce2386a9f8c03d007e35cc9568d90a7cb032c90f8ceb01d20384033872723aa139c70d84110846163423984931c2d487e393921ea7734ee49e5c519179248729dcd35919d607449dc881f1046209444c889111061ddc3c3879b27ca) (ReplayFast.packedGroup 6 0xe0c18683a307fa1d7c077835705b20f0c0a680cb0366019c0ea83c91c8a36149d68bc5247638ca1e4c11506ae0b6407480e100ce1ca41e483ab1026095c128866103fa07fc365829f019a37e471a8d750e724e640f28c02902706cc39387c30f7e219c448879d1016055c1eb86150c2e09240f48c0e8ebf0d5c18682d9036634821fec09303120d541458357029a1bbc37183c307060c341d1806701ee4cb41fe8e81012e0b64394875f1c660eac58e475f836603a407087270e520a7c14d80370542139c91485131cf10ff603382d906ae0c3407b932d0746025c06581b301c20f241fe87390a324f6220ed3d701ad0ff6394928f276a0a8414d43a385b2032c0d980e901c2376c61387bf1122202c9bf83d6861b0d5c16c80cb036603a4033827104de09ac1d18dc31bb637346e58dc5080a4a4c1868937277a37221d1c26b04de0d5c16c81b301d2019c3948097074637949d48ddf04060eac5fc83d31016203444888830f7e1aec12c86c11be90e8e135826f04e20d5c1d18bef1ca6101472243a387920eac06683a3080a092460181710c222b4c0f38bfe8747389c9498dfc8517062404983fd1bd20a2c138826f1c9238e420283a28517032c1fe8dcf012637a40c4814d17fa0d5467583511c920a2c20e932d1cc110760658dcf012e46840a681b300ce1c9c16d8519083e4a543af82530f86219c3c5882701ae10740778e5b1af6179c9d68c710edf1a54714475f8e4e198c72c91d51cb6179c59c441f85b6019c07b80d70f061e1c44c88910fba1efc17f82530d421984980428b8196373c04b81b301ba0384033872903ca101494a80f7059a4cb4730851924520a8414d8e2905160a8c6bd92eb1bfd0ff60a6809317fa062406580e925ea370c1fe922d243e032c6e18097036603a48dc83511bce0ffc6f280f717c6379428c9341267e378a1fec0dd04e209bc6f393af1bc90d56049814d01961dbc1aa8dcf25ea370a1aac76f07da0624049814d01ba0d5413783a325ea27a21d1c0dd061638e21aac14d01261dbc5fe83ed031203a437786e3245a0e0c91c835486b7121c247808086ab37a467583511c920d6c1aa91a1022a0fb40a680670746094c3e18867104e107472d85110bce0ff220ec0e901c21c9c8ea84e71cb210442c6851508f50e8e07480e50e5a1b6c37186ed0cc21b2c73086631cb2129c8c8848b0b4218bc39181f7236e0e8c09e857e87fb025c0d980670f161d7c3d480d702f203dc0c792b907fa0064409841d083e223e44e888f0dad33ae8d081b300ce49446758250a4a303a491cc2db279148b60c48093029a03a439492f507ca0d2c8dc921f85b62f8a8dcc0670366488c675c7c310ce1e745e24bfd9cbe4bd46f9476f8312053437786e307860e0c3b74bef81ba09bc1858e4497870a8414649e98616379249fc8910f322f123b7c3570edd1f8e3178795894a14f23b7c3c9078e28721e4c72914090626049814d019603a407087270dde1b8c39486ed1b8e378497a83831c2a38840c482550bce38748ea84e71c36169c01b858d053e38341d58bef0796312a12ac7270e524f6c1e283cb18a90626074818907910926393872917fa31cc1e78c2e8313024c6f08e21029a4bd470a80cb1b8e1ca439c81891c1a0eac517418981263784710814d25ea385439c82dd243e1bbc37183830196371c04b81b301d2038403387270e520a7c14d803704160a842738df71c3a179c6398c15069e384c2028e0f01ee4fd2049c0cb036603a407080670e5a1c9c39481d701ea062491682491b8e388490f82550ede0d2c3838e13265a388c0498e0d053e4eb494980371ae606b46fb84e7032609dc70e85e71575024e04982d701ae1e0c3c3889911221ebc3cc93208edf09540c4922d0492388490f93090126032c6e380f5036603a40338bc515561e6c0c988831ae61e249d680d71c1a0b5c1e4c6c71c45095691681890492075c0a680e91c1e27a494e424981ea032c0d980e901c2019c3938255079248e43ca87b30f6a224444187570ede1e643df87890fc624fc03e826f049609246e58e45012e045406b80190a2210449d9493f81ea06cc07480670002000c01e8151127e09bc1258e4501ae163428893051c8124fe2c180f501d203940338085091e24fc0668e4505a64b042c68661091638fa49fc03d000a000401d80f5036603a403382cd23720bfc06b8253031e1aac36392508f2b0f2412a80f50366019c0ee818f127e1e543cd889911061dac3ee87890f822f0c03e803b0002001401e804319d646e60d980e901ba038416682f905fe035c12982a10d5602dc3638d8699d703740708d7719d638ea5e1c0f5019606cc033826f0496372c04b80d716b64d2c723493f836603d40f183c90196019c393893f04de372c722811502a2183c30a8a8a927f06cc07a81dd031e078c91c872904aa0d2c1f281d70792103c06580dd01c2019c8dc811503262f0c0a887e1127e22446c28e090ede016405c807d0086140473451b99b8a376c49f8151021e04446c5805d237148e639483c901ea032c0d980e100ce09ac6bc876b0ede226444887950f661f840f181dd1786372c16682f905420a8c14d8dc89787063c0d981150322064c0a8893f1c8a36146d182cd05f20a844e9493f8e4e183c30a8b66879309541a8834b01ea032c0d980e901ca))) (q (ReplayFast.packedGroup 6 0x4d6458181b301d2039407080670e4e1abc9148275167a09749f39369006e082434a93b6967b032c0499359160606cc03386af01ae1e24441880d0f0622643d7872706960f5c1e986a311b631c40b881dc93d3032c0499359160606cc0338dcf1cc21abc06b92290f0e09d413c89e88d5f1a943578c80965703a436382ef05d62cac59e8e6096570bac177872916560bac17780e90d8e032c0499359167a4ed217ec1d7012603a4363800b08164d6439482fd17c6321461b8c7d051238d471487391c652f8e9ac872907e60b9c95f8e2885fb024c9ac80e90d8e002c49b81d70816032c0d980670e5a1cac17e83f317c6373c0528193035a0b1456542fd96061ca417e8c85186e31f435b93b51cc12f8e07483f31cc22f8c289851726bd2f8e1fc83f30196373c0499359160606cc033922701ae09d43c389e99bfe27a444892091b6a1e641a58bc4972f4a6473a850f1cf52e0e3c180d6967348f472d4b1d87e60eac5cb49e993d237fa569cbc9012527a6724836b241124de9f782cf1c51024e07486c701251e565818dc904060e8a145c7270a22145472d91d51cb1024e04981d30516107e20f82db05ba385220fce2305b23982145c28b0126072c0e980cb036603840338729083e388c6ee8df51cc23a0490e809701ae1e0c44c876b0f2a38d414f820b1af2382a3cac0cb1bba025c0d98067243a035c3c2889b0f9e1e8c07480dd01c21c9c1d58203051a0a84910817702f6000c2f38e7b09c613a496d8733a47a361a20fc28b0126074c0658727083e388472f8ddb0e6638cc1d587950a26207e28b80c1818239e23cac7331c66080c0658ddb012e06cc07480e100ce1c9c06b87850f0e226c44887cf10460a4c34a8e7923aa139c73984110846198c3afd3e11cd11cce0658ddb012e06cc07480e501c2019c3938729053e00dc0fe820b09ce382473c826b0082144c1d180d70cc2198c3c18e7311320d6a20fc28b0126072c0e981b300ce1c9c28c879508161d7c40f809701ae1e1c44888230e66107c6f08e151c3a383c39c8936929b0fcc639441f929a107c137826b019925360e981cb08160384393872903fa07fc8d0829f019a1ce46f18e2f126f0fcc2f38c72883f14640d98067012e035c3c4888310c61e1c44887bf0f0622643ee81d30396102c1d182510cc60d2c4a68739126e107c6f885e704a925363308519036603a407280e10e52396c72c8e291c72179c14f829b006e0a8424682fb0b061aa431049378e72107c1f9893704a9107e04b85190e4e31cc20f89378bce390240fc09303a6072c2058519019606cc07087291b8e373c6e18dcb1b921ce413783f3053e25340fe841e8ebf024c0e981cb0f2a102c28c80cb036602643af8dc71b9e370c6e5820304de0fcc20f47958a320a2c06581b301d2038403387270f2a23746e3881f1606372490180d70d2a4754273878725da375420884231122374441193e0903f032c0d980e901ca03840338729053e4eb4949803703fa35b46e28095007a09ac06b83a30f06198433188991baa0d6e3b5835a8f2b146414580930396074c0d980e501c2019c394809701ae1e1c3c488911106208c3df88630ebe1ccc3ca8de11bd237c46f18ddf0e72179c14f826b0c4200cc91185830696058a3cac519051606cc033809701ae1e1c44888230ebe1ccc3c4888310c61e0c44c876b0eee024c0e581d301960384394881f126e27a439c87950bce38bc14d93ad054249ec6c149e9812e03843948e2905364eb4150927b1af51e561458093039606cc07480dd0c3a188c31289e91c5a1e5471849e981961cb439393ad252606b457781931af235c249bc72d0e4e385470e8e0d0e72179c9d681ad1ae6064c577481f8a320a2c0d98067012e035c3c3889110461d7c39987891106218c04981d30dd61b8c2348683103e385470e889d8e72179c313861c903f14640d98067012e035c3c388910f7e1e0c44c877701c21ca43318813053e0a6c9d6929303fa0a84129826b24f635c2409c7271c5238bc39c85e719ed1cce07480e100ce1c9c39484c109ce00dc2088423053e38ac70687330eb11d7e28c828b0366019c04b80d70f12220c406878711221efc411878311321ddc04981cb03a603a4070872707fa475427184e709d21044211923d0ebe205c4098d8103264cf240bc0971c2e35cc02181930155204e04b80670cc64b0423a807909264b6c6be475f80ce37846f78deb0e67198c9f043fd83661c9c0c483f706aa396a1fbc73907560fdc1ea41898e4e1ca40c48de887931a54628428b8126072c0e980cb0e4e1ca407a80f701de370c6f48df31bea37946b793ad247a378c0c4cdf107561a542f38c508127024c06581b301c2019c3948da71b5a36fc04b8189279e0a2c6d7829f006e082c6d5826b265a370416d83c9074603dc07793d11b610f2607480e50dc61bb433086631b76123424384ab0b410e8e5c182528517024c0749375012636b41698dbf279e032c6d38727051636f41aac5e7061b1a54399428b8312032c6d38097036603a407080670e4e475427184e71b7613a401a80230822108c3318db70086124c23a881f1042208c44c889b1122205c3a987870886006406b855d022603d40778d891b5235ac0d181428313038439481fd04060a7c6d740938dde1b8c0a6809303120d5414583c306ae) (q (ReplayFast.packedGroup 6 0xa2c0ba9223022a240a145c1750d5e2d6c569816f24f648ea0bac6af0ebe2b4c234809326b21c9c37186ed03ae07344f48e291cc20a2c6da85a70b1a396c34a85e719b105b60b686af16b62b4c065809326b22c0c0d9806702ea4a5c06b84690e4e1b8c37685a703aa494401252978d5e032c0499359160606cc07480dd00ce1e0c3c2889911361dac3d787a302f2000c08a8da903be01fc311928f891e14f20bac16d0d5e2d6c56980cb01264d6458181b300ce05d4911927b01ad4a1671482d71cc149ee0499359019606cc07480e100ce1c9c0ea802505ae36bc719858d0bce2274717879b09ce220c2088423104a11cc2498e2aa4471e1c44887990f0622643d786af0ebe032c0d980670e52075491189031b6f07749428bc492071abc5ad809301d2039407087271b7e179c6de84e717de108c6db46af8ebe2d6c56980cb01264d6458181b300ce074c72f8e291cc20b5c06b8785113620c414589031cb50a2e065809326b22c0c5ad81b300ce1d7c5698e611c520b5c06b80e901ca038439384e717de108c72b416d8ebe2b4c23480cb01264d6458180670e4e1b8c376817102da1abc0eb81cb039a27a46da85a71c5239842c682d719b21a5414546af95a61abc01281d308d2024c9ac87270dc61bb42d3923b24a30b5c6d78e330b1a336435c8cdca4771abc0e9800901264a240c7875f16b6032c9ac8b030366019c06b87830f0e2264448876b0f32488c0c9922d113a16347298d852732382491cc27724f948b60338db31ad64e646d5804104ee01f2911c1b300ce27a46d4921f8b1a0542357c18f0ebe2d6c56980090196024c9ac8b030366019c7148e611bd20b5c0c8819301ae36646bd87852732274c44d8dff05421d4c3e786aea43b2c0c3938729243a31540be8115271548769da83ab1b5e38cc39c858d0c414866065809326b22c0c14682910402382c704869527d148265ad8ad30126032c07480e501c21c9c6b884e717de108c6e851b985420c1a71bc4e909c5303e6f181911b252f0e1008bc2913b019c0a8475f8196024c9ac8b0316b606cc0338ad317fe035c3c4888310c61d7c6b88e371c6a38bc607889d1bc538de569875f1ae2032c049935916062d6c0d9806717fe035c3c2889b0f9e0eac71b828d054246e271bcad30ebe35c41d580cb01264d645818b5b0366019c5ff80d70f12220c406800901ba03940fe935917fe09741a58e3707a546e60048dfd81ba0c1a6f5c3ed060535f637686e308d2169c393872918aa312c2f3858d1b7935c604993590196346646e8ceba406377263ec69509a9227644e8e32986f064c7198c278e4e1ce42f38aee981f06cc0e58daf1c66163439c85e70c412ffe16a93f28ebf2d6c56980cb01264d6458181b301d2039407080670e4e130427184e709de48f4274875f1c6a38ac16e8bef01ad1d7e01b8b5b15a6032c0499359160606cc072806705aa035c3af8bef1cd637446be8739075600f45ff92db039637aa5ffc4690dc61ca437685a727c636da5f7c7871122208c208803700ce124c9e984748ebf032c049935916062d6c0d9806705aa035c3c38891104603949e9875e96b72b4c28b85151d0127a672f81cd1be50026049800913d238e45e4800a93d3024c00489e916b62f247234be38d2a1cd463144cd85aa0eac00a801702fa133414949e98196024c9ac8b030012389416a81b300ce035c3c48883101a032c0048dcb012606cc07480e501c22f247238e4526b2389416a83ab0e4e1ca439c8c5507b2179c1a58e4109ce207e01b825c86ab163439c8c4a8013024c5e4800885fb019c965400985fa032c04993591606019c393800b126e00246f48dcf1cc238a472f81cb1b6a04541aa828a801327a40499359001624dc17e80cb160606cc033872917fe207c06b80090f0e370c6f1840b11220eac61c8c3510461a545f1481f8a26207a004c09300164d6449b89e917fe032c58181b300ce035c3c187891132220c3ee880d00121ce46ed8e3307560f4c1a5920917de3822004c0cb01264d64581800b126e06cc03380d70f12220c40689e907ae0d2c1ea878311321dac0e58bff00124f9c020827500f90026065809326b22c0c0d983ab11ba0a249048d1900112ffe065809326b22c0c0d980671c6a4ed4740921d01ae1e0c3c4889911061f7440683d324322fbe13a82a305f127a603380cb01260bf40059359126e0fd44f44be3903e1ce4358875f81d2038403387271cf247542738e730822108c3af481f8e4e146440f4b3d85462e72595d1d51cf127a69ac8b030e4e37a46e78e611c52397c0e58db5022a0a2c34a85e7127f1d0467d428b83660a2c06b87871122208c3938e5b252e47541a58e590b1a4c5a357c09326b238a40658b0301d2038403387270082080400c828f08221a549b342fd81264d6407480e10e4e1cac0eb86c70016102c49b82fd16561abc1f983f905ea39847148e49127e00dc10484e70586396c34a8b0c927f024c0658dcf26b22c0c0d980e500ce097c12e867906960dac72c8db50a2e4af2357c09301d21b1c00581d708160bf45959359126e032c58181b300ce1c9c395872913d21abc6ee8e35276a2c746178c3505860b14104893f2452132c91e8e7a927f024c9ac80cb276a37740d980e500ce09e412e8e5506960dac1e98dc1127e202a357c0cb0126) (ReplayFast.packedGroup 6 0x4d6437187290dda1abc145829107561b1c6cf8ad31cf21ce462985a11cee161c6254c5382da0624074800901de4c1456987e31cd92b4e0b6818901d2024c3638d9f26b20a2c0e68be30d5d1f8e06e87e286ab18bc29e416d831207340e5800901de024c9ac87270dc61ca437684690b4e2b4c0b68bc318a60eac6288c4718aa35f434a87390ff60d546df4d7d9d0216346e04c538dda1b8c23485a70e4e397c6da8e611af6163491e817519b12f0e37686e308d2169c3938e291b5e38cc71a858d0e7233720b6cad30dda062437181cb08d2169c0e6800901de03dc0499359050a0a4435383ab06aa1fec2f3816d1c890d563998355167348f46c243558e520d523fdce7b1cf21ce46be416d81264d6400480ef03120a140e686a70756072c148811515a603140658b03082e179c7408d850d2a05b4704939903ca4e6a353ce5f1af6179c59c42919b4248f46b542859c6635d42f382848313002407780f501264d643938de31ade48f46f8932d1bea1a540c483c313d2179c5434189801203d40778d6f247a024c9ac8de3265a37d40c48df282db019c0208201271e0a4a004c093019603a4393816d001237548ea93f71ae100260b680090196024c9ac8b03036603a403382910d4e072c0e68bc318a6035c3c287891136220c3d187cf106220344318d8127ee1c9c6c091d51b6e303c3fd811502fa0eac72f830d861a396a607cdc1181e39826dbc7271c5236bc7198e350e7218743a683d718e610149f64d819b7638b472c8c0f822a0eac0be49d3800e01fa3fdcdb51b7a133463e46a7852205b4065809326b22c0c0d980e900ce1ca456989d31786074c01282d71bc636bc3fd86a702f21e943d1889111361e643d88db68d4f024c9ac89d315a603a40b68bc3004a0b5c6f180092512389c3ac8c530522032c58180dd01c2019c393818f181e064c6ba939900ae37e405c804104ee13a403e876b113220bc26986a70d7233fa4e9cad3012600240b68c530522032c9ac8b030366019c39380d70f0a226c3d1883113a64a240e980251b0205e400a81151b7636bc8ea92209b03032c0499359160606cc03380d70f0a226c418829100121c9c9048d8123aa486c00a8115244331f46de521b8e4e36048ea80092412032c0499359160606cc03380d70f0e22443cc8785113620c43c188990ed60a449108da91be231f40a885832435488639391d5031e032c0499359160606cc03380d70f0e22443cc8785113620c43c188990ed60a440048193245a22742c1921b18fa393c6c193992472381a90dc0e901ca019c2088007090a123c03f4d81831e05b400480cb01264d6458181b31bde36ec72681931b024e6491c8e04a413063c065809326b22c0c0d98de31b5e389c0c98d75273248e46fc49d38f0a226c41887cf0f462c0c0d980e901ba1c9c4e9817b02f2005490483ab1cb239848ea8c7d1cb548263c4888310c61e1444d88311c5238b43ac8de31c6638d4267873909d2187431186251c62129429b49d3836603740708727031e37ac90489d31cb237a48ea81910326396c6cc8d7b0d2a015c26984e90171274e39387290756274c62a8c5123aa486639c93b8a41337d4730922107560a840be8013051937ae3938e291c6638d440fc73915151e363c680d6852305b4065809326b22c0c0d980e901ca03840338727052207343578bc30516314c06b87890f16220c433880d110a2b4c40f91d51b3e0eac5f18e790e720f541ec834b0e96098c33086be97c70eac3948be29b4336fc2f38dbc9b3f3a042f3875e903f4d6414583ab0e4e39d473985e70e7239b41ec84e70696207a5e1cbc305aa0b5c72c93f71cc12f0e9ac8e291c5a4fdc5ff4b5b97fe4a124e9c18f1bde06440c98d9f1b024e644e98bc31c090a460b680cb01264d6458181b300ce1ca41458c5316b60754569802505ae035c3c18787113222443d78799052236846df8db71be53686148809326b205b414580cb16b60754569802505ae314c58181b30e4e179c6d091d51be2497c6de4da182da032c0499359160606cc6f7925f1b750a46065809326b22c0c0b68c530366019c1458b5b03aa2b4c01282d701ae1e1444d87cf0e4e063c0b88da1052239ca6d0c171031e032c0499359160600240b68c530366019c1458b5b03aa2b4c01282d701ae1e1c44888230f0a226c3e787270bce37ac8ea8df11b7a06440c98da11b064e644e982a1243137ae2f380e91bde39b40c9930496b7024c0b68c5326b20a2c0658b030366019c39381d30d5e0eac16a80d716b61e1444d87a30f9e2b4c0bb8013051a0a4c1508deb1ce63a048ea93b89bd7032c0499359160606cc03380d70f12220c406816d001203742f3875f0e7237ac1ea4c5381d21c9c36393df1ce64fe45954b5b831e024c9ac816d0516074c35782d50756032c58181b300ce1c9c06b878511361f3c5698b5b1ce63a04148cdf323aa06440c98e791b46361434a89d305420a425adc6af0756179c3af89038e721ca4517475f8e4e486a357c7271cb2397c8ea85e71cb50a2e97f875882db032c0499359160606cc0338ad316b605b46ee8dc924120b5c06b41758d2a396a0b6c72702ea05b4394828b18a231543578ad30196075401286a318a50a2e0ba86af16b62b4c065809326b22c0c0d9806703aa009414580d705ae49ec08a8dae8517))))) (q (q (q (ReplayFast.packedGroup 6 0x4d2c1ea8e810a26025c0df806705ba035c3c2889b0f9e38840b78e330d2a0eac101829282df0f54710934b1d02144c04b81bf00ce0b7406b816f1c8a09bc36682dd01ae1e0c44c8d7082df02843c2889b0ea61e0c44c877707aa025c0338729275a0a6c14f8d85054207f401e8c4d015213140b7801887ab4d2c00483f50c3e205c1ea890301de1a9c624800a9207187c9a583f5102e0f5473082d701464f7c0e0809700ce1c9c06b878311321ddc735800b1c7236dc3534733854a314a1eac1c1012e0eac1ea80ef12061cca1eac2d500e60a0439391d501464f7c00480670e561ca406b8789110620346258e370e720f5491e91890a360b1427180eb18ce2e7429782ef1c7630ec2498e3e9c6f4f7c16a806701ae1e0c44c87771c8e028c39387331b6f0a9428d8c539c6e313240bc3f50012205c5f7cc4917dd205e30f934b18a6398416b872707ea475405193df0382025c004806701ae1e0c3c3889911221ddc7359209247a462428d84e309ce13a4015841101d636dc0858663102e3782904ce611cb2386c9068e3e9cd7312c1fa4c4981461c9c6244c53a6961b8c39383f523aa1bac341861f0382025c39483ab1cd61ce46294e6b9cd603bc3994e6b9c46080c16a872723aa028c9ef806701ae1e0c3c2889911361dac3e7828d1896391c4a282a50846361c27b84e498971c9c05180091893146c08682918522139a30fc72707ea47549a593df0382025c00486e30e521bb430f8e611cd64d641458e2907d60f9c005828506960dcc1f682831b5e169c6f181150b1a2aac98b817118921ae46254e6b9cd60fd405187270e52482290dc6a30d524b540b88af49cc300947304e6b8c3e1c9c1fa91d526964f7c0e0809700ce38d47068e2905b60a149678ab78f7e1e6416d80090e520fac1a59339156e09c46d793151c4d2fbe91e8e5c928b019c7118e751c8e39ac13780430926020230fc3f501464d2c9ef81c1012e019c39382850c3e01cc9ac828b17fe035c8c4851b1c562fbc27342858146002439480ed01de0a1414f802923e5187e9a583c3083e1c9c1fa80a327be070404b80670e52035c3c188990eee187c4a29209853e00dc73fc51b09cd314e6318c5f0d42319a626c03d0159251639c934b27be025c0e083c3083e019c06b878311321ddc371872707ea4754375868301461ca41458e0d0cc6317c0b882850a3600f471b80aa8c3f028c04b87270e5238d414d829f054200dc10584e51c1613a427a8041015a361a1ecc5e71c3a1ce41d581c10f12220c406886307b20f541a583571b421d3430f87fb8b0605921fad34b0bce39ec9ef81c1012e00240338729241238bc16b87fb128a396c1f5834b128e035c3c387891122220c3cc87bf101a39fc1fa494781ea03dc6298df0928b38bc39483ab0e72251c4a280eb021a31323fdd34b0bce39ec9048e2f05ae4f7c0e0809700ce1ca406f87fb01ae03d407b80ef1be239046c182831cb60eac39c830b080a393c1838b35057209dc70347fba696179c73d92091c5e0b5c0e0800900ce1ca43c388910f321efc3fd921b1cb51fee3c48883101a147473680df01ce39ec16b81c10dc61bb41d5873907b20f543fd834b07da488472083f31be205940fc862f0b39488606f830a87ef39ec37586e30e520fda904d34b0bce39ec9ef81c1012e4884904835aa44303dc0778e41275a360a906c26f267d0fde34192f318bd0fd616b80090e5238741fa8e5b07d60f9c1a5920c87eb0b5c0e0872907561ce41fb8947128a0f546f880eb02120fd4720435b80ce1ca4050816b053e3874014803703fa082c16d8e0701ae09ac020878307462264330835b25e5486e1f583e70696483473f8e1ca41b019c909827104de393c1ff8e40a413039c071934b0bce39ec9ef81c1012e0024033872902d60a7c70e803303fa082c16d8e0701ae09ac3c388910f7e09441a5815f07d636841ab8e5a9ae31f746b84e7f86e62f146d04e5d81ee03bc6bb4db780ce208c3df84750926385c71d820304de094a6c0c26f074535c61fa82fe98a70a0c72040cb8e52028414f8029019531367208e2f07861cac394810b020237c42058c479b060b1458ec2a51639032e395872901420a6c14f80eb0416032a430c4730fc7160c0b04291805603aa0c4c2a3048905d629186c682db080c138920d01ad032e08082c881271ca4050829f006e1c9c29184e6801303a4065800901de024c6b6923d0d8e35c2049c00901de03a43938729031207340b6930505221b1c43080931cbe39e474083ab0791024e4308291001203bc074816d260a06240e687270e521f8c6288c5501261ce40ba409385221ca439387e318aa03a43638189039637040498c470b0e185473f862f1899024e0d980cb01264d6458182910312072c0e6886101d21b1c60787a511221e646e0811500ce160c0a847e390c203a4004816d0d8e0a440779305031207340e587270dc61bb41d58db51cc2396c34a87e30b424be472e47e383120734074816d10c20eac3f18e5890c303a4049816d0d8e0a440c481cd03964d6407287271c5238b46d78e331c6a1ce44308cdd0b0e38c42528ad38cf2122a430c0e90126002436393591c6a06240e68e291c661ce40e58daf022a0a4406381b300ce160c310886111221e640a84291801203bc074816d260a06240e681cb0126) (q (ReplayFast.packedGroup 6 0x497c28f8b5b01ae397c3c2889b1062147c91b525f86b64d640b780970012019c28f8b5b01ae1e1444d883124be49ee7148e611892393472d525f812e019c06b816f0e4e1ca491186a78f12220c431816f0e4e1a9c39c861d0e9233fa631c1bf18c60a0c4b55251a6b2491e0b783c98e4e1ca47398e331d0247541d583c91cf148e63c2889b106248de1ad935905fb05bc04b8e811c660bf47268e78a45b2f146dd4e4d882e31f20b6c16d1c6525ae0df81c11cbd0d6e004835b12d631be28686c7004a4f7c2898c491cf125ae1ad872900120f9c1ff924b02de1c9c637896b021a312436380eb1c3a0094050896f0d2a38324b5c35b05064d141ad816f18de1b1c012872900120f9c1ff924b012e1c9c4b5922d1c9a47540868e4f01d602844b786951c4d25ae637835b0e5200241f383ff249605bc39386eb0dc611a436380250d06198c4b58df7821a03aa637c35b05064d141ad851f004a1ca400483e707fe025c6378df7245a147470d522d80121ca41f5834b00ce0b6c06b8de78f061e1c44c88910ed61efc6f34df78a3a39326f3c0671bcd31be1ad851f004a1ca400483e707fe0a0c0b781690e5a1c9c9168de11c26312470e841718de0b5c7069293275a37dc6b981ad04ee064c55d522d8dc6147c37584690d060d6c012816f0e4e48e26f3c27100fa001412843f587ea38ca6efc0090e520fac1a583e707fe0a0c0338de704e2094490981ff1bbd31be1ad82831bc21ca400483e707fe147c01280df01c6492c0b7809700ce035c93887850326226c6b98831275a31f47064b2b98de035a4e9c2d324250d6e1ad810d02de00243938b2b0d8e39844e98e5900ea475490cce5b01d61dbe39380a10ede25ba4e9ce611c2a1c9c37586e308d2274a595c35b1c2a05bc39386eb0dc6147428f8e590d0648e4730435b82de0d6c39391cd27be3a0428b8513165639aa4e9c68324710d6e0b780090e4e48dc363835b1c42388c39c810d12ea13364bb80ea86b706fc04b8067246e1b1c20f80d70f12220c4318785113620c43c188990ed605bc3938729245a11a48ea84cd06b60eac628921918a90d6e39391d508d201d40df8097001248ec4e9835b0eb148ee7198c27821a48224e9c1bf02de1ce430e8623021a4a3c311816f012e274c26784e90a751d7e0c98c26899b06fc04b806701ae1e1444d88310f9e1e8c0b787270e521a9c3af810d0756080c26684cf128605ec14684e9014e063c15080bd1b0d48b60b787270dd61b8c3418e6b245a48e63318cf319ee1a8c67a52378a3e107c91b851d1c0948de0df809700ce035c3c4888310c605bc39386eb0dc611a434192371c3f388471187390c4233dc2c284711c3e12e464f5237837e025c03380d70f0e22443df80e302de1c9c39492370cc6313c67b83ab079e1ce471992c304b148de0df809700ce035c916c16f0e4e1ca474086a724470eac39b8c54a41f2084906c89b1061482605080ea89c7028c2714e6b8e4e1bac3718e731cea1a0c39c8cf719f61a8467f4e3780ce035c3c188990ed6020400283a29c2f1ce473c46218e721882702c16f0e4e1ca47398e1b1cea1ce462a83ab1c5a4a4c702826b16cd36de70693ad1ae5274e03389d29b2335ec9d68e289ae34d2c7304c6781ae4ad40a84c6382d21ca40da93471bd20dcc1f54c538e4e310605184e696eb492c07548178e52318c354881696e72dcc5ba86a316ed30f66f88aab1b79205e394881697cf0b4416d8e0e96731ca461f8c410d6230f2598c07301d52cbe71a93ad1b0d240e06f8306902f4b5462e422981421e1444d87530f0622643db876b012e019c394829b053e0a84010803303fa082c6fb804104ea0064114808102260cac24a84931b22387c9078e168f17019c331826b07451a9e3c388910f7e38d4050816b1c460f0c20f800900ce1ca45f3826b03fe0a7c128802900660d2c1ab815f1b81187e137861986ae34821eac2cf05b2383a142c6710d9505be39386eb0dc61ca49a583d51d0205bc8ea8e73050a186417e8e5f02da491c0da81731be60a0c91b8e4500164d3471086830cc62cba0b6ce8105ae145c04b800900ce1ca406b878711221e640b68e2107d60d2c1b98bc51b7d05b616b8517012e019c101816d0cc6187c1d142fd8c32025c0df82fc8c3303bc59c42fd9d020b5c39391d51ce6145c051806701ae1e0c44c87771896391491e851b0e663612142d34b07aa3a04393816f23aa39cc28b80a3012e38cc0b58e2105b6198c14283f51cbe06fc17e4285850a05ba17ec0a302d6388430c872723aa39cc62582fd0c3f09bc72246198e4e47547398493231239a20b7d34b07aa3a0473c816f01da03d407b80ef1be639146c282831cbe4eb4719869507561ca48cd8b31060e394c13b82b91c1113167108e810dd61b8c3948e730d06198c62d416fa6960f547408e790a26025c0b4800900ce1ca40b78e5f07ea38cc16b8695098a38841f5834b06e64a9495e8da0898b4d2c1ea8e8107ea38cc16b809702d21ca40b68e4504de2dec99f8619166105b604b800900ce1ca414183eb07ce37cc1a583ff036a05b472943f5812e00240338729014205ac9208e21053e0fac1f382a105b607f4105834b07da382413582510f861eec43388990f161f7406b82f9036a39141418df282df4d2c1ea8e8102de4d645f18e3282df) (ReplayFast.packedGroup 6 0x2e620b6c255049102f605e934b27be3a0428b851301831c9c06040bd82da05bc5d880bd26960094005896f02f61d4403380770e4e1bac3718729165a2d9c5b186b105121a543518b6117764754341417b82da02f49a5800b12de00945d8816f012e05a400480670e4e1bac371817b019638341378b6716c61ac45b0868308d21d6497092b125ce035a0bdc0bd02da4d2c005896f004a025c033817b01ae07041fa417b801202f439483eb06960f9c1f68bb10a3a05b49a5800b12de00943c3889102f60bf41148e1a85fb019c13784cc82f72adc70640bd976205b40b7809700ce1c9c4b5894126b224dc06b878511361e8c3e78831128a1fec17e817b1cc239648ea8e5b0ede1a5463e84d3002a005c2748179051e063c15082a51af6040405e417b926e25ac04b87270e520eac4a1817d02f6004c089818f051a0a8415282a3250a253217ec7fb128a25ac04b8067176205b44a09359126e035c3c2889b10621e0c44c877702de1c9c17e8e611c9a396c051923d0a361ccc6bd42fd8ff625144b5809700ce2ec40b6894126b224dc06b8785113620c43e787a302de1c9c39483ab128605f40bd80130226063c14682a1054a0a8c4a6923905f925366d28d871c16017492f47fb928a25ac04b8067176205b44a09359126e035c3c4888310c61e0c44c87dd02de38d4714894d0ff64a24716897715a701cc2538ad292ef38d40b785830c420f224a6ce29126e1c9c2038e2707de09e46388c730d460bfa3fdc94126b238a44a28e3512d6025c0338bb102da24dc06b87891106218c3c2889b10621e8c039816f02d200244a6921d05fa1fec310494da6b20dac5e14945a69225064b58bb102de025c03387272696107c06b87830f0a1e1c44c889b11221f743d187cf10621efc4a2894d1282396470a8e6123aa09bc72d92c118fa198420a91911cad25060b782812512107c4b580970e4e1ca41d58c5102fa004c14682a5260a250498f8e22928325ac04b816f075605f408787290e4e250462a800900ce09bc90992c1069625dc0af8c0e929b25140b68009129a49ec0658e28929b25140b68009129a386c706851d019525364b5934b083e2f9c4a649778e4e1ca435886a918a20f1c17f494d928a4d2c5d8816d02de00243938e351c5a4a2403a83c90e7225dc075810b081625346f14be781422ec43948be6928b25ac04b80672696107c06b878711221efc3c2889b0f9e1e8c3c188990ed62ec42348e1f128a0eac70a8e6104de198c96049458dc61bac341816d02de025c393872918a231544a1817d02f6313c0098113031e1ac41468da5128a0a84152805f1b0e497e08080b69c3f1b8c9a586eb08d21a0c20f896b176205bc04b80670e4e1ca470f8e151c52398413780a10cc633cc1d18cf703fa1a8c928c29d0542489a70fc16f26961b8c37584690d0625ac04b8067083e035c3c4888310c61c9c9288e1e8453146c11484171c3949460b7816d26961b8c37584690d0625ac04b8067083e035c3c388910f7e2ec4004826f24a2032c92f4bbf8cc62efc631525f88d21c9c3948e352672198c62783cf19ed49469a586e30dd611a4341896b012e019c20f80d70f0a226c4188bb10e52038c28d925117cf0a7c5f3829aa4a338d417e86631025491e274853897cf07f41509246976305b40b780090e4e2f9c9a58e47019a38fc5a1851d0196389434a8a86819b002c7078e470e4e1bac371872b0e5211a4331868319e6313c5b0826b019a0a0434a82891c822ec491e82c497cf05b49a592511c7e14740b780091c8a2f9c0658e24a4a305b471c81bf012e019c9a58e4705ba035c3c2889b106205bc90c93591c4a2f9c17e4b438e4e2d0a3a8c27904de1d447095247812e019c06b878711221efc0b7826f245209441a58254a45b1994447c88f10f12efe5df8cf2a43311a437186eb0d061c9c71c8e0f1c8e391467cc7390cc633da67ace450b1a36c2631c72719fe33e43588cf497cf38e491c8e4692df107c5f3925a899b038c394829f053607f4150928286b74c641698e0e82db05bc004872706b601cc9ac816d0a1a13343638c631cc2043407589770d6e25ba631d3df248d1336286846918921b1c5cb416d86b60024631835b26b201cc0b7816900121cb4393872902da133414183e707d60fb41a5837324321b1c012922d021a3124075809d12de06b434a88f71be2064c6c1522d8012378c6d7810d022a03ac555809d032635d290cc09700ce1a9c35c82d701ae1e1c44887990a3a48b2266c16d06b64d64039816f00124a24363921924a2497c26652199cc204346249218a4bf1c9c394925e899b1c9c71a8e290e72043426652898a3e1a9c35c927b250b48e41e4527b8a3a396291cc7270e520eac39c8c548d73147c28e8e748d4f1474716416d86b64d640b780090e521a9c1f5834b06e61ae4363816c8d731a9c1ad80090e520fac1b9834b26b205bc28f816d804a48e435c816ca46f48dc06b46b988d21b8c37685a70d7148e6353835b00121ca41f5837326b205bc04b80671b5e312416b8dbd01ae393491bd20d0f091ae604b8727022a163466c8cdd0d724c5a353c35b26b205bc04b800900ce48dc3638b5b01ae1e1444d883124f648e404b806706b64d6491b86c716b6035c039816f00121c9c39486a724bf0eac4a18df6a46f0d6c9ac809700ce))) (q (ReplayFast.packedGroup 6 0x1fc0a8848f0b0619e42444255817a03340b7934b128a107c4c28b67052e09545d88b4284ab4d2c20f816f128a261414b86ef0dc60e0c3cd82550fbb14442898e8084ab4d6c150809b0e4e1ca404f8009031a043c933818f16ce0a5c03380d70f061e1c44c88910eee1dac3cc8b2f12d209549f880a91ae601f415991d684ab026c03380d70f0e22443df878311321f743bb82a1017a237413782fb24521a8412a83a304ae132400281ff06ae02b46d582b31ad525a60338db112ee383a3cdc79b12d1261605e8ddd165a372c6eb8dd51b8e026c28980cd04de03dc05080bd11ba019c39480d70f061e1c44c88910ed61efc4c28da706ae2cac12886a103fa49424c2c26f01ee02f44c28117263a362a4c2c075014202f40338d7900fa371401d8043041600e42108dd0928b4d2c0b780bd11ba25149ac8b2d052e2d9c55b8bff165a1c9c394809f00120634087829708d22e5c05e88dd00ce261404d80d70f0e22443cc8a2716c21a546be815096c3019c90f8e32944f289c6e0498580ce38bc6de8e7901321634633495f9c82389434a8e46928b02f4066934b083e05bc5bb809f052e2d9c3938729001206340878469172e019c4af80d70f0e22443cc8b75269605bc20f8b77052e257c3938729013e00240c6810f0dde1b8c1c18b6708d22e5c4a2898526b60a845b0495f8dda1b8c23485a70dd61a0c04d8e7b1b7a39e4979858d12bd2d8613784690dc61bac341806716c248a4913866325aa0f1459549859c824a546d88cf501364c5a4a2cb77052e2d9c2348b9700ce26144a289691c82026410192f31b012dde23486e30dd61a0c05e8ddd1b8e198c05e8dcb04de376c39c8b768c3f187c6dd4bb19c3a187c6de4b67801203d407b8bbd1cb9261620b850f01360f543938729013e00240c6810f052e019c06b87830f0a1e1c44c889b11221dac3a987990f7e26145b38b759b5a4c4c0a84b678e4e1ca404f8009031a0464087829700ce080c00c803f1b2a36241378357242526163938729013e00240c681191c4a364c98e8e0c926f19cc12f46a7a7de24dc712416f817a237400487270e524d2c3538dcf1cc2027c0c6803502de1a5435cce7f1cb505be0b786a7a6960024353898526b2207c35c49858d4e02f400487270e5226145b380a323aa139c6ea803503192d9e9a5841f0d4e002440f8b668f371c9c394809f001206340878297017a2374033809b0a261a547068daf06ae053c3cd88830f12035c07a80ef1bc64a2c6ba4969817a03343938729013e00240c6810f052e019c71a8e81165e02649ef879b11061e244b480d696cf02f446e80671bba371c6eb8b2d0136144c94993ad1b8a35b40668ddb03fe09ac077873907461a845bf49858dc64d2c37584690d06107c35380bd0012019c39380cd130a130405184e7006a104421191f91ba237746ed92ed0926145c39c8475130e208c448878701ae03bc91e8d6c930b4d2c3538009103e26125b0c7270e52027c004818d021e0a5c05e80cd1b8235f47118357262e25a607a80ef12d1261637186eb08d21a0c05e80091bba371c6ed8b2d021a1ce433180a1130a03aa40fc72d0e4e1ca440f4b2d817a3462353c6a701ce4d2c9ac86b9052e1c9c39480e300120634019810f24ce063c37786e304ba0d2c1be8c4901be02f446e919b06160fb43c58b2d0d2a30f2596cdc1155637d23c5cdaf1556378a35cc0bd11ba00246ee8c4924051a9e05e80e311ba002439387290f161ae4596818d00660a7c3538695189214747364b2d8a3a37523c5c009189202f4066934b083e038c46e80090e4e1bbc37187290f160a5c0c683830066043c14f8b2d01ea03bc4a289690d2a37c49458d82928b1b8c37584690d0638cc4a689448f17143407180bd11ba1ca46ee8dc71bae480c04d9293275a0a7c6e28d6d03fa03bc3c54b2d8a1a02f446e8067165a026406b878711221e6459786951c3a25dc6de4b2f80ce37044bb8e22965b14340718067061a38346d7809b06ae035c95a9332956f070c6e08dbd144f1a546d7497786ae053a4b4cdf52516361a4a6ce350cc638324a2ce351c1a36bc39c83571845250616c8e0c903f027c933818d004e046407580ff021206c21fad2790ed505be05e80090e4e1ca46e78e29013e05ba186c0bd00121c9c3948dd71c5e05be5e0818c819b070c0e38dbf052e376a05ec0090e4e05bc05e80ed01ea03dc18683f51cba379404e923d128e1ccc01280cd1c7e14740658e250d2a2d8c03d84a719391cce28f925916e90fd618680bd01de03d406380c3018a03b40b780970012019c394828318920f9c1f58df11ade0ffc1a5809d275a492c0758de30a3a147c6f780251c9a20cc44887990f7e377c6f08373178a36a2186c73302de02f4077934b0e4e0fd46bd8e611cbe48f418647fb9c2a398439386eb0dc61a0c72c87518cc633ca1fac3f50e6705bc05e80f726961c9c3998e5d1c72391c712809d1c8a05ac39c92190ff638fa399c16f017a03bc9a58727165e36443999359103e38ca399c0bd01de36dc9a58b2f001205bc39387330ea239ac03a923b0e721fee5b380bd02de1c9c03d84a7193d1d4639386eb0dc611a4331868312d233dc39c923a8e6705bc9a587270dd61b8c28e8683177e3812266d28110410fd61d5816f04931c9c3948a2684530fcc617417b854a) (q (ReplayFast.packedGroup 6 0xa3457681931af50306234873300e22c0c3cd8be31c3a37c4060806b27be48e41ec84a901ae0a340788d828f370eac23481050e4e1ca46fa8d9f09524b4c1468adb0f2b064c6c346818d0246c2273c0710dde1b8c27346b38d661a923c5cc5b02e22bd43acd2d1010d1ace03886e30dd61a0c08286b28e6733ac46d46b9902e318235bce23069a3952262c69509891ace25e868f2402022a352c0090e4e1ca46a88d5b1aca0eac34a919518a1139e202837b09ce057a340d2d123f9139e00f91fc86b7179c00487270e52488c6a8430d8e4e1ce42f38a8a85fb38d437586e31c5a1a0c4a6881284ab38bc9a582551b910a36027810500e2022a12ace330bce37aa048c055012105be027925681a3034416a82d31c2903464a08e28817b0a34009820302fa4adc70e400982de02f4004872907d60d9c1f3935901a20bf4207928b24fe09541229263239d095605e816f05fa002439483eb06e609546d881c51c890bf6068816f00121ca41f5834b07ce0fb4141868081a305bc05e80090e520fac1b992a504a902f60b780090e5202f414b86a4817b0d6c051830d04aa030c068816f017a002439387291b8e372c3598dc907ce0fac14f83ed069600dc17e84e68d670c3405e8dcb1b8e09bc393835b23aa13040b788dd0dd61b8c0ba80250d064bb45938b0b247a49fa1adc35b02de002414b87290d4b0f9c1f592f507da0d2c340c7270e52027c004818d021e499c0c7829704aa1a0455581c51be51a066d481bb1b7d0d6e1868255018603440b780bd0012019c3948dc71b9609bc35280a124820a7c15083e707d607f4948430d84aa05bc05e80090dde1b8c394828307ce0fac1ff837f052e370c0dd8dda84ab05bc12a835b061a1a043dd800a8d030024624825486b700245f7430d84aa028c00487270e52312c186818d006a139c286852312de1a02186c25518961c9c8ea816f017a019c37586e31b8e37546e5826f059a1e6c01286830a2e198c3ca8913268109560b780bd11ba0024393872904aa4d641f383eb07da0d2c1b9830d128e0d6c04f9267031a2d9c0c7810f05064d2c3c5869500490c360b7825500121ca41f5837306ce0f9c9ac830d0d4a027c93386b30016103c0f587328d671c9c39486a5013e00240c6810f24ce063c0b783eb06960f9c1f682830f160b5c9a58024861b05bc12a80090e520fac1b383e700e6019c39386b3013e499c0c6810f0d6e103c0f580eb0a1a1ae406b809901360c3235cc16f00121ca41f5834b00ce1e0c3c3889911221dac3cc814f02de002439483eb06e60d9c05e806700ee4dcc6d892ab250d1ade3938729013e00240c6810f0066499c0c7816f07d60dcc1a583e707da4d6403980670506207c3c580df0a1a026493880d7128a36a2359c25526b21a969a58b2c84ab05bc37786e304aa0d6c14b8b670c3f28f49e383ff06fd0d6e07b80f502de02f49cb8dc284ab05bc00487270dde1b8c394825507ce0fac1f6834b0c3e027c14b9267031a4bd41bf818f0066043c1ff829f06b61e2a30fc0bd1b8e0b6c9a58ddc84ab002439387290c3e027c0c68033053e1ae412a816f017a237403380770e521efc012895f0a2e144c98d86b30d4a1adc3ac826f166a0a245dd47bfa39a1ae630f86818e4e1ca404f8009031a043c0199267031e0a5c0b7806707ce0fac97a829f07da0d2c3c5809901ae1e0c3c3889911221ebc3cc81dd029e36a230fc25502de0f0c05e8dcb1bae371c30f85131ae1187e13780bd1bae026c0b7800900ce1ca406b93410f0e372444887bf25de0faa12ac16f017a002403386ef0dc61ca41f383eb07fe0d2c1bf814d052e4dc46eb8dc70136379c63780d682df02f400487270e5209546e7809f031a00d435c80bd04aa4de46e787270e52027c004818d021e009c019816f16ce237404d861f1c2a4d6471486a70d2a3984430868112d3019c4a280d690c3143428793f71cb1187e05e825526f2187c340c1c51cbd187e0b782551c7202f46e787270e52027c004818d023236645b3931d0ed622643c182cd0136019c06b85111cbd09560b780bd04aa187c03993590d4e1eec066872723aa028c05e80090e521a044b48dd48d031c9c05180090e5221844b480bd00ce372c6d38b031bba03dc28b80d70f0e2244411851b18a610442118dd109261a042394861817a002403382971b962c0c6ee80f70a2e035c3c388911046146c62980350822108c6e8849310c11eee29184c68c3f02f4066816f07aa1c9c12a91d5098202f43dd8b431baa386c07b82970c3d1eee0b782550e4e028c00487290f7625a60c680351cfd1eee1ea879b098202f40338ddd1b96371c976851701ee09bc28d8c53084637442498e370ec2003c129479b8e4e475405e800900ce148c0498c53006a108c8fc8dd11b9637546e38dc90086124c07b826f01021dac44c87bb26c5095605e88dd269609549ac8b2d052e2adc9a5825526b22cb43938729013e00240c6810f006605bc5b3829717fe019c3cd8dbd1c5e02644b480d727be39e24b4c073128b019c3c388910f32493a3cdd34b04aa4d6459687270e52027c004818d0232043c01a803302de2d9c14b8bff128a019c04d879b0fba035a3cdc0bd11ba4d64513807300ce1e1c44887990f361a54999834b04b91e6e3c388910f321e0c44c876b00e6019c6d28e75007e) (ReplayFast.packedGroup 6 0x1ce406b8c7318721e0c0b8889915c21ebc96881ad03c203ec31291b31ced0bce060934b0d660bcc060840b26960a6c20f80090e4e35946a091951ac60fcc1adc73918e50c3695d892085e7391c1868e4485370284395872924d60a6a145c0c1051605ec3ca428b8e560b1437786e3070600243938d491c4a38347198daf0bce0d5c1458b9085db03ec02782ec83ab01bc0ea42ed8e4e1ca46178c390012356c037872d1cf2185c3088c2d1862075431841779c5e39043958729188d02f606086b30ebe1e540bd86af06b5022602787950756042c1ea81bf012e1cac39485e71c4201ac05e889b0f0a1ef4404817701ae0f6404482ed05e6484c12483cb05862e72044c06f0756042c3948c35099230ac97e808887b346d4037810b07aa06fc37186ed07da4d4c1a592450e6905de02791b51cfa1cb436d87290dda143c26584c31ce630fc2548501254239a42bf8da30abe311205ec0970f461f3c0bb80bc86b700241ad8d6282f70eac06083d5037e025c393872b0e520b140bd83d9054a03cc5cc89191736179c2658e2101ae080c9e0417b80121c9c394919502f634d23cac3ab02161c9c004872b0e521bb46a58e4500de179c4a18249058637ec5cc82a71aee013c05d9231011246348da87f91b2a38ec721855f18851d7e1ea81bf001235247128e0d1c6601ac28885e70d5e00246a4806f1c66042c04b8d7501e6035c3c4888310c61d7c0fa86230c5e186c71885830b0e16146d78e2d02c200d48c3475fa5a246a23aad18d0a151ade3c480d68d6703042058229083e1cb43958729058a06b435983ab0d6e1d542f38df3163a36123aac7270e5230bc5cc83f3054a35ba35bc7270e5237946bb8e450326179c56d46b38e4e38946ba8de31c66064c1f985e715bd08a600487270e5235246a58d41232a0eac11446af809e46a20bbc2a125ae48c40c78da3022605da20fc04f00de495a1ecc72b058a1c9c3948d771b0a179c5cc828ba39e092602991a883ab173404440c180121bbc37187290dda030407081b303aa373c6eb8d3f1b8e026c03582d9265a1ccc6ee9293275a0a6c14f85131b8a35b41508021008e092406680f11bb6370c39c81cb236a0e0c6d38dd90b420d5c2c38c0c8493002469f84eb231a37420eac0c101c200243948249051635440ea841f1c51075614583d91cc2030470a8e5b049211a437786e30d2a1acc1c18db50012354406e80e50db61c9c37781d50d5e304c1a88e49080a021c9c183a100a60d1a359c0dd03961e2a262c05323b5107e3dd829e85170a2c12480090eaa356a1e4d38312410a2e37786e307920e0c1ec824908d20304070872903aa0a2c14f87bb051b00243938d471a7a35948ca8d6306ae0a32145c28b07561adc262428b9c6a38346d7835705150f261ec824908d2030406e80e10e52072c1fb84a925a6107c010804f053e0f2220fc0dd01ca022a1e4c7270e52107c1d586b3079248e456d87951be91ace39485e71b3e37cc6c2869503262b72262c7270e522fdc5f886951b3d107e71a8d75186e378a1fbc0090e5a35948ca8d631a8248e46a493ad035a1d7c69a43d9a65a030217ec7270e522fdc5f884c917d9092604b80c1036603a496286c7172e107c1248e5b1c2a398472c91a1082e198c17e8db5022a0f6434a8e291b224a4c6ff804700321d4c44d87851042035c93480f113d10f6607486c70ff6179c72f42fd9c2a03a43638e611cb2198c37186eb0d061cb439381cb1cbe37a42f387fb0d2a38a46c893ad032606b457542498dc6030407486c70dd61a0c37782491c3a39ec97983d901d21b1c73d92f30dc61bac341872d0e4e072c73c873907ee33dc1d581711c5e2be49d681ac8493030407486c701ba039407087290492131417e8255053d0f661c18dbd06ae4dac60f42fd85fa38ca060c0c100120f646a840c18e520304050829f00521e6c35947598eb2309435886a118511eee082802900424b7a3cdc10d0a3a03aa1ecc0c101421ca41ec829e8eb31c9c6088c1f0992301a359d34b0e520304050829f098a0f6608283d8898b1b8c375868300121c9c6a38d651ab2465467c8d6287b300a412ac021010d033696c80ac818303044b580cd1b9d030600486ef0dc603041c1934b0e660954262807507b2354472d8e151cc236d408286950d660d4472487590f1700246a8846900ea1c9c35784a90116014402792d112422bb23acc105080a1d640f946b38012354403a87270e522fdc609817115aa4b4496f43d98dde1b8c1c1872907560f6470e8dbd1cf60d5c70b8bf887b31bbc37183830d660f641ab8be31b811ade39a83c902da48e420286b68e6b179c6d083571c411ace1d587270e522fc45fb86a58bce139e34a8e80898b09549a587330dc6002437587290d0613146a88e5b1c2a3964730806f020a198c34a878b0ff51316371934b0dd61a0c12a87330dde03041c187290756131470e8dbd1cf64bcc1ab8bf4898b09549a582490e650f665f18e2284930eac12485e7098a3a0212ad34b0e661bbc37180c1070638a47068daf1c6a0d5c12a846905171c9c719828b051b1ce460a42559c6a1bac3718e2d0d06253439a8c2281a336b41a68db2818309549a587330d4a041435980c109ce4ba48d840c184aa4d2c39986b308d21a9408280d10e4e030472d8de90d5e398434a84a925a6)))) (q (q (ReplayFast.packedGroup 6 0x34e40888d630a22035c3c18787113222443d7879903c6053c0a8834b0c1e05b2265c0d70a22358a1eac0091a92352c39592ad1a6a0b141528ba50e6e358a124c089001209241d0c2f31aa10926044800904920d6e1798d5a8493022414b86ef0dc60e0c060840b04920bce1d0835b00de1cb4043925701ba0bca1d0c119270647e2124c16d02d20e94265809b07aa0a5c0bb80091a8e352c9818d3d1a820d5c0e183f301ae2c7c3c3932f11221e640bd8d39067e0e820bdc111029d0306060807301120a5c04f87270dde1b8c394817b039204240c6803304ba46641be417b818201cc0448009049205ec6a84249818201cc044824902f704140bd44c389ce38ca124c0c126b200246ad8d49269235946b187390d2a2ab2060c089013e1c9c39480c103920634019824907ef1ca414f42498112030414b86ef0dc60e0c3938729013e07240c6801f004e04240b483a5010e0fda05ec0bd02d9034612480d087ef00246ad82299a921a549a58d64818302240608009045235421adc051013e1cb4393872927090bce0d892668183022414b86ef0dc60e0c06040bd899202f2124c34f06ae384a05ec0bd17f503060608229820a01bc0bdc09f0e5a1c9c39480872466007c0288cde82ef01a40358dac818305a41d2829700121c9c6a38d5b1a8234f403582d9013606e41ab934b1aca144c34a8d4926b64a4c9d682a11a8634d40788047019a132460a87391ac50226044935901824d2439940c182f602240bb80c11c7200246a8810326b238a472d80730e5a1cac12480871bfe0b0c028804f25a201541518d991af608a472b40c180123544081935900e61cac060417b82ee0224039817b02061d720bdc2f3075605ec044935906b60fda1fec00923290d6e1ad808887ef00243528d6486b74d640048d4b0e4e1cac39482fd0412350c16182a3232a2e6217ec073126d0bce0bd808900e64d640bb80091a92040c7178e250e5a1cac12480870586014402792d100aa364c6ba91cf1c5608a6285819509d62b0a0bdc17701124d64039872b02120bf40bd82f3018308a4060832d82120c1a179c0091ab62f8c6b2417b82ee0424044935900e600246a49233011205dc00493591a9208a4084872b05e602249ac8d750012352471781770e5a1b6c377872b080a389c1148df9068205ec02892d100aa364c715850b032a0cb42758ace85e70b1c18142ed839603aa114c073124505ee08492a282ef02249ac807300121cac0bd81771aa2396c71c8e292692398434a81070452022c0288053009e4b4416191cf12422b22114c009097a35420bbc17b081602249ac80090452356c7208df11c5e05dc1f983ab05d908a6044817b081608a417e835b07560bcc039932a87b3082411f435b88164d6471a93591c4a378c1f98e330e4e179c1ad42fda6920222179c72d0e4e1cac3948051009e4b4402a89210a162b6c56e84c915b108a69ac822882f702249ac8b0300e60024393896b02f6354472d8e291bd2397c08285110bce4d2c7308b5b0d2a25b43c58e591c9a20c444d878501ae03c49198d7a82f705ec73c934b1cf61ce404493591c5e37c40048d5b0e5a1cac17984c51b0606b41638e0703260a9c566417b81124d2c0bd83f685e70414953428d8a4a4fda0bdc4c5020a4d64039872b060e030691982c68113030404480091a7e4d2c3578732811303040448e5b051a385472f85e71c7200246a882491bfe099c0bd8e391bfe1c9c3958e2905860a8c583428d811203049a58e611cb600246a88e5f0bce1dbc146810700de1cac39484bd124e022c010804f05920a72146c0091aa2396c72f85e7020e39843b78de9036a025c71c80f91c2a01ac166935d01ae1e24441880d0f0a226c418806f1c5239341fe927b01d50a2e0378053011502f617e83c718110226179934b018200240448d5b1cf639e439c817b0012356c12484c281130a2c179934b018200243af8089017a358c0bdc10300de028439482490d66021a05ec513037e1c9c37786e30bce1ce40b689750706072c340809700120a6c07e81f303f2063c0d186231a721874089886902f220443d5408981824d2c179828d05161d7c39386ef0dc61ca435280bd1c660eac34a817b07b231446008765011102f6179828b0dde1b8c2f3816d017a1d960e583828d4b00246a491952472358a146c28d0d491d7e1ea81bf012e002437786e31aca391c7118e8100de040c03593df0bce05b4124834b0706382c0e591b103fe099c0fc818f04a2188c3e188670f5221940bc861b021e1f8a145c2f3269603041ea81bf012e00241f6828b1ab638747208e7900de092403593df1c0e099c3af816f1b05130e7038e410e561ca471782c307562cf2145c0c105e64d2c261828a8d5f01bc0b7829a8987130c14d86af001246546b187390e4e2a2a3afc2a901e648a239ac6a119ed130e14683ed07aa06fc04b80091aca3a04037824927be130c0b78d868987382c07982a909850a3605080090e52352c0818249051a1ace010804f17ca0a72146c0090ec90a2e05e80c105e64d2c37786e30e5603740e581e507060a2c146824905864b5a352c7951c49130e7118e0b00d6099c91443d98e4e1ca461786a518690bce060840b26960f541798e1d1c8237c403583f301f239e40048d5b00de37c473d81bf012e1cb4393872927be) (q (ReplayFast.packedGroup 6 0x246b1476f8012357a3b2c0091ab51d7e0048d588ebb00246aa47598012353a3aac0091a951d460048d488e6f00246a347358012350a399c0091a811c1e0048d3c8db7002469c46b9801234d2359c0091a7d1abe0048d508d4f469c03e46a583961a0603892528c3f222c3ed44e781ee4c72265c505232d130e11f86990e61123603881cb02bd0f5634e82c287930f240c981911eb50f267c481951fad0e9616780f907e60be2186c7df0f9d0bce3a481e2852f1974230428d804e00d4243426580ea123206bc26f01ad095659f880a831b1c8c2f0416f90ce203a06bc0f71a4102f613680bc81830d4469040bd84e23c62043c0890dde1b8c04382970c3d021e044828301361cb4394808707d6485490b80e101d206cc0e980bd25264eb492083f7035a0a8401086c7004a035c12a80c102d70c3446d40c18112021c90a92170e520fac07480bd24821b1c07083f70042026c14181b303a64a4c9d682a101ae0954012872701820a3206bc00904ca34f2060c0890e52021c1f580e9017a1b1c01280e107ee00843968283275a06b494981d30e0e485c90a8009232a13240b5825516721d640608dc71b4e0d446e640c182e205ba05ec087017a030406b80890e0e1ca41f581d30e4e304c0b6804f242e4854141808b16c6063412a8cf3049a12ec3fa42558dd61b8c96f868282db002469e8d4f06a2351a06bc0bd11b60224394808707d6074c3838da10bce38847298351142d030605e88db01121ca404383eb0e0e0a0c3968727035a035c06083c915d90306044872907d6074c1e18da10bce3884729816d06a22b5205ec089010e030405e804f242e495a0c6d24d011102f60448729010e0fac05e932d0e6502f6043872d01120a0c0d680bd0e0e1ca41f580c101d248540c686950d8e496a0c6c18d1bc505b65fe81931b0902f62f3934b0985021e04480bd249605b40828087014209541fb416f8bce13247108e531c1209a455c408782da022437186ef017a0dfc0b7808705e50c36393830d07aa05c41d243d58e521ae21d2cafd24362bea179c72d050606b4082924b25760bcc49088fa861b33ec63186a919e50bce14188db268a1cb40d6810503a6492c04d87272576248457688f90bce38846f98e331b0a0b4c078927082df0224925816e810f021c9a58732810f0224141816d017a492c043872d035a041439382f30bce0c3447b42f381c61b1c261408781120a0c0438de30d2a4d2c92d414f902220e2043c08902da1b8c37780bd06fe074c9258087029d0a3663186a30e69053e04480bd249605b4082872d050606b4393872b0e52063495d892115b60a240a78ac6831b1c9c7068e271aea064c55d8269124e37e2043c10501d6143404d85e7099238847198d8500d60b4c07892db0076021a0b6c089017a0a0c004872d0e4e34fc6a78d411a8e05b494993ad1a8606b469a82690326465455d416d81121b8c37780bd06fe074c92580c102da02749a58089004a00246a387270dd61b8c8ca879b1ab21a0c3a8416d81120a0c06bc009232a0bca05ec0890506026c39483ff277e0f9c9a380e101ca037405e828d0e5202241ff83e701ba039406b92330e5202241ff83e701ba05b418140d7831a02241ff80090e4e465406b42f38012350446d872d0e4e06b469a819315d9063605e80890e520ffc1f380dd01ca038414193bf268e026c0c6828da5264eb492083f7054200840438265801234fc6a091951a8634d408a8047032603c405481790eee08a644c87a0831b1ca404483ff07ce0374060830301ca48cc0b6c72b029f131416340c1801208a205ec08907fe4efc3938da71b42030405e80d7927e31c2060c089277e0ffc6d38da1050636a43968727275a06b46b5819315be1d0457740bda696289a044c0090db61bbc371872b0e5202240b482970182053c203837d074a02f46ad8e5b1c82393c6de93eb00de0fbc5f580d726b238bc144816d058a0b0c956804f01f608241a1826101161a1c12040d78dde1b8c0448297029e0df40608407017a36f47208e5b1c9e0fbc1798e1c817b02240b486ef0dc60a5c0a7837d074a030404f87270e52026c06b81c92516499c0c6818f033a00cc01380bd26f238e46bd8d9900d203cc02283d526b238a434a82a51cc202a414688610ef6099472c88910cc2208c9348e5e87ab02f470a814f017a39240608e3904da02240b4937906a200246a887270e52027c06b81c9031a007c94586ef0dc60a5c1be83a502d62c8c2648b2082db1ca45c78b8d078e2e5205ec089052e053c06b81c90dde1b8c1be80bd0e4e1ca404f818d01a3009c019825c817b02240b486ef0dc60a5c0a7837d074a030420380d702da0724945872d0e56034405e83a1a40a142a179c35104da2c7a06bc0890182053c17980d682d71cb4395875481af1bbc371829706fa101c04f80091aa2352c69e8d4f059e0fbc1a780d7163e05ac1368d4686b7025407982a9008e02a2124c019271a1f0a0a7c0c10112027c00487270e52053c0e4818d004e007c8fe8d5b1aa205b604d81c924ce06740c7928b052e00246a58d3d266234d469c82cf00d2070c022816d01521de444d8785099505b600482a1054a4d6c6a4414f811200241d0808900120d6c060824926b21a9c205808905e6035e04d82970012352c9818d3d1a8201a40e183f307aa) (ReplayFast.packedGroup 6 0x30b62fe854b0af530ae18c83be984b152c2bf4c1f846a0d1a60ac319068d304e22a857e98231c642d34c0f8e320df2606c5490af930262a4857a980f115432f4c01a3ca4dba5ffc1ef08112ff631f863d007107b62a585f083cf07b40f380ea97f704f41a34bf9825a066242cc81f10b12fde1db935697eb01ac41392c9246a4b34007825297e3026c289882e97df027407e80ea97db007c11d453f8c1a14fc075809d0359223e44786669577077455d80a897d7016c05c4be7867e01741204be597ce06f45f24be797ce408c0e2909297cf070c0df81c720492f960e081bf20b1020623a83f501012f8e034858d10ca47140ab4bc59b1e1dda5e1c19701512f0616783f307a52efe37f86fb04812ef616783f326f605bc1e94bbb81e613ac02480ac976303cc275804901992eb630381b09743010c249847507ea01fa5cecb9b2282125c89d4b9b8926125489e4b99809e02e25cbc51f0d892e562a885f09723073c08f8184971f1a742854b8d820a2e0e02a918a96ef073c0af4b7583860d5c9574b678aa217ec2f84b63823207240ce818496c3061493281270be12d0e02984bf01152cf60828b1c9673072c20181f8966b12ec047488b8972222a33fc10d060d19ee33d867f0ded191632286f6965f042491881a300ae0af415c80b915aa2cb630486fd0e612cae296808a964f10b421586f6964718bc29a4b2187fe2bf258fc51d090d2c7625e808e961712942454913857a244a583c1ff1af22eb41284b03862e0d0257ec10d06152bee016815e95f301c40e980ea95eb01fc577cbd301552bb66c7925c95d7074c1ff836907c52b6e1f38adb07d10bb603882ec95c3100c9d34adf821214e256ec62f236d2b6e18f83be95b30f740754ad58286052c08d834095a7104c2394acf8b060582564c1d300e24d0a563c161006a1212561c1df01562aee97887b095730d443e74ab78f261dea51ec7710ee61ed43f281e30e920bfa513d32903bd285e32a86f6884f4c9c3c98b3f084e01fa4f4c03d00f9274e3a681dc930b18242bd4977806e09024bac51d090925b66c681dc86730ce4120496b82a2492412c496982a2470c00c495f8a3a14da443c0fd110d253601b8460928f083411f49458e46177a4a1c6f90e6125062c68156927f20bc92e49378abe04c2493c151278605e2491c3a907c524862928421090d24668cb81f89227141405d48fb8cba118a47cc4a110ed2376281873091b70ea41f683e2913f4c9c042489d8202140405d45098842118a213c1310b5a054217dc2fb0e960be20d2c1a50e61109621384250ded0afe02c82bf0a1202ea44dc07d23fe1f3a44cc2bf0e61225602891a49123051c30581ac911b042c29b438187020582445c7230d21221e29e84cb0a710e0638c837a86f30de43748380910b4b1c23a4883a64e01f2440c07312d1033604a80cc874701ac1d1487d80d62caa35dc2db0d7521ee07892da90ef01d48e0476180da1d82438c1b724f921ae04c8ba090d3026c72646218a321882433c06d26752196288926890c701748e8417b836e05ea430c07525bd1e6e03a879a90a706dc44e4851836e3802427c0951899212e16992e48103019c040407d80ce01f2041c067010501fe033807e810b019c042425180d60942056c095015902be04a80ae851f02641474179812e05e20bec09702f911de036847688eb01b423a40a9812a02a2268c09b09a111ce036847288f701b423d447980da11e212cc06b04b1094e035825284af01ac12b415780d2055a0a8c06902a1054e034815282ab01a40aa44cf8136133a269c09b09a502ae04a80aa8527026414944d581361352422c071257520ee44a887a90732254425475791221d5a418c891109d1e4e4488792905f22645c1474f91321d3a40ac899105d1fbe40a87ee8f9720543e5482d90d621123d6c86b0f59208e445887c903f222c41d481d911620b240cc88b10e11b5e44f86d6902f227c4404813913e21da408c811110d203e4088868901b20444294809902220723fec86711091fee44188628feb220c42847e391061ff23dac8830f691d4e44d87528f73226c40c475b91361ee236bc88d0dad00663ad80188eaf1d5c00c47538ea600623a7c74f00311a9e07a80670d4d1f7e1d581bf05aa0f4a3edc06b13a51f3e08a806925191f0e28e8ad28f7f1c448f847bb80ea461a3d4c1072309137e05184de817f027405f40bb813a02ea1a2c6ff06890d1e37f834684bb01cc12e44e181461382272c0a309c90986039826084bf01cc12f426380e6098a14fc0a1053d0a6605082988f4702848be429d81420a721ddc729077515ee37e857a8be71c9c2f945f58e4e17d22fbc7270bed17c639385f0890f01d4243415f80e2057a0b2c07102c9059e0388166811f01bc04740b9813a02e205bc09d016d058e038816282c301c40b0465f8df6197a2c0c6fd0b0115f637e857c8af31bf42bc457f8dfa15fa045c06f01150d0e37f834286931bfc1a443418dfe0d02392c6f90e490f0639483c0877b1ca41de43b98e520ee23d0c09f22ed061e04f8186830b027c0c2418b813e062a2fcc7270bf1122603a8488891701d4245448580ea1212043c4c1010d0fde05083f68f33002499147958dfe46f23c5c42923751e26029919c8f0f041c49344b780aa12da3c2c07322e51e0e0048d648ef3))) (q (q (ReplayFast.packedGroup 6 0x4648fb494f93f226a40968a68916b2294463812d116924f67f38fe90b123eb249dc07102c200b4075493980e6097c01780ea926b1ca439849338a9224ae38c86f6922f014404648ff887a23e631b864891ef1b0c01248d9844a0ccc3f587ed103220b432586d30ac522f618e8137068d22ee34e80b50589223e02d80be869f22b41a788ba8e3f4544796849322b10d3e46c88bd062a0ebc45388f711fe1be4017825d11f2038c06c809d006200b4050870b049a1c7c34d88c9069e0b1c19487250cba2d0c3458655090e1bdc2a089170d4218e444749179262253c1c389159dee43fc24991008e3f09341d788f7122a0d3e45380e30d8a0ebc45e88f711fe00bc12e899301c200c4050871104ca0fac38f891712720d3c35090f0922f40fc887910b221a1a842c48960869f027c1e783ab069e259c80f85892101245639284b90d1d23fe49d89151302093447f897d1302245404e80a1131218e448b886d1892192410e8225058e24cc34e834112aa1ba4220843b0e4a256c2eb8950922f26044c486390e16245412688130cce1ac44c848ff813a028434d88c9058a0b1c49982df043a0e1c9c4936091ef00bc12e88a7075e038c05180a10d1a232436288f7127624544c0898f13120e2c12688fda1de440c34a910891ef00bc12e8743130624f448b898b126a093435083872211239631b864b119b30bc43a48c9813a028434d8235058d22ce34a90fa914f22f445d88c9119a22cc44888a7075e23d446a899301c2027c472817107d623dc47e828912c2185c4c648fd8142027c843907b069a4222472c8e50bf62342472c8fd11a123364648891117623341d78993125623fc472860512a623f44b949539256224447f80a1005e027c0b8898b0512421c810835104ba41ea472c957014e2394144898a91cb0274050809f1ede05c44728972889b113429e49298446193a488c68f121b17446ac48f7a12240941a8908491eb00bc12e48ef860e103a46ac5cf1ab1233646687431275233649488cd11de23541d788fd0e86028404f8971131205c4144908707162452477c3af1252233405180a112f217ec3028d7b0512243447b88f5099223bc893490d8512028404f891112a6421c1c5890c9223028c04e80a1014e3e6c7cc84c9071624426bdc743131135de41685609aeb3f3c7de81931ea523962fd88fc875f0ebc47288e892531d0c49448e58e8623926b9c5d30af135c640c87ea86630c441984891813a027c4484d658c06171c6044c478ffa4dea57dcfcb03263d2a4a9c8f502e2254a47ec0a3013e17d247cc0e101460fac04448d58e8623f2466c09d013e25e4448c60703de06b21d7c3af073e22440f788c991aa1d2447245e9899217a21d7c02f04ba00b41cf83291326038c018801d028223241d788a711f222ec57d802d003a0e7c0a080d9234a0e1407088b7117a22b44688171119a35d46238d731ae217540fa8d649aeb22b406c801d234a00bc04f901f1d62093413588d9203a1a141204d7381b200748d28385013e311c6b890830b0e42126b8c35704d64c42623c09d013e3b1c7428357032e3b342008ec291f3172c37c854918121c4460685a30e5a23e21d7c8a711922bec016801d073e0504017825d070a264c45d83af11792bee051809f0bfa2bea464c39f1192311c45d48c9914e22dc09688c8988f232445388bd005a00741cf8141005e09741c28993188e0eba6afc4a7090d0ebe18a809f116e234419881710fce3eac7dd930f06ae0eba623c39f0146027c2fa85fb11aa0c541c288b706621fb44168c471abe23326b7c5631adb0cc46b5c7ef108d224604e802d003a027c44881a895f7152c2fb499381c22bea4bdc97b0e7e264a6b2c09d013e41ac7dd81971ed924e649c83cf1319358e31b864a9abf028c04f85510bf13556017823e9aa335446aa49798e8a1d0c4bc4d519aa23f440ca8f829aab355483748ef871623ba6adc6ff0e612f4e01e807f17a6213a6acc7110e4935567df81971ee535460c881931ea92d560ca8f8a969f084412f4b47a3fe4aba10ccb55169e10ec5a34217842e086437b4d4f8a1e105c23d920f09a91d3e03581ff0e9d352e28984170cc611ea6a4c66308f1351e08a8c669a87138462085ff187d350604d8511105d34fe07980f91d0d34f607f82af017534e60e88d35876e061268cc1cd01d533ee202830499f3147429c4cf7855a33d6105829c990f00d46399175028532163a38c850e7a1d046414c859a661d2c64347478e861cec3a38c8486c701c41b146d18b8a20343ba436380ea167a1aec35d0da20d8a679c5e7099d33ae02e814699bf1a542684937809624da64fc55f0b7d1e4624b855f0f2201fa64ec111022a3d1a3c8c7910261319e0348c6698fb0a9410189c898f7018401c4c738c8231c638b86f6861b0b2c17c830d139131be32f86990d3602fa631c021011531860e7811f02cd119e290846698b706dc63d815487c707441db83e298ab1c4c1cd872498a30af4627c0ff017531361ed831f0771312e30680b503610d3e882834f2089312631a864a988f150c2d58562988b204c4364c438c0615e261fc5510be5052e08c8184828b052c00f8144987b152c2bc4c378baa30b261ac1010a75119e214848688bb117401184669863040405d4c2f8fde0cba4c3c6f30cbd25fe4c3873d12fd) (ReplayFast.packedGroup 6 0x1cc420088bf01ce036c29c869d115e23825a1c0f704de0b344178c670ed6000c03e491f898601d4125820506c601cc038891f22aa415488291350b1a243e137890e923f01d4102836300e601c424a905322022d0c2c7c587121d130e1b1807500e201bc6c5824b040a0d8c24780e701b601d4038806f003600a42c7876f1aba3c6c79b8ebf0b1a14e46cd869d0a0a247c14c84c31d29366e0378d5d11af1dbc398458f840a163c12588d69aa701bc3af873091af0d8c24780e701b601d4038806f003600a429c88d70ebe355c78b8ebd0b0e1cc434e8505123e0a642618e9291af036c24780e70a720d8c03785850922032c6a98f1500de1d741b1801b00521cc434e8505123e0a6474884c38986258a065c0e701ca01bc01488fb118e2f9c28082c9123e1cc406591cf0ea9163e247807500de1b6c6cd424b891e01d4037858f0496235c6cdcea91a6e3aac2488dcf1d4d235e125858f091e235c24984951b36373c80848d7840a0d8c03a80711f662b7c80a424b840a0d8c03a807100de092c46b8d8b9e4a3ae46e28f2891af0d8c03a807111ae45548298adf8b0e232a46bc36300e2125482a88cf8b1a232a125c70304950c2673784971cc5092e247824b0c623702125c58f0e62039c06d840515be1a741844205891e092c5e0820511ae233c24984951b16367a6e7c8c70e61362e6c5916c9b3f081446b8d9f119d36fe10183a29b7735c43274d9f891e124c24a8d9f1b6723ec7324d9f892a124c004848f0e62231c8b64b0785a64aca463c0e701b6231a4acc26b160d233e46b824b040a233a4a4d1a3060d22be17788ae91cf25241778958919f002424780e701b601d48b78e71092e45ac47388ce91af081446b4d8b8056006c2bb8d618c0a117a237c2cd03fe0aa406680ad08de1dec99a82529aa701d40378d5d1aae12446a94a2784ce263a4b1c2a505523b824a5c96312960bbc48f48fb8056006c37e86fb08c5239e015801b09fa15dc22f48d79b163622467c731118f13fc29c42059782092c247806f040a18bc3148f2b1dba01bc3bc8d610e46231c78e8db30e61231e038806f1d8206dc07c80e701b614e403787791ac22124799873109d201bc0398f03059a01d479c80650052162c34e85051e7a0a6474b850f1e1e012415280cc909315d44248dba831306243a848498aea367a381c02700361bfc37e81468b1f039c039806f0056314c103c0870ec908165e0824b091e081424982070dfa171c2ea86030ada00242d488e711961c0c38e88931092163c2a388cf0be21cc42c5c0e701b613cc29c42078926002424780e701b601d43148e71118e1cc421e85390d32235a102cbc11b7e092c004848f0056006c10282070c5e42ea103c57511f5081603a807300e2009c00d80f5040a45ac8ab911b20ca15d40db814702860cfc0c78a2721c9081607a85a9091e01cc03880650c52373c2e385d50aea232c45088e720be453c88a847108da1c0c2c5871d1126081410382d9059a4594590913e9b9f002407380db1b9e399c8a787230e62374629c86990d25373e004802b003623ea513ca271af1373637d8da78d3245fa47dc46308be1a646dd43a781b64a3a125c075202e123c4c9848f074e124c24a8d9b00de1b6c039807100ca406c7fd8fb7202618bc3148fdb01ea372c27484ff09de092c80c8fc90a1e105c6d385e50be2133c2b5883311f64c9c6bc8fea9b97039c06d8538849704540db80f509d213bc28090191ebe143c0c9824a874f01bc7564207836e1adc9bd87b5246a06dc12c834b074e0fb40f14205840e081436b4dc58b12232a6e1c8252592470c966800d02a1370624789929b7f188c5e04dbd8c1236ee013801b028e36de0a186ff22fd36d634986910c76197a6d9c0db0d261a6c183487b812e21ea6d8c2d90c312f9e32e8be69b5f239c39d88ea8fd31fa419b4dad8c1230226cdc02b00361bf437d84631b3523ee015801b11f5092e04a803d01561dec3bb9327167e20bc03e824b255d2ade0cb8ab69b5736ac83981951f0d36ae0cb81911eed304e2a48609182536a620b84ce9a8f06f46a34da781ca009c8bf81869b4b368c74d8e8303263a626d1cda31d0e06547614da3832e06447424ab781562adc0984081802e00140404da18c6a19226cfc02b003619642314d998d361cc26cac589205d2e862098ba09b27430c13a90f4919b08944664d9184ce09ac78d48cd919a31226c6c311044a18d4624870b2485234e46988c30b62232a6c5c07500e201bc79f8ec10b123ce26c4c07100ea361e2cf88ca9b0b1c4c3924d8389fa1cc26c0c6010e6135f6137826b219935ee34d8235188f261c1a04bc191c21d244694b4380ea01bc792826f2261264e07380db0a7926460dc8bc0931f0b341d147618ec2094a4c6c1cf0b2e05824c5c60103612626209849108e5260e0ff898185b6094a4bec1470282182c2bc42f1809e0bc24b9c023005600c401b91750af925c610784868a4b149424349678cf222224b0c1b907e249ba4adc2d101e64b324abd1ef04b925562f3817c82af06f408a815692a710041dc48118236008418d81408faf036c06c842300be00e235ec2d304b10bc607d808a85d3026c34a820305d20e8c129884b0f8a0bc440886bc85d30ba414787d725c620449ca82f70d790ba617582e9188e1af24a8c1ad175a)) (q (ReplayFast.packedGroup 6 0x429459f8b75164242d214bc0751f0e03bc0389029022201cc852803f01ca036c013818f1b5606141d4874f216a070c16c835716ea18643ce826b02de427c1e983ed06060a84156829721511d3e01380e5030a0ea406d807507fe34e485493d5052f01cc03a90a504060b4c0778095091e0194015801b13921f443ea93270eae1dfc6bc884f213e13a421a829721710bee065807500e2109c814811100e642940c680e5004e139c166876b0f9a363c5ba90b50e9e063c17d8f871b5634e40c290a9075231f217dc0cb031a109c03a874f031e01cc85284e70ee61f94166826f01ee036c00d80b705420bea3a7c07500e240a40888073214a139c3b5876d13ae4bc407b803f091e0194098812f0aba0cac45290b9087210dc05589931f0e42a49cf909f0e9e026c45184f52179229603a802b0036117c274850101563e1a213c07500e2109c0db81bb20c9109e24780e701b6109c29e46df84d64342213c18d019625143d988bf0dbe4c9c07a803f00ea01bc3af848f00e601c445290431c3204442138bbf2231229636f80f500ea01bc3af812b091e039c06d84e71af22adc5df88a50a72036c03a8c4b0a020c1c5ce4bbf8c52362a55bc075003600a45df8e02917f032c0958bad117e22924a2c623031a03d40ef88bf81ca063c01380750196063436f8dab030e17ec0cb8fa5091e22fc4638fa7092e35747d448bf80ea35fc6a946df8322063c07280db004e006c05c8605117e061c06d801b017213d4302807500de1d7c4a286df0be1251606d801b017218142478d8a917f01d4037875f091e374c6c5418d80ea01bc3af80cb091e01c46ab8ebd0222063445f8f37128a3b6c0db8151167e1ecc5e086291a9a03c455b4d4d8c52188c037807500e23af40db8d570ebe077c0cb8ab79b163a4a4aec19712b9264e04c82030ea5257607880aa928b123c4c9806f00ea22fc3178f3691a718bc0fa48bf80ea01c42d48d86874f182c604418d80de01d40388ebd031a0e9a3c9c7930f491c0e015801b0c0635820c6c06f00ea06342c18f250e0617546d74703891e25122c5c1971585130e02280f1156d0e9e79c85871e6d06360378075031a3c92102c6f10afd06362c1806f00ea123c469818d1e6d032e07383a70b16032c102807500de130c45f87030c5e3b6a48fc65b0d251c0e39183fd0c52247c2478702917f130c2c580cb00de18bc76c44c3917e162c26180cb040a123c03a806f037625743ac8d4d1e4a3c8c28a84130c5235146ce8d8b1d1d36763c080e701b601bc0328027012a03c4024878d05b20b4c29c8f211e1213a4055818f032634e47654d4580de01d479280711d72163428a80e7105211ec33086630d923cb24aec8bf0b16130c0658205091e247c314895d00ea01bc7978d9d1d260124078875f037635143984d9d80de01d43af8d8b9a6e1cc26a2c0e701b601d40378065005214e4274869d09e60a6479a8f0b0a220b4c06682a5060e3c5a69bc0e701b6141429c495d819618a46c5820507fa162c48f873087fb039c072807500e201bc01580270dda1b8c393870718a647e42d3858d07fa257248fc06f004e006c37f86fd028e34da45fc58b0196123c039806f1dee18a4391806f00e6351439b87028b17032c247807500e6002445f858b22023fdc70c8723123e1c0e5f387308b1722fc065858b1b8218a400480750e063674398470380121c0c3984d9b86ae214248fc027003615cc0a186070bc5162e065848f1aba247c02188bf0196081424780e701b601d403880650052414c2c58571038a14e48a990b109d21a74282851101ea0a647d2912505a6033415283072261362e2478d5d8e462f9e07380db1ba12e6e15480ac923f130c45f8075019621248a448bf840a123c06584c3092622fc2c680e701b614f446585cf1b5d203e30d880f0f3d22fe038905110931c8c6d744c38986123c6e544c38986032c247807500e222fc2ba87230bbe212437686e30b4d212624780cb109222fe6e0860500de1b6c24788fb1b9d130e24788fb0986231c45f490f908e1fbc19b48bf80de1d64398458f8bce3ef22b8c62f1325130e247802b0036032c2b884fd08bd11be24a84911e45092e249914c8197032c247802b004e006c12586050c0e180c22f84c3028611ba261c0270036050c03a806f09863aa424b900e898712542488ea68497032c1b1848f01ce036c29b84fd0496234c237c07500de3aac80a84932021092e065872d0e5e123c07380db1b7a14da065c24b040a123c07380db00e2019401484c30012247c6e0858f092612546d988bf01963ed4826905d01ee09bc4638be7232e40e429c902b008213a428081bb08de3da2065c2050b1e1634247824b0986247c2498495117e0d8c065890f2005032e2c6848f06c6039c06d85390196243c5cd48bf86c6039c06d807300e23fe482291130b1a22fa2c7c2050496130c48f8363091e039c06d807500e601c42c791191fee410c24b8587117e44422c7c2050496130c48f8dc10012123c07380db00ea01c403280290b1e36e48318fb32096125c07b826f059a416c4638be7232e14e481b902909de01040dd906100fa35043b5458f8496130c004848f00ea163c5ce8e3d1b9d22fe0658538915f0a94896458f859a130c13780f7040a071448f8dc106c618642c78009091e01d473791670c62) (ReplayFast.packedGroup 6 0x16347af4de182be169a6b6cd6d0ad12c4e1128b129bbf1c4c1ce837a8c9311043244ddd8fd620646244ddb8c721ac43324dd986220cba6ebcd71066d375638b837e9ba7150c2b14b09844a2c22578c73f15e1341668f873f1a09374618f83db0775373e02c80b89b9708946244dc98a3613826e3c729063e31ca6e2c42f024e083c6204dc18a3614f26dec70f0d0536e638a8682900b146c62043b1900a0ec26d9cdb319871cf439f8cc29b6733543a48cc69a2334bc6d9873d0e7634426d9cd2f1a261d0c68a4d2f8e7e1d243a28d329a1f1cf46874bdf8e7e1d246974bdd9b662f7439e8bde9b671cfc3a48be89b5f00d401181469b3f008c120452f8a5e03aa6cec5530071364e29e810b0359362e30289429b131c442ce4d878ace360e41688729aff0df46bec1cf023e061a6b9c10b0a79334630b8d728c6f18dc5ba4ccb999633426b9c47122e1332e3548cca99531a8c3588ca89ac31a8c3588d08999b1a8c3588ccc9abb04b44d94d5780720c9c6a9c5550ded31b6096899c98d7354c636873d18d5354e3a0874b19a9333e3508cce8ccb11c43324d4d887a478a6a4c6830d12121222cc4591a8b08dc32f4d3f839203aa69dcd070e7a340a62dc06918b5269e09689a6921f243c2b44c9784220a7a2d5c5b70b7216ac64b4d378b6e16ac52449518c0e254255bc493156d228607a88a080cb1454032458b81e2162a060c2710181256e04a895a995b03d40ef4be3838a2f8a06bc2cd01ad2ce60848b389737011c5cd4cab84e235f24c9c06b132525560e0895492671bf44994ca78a2e35225e1c045178521ae16a886a90d3143c4344621838e1882433c2d710cd2196036886498fb180c6b94add84262b724aec04512b92f9e0e58160931b047c4c64b7781ee34fa4bfc11f16ed244e08089128127025c393809b1bae47546ea80991b924d646e380931bba1bac371897e97831c9c394818b006a49940748c4103a202221fec06f00ea1d7c1fe8778977f0c641dc46dd8cde1b72313c62703bd2e665cc8eed04de434a5ccc26704d63c624bfc6630d0625fa5bac2250c952d163978b4496ab17543924b458af21b9c3924adf8066007c1204add86ca098255dc0f701012ade209804304e20d44041876b24f249dc23a80d504ad289e062807c93031bd41bf494ba3fe01fa3b0c41308ed0e9615183a48d8b148c362408181021d8235ec2030d79251602e814888df11bc5aa9076924b180c2bd491d953a297c2208a6e91f723ec65586a1195923ee35486a3194d239e220843d1689233e25d82f0919707fc16c825081f703ec5cc48c780a207ea45fc20b047d22e62a585f2916b190c01c48af884225d2452c6710a490ad632e8061047e0ad4127873109fa14d236fcd9304de1b7a451c103166922860de8aed0f9d213e07a807c8dbb1b9436e86eb0de221268f7825e8ec71d6c3de417b812e04540de927280cb025c036858503821d8c4c4402b820a2cd2014c6631301006e038801b02f600a40158495091e01bc383849300ca4172015c07100de1c1c2478d3b1d7e124475d88c700551f463b5807c8eff18242bf474f833e02e20bdc17b0037212400d47038a8a15822c5c0450b15139e0ff8a26886b06dc07c8c6687c70d2c1f1436381e22aea0bdcbc102f600a41b1843488df065c0c88f7a886b123c0148495092636cc004916d118e10d21b1c58d1b1105ee0bd80290b1236220bdc02900de0d8c4678f3e81971754349401b80de006c0398ef7005205ec791841301961e7c6a28f2a819700a4037817b0036123c2378f290ae201bc00d80cb00e23ae40888ed9036e05442c1806f00e2006c75c80291196163479544358e061cc200dc01b00f622a200dc0cb003600a4249849500de1d6424780e701b601cc0bd914d1c9643fc6bc84e721b244bc18382bb05f7093c29e417b80de1d642478065918e23ec015c0e701b6360c29c401b8056006c0148495091e039c06d807100ca0d5482a4065891e00a424a80e701b60d5403240a9a2c6457434a912880cb00a41b188cf22bd006e3b58d8f0eda032c01f8029092a04ac247807300e2019445082fb21664154882801b02f606dc088915b0a1e105c054875285f7123c47d88c7178201bc3ac824f8c521cc20c6c1c50b1a0542054c24f105d00ae3b58d8f0052124c24a80cb00e2453482881111b8218bc8a790af0b1a214a014c18d00e201d4014905322aa0d8c56f9156805300a417d80a8803700ac00d842789de4624184cc2d08bd0bee24788c711f601d4037875f01ce036c14bd1970a790636054848f0ae100a6054818d0196466c03a812b091e039c06d80290ae22e746e0862d0b020d8c14b8d370a721a6434e829905f6252c1848925123a10f42d69168861301d447385ad115e3ea217dc1ef116a0e7c5f342979b8218b403a806f0ebe1cc424786fd15ba0c22054c18d019601d421390b105f642ac0548297057a10d406d801b017201d46f6806f0ebe123c07387310c0e14da21ac297057a01d46f6806f0ebe237214bc0db060d02a603a80712052044403990a5007e123c032802b00363e1c04a80ef052e1d3c3bd80a901560a84274877f213e35e40ff876d0ea6275c21a81312172157422f477f80ea01c48148073214a036c00d802904760c0c1cc83ff11720d5c85a474f80ea01c4814811100e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e4601f8790917307144a0483f8bfa22e2415c83f1055405e28b81ff1109405607a81dd265201fa801c6fd0dee15b41a34fe98d36081432f40d786a2035a73fc0b51cfd116634e8458980f1a646034b9b81e62e6a5e1c0f1178530fe2fd8c3e987b17f461e4fe7822e2f9a787c7291e1d39d63938e75004a47540444c87806e321a15ac4b105693f6e16e937c977b06e45de4dc380d2370a442c663110a00a27ebc1b71e313f463e0877100fa00141294fc9860203aa7dfc69b12693ede02f91e102853ece028808a8bd705c42f54fad80be117a7d5c31d06853ea6085934289b313642f84fa7853e0b1a7d0c09d0146142a7cec15b06fd3e6e28885e71b513e6637485a094ef29dc89c83f9216d3e4614180889f174a043b64a0583de2eb21e3c3c714093e260e491f69f0f06c40d6811919d53a4e02f8146998b0c8c8fb4a418aa610c24f6ca4113da33147494f83939e1cfc4e14cab847232aa7b9c1b1035a04cc7b94f7b862e31ca155c289055509163aa82450d713dde225854d0afd354e38a8d529ee7027c01c4f69a23e431c1548f989e47028c7914c918a86324279fcf3f22423e8415390d49e7f3cfc15182a91f393cfe7c882a521953cf63aa808903121cd2181c0d9060528ae3988a2b03593ce602a808c9c5703747154f35839e0582122d241048a0a943a84f338e763c52797c31906853c960e891f697db00cc5f643fd87fa06b40d8809f1e1e04644f3805f01123c8e21180389e2b3c545014f2189ca18f4211865e9e3304440a84f158722273a0c4d23f03113c4634a828e9e1f00dc019872723ee49540748f0b98a60222776c42f09bd3aee1bf837b03a60582714d1231e12124c892492b8df624ac37d8ebb1c51396637a86f31cb13b76794913504de44124f6ccc513d93b6e2f1876e9a8f16346a3492b862e24aa4dcc3ab13710e061c0837882ff05fc2f94caba30238840998342902f00fc03f4697902e1a5a651c42112e132062108e20987330e41448c808b67328c7728cab21810c9e2d983269d9b088413d4ec384424d8275fc37f02461bda75dc7191aa53ae609980389c430c6c18e803886430c84710489d80b62272758c0e9090d16662cc85938b261bda365c0df0d9532c62a88e7c994732c46514e21864600e2484c01b1211345652385b914950ba616d82e8968701ac5a14cd7917a0d1c18d8038996309d41338ef6994b04f41a44c8f996232946474cb19962335c2db8d14994b16ec2dc8ca494ef0fbc1f890ac878b0f1451746118c222a1430b8a769a6f34dc7104e979516183c5414ca3a1e632ac7884a419402328c5204e93872626da608c15d18213a163898e849d23181c4a14e878236047437b4e8586460dea740c38d148539fe3068b8e9cfb18042f84e7b8242168a73cc6070e6139de5398a550b5a2a0a739ca650b5e29d2738ca730e7a29ba737c73d156539b6736874b0e822ac2736ca3f0e7a290a732ce6514e139ae2dd8a629cd313cc3984e6794a2326639e8a54992b325439e8c989ccb294c2d68a80977f47745df4e639b760cba730ccf11ca7181c7294e5f81ba0fa272ec19d0c61396e86590e70d2a43a272cc4310649395e21084888523148c1484e558e861cec5584cdb8a8a150c66d4d018e962942332c6a10cc933f667e8d009ca707bc3184e4f95661cf45574cfd8e7a33f2726c39f0811392e544873d151524a621e89288a6314c429480ea9c931c5437b88b58c8222d2723c4470afd391601b823e9b07154c63947039b061c0a69dc8150eed347669d873f0e923472721cd6b0acd33c671f8cf09627089c5894c89888210f46444e41887a294271fc74910b31cfc55844ed90b213b270fc6b70ff6186a148c0a3052135866b08e1f1a2538f62e58c0896272c4c5c546118c22185453a4e3b844626da71cc103036138de31c870b0d4214be12686668a4f149c2974e35806e156a719c42508c138c659382649c5f11043818e2d9b06193a6b7c12b0b52158a678ca930e7a2a5a677ccf10e7a33ba67fc3110a8a35ba65dc1ab035a015c0a34561997633fc5ef8561195d38867108a469c47388c5254e2b81d214da714c5532301389e28d84e29c4b275c4104e238b5a29da710c5b114c537ae18882211bd5387e3508d0a9be306ec6f84e1d8872478a2b0c545099216dc21c8560903f06ec1b145618ac213b440f88429c37008401b845e98e31bec31d8c709c3316e42dd8a4a998f47542ce4c8f998e16f46474e1785d60aaa662c38f072226ea65eca9514a616dc5384ca3871a2732649c0d901c614f22d5cc930b5616cc5384c93997a324c6514cbd997a33142da8c8a992716bc2dd8c9299c7295439d8a529947328c2d68ce29c2b05841bc4e0f89ae14f2706c3bb077a02841924e0b813e02841de45b38b6616f45244327949616d453b4325864a0c9c01c4e09813e02740d74805900a142a5d4c1311752077a703c42309c1381639e873f1525380e110832e9c0343742c690349b13108c27248578a92362241cc83910ad37fe02b80b69613089c5844d898b9636226fdc035004605026fcc299077d37d602f84609be71c5437b4df181f2139a6f7c5fd0a96018402e857e9bdb1be4394831f0e261bda6bbc31f078123fe21e88ff1aee21ca683c7451a0d37ae1c3832e9bd31ca48bf4de780c2118a6f2cf591bc7) (q (ReplayFast.packedGroup 6 0x2b047b3810f22e5462e0db81b9230f3d141b98f54a30b057c7a248db85960a8c84f88db139145be2c1858d22dd45fe0aa8f448027004c129517d80de04140755177875245ce0c78184a2e306e4167882e92c30fc40dc809905aa1adc4b093cd031e1f7c1e98f4707520612856c09905aa4b32613c2cd05a63d446138f4e8f7710a43dd4c7b84ee09ac7a9836b1e9910962128c7a9a9f01cc6b48d67211201f47a5803b0412010c01c84251ead2e5616582cd05a23d3c7a690ad1ec123d61fc81e28583084c108820905820ee4570821104120b1c34e872f04260efc1608f4f04b6198401b803300e606c40c385e5021a372447a8f5f1eb62e5428f81671ec23d1434a858d1a9d45be0b38f44a2db14547af516b8f0e3d2a8b4c1031639459e00f91c6a2cb48447a54dbf813236fa060cfd10f6a03040ee8f45031e1f441a68f5522ca026404b8f4f1e8e047c69c5165905e0e8c3b58005109d458e04c809b1e9e3d6c28d92088fa3095c43e927700021f428afc26704de3d2c3c38e828c3318647a2515d84ea3d2a8adc1c11ebd45360dd8f5ea293198c209851708f53006600936c9c330ae444e4d158d0e1a6c6da4cbd894222922deccbd1a2a38642de8a669aeb0d048f58b9380ba050a521cb931ae90f161e383c514850f1e1e38a1ca28318d43344f6781ea07727b1cf63054e0a8c7b34f639ec60a94819513d9aba29ca4ecc02101720b024cbc9d9132e04b44e8417f8c0205fa834c023090d2f4e04c906888cb018423249bf81de2f4a0a4c057029126de02f8148932b26dc4df812d132941d65a78889058d3f166338dc3140f005423943c7878e281a6aecd5d14053f0609281849c13157c2488a469be70e1c4de4091820a0242498c021006e118a497c5491be524b609e860b1c1123c634c913c879324bc478892d126213241e4446f88de3f021e4c0a3013a027c1e48fc520ea065c7bc4fc58146027404f83c91f8944f630484551f410e3e45b838f118144ee00e802f048144e62e98924a0d30b5456047d9854e0a947f046978d3a45fa155c2ab05121a5c3ec4f7f813a02847bf82c495f72bec7dc4f7d9efa41a40ca8fca9eff027400e80a1005e1a6c12082c09ee31a64649844f1f413a360ca8f7e9b5736ac7b84e8b9d1644e474482a31d1944e615282a71dc544d62fd85f69de73bcc34a8f049f7f064c0ef4ee18aea118a615c0a1013e30aa266c865099a2552745ce8b1dc20aa47834329806e00d419442058c1211541028c069a8b1a6c22d8d4497b703fc05c4bb58df63efa5d9c2af17651316262840e970f1d2454a49eb93d62da6506812d13352c5e08881c502a12c2658b8bdb04462e1a4bbc06112ee118a43fcb09176a08845b447698ed221fa898d279109944be3a18a7ea25b0fd480c509389ea0404849512993fe1cf450151278c4614ea74bc50117d518463088e97152d14be385852ea24b4e1c7665123844a0e1c890c31111c9446e341895706de1bda887c6fd06f60dfc0e98ebf126605824a6c02112993bb630484550af131e62a88eec9867093418a835e973f2e7c63c8289186540b60de81b5038240b2886c06722193cf639582c31e794436034806d1d79442e03380f705961ada87dc72f0359427e8448275213d43d637e87270bfa1cc25d4c111036e2ea2878c5fb0c0e061a874c72f05892e9e27582a7174d439e6b286030b8e41b602f85789fb30f3c18a83ac8bd3151c2f44b939fb22e4c0ca906ca1cb046408e85f2a0e3182c2bf4fd5869a3f527d4c0a11f513f660cb8b929edb065c0c88f6c9fab0b6412b4fd38a3a122a7e3c6090b013e1608586309eeb3dd40ca81911f093dd67ba819720e13dc67b88f58979b2f347a64fc392ea008c0454fc19eba3f1c0c98fd89f033f040c98fd29ee33f540c98fc2979b3eec0c98fcc97273e040c88f7097032e045e6822117252e061128223170135461e78d5091eb23d4075508980824222869c04100fd218e19f8862a1931ed40f04963814a3cfc4b18ee3092a43424b1c2a512c6125486450cb84de3f42863c26304be0db48f750c38062118285ec73b154142ee08a8150a16f42dc4d950b99d0e050285bc73d135d42d608a8178a167085c14e5015836a4052856c21105f942ae33f840c9c0f13bc70350a98c0618c2121c65d0485427e9a782f8a127146c29c509188c200d40a0508984ea01f2843cbc10d6542162c485bea103127c457507b882e143c23a5077807a01fa839c0dd01d214e2837c5891491381e28d8e06a0c7007c8314f6f8132025c7b7430d84020a8c1865063806a1182830c9b10e8626ba82ec1ff04a52cd60838b349cb339641dc505b8422097279ac11f1e694166290842904c9415611e83d920a70c5c1cc805d068541460088017074541365218a9703b626ca822c11702c540fe0e98164a07304b4198424380c2090a81bc13d23d53e6637a8f989ef71bfc7bd50358c3605e4940885ea05f0e648f5502b87322c0a61ac4f5186938360388e0d023e00e255dc2cd157540a60e4809f021647ca00cc415009a0062812c1a1030d408e33c918ea04300fc089819101ea05e47c5807e9c632b741328e31006e0db4130501f86a209c43ed501d838a161c78c49898a2a262280dc58913114066287841708e532b608981b502f12bd624b84eb15e9250631281bb1959) (ReplayFast.packedGroup 6 0x3d140948559184e3d648ea8f5f1eb625543d28b3f0f9d309e01a802d004e007c5e482fd1ec20b5c7a78c97064a0b747aa83b706e604a42ac83db05a23d446138f5b24423102613c035005a009c00f8bc905fa3d8416b8f4f192e0c9416e8f55076e0dcc09485550ab23d141a58f47021e3d7c2f3858d17c61ad466c42fd979200cc17e4bc9804e3d344e4c2db1ec2035428f8c26937303540b0499382c23d124a5c4a712e9246628b85131eb23d6c051879a919722248d346a7836e043c0018c9d22e61a9a452c76d1642129c2588f551eb23d5c16c841307a63d3c1018993021e0f4c7a78b211eaa1dc43da876b0f9a035457e867f23360fb41508f49139221ac0dc83a91e8e45cc0ee488181ea01fa3f1d1691d06043406a8d691ace3d343f1827104d63d4c7a58cfb080a0aec48c47e39e9a19848b48e83092a145c3f18983160e1ff67a583d31e9d1f8e3e2927710521dac23a800701051e8e7a781fd0c2b0b5c78843f19b8611ca17dc107011d084e33c8f4c81cb145430a8f5881ab03543fe8e8281ab03947a6806b036603547aa81cd03a607447a48f451e8e32747af80f5012e084c17d8f590c2a0fc48e18ab910a63d4c2c18b21115e3d447ab82cd04de1b26021922487e303547aa8f5f03a63d140e88c9d039a3d2407a821305f63d6430a8f47012e03947a6806b03661dc46bc8f4b07e21ada30ac5190a223d8430c8f5a87e303947a682d3059a0fc217dc0d51eaa07447a38097039a3d2407a8f5f03a63d1464e80e51e9a06cc28a858d031a2d0c6a391c31ea20b4c3b88f4f1af20f4c7a54213891e12c42538f571eb2010c4a5818c81ab03947a681b301d2037416c82131e8a073c0e58f471ebe3d2404b80f501aa3d4430a86c90f5e0bea364c0e51e9a01ac0d98d41105e3d6c28c85151ec23d6435dc4a70c3310a4452461587da2bf206ac2131e8a072c7a480f51ebe03947a681b301d2037413783f301aa0bee0f186230c4a14f425c8f5c81ab084c7a281cb1e9203d40e78f47012e3d7c0728f4d05b201ac0d987af0f6a20bc7e885150cc203547ac421381ca3d341ab82d9036603a406e8d691ace185410981551e9203d46cd8f5f12b23d442c3858d1e9619fc7ae8f590576129417d461581ca3d341ab82d9036603a43ce91c302de48d430a826b04de09c47a58f511ea619fc57e919b055a0fb47a48f4f07ae03d404c82030d7a1aec33086c91ec118560728f4d06ae06cc6d888cb0fb603dc7a583f19e9e3d441e9c2ad0cfd085e10b829e81ab031c06a80e51e9a06cc07485111eb610a482c8619039e350a1cac0f901ee3d248b48e8284b703dc8444213839607248d48f4482b303dc1f782cf213e0f4c15082a31e9e0ea43d140e584b6037410981d31eaa3d7c0728e83234a008417e8f610e72273a072c0e50426072c7a480f5039e3d1c0e98f5504b6037403e876b0ee21dcc3e687b50fc61f940ac825d20b607f41048f4f1e960e9443591b91ea1056610981cb1e923d7c0e98f5504b606cc1a5815d06d627047a983f1072e0e540f1832b0c2a3c52072c21301ca03846b48d670082010c7a58f570412097c12e871706e2056421242138ffa084a1f0c67904bd084e7a28e8307c2084a438c9671e95084e7a481cd1eaa3d7c0e48f470426097417e834b1ec21f3c28c82dd0f3a22040b780f71fb5084e7a481cd1eaa07247a3825b042608444dc8f4e87c30f845e48f6087c33a0c07a825b036646544388c7b0002000c0208ac11e960b4416b91b11ea20f847a74c7b84b621c407a81b318f601f40068b4698f7019c12d81b301ea21c444d92251e8e0b740e88f5484b7096c3fec0dd16391afe28b8f6084b73a0c12d888904c63d2c13a8c7b1ea23d147188afc84b73a0c03381b301ba198433986790cee3d847ac8517237a3d140e981cf03963d547a38f5f1e920b7439c809701ea2e849ca937b1eae4b8c3fe86bf04b6097482d81fd1e9e21ac15082eb060e3d4212dc0e501c235a46b3825b18f60dc40ac84251e9546f63398f610cf23d6428b8e83238246f47af51c19d06037412e82091e9609d47a8830b1c633a0c13b8f5304ea3d4420283ff1c623d228decf590b1a3d8433081b3069605543cf882908f211ec03d8011002a2b0416e82d11eaa3d441ef93a08ec31d847ab49b9878226e28ddc6030afd3f6e7ed8f5088f3163423c51b789720d52438c34b20b63d3c16b809904ba08247a5802104c603748d28e8310e2145c33c8f589c633a0c07a8f55036603a406e80671ad2359c718834b2422097482d82631e96008401b821504263d3c33086790cee19cc13a86f71eb23d847a88517215a2e849938f5721a6123c24a8f5d0ad6117c183917b0a7938c674180f51eaa03a46b48d6723623d2c13b8f5317923d8416e91b71eb219e45a78e311e9e160c04c8f5f0a32316a8dbc1b305ba145c6f18dc318b602648d9c0111e9e11ec3308b4ea3633a0c07a8f5512ce22247ac86731ec20b7428b8f5f0e7216344768c5aa3531f3c7a351a7a1123d2a8d0d05b01323d3a440c115012e06cc4404cf7869609721f0d21107c233da8cec10d1ea1263e0e9816692d70034007896a8517026410184e7131e3d2c137828b1d0546667b091958a323d7a174c51305d14176135905ca31b0fcc41787af26f605bc1a5836b13221f7c7a283a91e8e))) (q (ReplayFast.packedGroup 6 0x1e7c41480291e9a07142c680171e8e04940948033262e004423d8661030609847b08c0f0e722592093c1531eb2043c0688f4504aa22e43cf8829167e00a47a681c50b1a01a40948127262e42b48d94127802e3d1c0938d691ace431c330852684ab00a41e08f4c805303447a2802906ae09547aa402982a63d640148f610cc603447a281c50b1a04a4087852712d64c5a12ac2551ea203447a280d506960d447a983ff07d100a60148183802e3d1c01a8033030500a612c802884ab03447a281c502a63d642c68129021e0e541928e8322d23d24633803301323d3c12a829e86b3198c8af802684ab005c7a381531eb203447a2810f07520edc7aa8357117209544c84325872a03447a281c502a63d642c680171e8e04a401a803304de009c3318f610052060e04c809b1e9e3d6c291829f03063102014c0d11e8a04a40e281531eb216340878c66804f2fd4828847a802f054c7ac80d11e8a01a40948097037a14947a680271ea20c941ca86611ebe163428a878d105211e423d848f002e104c1d18f5704de3ce47414027804e00b406a8df70052147c7b0432580523d8428f80d500523d8401680270d9603aa014c1531eb214947a6866301a23d140878027005a03542ac802901da0e5429380eb1ea20d5c1a8851b1eaa3d4c7af8f5b07fe248c266402982a63d6428b85251e9a03447a281bd012e01a4094937b246a0c947a8915f06b200a4741800524490c960688f450a4a3d3419283511ea60d5c5908f54864b054c1928f588ab3054c7ac85170a4a3d3433180d11e8a06f404b8129021e0d2c560852782a63d640688f45021e009c01680d501da03ac28d8f5f17c63d6a292c03304be054c7ac80330a4e09741a5916d0a49149e33081531eb203447a2810f004e00b401980d501da03ac28d825d1ebe3d6c1a58be2864b145c192452582a63d64192c0d11e8a025c0de810f0252378c98b41538a4a3d340688f4502a60d5c7aa83250cea19b40a9834b006a007c013802d006603546b48d671296355c1f545258cf20c92273d2091e9d0c9601a82138a3a357a0a9c51d003e129c0a9808d1d05054e1928f51072a00d425384870cc2121409481532386432c1094325804e00b406a8325021a4d0c8cc441b838a3d7a0a9c0d11e8a043c2c18152864b03447a28129021e00d4013802d01aa35a46b380eb22fa03b40848e831e9206dc9578ac12386025c00087711e8e01fc092812706490f060198cf686b30e5433184e722d50c96247887683b3042c7a440d181a23d6c192811f024600d41e040d188363d84289802d004e035419280eb01da07647aa80d11e9a01ac08f8f47012e04a4087835902b60fac7af83a9038249d44aa43598a4e3d6420d8f610a260d64016802701aa0c9407580ed03b23d540688f4d023e3d1c094810f006a099433085248a4f106c7b080d11e9a198c1ac802d004e035419280eb01da07647aa80d11e9a047c7a38129021e143c292cf5f00d6025c0e0887d0d6e0d2c3d383eb0752255220dc359005a009c06a832501d603b40688f4d00d6047c7a38097024604a4087803500663d7c0e083c11eb6144435b87a712aa0ea414f8f4f0d8236fa20cc4a710ed0d66016802701aa0c9407580d11e9a0d4e8af919c864b07647aa80d11e9a047c0908353064a0d648af8f51167a3a0c1388f53077e2baa1acc353064a3d3c28680df03b23d540688f4d023e3d1c094802d0a3a2b247ac8f611ebe198c0e08dbe86a707647aa80d11e9a047c7a3812301aa09647b0851d0a363d647af85f91eb6198c2f383531d0603dc07a8f511e92100c9868f5d092a1f8c64d852b16710d4e8b48f4901f22cf47a84325823e3d1c8ad851b023e3d1c04b81290a1a03447a6806b0d6e1e9c08780331ebe3d6c192895483b3047c7a38121021e00cc1e181d906b21e9c20c852306a63d7a20cc11f1e8e00d4090812306b21e9c1e1810f00663d7c1e083539eb625541d583528783310427085ff0be50d660ec8259023e3d1c0df80d11e9a01ac04b8123024204a401a86b71ebe35a46b385151eb219ec253852484b3009c01680d501da4d0a0ecc11f1e8e06fc1e18121021e009c016803301aa3d8412c80ed01d6147428d8f591ebe3d6c39c85e703b220d443483538ab23d3a0eccf5f0a363d6c2f380c70f4e1fec0bc861d031e188c0ec91cb1e9109667b0811f1e8e06fc0688f4d00d6025c09483c1232a4dec35b92cd246a1fec96487a50b06149c7ac86632292329c23d8f57091e005c20d841904b20d341ac83531e723d4c36b8e831126125438e8f5d0e462a92293c583023e3d1c01a8027005a03547af86210bca179c7ad8b1f0a4e16923d2c11f1e8e025c09481bf01a23d34035919526f648d401a87a50cc6252c7ac47a5878603447a68121023e00cc06a85591e9e1af41a58164878303541e087150e2e05921e0c6611ec2047c7a381bf078603447a6806b02460484094801f006635a46b386f70c7615647a783c104060eac3d2886b054246546df823f1e96088c7af873918b11e9604b8129021e1f4c97187a7272a05f428b85130bca3d648ea8f5a8ab30eec14f40d1824604846b48d6701a20ddc36e86f6864b0ea414f42fd8082226a094cbc9006609745e482fd1ec20b5c7a78c9705ba3d541db8f47006a00b4013801f064a0ea4087834b06e6) (q (ReplayFast.packedGroup 6 0x3d7c39c81c707ad0396183872f20ea19cc7b0830705420bb4286851b1ebe09547ad40299eb20964183850d11563a0c033801701aa0a841b2830b05620aec7a78f4b0132080413582771e9a3d4c8cd83ff1e9206c47aa80f5037200a416a937b04c609743ea82c110d603921b2cd691ace1cc212ccf5905da14344558e831ad2006c28d8f61060e3d7c7ad8259008601047ab8f4b0962197415d89430d25096615082551e9a09647a583d31e9e1a54425425993061d8c1b24255882e095423d8821104a4b8c8e193cd06da0d2c040825922fd0db612e905b0f450966040825906e60b747aa42558b1a09521b2c417054235a44c181ff202e1ef4115848f25c6191c349861512860ac47a7425584aa3d121a8c8811ea610147a442ed85da3d3433080d500363d843318f590a3a1e6c2538031090d0bb63308889169e098c57e8307058e1a6c347868d097247a20c2c2ed03090be61ca88f48517005c4dc40e5830a3d1a029c0530119035e0dd8f48810307140e39186805303d41a58067002e03540408f5101ae3d4c014896081af02047a882d50132462c07a834b01aa0dac7a2802918b62f4c64e809f0f363792014c10d01aa143448c8b3100523d82040c2d5050202648c580f50696019c06a82df01ae09d40408f4b231a082414582f901ca01fa17cc50d00e6005c01d80431eae3c8c8118f5b0a1e3d62145c3f30ed60a2c40382ed87522642072c48f01ca3d7a145c01701aa1dac3b888070f6a1f7c7b391731e8d035e7a7918b06963d441ca801701aa0a2c7aa83f305da035c17c836b06da0d947a28d4f0d4e2d1a17ccf51051602047aa42ed9eaa3d3c04f8f471aee0eac483428b859602648c5834b072a005c1b9836706ea0dbc7a28f5325520fe414588ad1a9d0a2e1a5876b0ee2363c3da815503c6184c7af40d7a3160d2c1ca801707520c7c4c8880b02de4c9c94f8d4f06ee3d12040cf511ea60fe413c81d7078610344dd407184de0e5444f406f892a125c7ac91911ead006e00d81071d060e8c7a8851f00de131c7a6826f059a0e5403886610ce23d6406b8f5d09721c8c34980c10102124c7ab865d1e9607fc12992770ed6422206bc6711eb2198400d81071d060e8c7a8851f098e3d3413780d705f101c6365801b8a3e035400d8070824b3d3c69c8f4680370e8c7a882cd051601bc00d8f49072a005c06a82ed1eba12e439186910cc219c47af8f59024a06ec01385830b1a264a176c06f07463d441458b1d1d060b34035801b1e920e141ca851f01aa035c17684b11eae010c45480eb06a2027c0da8f4686a3147c06a80eb22c600a491242ed8a3e0354485890901d50a2e28f80d50516457c7a6401b8a3e03548b4810b1d06006c137807185163d3200dc1671eba0e5428f801b08f23d3c3b580710a4d059e085851f236d035e24b84951eae3d64338918e80e349dc292401ba2d23a0c08583850a3e03540508fa905da01d400d8f451eb2035c7ae8589010a0fd403840d7897215c2038d0191eb61b143308e070ec101be1d18f51072a147c06a8f5300de123c25e84a7097212c47418f591eba3d5c13c808508261dac93c927700e2042c2638f4d02ce3d3c0508fa905da035c7a280d32035059e085851f002e03543ed901f06963d140b382ed0b0600a423940718a3e149c03784bd1e923d4c1d18f511d0609e41ca848f010a1dac93b927909623d5c2538f590826147c00b80d506a23d14038815f02c20d2c2c187db08e63d3c06980290c4101be7a983a31ea2147c03780d901b6042c0838f491d06131c7a685591e9e18748a68621859a09e41fc83950c423d5c0218a3d109d18861668395069625647a5820b04f2005c0308f2300723d6c2108f590a1e1b043e8461d9ea23d4c7a48e831e9a0d447a2801701aa057a2acc3a31ea23d4c037810b1e92041c741851f098e3d341a88f45059a09e403383950ab10d461a888508ab3026400b80d502be3d7c1a5812503764cda17ccabb018304947af406f9ea63d4428f80d5018201bc07580a11e9e0be4293c4c71e9901be7ae806f00ea3a0c7ac849511850be67a9826d1eba0e5428f852524ee0be43b583f91e9211e68b484788a4b1b0458342f984da0b341ca933524ee1f843b582f905463d2c3c384799d06021424b84951eae3d641f4c4211979030628f853d1ea218bc7af8f49024a06ec1f48f4d0d82030206bc06f00e23a0c06b8f4487d30354145c673127103061fc839501aa01ac166826d051603047a78e83014201bc07543a38a3e35a46b3810d172e0e8c1e0c539064a04344a443a38ce23d643398f4d167a3a0c330848f09623d5c02183a31ea6466c5908f491eaa03d444082d90ed6229493b905d1e950e8e021841301aa09c455b80831e8a1dac038927901a200a423a43258a72181429e425986960dcc57e8f5507da4f7212ac01701aa2b3a0a9c3e11eb2097c33080d50ce63d8448c8ba101ea2b847a44129a3ee3d1a093c1bb1a81049628a8f59094e0392068c10d268500a600b802f003a00c40518f5b0a1e3d6433884a712e1005e0a98f5922da3d7c01980291e9a33dc0148f4d024a03447a281c502a63d642c680171e8e04a40878127262e02647a78183876e325a093c033024d04960148f4d0066095409281278a4e198412f41259eaa049c0a98f59021e03447a282551172) (ReplayFast.packedGroup 6 0x4455800f1eb63d248b68f5900363d14741800d1e9a000c3b58d8f24ee129c3c584670b0619840098852801f14447af40039e9200347a6801b1e8a22ac741806f000e3d44000916d1eb203b403e8029094e000c7ab9191115e19842c190cb2386214a006c00d22ca22ac741806f1ea2003400380ed01aa42243b587730f9a1f9400b8f4f074a003c7aa4017801a00048b68f590cf21e12002c06f1ea200044558e83000a4572006c001069600347a6801b1e8a001c4558e83021604347a488511ea100361a5916d1eb2034c00d8f45000e03b44558e83000a3d2c0868f5121121dac6c781550b061f0a002c20904be259c33986bf1eb1000600380db01b222ac74180171ad2359c00680011e9a0014020836706de0dd47a9827904ee3d447a58209004e054c7ab4041800e22ac74192111e9609d48ce400580e60012007c20111b5001600680011e9a001400d8f45000e03b44558e8300ce4894001804115823d2c1a59210800b026404b8f4f03063d1a000c00f001a006c7a2800701da01bc7a8807107da00043b587710ee602043da87e51e920bfc0db82f28003003c00380ed11563a0c03e807300020012040d2771b1e006c7a2800711563a0c00b840103d63d4c80f8ab9024901c6007800d00363d14038841b000901ce00d8338800b01bc7a8800f00363d1400380ed01be22ac7418067105e4b349128b430ed64cd40028583010a094c24784710cc2122c7ac407180363d1400380ed11563a0c04c809701923d3c7a383e31a4101be0868006801f0d4c003400d800e467400688ab1d06003c13a826f00e23d2c1048f4c801f001c07688ab1d06006c7a28f550386003c6d88f4c801f00344558e83001e01048b2400f80363d147aa81c311563a0c033800701da003c912402991563a0c021806e801f00347aa801b1e8a0264000800f1e9e00a47a5820b00e201bc3b5927700e648447a6407386ae0942038c8ab1d0609bc12e8f4c80df001c07688ab00fa3a0a014c00d00363d147aa88ab1d0609d40148f4d06ae2412014d1a1001b3d54003919d0052025c7a3800d0696006c7a281c3000e22ac741801701aa042c7a483f3255e2aac3ce818f02de0612014c34b00363d140e1800701da22ac7418067105e4b343d78b3f00363d140e1800701da22ac7418067002e0354085810d1e923d443e783f3177a3d1c8bb8f66804f0824212401b800e043414580271eb2165c7ae8f5100363d3416688ab1d0609bc00380ed00e200a403787b50cc23f42038c8ab1d063d4400d8f4d00e21ecc014c28b004e3d647af85971eba3d4400380ed02163d240dd862505f2078c7a983ed07e63d541b48e5e804f3d4400d8f4d0516160c7af82cd11563a0c13780070a2a009c0dd81d8804f001c07682ed004d006e7a8828b000e03b406c88ab1d06005c06a815f0e320dac1b88f5304f2006c3b58d4e803700a47ac8f5101aa005c0af83731eaa0b3c145858300e6198400d8f5e80e7201c4558e8301aa005c0af836b1ea60dcc7aa83ef059e0d2c00380ed00ce3d7c0408d4107ae3d6c39c86c51ec100a64558e831ea2035400b815f06d63d4c13c83731eaa0dc414587190696001c07680d91ebe02046a7876b100e0564438401b8a2a49e400380ed11563a0c033847b0022042c06b882e800f006c0038f5911563a0c01480731e9a09bc1ca81290cc246447ab80430182220c41940c184aa001c7ac851d02521984243841105823d6c7b080d500ea48247a786950182491c268412985823d6c7b080071eb2147406a807504aa0c2c9048f4f0d2a01cc7a68203018200a416688ab1d0609bc00b8b070f7a4b8c9068293075214e427484d30bca05cc094430b800e3d6428e80c100ea00a40398f4d059a22ac741826f072a03541858dbf09cd0c2e01480731e9a0b341ca82c11eb6026c4558e8300ce03040038f5904de19848c886c91ead09560038254858303540038f5900ea481a12bc4a70f15001e00b80d5000e034c1604007802e0354003834b230a106c18541b98a3606e2003c0731e9a0bb44558e83005209bc166825724ee1dac3e2882906160e5400b80d500fa001c23d858302c20ce620d8f448617005c06a82c185822b3c18542ed8cc60bb2185d16d005201cc7a682cd072a0d6417642c185820bb600d8f60858300a40398f4d1e8a0b341ca85171bc60d6212ac4a71eb1084e18b839b06850396030865d06721092039c07301aa481c7ad821301ca3d62109c07301aa147407580310cf2084a072cf5f0052005c06a801b1ec2039416884170a1e026c1ca88ab1d06019c00b80d5259a4dec964816f04aa219423d8f4522de0dac1b9834b1ea63d541f793dc84ab0b441ca88ab1d06019c5f8876b0cc2232a072c081038a4612014cf51005214742538d671ad20f02014c2ed1ad2359c7ac802900363d8418582551e9a0f042588f57082622ac74184b11eae010c247851708ea039441482710eea0d4212cc539064a468a12ac01b1ec200a406a8073166248240518f4f1eb61a5446f41b98962039e277853881cb145c442901704061ff2014cf5900520c2c17680e51e9a22ac74181b91e9203d428680e700ce005c06a801b0a3627247b08f5f1eb606ec04d92cd2592352c4328583132506e61f688ab1d0610142018f531eaa09c416c834d1faa1f049e6801b1ec2)))) (q (q (ReplayFast.packedGroup 6 0x14fa542c8e1230129c6470918281d723840754a6591c245e201cc8e100712986470917494a7403c809858d1f61292609689ee947b1a746ad4a1f86d240fa2facb610be9280647080d125b927fe34e8942842731546b7821293eb1a7405a82c693d3048448049c9806638d20edc1db149526ee7c481b09373111c23a49b191c204e475c4993822e0582332c6390cc9264662881b09317104c2214989846a0b224c3c699130718146ad48eb91d60d1a4c0c13d17f61bd48384971827a2fec37a857a92cf259c1a3496b9fde3a841358fe090e717648f440a790e6029c3d6819a92cf1bd449249658bfa30924b0ceb71d6a099c759495984d640ea475c6f50afd2386470873d11d5255609e890e824b02d409249498d363a42061c0c300fd25168ff8620925f04f483886f5068524ae1368ee2924f1a3c491c70f0e49246613a8f00921f182c2c0490b8e76341a43fc87f161124164828afa92131a548994907813e34fa482cf7d032e06447b5455b8bf6180c2ad43f180163c2a151c2a31f1d00467e2801107e123d604a809b1ef1239e0708c2b07cd0bd617382f5178d237e2e988db8c061602465c5890b0e450a461cd1f0e7a346a45cc55f06150bbe5be8b1105de2d02454c945136e197a169c50717d50a3e10182d3051d22963c88f8b109d227e6b08d0c9137148c27048938b0e18821dac1d1076a3f02446c0dd01d214f236ec6dd1636088c1128b8a910b1cf456b4883935e04b44ff486b96021cf457f47d98fb200020d4c86b035121f60d481b10c023c92438d1c50c41213e01f884e90d7262c3b1486981320b2c9664865821a14f22acc32714a5149e2ac852690a31f04907901890974e1c13f4849806a314a415c5ad23c620ac24c483986ae1a0a41ac7490fc120c600e90c2901f03bc4f4480b94ca04b44fa48078a92310a3fec5492326310a066c0f101991fee53889b1025a28023f2c0f101591f8e37983d68fb71f6c51c47e1947e272c1c689fe85b3418c2bf42d585b20b5487743f58fde0fd219acd6b06691f6e4e2838d13f11b8637486e10dde1bd410b47d3869a17da33dc1b50cf51f460da902085db010c17647cd8dfa24ba3e2c7291e791f0e04c910a87fb1ca41fe47c18a1e36a236bc4a50dad184e301861289db043427641738c0a05ca3dec6091c8d091693f824489b317ec26c47a581de41da3d1c51b18691e762c289888f23064465641ed8bfa07b20c2c1a303091e1625d8916834f06740d34773812a3dba3b4c54921cd1d8e0e7922e8ec3040474b42b58062321a105c20b05691d3e1918ebe8e731c3c6a4417b80d205ea36ec32b16250ba603582e883131ca40c4438f871e23a2263c4c71cc917be2f78dc48db31084215857e8daf147421246c9901e3c62362c0fd17d51b0607e874e8d7f1e2c2c888768d4f01748f3467b81e23efa326c141028a017c61e4621837a42ea073c51b01cd187637389808c371a746f44615873a2ffa309c5d50af517ae2a4859c8bd31a7449a45938c6a14ba2b8c7270a9637bc4a345598ab2349c3588d2c8ab31a8c3548d228a4f34ac69986a11a6114962ff869909b6112428544ed8a3e14f2273c7150b45131e26385b51cd5131e52385af149111e669b8e2314cd11d6304857888af02648ec44258c5e223220dc05f1dc10db61b68f631ec910361948b2687eb0c4c19a43e3844a377419b43d790920dfa1e9c6590d1d0f2e1cf83c786821ba439243c58c2e17aa1d2c549181215e402f8461084216721d1c31712550e6e3438888872b3224646843b19690dde39d8b7e86eb12e429a4371836e077a1b7c67304c501d603a8c80869b17c40c540058a26001210cc34d04322d421b6c0a51ec640c4154904686cb02941528f6886b328241c48a30808f00f402380491dd10d5e593848486a700840198142843308641a6843916910d4609c813311690d364738218867326ac535812d13f5034e096890e818f16fc426883124f21ecc23980d3018e077a185c5150c4a161423991310b7d0bfe410876d08e6031c03f42f9894e257a179c5110c4a186a176c49712824ca444042c182261e42155c62515090a4e2888cf2851704746ce425598661da4297425397fa08d403741d98232061a0d3c1190392061a0c2c0fd0307015c05c407383062acc03986030b9633943a48cec80e71824530860300e634442eb8a5480e72ab42fe860300e616a42c18a8b0c222a9c2a385e9107247b2039c583155a17f43018d110d0a2a2c3088aa1087601ca0c1c71b0c063442038c2350e5e01c44c3834682e71b6437191a282530894094833682df05bc0b98ed704d642820b9c27504ce3b520b7d09d1da609bc84d41598066007c11f415588ae1dfa0a9d053205504a66b8864c824b1a7416440db880e035e196840881ab146c27a84e281930c7c66240c18dce1bd41be40858df63662040c6f90e2647a46ef837d0dba164c79a407d8d3a14e2039c4c909da17a2038c44b08b615dc66b406f8d36197a020c115124d00a61448fd8804f08cc09f834680371bcc372837a802f1a8431c82aa80273b3c83f826b20f1003e1a083490236015c0d380b90c12050a006c1192049001e1e383c507960f3c50f4005882a337a001c0ff055e0c1a000c00100de2e547a84001800e000c0858000800701bc7a888ab1d0609bc0028f4c8003) (q (ReplayFast.packedGroup 6 0x190c125c4dd068500a601485a9098e31541e5839f144a1c94374870f1cee0d0c361805d028600d42448917049632a482b906f22b1092e1258d751e59092e3518ccd0d6216b46734029849600a4737824b155e00a61298c990051094e014870504a61a1412ac2550a8623fc31cc73d1541094e0148705073e2e1c3478d3f1106351c0f8808f0eb2261c18a825304ab1cf4541425384a6095218ac73d1439094e2a1870d062a094c1e78aa70c721a846b447058e7a29ca144c73d183909565108d311451094e18a825505120eb4129880284ab26d412a89e084a7210441d82528053294453f8b8714de150c1cf8ab1143223fc3828a9d10f234fc400888313ca00a451647058e0a150c47f8ddb153a1a145514b879a6e47a21e3c917156a0d22125c24b073e2abc1cf8b86849732bc68884790bba1c941e386e90e1e0d0c361824b11f64582657cd1108f2177439283c70dd21c3c1a186c3049645846548cae9aeb125c24a91511cae45626b7c8651ae6103a6b5c6ff0d06446c90886f5068135a6238922c84ab18e435082549acf0d041a1805d03f519f633e837e9a9b10f47168d4c968f196c32c8b47068135866a586929abf196c3474d57a39635ca6a7ceed0a69352e6bd857500e135262b686f69a7f35ec11a8d1b9a360d22687c7491a1d0f4e1cf87250e1e1b9c3018c4307a6356a125c05d028600d42449155122e1a3c794865d04952aa669f8aa89a8f103c2048dfd07d5350e21c882a9a7f1cf45564d37873e1bfc815902f062e1c4c6908ab506a6047408b875906fe1bdc699c66f04bd34c621c847110551b4e3938d308bb7176c88245678da6159a297c6390d6214ba698c69b0df63602696c7271b01307e7bb88eb08b62aaa4b3cf271e5a1a5478448df85e22e34164407180e2232411a8027183e3ddc22d8ab2888b237c222822d12cd34ae34c8db482ab05541a145af934216bc4d14d05844a376265ecab3068131b631d87cc9867178c2ce4bb58bc632f2589d3a702492c06497892d08962ae2519c08f05e2245c71c488396260c643ca8f2f1bf208e45be413b98da28ca09ac13b026a2c02332c88314dd094e70e8a5f0cca2972102cc0711e230cc1024027917a094c03786f3004d2bd63058bb4930303bc57a41558dea05523fec5c70ff9242e4858d0492e324b44c048f5925a25c21fec72d07f91b8604b88f487670ecc37047bd8a9a1ef2693c72b07ee0b1a040c39d0101095638582549a47019c9124d21862e35d257dce0b15f52bd60248af48dfb070481a45718dfa15c21b2c2df06c90bce0dd82f29a3f03e48b8401981360062384ce0b1c1901c6464807084a7232412946658e12199255ccab91969346e02f8ad4944b41147d58162874f04f41d34a23944616bc5124d19804602cc02f880499ef1c543798cf71565345e37986e90dea10c40ba86828a97152c27080e9029620fa686c43d0876295a683c6ff004e38ca67dc44518f933de240868288a712046624155863613740aa8ab2888b114c22284dd14c244e2679c1ef0c0e281408c81ac993b4cb46f04b1384622c4a4c0c13d130241c411c8c9c99db3204627c2b9189d153e0b190450a9e2492672ce7b0ded193608c864c99bf1a8c68b44cd822a133266cc2db0406335e34a8456979b2f347b68e8d20d5241e3ca8319120d30e61da81d102960d0a2e4c71508fe17242f54ba598722e92662c5530b3932f637a859c996b0d041a48139156532b64d88346995726c4559834297270d041a1815917252c4e18d8b12994f04b46b64c9d846229824b8c60b027a3ddc4b8857b0a9e2a121d8c3150761326e225831b09b92d2637e8b48991b017c0a14bbf87ba2efa19ac3130669322630185e0990f3a1c0a14c8180b201740d84c7b94c215e262dce7d1721316614481712115314e95f8b0e986b273c39e89ca86ef1d0c1bb49898d362622619c63d0c7e1372613ca850c7a0e8a612c16106f916e654685b914d12ff62fd873097f700dc3e9c023047d17f60f284088bef0c5c1cc837c8a97152c2fe87d3023217da5fad05517e30da41bf4bef8dfa1bdc396857a97c7081c12242b580460ad21b4c31706d2058408b83428b6b16d44e044dd827e13725e9d06d0af52f2628e8356978f04640c54bbd863e0f6c6bf8dd089bb04dc01c44d98be2136426e8dc8972b045c1bf474f8e9e3aea19ac543025a0cd42b14b8b86421bda588c55316212df608c8142900f171c4034b51816a18340d64a3d8c0a28f22f6cb2710ed13261c689ee85b31e840c381d905b10ec6264854702e20ec42f64907920e477a5a4c54916212d1e37a8c42968715fc475854f0a9a08cc1168038968319cc335910e967b072c0b249bb937606ba59cd1f703592cc609e8f2e96430ca41ab48398de21bd441c4b1d83a20734839850521f52c6e524899e96270d4c1a34907830e07640ac8c1491c3238448346a791c21a9a038c8e100e1094e47082528517238414548b591c222d2588c8e11c910d4647083509613238490340e591c20392068c8e101a12c1e4708d18960323845fe4aff91c23ea257dc8e11cb12bae4708fc895b323848144acf91c23c8a55dc8e11ee52ae64708caa874723841d14ab791c22b62559c8e11c4114c647085309557238466b432191c20c8215ac8e105692a964708bee83cf23840f3453f91c2) (ReplayFast.packedGroup 6 0xc3474591f4861b124c36f837684971c7444b881d093a092c870913f222a44ac137830c84971c7444b881d093214548978e010b1a0db48139049208222c46f840a9801e0e140548aa88473003c19f8643073e00a434982390afe29842f0857c8197204405184230495003e065902b069200a4007891f06821dfc64d85590c061bbc6ad813f0636092c223869e8eff003c2ac80cb20561e5401483410dea310c3178d468d8b1bfc4ab40cb801e00a43628061139a247c065800f0052156436280610efe1bfc8cf49cd8d8a1974014800f0ab21b14030877f18aa1a4a3bfc6030aea40bc1a1891f0dde2acc0aa8d5b08961a7a362c0290ab21b143bf491f9856229a3bfcc430dce1c9430186ed123e356a362c559001e05d22dad39926a115ce33f840e8ab3003c1b4c3c71add0d3e615834e864f0c9c2ac40cb8462112c125400f8052032c1a086ef001e180c042836907961a4a007c0cb005229cc00742178e7a273a007c34106361ba437786f50f2a1bfc7d3800f042e0b0a007c341069204fc37986ef06022f6c0078c0713fe1a4a129c5b51399032e06582350d1d032e01480cb04a608cc11680a30496108c5308c4306d317546b04253819600a411682330146092c2118573005208b411980a30496108c53086c50bc20da44f0872b080e073439782528d8b30f423a84e32396103a125cab3049515ce1168233014629843c58573205e25941a1877f04ba345c2724573860208b405184dd1c1e14d2065c23500521b1406585728d8b28a454386c514e71a7429a46c5845a00a437f8a8114e6103c20386ef26ee0d0c04e86c5088e1372543ca29046a00a4543872b0e5e101c20781cd04a62a245a286929513032c0144253846608b437f81f501b2094c5a18a61067a15e437b870f0bc12a1e51480290dfe2a1c539840f0dda18bc6214a8794522a061168369046a15ce491869286d300a42f089e10e1e101c8e581cd154a0b149bb8369053d0c9e193857294e7180c3984a2980520aec1809399046a1a4c38787250baa14d429e86090a16038c0aa4a258e7a32fa510cefd09223bea4f0c39f081d260e1268bcc923324646c88eef04de435248cd0f9123243124b3c37713991a9e02e820d0dee1a9c31e823e8fa719743e9490981e249b205ec0bd04da09bc4b340bd817a447c4849136817b09c405e48fb9dba23ec13682711e3523ee780827921f119063208f00910729f49d28a86805300a455447d39c8a118a3b9c6a3154100a672a80288c83444c249911887631d0c6298b5d16ca2af459983b116a5095628e8864805300a472741098cea2c9c1078356805300a41c283d302120954320868e8cd709e413b8271217d19060148385079634fc2ee81758cfe05d212ac109079600a42ee82550ee60e143ca8b0324550956014838506922b540118b03079617741a086f30dd21bbc37a87950dfe1dcc4ab93070e71042601483850c821c3c08487250bba05d6317840e821300a41c286410e1e1c942ee82550ce619ac72681090c5605d418382070576356a335c0290c8209541c2867f0ce619ac38782330fa60c6418b922a8fa71bfc1a18d6702860dfc9268e8684ab0e1438787250bba09543b9c62f1c990956342870f070a0ab43b982551ccd1dce1838b9301be1bcc18d87d30e7109561c2870f0e4a17742d48685043a0aec3b983430dde356c4c185fb04aa29bc52f8a9d1c5e2a223b9c23305761c3c34282ad0dfe050c3b9878b0cda081c7434773870a1c3c39285dd0dfe36f4375824e84ab095438242ad88064e641c286ff242219bc1b9834b205e348482a83df005a043c08c8e87055a0c0407587730d721e0c3a8873327221c1c28682d701e22b0205ec0bd1e3e1a54783464180520e143478235110623ec320832d1c99190632089078806351a47dc3851106103c203864125f523ae01f803d000122ce5a5873d169921e687688b321ed21067868f410d2a3cea41fcef31dfd20ee07a81e290730914203481180be01841a44803881e200697d84068e1b16a424b8495173a09d486e46b18732180c37f869308aa19646ad90f5126a36240449215260e14e2054c0290152393a321c39918560eba2fbcaff0c6115fe301833f0cb615fc3768d5a8b63245c0298f3911d505562ba844702a915ce54a85b1150115c61cc8aab182a0eba1e9c91700a60d221a3c69916590ad648b80531e720d1c37a857c81530e7c05485a90e4a1b9c371870f07a6353c34740a9856a02a22b6c8fb14a10f1e06f91cb11dd0ad61cf85d51ca20f4a054c39f0dfe02a439286e71a9e467a054c39f0ae61c3c1e3875906d21bfc15a8e4d080e472c08481f501c24cb40e581c904a617dc41f856d107236f410b878b015115b6908825d068220441a442b5873e15cc38783c70eb20da43428571056a190a1b4c6ff0d610ad637f902b205e054c18b83df056a0da41bf822d0ada04dc5a0820f090a19bc88d4643873e30e43ac870f0dfe4c1c41f86c707d603841298d6b0f160d5c1d980a98c2202a22b9c39f0ae6393420381090c860c1a2b9c39f0ae60e7c32092fb0c86351a358cc2b06323cbc1298d488ae30e7c38686b10f2a2efc2b889068e1b40ac18b83df17e91ac697d8d468c87352c34745738e521e5479785731abe250a320c39f20560c5c38983df11122fc2129c6f30c82))) (q (ReplayFast.packedGroup 6 0x169c19683d681af341c40340cb80ea086c00780270e320c5c0a9902f20561bfc065837f0412035c12f863b0f9a321a06bc0272056003c38c821b062e01d4065905506fd032e007902b0e320c5c0a986ff1ace15244038933041a195c11f402780ea086c00788d5004e0c3403a821b123e035c203840f01963cbc0f89307160d035e065821b0686009c03a800f2732484446a80d7076a100c4b3827120c1032e013805d067a247c03a821b001e0814065814b91aa1a42013c14b04360d2415680851a7e15dc01342ad80ea086c007820591aa1a4a0a5c21b06820c6c37486f506921e5403a800f11aa0814203840f0d8a30e414e86a5187e169c34989870b4a1a443388075001e086c46a814b017a259a102c21b0f2a241c06bc21b01ad052e10d800f00ea23543ff40758436003c03a86e30dde1d641a18341029608143df83531ace303c1bf825f0ce61a14156800a840b086c03a86ef06821a4c11a83688297086c03a86ef06860d0402e8729001e200c908820702961efc16688490285052e10d80750dde0d04186807504361ca410240758436003c37f80750e221efc0a5902f02a60c5c1a98c871ace34cc1bf414b8436003c03a87bf063a34fc0a588110fa6346a0a5c21b00ea0c7400787bf1a7e052c1a78a710a6a1a6438886ff188e195419386f6863b1a3c0a5c21b001e01d43df86ff06760c741a1834106a608cc649814a863b14d403a800f04360cec34e831906360c7411980b381663e9a18ec00f0e221bd43628c93063a1bd43888ab319ee120464e433b8d0a1efc5c983278632081619388011a8d01d603a902b061a003c03a8153205e40ac29a821b0e320c5c37f833b0dfe152409b820d0d4e23c411f40bd817a21e447e8279107d01d63488c93040a086c007848100ea0d241a1831d067d01d600782050a6a01d402e833d0d26032e37f80ca867f2a14349407584360d0403a8d2b0d250a2e4818864840b0a2c1028690851730ac45388c90d250816007820504360cfc1a1834100ba0d4c145433f801e1c545da427184e2290a145c715051630ca102c5350d22003c102869318260cf46364205840a1a4a19dc5e3190e359c8d7432d862e1bfc6438d670cf90c9e1968d4680f301e42d042719b4a09c45e6430d846a1a4a166d3072396393215fc715116a1a0a03ac81100e90ad639391d50e5a1b8c376923d0b4e25fc0d64253874e16f43b7424b83761de211cc97f0b3d086e1cf82119caa393a0f6ca9d087a29ba0bdc5751f6d05d624a8daa82df0f3c4d94155847236920a5c71502860a2c64381170cda169a09ec71523a61672084c4971b49032e118863b015102c612689aa8153354c588803880f73a741338e9e80f303a43404071806a118a007c071001e014c48b808d011e0bc460a801f03d6041443e840a80e3003c03c807100f60e7c05485dd01624b749d5800f00f201c403d839f015217743068bff112207bc0d681d10a6102fe31c8a9c81630e7c5ff92dd112240ac65a8795006e0a7c4fa935701620c1a054c92d02aa24ba03dc00f00e20e7c03d80a925ba181c0f7834919da2812054c00f00e20e7c03d92dd00f21bfc09c80a9017e40aa054c00f027201c403c807b073e4b7437f80a9017f313c5ff92dd0c0e07bc0d681d114560aec0ba40a9873e2ffc96e81ef0f2a0d043778e9118a24d5c87d407b801e01c41cf80790bba182c09e892f194a2c04598834320c6253437780cb1ab601ec0f582bf03da26ea03dc60b073e04f41a186ef1ab624bc408899113c101c600780790bbe04f42f08a050d2625c4038889c80f3003c03c839f0e4a394c371807b1b9a14d203dc079073e249a03cc00f0d2623d4263876f1b9a003c34988f500f2196437f84c70ede39e429a4079801e394c00789550b561dbc29a860d0d261a646ad40298a3a14f2009c88d0a6a00d426d909309ae47dc6c9400f8052003c1cf8013056a32242d84013801e0e7c671800f02120e7c00982310d25004e014800f021200dc0108571002615d42bb839f0d26196403d832700f101ee1cf86b080f31bfc46b401382120c6c01b8021001e0e7c1cc80290d261a446da8d15040a1cbc05f80a9002630f42bc84e500f2084433c836f20e619fc3d083bf00f6052c3868e8b13b5052e79f814b1e623c344208f3b1d2a2e9c777414b973a09d472d89e280f7094c79f8b0d07622c1203cc00f073e36d43978029002615e408480370d26081434886510636086c4ba86e70d0641cc2fb85348027003c1cf8693015200a4102810900421a4468a80bf1b6a1cac3308651006e0e640198163063607f41c285a90bc2400c38086770cea1c7410d8897103a0ddc33f86230b520fb43178dc9081648fc1db83a90dc2004c24e849b0826258403c8ec71e06133477f40799732143c03c8ec9099a3c7203ccb7704ce0b347448ec5008e05ea009c16f221a1b7c03c807b092647d4897801308da11ac81681e30f661ebc3ab882f022a0b848244109801e00a40a58108847324141358bcc8297190c1cf869308b6197422584dd0ae10426007839f19c6003c1cf86910dfe00a43218693047236d43978c1f06761cac328813f14c21bdc33b87010af2178445e810909ba10c41028d15017e0e640b18385015216a433083ed0cfe41cc713862f0a3617cc205853902962fdc07683a90496) (q (ReplayFast.packedGroup 6 0x23540f88e710b520e5c19a89f31a9a27ba19ac3350e7a17dc541435399e20e1438987250bb2175446a835311660e5439e8b5f0c862dea1cacb5d0c862de21a9c71516ad0d162648a3084270c5c1a291eb0d4e08b4581413b870a1c4c67887250baa17642d488d5027647ac0958b03043a0d4c109884310320e52109c5690426216c21e8c90872b358c327843d149d0d4e0078c6a827733c461a813b070a1c4c39285d50bb216a446a86f90c8e0d4c1fa87e101020f142fe92dd08c6136401580b508ba0e543ae43c58a8a19942b1883d10aa0cd41e28bd8866b089419a43c597ae2fa45e883c515a10fd66788c3507ea0d4a2a2c5450a8629d21fac3850e261c942ec85a90e7a295439e838511aa1a041128a0286a733c41c287130e4a1754738413b870a1c4c39285d511aa04ec1c283170c8e1b6209dc385027618e4111c7e10e7a139a09dc647047a0e1438987250baa176446a814506a61b243f083050d62088c1758fe1027627c44f98d4d149104ee1c6813a86a70e1438987250bb217542d488d501020fd41a9866514de336c2b188431032390432743f58e0a1cf45458d5d0dba216c340884718760fd45ea46d98db22e4a31cc0810c711c5639e8b588e070c5c389800f121a1a24353433594fe28b419a89ae81031ca404047018e922dfa273c9cf1d02280a1a9c35309ce2c3a1a9c223044e2c621a2c3170db20d4c1a281590dc3222475d46d9862e2c0c8f5813902660f6475d46c993aa0e344e846c5906a270c51b838d13ed1ac64ce838d13310d4e1a986a784be2e5475d4283850614d2340c43d1a9a193c3818cdc8cfb0e14203837304d109e686b82791de10aa600087d905523ff2335cfe104f23a72305c27304ee3a8224cc4990ced09a6134866b12563b7a134c27304d209dc77a43978c1626d411289d0864737ec36c431f98d21cf463242fd86463e7215ac6c305fa15b415a831f072e4a6c3e7431fa12e42542498ed081030c7c1ed80811ba1032e0658a8e8cef3a1470a42fd9e8643ac8339099228e03dc17e45fd87be17f232bc7130df2192637886f50e9d19164378c488afb2614230857c8c87150c2d688fe8a171e2c457850a8c734b745ff83df170a118a305c2271c7517de6a68c3b066a2b8a2f0d13d0e7a19922efc317005a03844738c2486fb1c5c18b86ff1a42359c08e8dd506fa19cc33c866f22361ca49d1800a8b77027c050809d21f60b1a060c3e7018106b605a860d189616ec0d645cd87d610220c4c1890ea916ee08c8e928b6b36bc74988048b6308944fe457f806e367a2bdc8991f0d15de51e8b92851f1f5414740759a1a01d22b8c57b17a642442bc4559870e34122a5c54d13710e86395872d074105ae5e0816a8a7f224450044d988c60af473c417f9122181c26c817e89cf08945c444e39dca124c86d44dd88fe173427343d78e8619920adc15b07ad136e40589a489af094c2dd856c899b1b7c1b48eea898f224453244c58de21bac3f1449b989a37445a7849a8037197c12f801a893b3a1c454449b9afa0de224cc1cb06f10ff61fe896488db3c84044446b87b60a7a231c1ef0c0e33cc59c44478d0e16f209ac60b00de04d47f44441825a390c81c44038d360b221fecdfb0a950f4e25c8e52876b1bcc31e863f19590ec673c8d10874f3fcc752826b1fc90e4e0e286c885eb27141c98a3885df0bd417743998dfe251a1bbc7a11afa16821b4c6df1dfa099c78b42f585ea320c17a836886df0834322436d8a5a003a1b4c2eb17450cfe19f8ae50a8e2b9a1a4c687001d0cfe2a2854315d10cee67484c4802f0bac00b432d827e2d22193c43914b50c7618e874b0e9a340a18ecc750e9231da18dcf751f020002186c44b09b90b363ec8fde857711046c3864882ff05fc07542b5a0be3b042499064846704fc11942ad827e31ea141cdc10a15082676c8209215d094e1298ccd1995094e66a8ccf19a508fe54b8749156108ce5308cfa8437410c24a8eb4841f1c9c5fe4209892642c20edc1db1461081629388f681af1a8466f40cb8e7e2a9a013c73f1831004e39e8a18801f003c1e98053122e023c1cc8c1501ba040c08283eb0815003e37f821b004e08148158153001e07bc448860725ba2ffc1ef80130e5628ac2988c4e80274b7481586ff1cf20aec0f8400f840a40ac0078027043640dc06580d7205e082439381330e320c5c0a98013046a1a14481888906f6081c1ef89e7080614fc27140138e5a1a3c119822d0572004c1078abb05063c2a009c48100260ff42118f9080271cb4375872900262902119c72712062fec1ec8c41040d082641c81a313c1032e37f82090196036407182588197081418b800f004e086c37f902b041208d40658d830d1d08260138205205e04cc007902b0412324c6134209840a054c8158d55040a054c18b800f0e32009c10d86ff205e04cc81586a707b21bc41bf859923d21a4a102c0270436003c67881ef25ba0814377834124220ad41034205804e003c678821b11aa181c0f880850d2507c633f92dc81af178c12940cb996a08b41198caa817b032c05e8bde81972a4405ec0bd186901d65238a4508822932013c21b001e01d446a80270dde0d04186821b004e1bbc1a083430b6a19fc41c402780ea086c0078027205640bc0a980cb0e320c5c37f8a3d046a035c6908d670aaa) (ReplayFast.packedGroup 6 0xa7c3a885c902a6359c26e815c82a7003c24783ed069604cc2fe89b123f210443598477104a209c8e193cd246a055c3ef87070d5e0dcc35e87368273003c23f831716060d0c02e815907b24d2c15f40a98166036c00b8385015218ec1d18b028153036c00b83170dfe02cc6c1838504e206ac02e80a90276005c09c80b301b60c5c0d581f114d209c402e8189070a235437f8159060a0f6445a8dd50b321a2448b8a4d02a623ec2db8a8c82a72cec3a58b6c827304e400b80b301b60c5c1c2815320561bfc6c180a9845a02a401c866f05f904e600b80b301b60c5c81781f1001e11fc1c2868902a640ac37f871902760e6482a8b930de237546dc81390b321b1c4ee8903234a05ac47d85b9153d02ce1c2801701b6062c8f5821301661ca491f8b0303621e1c18286c30ea21d543c1822307de0fe4357873324620912111c729174a2e7c35488f283632c0c18b871904261ca491f91eb0b060d2c00788890676123c17e837b0e6e1d4454288f7082211f43af851708e64b1c43340b3870a005c0c580db04e247ac02e823101660e8a0c5c18b01b604ec1c289110311062e06d8017070a003c486868c826f2bf445d40db9cda036c00b800f0d0e04ec85e80170276036c00786891185036e72a8017026e0e1458180db0cb60e14581831723d604cc37087130dc61bfc1d840db870a2c0c18b91eb02661b8438980da826f3954111818b070a005c09b82710356196c10982310dfe344410781b1178e0a7429386c3179621ac18f87ff18b233f2138c017070a2c0a111c18b1909084e11a8b02831704dc00b8385031506ae00b8317070a0d0a0c5c713062e47ac3538231160505ae5b8873b16dd04de00b816b02760e1409b818985ea2a7a09bc3170e26084c8f581370dc22c0a0b5c01702ba003c439868c82bb0e1400b902b02ba08b409d817f12150576007831702760e145c982711215052e1a3834518f902fe37284c4802f005c05f813b0fb61a2c4f640bf99e2005c4398f331c9d005e00b821100e704ec00dc685017d005e678838502961a4400b868f19e20e1438981890036252436186eb0dde057415a82770fc201cc27384710d5239d20aec6fb0d36181c49a86d325ba07bc2fe895103560e5415c837f0cbe386c12f401b84460e1467881890e261c9434780170d361bec040815d068e097c1e2801b0316014c0b5824e83170d1c34d865f04560b0c3798bdb003e3aea00dc1890c0a27fc00d808d02d5057634d86fb041e02041c28189028a1c4c39282a102760d2c32e8f390642386c8f0825f03160f140b587310c56103c1808beb02ba42da190c1890c0a27fc190816b20ea0f12161c3470d3611ac16143958d3a02d43068a2a84e3175c8f4415d9b4a23ac0ae4251863611bc2488daa84571a6c7d3415d84e236945e6890503fe08ac3db875b24ee1db4513825082b734bc0ae40b38df61bc4375863d02b5006e11b80b307b6006a1c6c3d70ff50c8627b850713fe05ac044401b868e1a6c00d40b38d36008411b80b282b71c64190815b00710d1e34d863f045e197a1a2c6f11a8a29820aec15d15290cd639385ff13fd0bf638c82fc826b115409a40179e66005a15ac9c113e60e3451a4017802e088a13bc9c714760e344fd40179c9e19fc00b8385081d005e13b801684f305142f0835284ef18bc8f44253827602fa124c73d16e106263898b5481b704ec461401781b6057400b40db8e8a005e00b8a950e92036a0aec9f70722270a06dc017155d02f60308038802f005c3624073868a26f200bc0170d0a057200bc0db070a08f4345818901b608f4345865d0cb62fb490591e9156a020437c8385069622240398ceb04ee34b47c4801715c233d4361824909ca02f2124cda7163e23dc3ae8751258a1cdc35980930ebe1b6c129856d10ce10fc21b82030226092200bc0810df234b43458ddf0dde369c00b427781b608f43458d5680e7222411e868b0cb62fb490591e90df2172c87a83c509122f9c97a80730e6109ce7878cba81b70e140ae868b01b60626145840e81b70574345828b01b6057437c91e911460e1420381891b4e0dd20c4c1890e69005e702801682d7051436d88f7227a1994351816a81b70574345828b01b501ce1ca807281b70e148f4840f1146036c0a28f8306a20d4a06dd1e9070a103c45180db078e0f7c552824502ba1a2c04083ed0e360d2c1a385cb066a122c1fe926507ea184415a827904ee09cc78e43f5a3d20e1420788a30cfa30d20d5c763132606aa1e2c49908110cb6579832d17c10d4e305866a802f0d4c5ee8db3002e158468940179a1e1d245db8c571a16088400b43958d861cfc39e8ca119de342444f8cd119c10d4e3808b6a86a3381489e4335a3d2194c38986f908b615ac2258b8a865b04b4664415d8276347209cd1eb06a204e45818717062e1bfc45f83d91baa0dec0ae832d158a057430385991cba2b6a196c4c7001d07c609b832c83630f6c24d8717177904ee72a813b1c9d05fe381902e82771c4c1c28cf10e4a176409d800f1cd904ee1118cf1070a1c4c39285d90c8e0d4c09d85fb0e4e17542d488d50df202040f8873113fe0cd40f792dd06020af40bf81b10a8204ac73880750aca210c40c864f11f216c219ace71066a27cc4f7864313f90cd6112833483e30e1467887130e4a176404083530baa))))) (q (q (q (ReplayFast.packedGroup 6 0x1d443aa873308d20f8457c934b0fba03e473a817719b21cda06ac727039a035404440cd8cba1cb439386e30dda028c274869b058a2e3c9a584c108522bf43c387830d721e643ae90870ea201b428b804905ae21ec39981cb03d21de42d3861081471bec05180cd16a2186c34b8f0f053e04da066c0b50c1a1a6c37d8cf1019a038c01a80230892149473f91970c5e10bc394897d1375038e67880b50d361bec294919726ee3c2a066c0a3046a2c4a051c0a301c6197473f851b019a07ac0f280ea819b038c32e87871cfe146c1178237035a028c30686fb016a1a6c6258b51023217bc0fc8525085233ac4be8af5097247dc3b18f2501ba4d2c141825902e62ffc377806b0ef203341c140e3835a028c30680b5024a04d40718180835b028c13c418198962d4408c80b50c1a1a6c0d685b5068e060411540e38d361bec39884050dda1b8c37586ef1a4e3c3c1a0827100663a4c0d740a38146036407188911cfe113c29e4279816a1a6c11a8989076a197c227800f15f909de416856681cf13bc8c480e70a6a253422e90630fae30da139c0f5127d0336303836706d607bc1ce93651466043433f910d0d260a8404286d30e6602249ef824b07ee2d6c71381b9212613a43ae86b900920332138c6fb0cbe1cac37b426d95be32041368273048109b62bd823c84d316742cf85550919099e58d8a4684bf197422e40c181822462129c0f10c4d080e20a84eb052634ec055416d85520b32043c5e70df901ae01b825d0046023403582530e4e1bac3718035006e1cdc101878304be081c04391d5159e1e64341875d0cc61244086851b0a7a1dbc34885cf02c605b450a425f8046023403587590e6e080c3c18729006e1d54136825f0eca0a7c992875084bf1e0c39b87270dd61b8c26091d50f321a0c3318b7284071c9c394825e80d71c9c394825f04ce094c011808d0e4e1bac3718035006e01ac103808704d101ae011808d04ce1cdc3c182db00d6094c39480370eaa09c4044876507ca0a7c2008513001e1d443e287332606080c34a920b04960a8422b42718e4e1bac3718023006a00dc2608269a3aa2b3c3cc86830eba1244445876e84cf00dc12e42538046023401b825d0e4e1ca4129825fa4564cb44ee82910111094e39b82450eb21c9c37586e30e5200d401b87830ada19843418469090210a43cc8089040e0f9414f8f250802263c3aa8751268e0ba2122c245001e27bc6f9801714110916680801706b22cda118c3e521f9088e175824d224a37aa109c6d516e907e611b822f007107de475807e83e328740dfc73f142106c679b85871d7906ae88c85872085062e036809b0a1e4b320c4c2671e2505fe13485b282d7074c4c9415d9e4e3cac2f38eca82b72c8424240e59062418c4a680e482b303a406e84b9078103ce079886882af363c93c858d0a2a281c0c6413b827645120a9c4f11cd104ee465904f0b0a412a060c0c10276054c13383690b123ad20a9ceeb0b123aca09dc6df04ea09bc6ca40c18182162481989591d6d04e639e8a7e82671cf45af40e189fe1cc206dc4ff165902c6058899a80e3007c03840c186d2434205fcfa51d1e124c7d140b389c64362054c6010be50266373864880e7440428a9106805b199489e86a90671005e00b80e1005a1ca4051808907ce01cc00783851606036404e801d04a646941cd8be280e7005c12980b3002e00b4051808901b2027400e868b00e6022c5f14073802e00bc342825e805b005c0188099005a027400e802f01b2038412980a911920c0c05f807311ce0c5c1c287170bbe31b431d86fb18e230ac06085991182036c3038abb1606196c8cb402d802e094c0548099017e0c5c1c287170bbe31b40168d2081b707e42238a7680e701cc05fc317002e038c07080d9005a0e1449c88e707010266054801704a60e3c34280a9002e0e3c12980e301b20e1405f88d5013102fe0548017071e036407180e11272094c37d8385127619dc32b80bf1bda0f9a054c01704a602a43428349016502a61298017005a0e14054800f01b6224469085d30c062d1c6ad40db8152005c1c2802f02fe25e44bd40a9802e02a4059c8ad11d20e4445b40a98152005c12983850d16235464940a9802e036400e91a501c6038449c8253014600bc04f838512760de430e80a9226a02cc45680db115a00b400e889102821bec34d8f7f0e622b8430283c9072223a206dc307047609a2059c017005a007405488910282038c07080d912720e1449d861d04a61bec3458613115a096406c801d234a00bc183823b04f102a60ad801701c6036412980998d1614f200bc01701b602a439686ed0e320e1418b834301661ca409c8b03046204ec0a98687001e0df455c8481182202641f3837a81330e1400b831701b602a458186ed0dd60d0c05987290f0e1cb409c82310276054c343800f04260c143aa837d02662ae42408c1123f21acc32e8a4126161d7c036923f0ea20b2c04c834b0ce60f9c3c186af0a2e0fbc0df841d0fbd054e18685c7055904ee00b80b301520e1458181390d0e1a143c3813b0b7a3b6a09dc017016602a41c28b0302721a1c007868504261e1c81b81f70e660c1482687550e760bba09cc38501b604ec09c818911aa0c7209cc385002e0c5c06d80a916061bb41a187870e5202cc3308583001e11fc3af8139045a) (q (ReplayFast.packedGroup 6 0x4648f0903d20fa06f407385830c422cfc8e187b303ca44142d18711191e07ac77b92a1214614047c9819301e21d040ee41eb8ee212543d285011f25079607380db00e2178c7088e130e2207363298e8681cf036c08b903d02fa440402f80e70bba4412073c00b0b12325424a80e682fb017c06d8e111c261424210845f09d2079483e81cd191a00cc087811b022e40f40be863b1aa63a1c38785ab0bb505f60de842108ce122424389212206160c28691070c42179c3cb9281241a05f426983a9053e23f20e6c0db00be108422f85090c1a3dc40e680db00be142432984211c22384c743867507d2122488485950e22441426b8526839b036c02f8509084207320f2c0db00be142404f8119084232340e6cab9028d06062c3910682ff225477b40db81b614d406d8181097215740bf41af89523bda0bfd105091e440c25e84a71dee44040bf9106835b12e488241858c22441a0c0c0db0016146c29d417f882e16141858177214606147c940f3a262170a073c08b1ded036e00580f301b6440428e844d0a9611d42a4894a81b703cc882855d01b6428c07390ff0922104c0854177892a04da073c4ef2206036c85180f3220a15740058177092a039a0bbc41702170c2c88340db81e6384c06d810a82e712542c48137a25a1e92085d10521fe11d461e8549034e3f9c883907d207a161c438879c81e713a42ae8e130f0a15d477b90ff008603cc0859101122a262c4048775024b1e9403f8f9301ee2cbc879410b894a14746b940f3a1fe1e1477b800b214603d408580f3022b00a448a410b81ea03cc021807f0ed61db46c787b91316110c8808411002a147424285830b2e214c81e40f38086123c252807f22021db43dc898a81db33a485140e797063bda071d105097e0356005808e819b045481e40ad895616542c885ec807312ac21486be804b065c5768fd6801703b47088e13021a0404085810721e63e4c8518ef7012a00f4033800b221200e412d807f101e43042478093019a23ec0569101122a009432e820b25e21a4c87780e70596440c2879394815b002c88480df050900e60059109020e3bdc08590a302023e4c08690f301da037c3b5876d264e4bc401c8093019a441406a8ff1050a123c77b8067007a025448a80730aea017c68f80f321fa43bc05690c117360d6c274818f0326478469c907c815b097c32e84e9117e0a8405640cd892e125487f83e9220100e608590a301260334882876b24f200e40719101024a12c487f81358f3a441a092c10d21e604047c981071dee1db497881250ee21ed408590a309d214d431183fb107504964df8b9b05420a9486091dd21dd038e00586bb221100e688180e32202129c88180e300724402071c0cd220a1dac93c901901b316148834039a2061db4978800b221204047c9810d21e626f41f490ff00722942066c0cd2206036488340cd81da04047c9810b2146002c884809301aa3fc406684a50c31036608590a3012603b408690f302023e4c0838ef701aa3fc43b887b50ed6019c06e8127059e0b2c87e90ef01b207740c7819320fa046469a40d9821a43cc08583fb214503563b887b5032e25b2066d1010016442406e80730ed649e40668583220e055c4c9903c819b11cc5699019082243fc88184ef1135002e005910680730bac5dd400b821a43cc16881071dee019c0808f93007a025408590a301da14640dd9395105e4bc43d78d2300163fc40cb8bc305ce0772005c10b214606ec0808f93012a041c77b851901da043487982d101aa441400590ff00ce256c99384b901c6245406680d91c22384c02e8125207a04dc2c185910b2a10d4106810f007210a409a8b26826f3844709894b1fa61e2c21591bf026b440c19e8bb10542482a092c0df01ba165c56340e38f4a3bda06ac00b21fe043487982d1020e3bdc03381011f2600f404a810b214603b424b88810ed6441c28c81bb105d02f61db90ee8017043487982d1020e3bdc03381011f2600f404a810b214603b400591010a2e02f4882849511021dac049882e817b002c8808517021a43cc16881071dee019c0808f93012a042c85180ed095e02f49ca92f1019a0096030803d0cba00945fd82a1015a2f0c2748ff10aea097a066c0951dee00f40bf8d22817b042c85180938376441a012c461083613a44ae8ff08017043487982d1020e3bdc0808f93007a025408590a301da037c06c8e111c26127c21090812392160c00585970b22441c81e85190376348c21a817f021e083405e400ba102127c06f84212392041c77b810b214644142c1810d21e60b4403381011f26025407680dd220e189428c81bb127e387c0c781930bca0ddc83e40058e520014005822f053d002e3948005192e1bbc37586e30dda1a6c138844f11be140416484ef040d0016375845901461a6c00282c70a0231ba002c72d0d3619747d0800500160b145c7851b021a03aa005c65d014613a41509399247a1e1c044875d210e1d443b287792696002c20a8293004a1cdc41b8695051d001634d872d0cba3e840518bc101261c9c27480dd01d206cc0668035100a3c2c620939915f207343c3934b0eba1d443aa87330e0e1de43b2878307e225bc00280f900d24f7c91b40cd8d361cb432e8fa1045e028c15081f9019a4e6406a81b301d2037437586ed247a1e1c21880890eca) (ReplayFast.packedGroup 6 0x440401e90ff001a188c00590a300a23bdc021805703d61dc43da883b07da1d1a028c05110c101760a2814300ba1e5202bc0431101013601e90ff007244140068623092201342ae8057207a42144268157220d015e006804d007a00e4403855d21fe104c88284911fce042c851404d808200340058e1300ae01347c98dff00e640f408b8097947a0522039c057001a00e4882803d21fe12442c480730a5a3252039c039029a11a42cf4057801601040c18f93009b11a402b903d00e6013202bc039220a00f487f84910082231c77b87a50ed649e409a404d8072441401e90ff09220034311858915a620943fa80499caa171201ec039220a010401e91010ec23e4c0249103240a3bdc06c8176809300f48808039220a481477b8495240a3bdc21184ef00821d847c9803d22021e943b887f5009215742588fac809300e4882800d0c4603642df403d807a00e4020800d2102127c46a8c8d0ade012477686928093127c28e800b0a7100f621084a1023a046c7088e130a3a21da01cc041001a38447098049009a025c01c90ff00be15d42108c8d0a123eb408d86050d32142c58f863b1aa500e602b800b001a225477b804d1f2600f4077809500ce01243118e111c2618bc28e90a3220e06ec01c91030a22105427580ad20fa027c066883b024a20cc0a793270f0202ec3c6412587da440c02084cf0bca07640e890fd07e6498487940cd81de00f4056907d013e13ac0dd80670016384470987b30f621ebc99392f11a8202ee40787e505c203ac0ac90f2815b064c1014007801e14747088e13015a25d47e9842d085619d47bd86f70632001a056ce111c2602ec0564039801a012428e809700823844709878b0b2e1ff40a2800f007202ee18c8317000f001c11840978956012202bc00b001a01247088e130a3a129403e824e809b002c00680411c22384c6ff81830d3a093a024c4b9009243fc02087611f2615d402f800d220e18bc851862902f62df40a184ef20fa439488181930bce2692024c00d0c5e428c88381bb0016225477b80f500e612e4880806d0c46124c021807f0ed61dc4993927902ae1ed4569903d1076160c0b588c521fa4b341e68a548083012487f80411f26068c85181a120fa06d4006818f0c46002c7088e13009a3bdc02180f503be1ecc993807f091e125c48a91050a3a14e4282824e809b01047c98057001621840208f9300ae003400591011656012487f84130f0a441403680411f26068c85181a120fa06d404b8057031e003400580bb024a0ae469e90c121de441c02682010f3a20843a988450199049631190f301f2077c3d992c9026901260208f930346428c0d0907d036a015c0c7800d001614040a88049022b481477b4049a202188c7088e1301ea077c3d987b5264e012486090d304b61254879910501db244c1274049913a386415990f321de01cc3e1404181da428c0248ef7008243fc0068e111c2604548828575095e093c27f865908b904560c7800b024a054488084950f4a04543b84151893e33e2092c03d01de13a4055877d022b441c3da894081db012477b804121fe063c006819d20fa03b481e8fe70b0630fc3179189220e441488181770bce4404468851d03cd03b60de862f220e44144498797250242d42f285e72312440a024c041240a43fa020c04101de03c40768ef6808300340209105024a40f43c280490866063c311800b1dee18bc851811506e104960209105009210cc006818f0c46002c88388451dee18bc85181bb03be04563d987b1264e4bc43d280ab122a13a4073c51d270101060c7800b008240f408a80e720fa16a4024800d0c46125c06d89810f4a13a488187710a361ed433d90a30d4a3f9c38c8c79187e16942ce4115808240f40c7800b033a428c42281151ded039e4228ef68127024c0ef4041830201240c780e7104a1df409a80ab220213a427591030b4a1794092907d037a0102092c51d031e002c0ce910721460bb40d7853881cf063c006862323861ed4310837120fa067485140db8f4a03bc577400d801a146c005853b001a00a67088e1302a5003601481ad001600344228ef7220600a424784a72202036c7c980d9026d036e07390ff001600344228ef701b6063c0d190a3022b0bb488340db80ae036c0fd800da206039c87f8029091e002c81e84b9094e12f488291011dee16240218115026e40647c988251052060c8e1877509d21884440885120fa428c2f281c90019045607390ff008600a4247818f13023e4c0d181a1214641f44a2888081cf12c40144015a4f2363c239801502a100a608a80db03ca076c85185dd0b06039c87f800b1f663bdc021802922020494105c76b24f201cc56941259c26049208ac00b1f6604520edc00b1f660454105822f001e076c4cf422f8416036c0a2420b83ca002c3c28ef701ea08bc83e820b046e1dac40a85350a7a1e8c883851d220644042748f9a846f039c87f81e50f0a3bdc021811500fd082e07390ff03ca1e1477b8043031e082a117c0e721fe07943c28ef70086063c0d0820b9f26081c055877b264e04543d24207801613a42758e2b1612440a08ac0e7001604520f2d10501b616f46ac81e483d71894368888083cb441406d847882fb13a44af40e78a6a039c06d8e1309fe017c6db8e92823307ec81e40e782fa440406d811d022e))) (q (ReplayFast.packedGroup 6 0x188c06381e280af441c0dd800d1fe2015c06d903d012e3f5c59f91c30f661dc404880c503ba0fb49028ef7015a213a048d10701b640f404b800d1fe20444049848f004a440c28881bb0136319c21a80f521e6024477b40978b06163404b40db80ae009488191070a2206ec04d92051dee019c06d907d013e073c085910501e617943b180bd1c7e09ca05ec09f001603ac28f910905ba0b5c05e90fc821703d4883800b024a03aa079c0f32202481406d907d03ae042c01291030126481477b80f500ce123c02b91070a2206ec04d8273272a188c90687c109d214d2085c11f039e027c006800b01d6147c88482d105ba0b5c87990fd21de0edc69c8003035103ce2cb908081b73bdc07a800d1fe2019c02b80252206441c28881bb0136179c45287910f4e08a435b87af03ba031e1f680ad85c62bf48794097a1024402049c057012e41f404f8093039e04540129103220e14440dd800d1fe2002c033803f01ea01fc3b5877124f2205409387b503be03ac28f851d2212440420b901920f6183c35a84d48127441c0068ff1207a481477b803f01ea01fc3b58d8f02ae024a04bd107004a440c0068ff10bce1f4408a40939fae44042c1908080af00347f8818f032e1d847c94051801a3fc4882855f004a440c81e811105e23e4c026c4eb0985010e033849701ea246c02b403d81e203d47c9802985e23bda012c029004a441a014c0ad1f26025c851800d1fe2065c02190ff009600a402884e9007a3bdc48a80da804b025c85181bb015a3e4c0068ff10a3603c4014800b094a024c2c18597022e40f43cb802525e2188c0268536815b02b427d84f91c22384c39840ad812e428c0288028812f00a40568f930a3613d404b40ad80522cd405680a5001a3fc40058ef701de031c0ca907d01e6148447040f39dee160c02190ff001a440448a820b03ed031e77b80ef001a3fc402190ff009600a431780c7122a036c25c8206818f02b40068ff1008643fc02580290dae13a488380ab178a045a056c04300522cd4056848f0f162452056c00d0052010c7f88ad920fa065459a8ef721fe012c06d84e90159024e01484c10f16052409a408b831a16343cf882915a5012608f8be68087042c014c00d00523e4c021804f0092022c87f84f709460462045c093031e01242148521011641f488381c1001a3fc408980291f26441449b878f045205e42f284f509bd024e0148f930086013c0058092809300a47c98043009e002c024809389ea02e2024d107220a4404021800d1fe2022c83e8113031e01040244043a20e022c83e80291f2644140058ef70a3613d40a89101092a024c0c791270085024e2c2800d1fe21d8472a90ff0abe03cc3ce408b80523e4c005851b09ea022c0c780928117002c0148f9309ea146c04980291f26441c27a851b220a067c85184e10c4a00347f88411084610a487f91010abe12442c280c6805300a48518153220d00a6260808b0052441a045c08b01ab12a406a408b801a022c024c04921fd022e8809105097a015481e800d1fe205648834055a20a00347f8800b0396022c00f805502c243fc6068e0882b340748e2879c82a71304014800d1fe20114882800b01e206ec0cb86251586077c27480490f6643fc964879d220212a40a940299dee03bc01441538a4214e20a8c4a721250526290800b094a1e2c08b879725e2052485180f501e2013477b8f930a6e013c0ea4149894a14843178d72826b12942548029a20600347f88ef7007e002c28d8135005214dc247807f0ed649e4258800b220a43fc3ce82f92201050e2af8a46826b3bdc00581b90c4644140068ff1007e43fc24b855f00fe1dac3b892790fea1e742df91010b06095a092c00d1fe200fc28d851d2206440424a8585023b44b403f411988460c242d24117801a3fc42c18597162e40f202ec62f00ba428a085c4b50a3613bc0288425214503368e180bb831a441a056c00d1fe241f40ca8ef701de43fc16091050a36025e25c842480e706dc0068ff1032e3f5c59f87b304a6441a01ec00d1fe213d40268f930ef61df459f87b500e641f401e898d0f7640f42c18fd680e703c40068ff1032e06d44e9867a807b44040068ff10016441c0dd803d1e3240f40e78b0880a3146c00580511dee12ec29c40518a3600347f8800b01ea01443b887b500e6063c0cb8f93012702e401184e080e7146c005805d097214da02ec6230125014607a800d1fe200fc28d800b00fe123c29c404d801a3fc427484f512ba3e4a024c42300aa12cc2134043801a3fc408985150b0a1bf42f2918921fe01063ce8e25126d00f62c1858d1e6a40f201cc4ad158d00360269101007a00e400680490082180c40385790a9a252a020c043207a045c01e90ff0072441402088c71dee125c0284049809a440428e8043207a00f487f8039220a010400686230ee21fd402e8073090a160c40388c71dee125c02440738082003401c803d009a44042158c430046010c08c405d809a129c8804043809a44047088e13008600d408d811d0a3a1062021c03d21fe00e4882800b0086123c24b8fb31ded010e883804320fa00e4882800d0c46002c2c388930f3e470c40687710b7e15740bf8051808200340058e130f4a3e4c6ff80970305010e01e80390082010c0d38b63187a0172021d107038a00e48828587009a) (q (ReplayFast.packedGroup 6 0x25a43cb879f03fa483441484d108f623f435a8c6701ee03bc8798f93055e0a62015d03d220200662c69106802b00347f8903d0222009488191010a1e13a400c90ff09d63e4c00a89150116441a014c8251052470c3ba80c31e3100560068ff102220094881850f000e428c02780fb0d8246d40c7907d220a06f42488589126e00543c74019a07a13a488080191f26441c0e28007214600a477b84b7220a1624259800d1fe20094881850f00da002c78c8b3f171a43cc29c895b0a3e4422014c025220600a40b991048053001c01590a2803340f42748025220644042878007214600347f88e111c261d840cf907d037a006487992051dee00fc07b8029220a00ae2578b22805312542c4807f002a1daa00cc76100b6244c0d24007a20e06ec0129103001a3fc402b90ff0096001c0158019091e12ec2528ef7220203d403f932703150066015800700ae43fc88381bb004a440c0068ff1005200640188f9301e213ac4ae805d0ef61ddc978860f167e049c0218fd700ce440481e8ef70a3a045c0e78038806300ac02b803d220200c44678914807b00ac00380252206441c28881bb0136002c7088e13009a165c08b903d238601a402086b68063001c0068ff100ae43fc025910703760094881803d03164b249938030803300640158007004a440c02b90ff082a00347f8804b220e14440dd80731f2601f4880803d0316010c9649327241a133c21c803180fe40640188ef680fb00948818511001a3fc40058e111c2601342c18597022e40f43cb8393241a188c0be84ce80e71054275895d1a76133a026c9750046147402688dd00a31474026895f1cf202e2026c50500fa30c2021c007004a440c88385110376026c036803d272900a600c80252206015c87f8415220e00347f8907d0bce1e443d5814f052613ac21c8f930fa200a200cc00d1fe2015c87f804b220e0094881804320fa044c0c885e7003204c2021c02b00ae43fc88381bb004a440c0068ff11c22384c021862300ba3e4c02680f501f23bdc879804f01d901360068ff1004a440c88381bb00ae43fc021862300ba3e4c015804d207a233c028405d89d6162a028c02b0c52188c003800d1fe2015c87f804b004a440c88385110376026c77b806704e64b340c793271afa01fc5b385f1122a155c4ba404d8056010c3148623000e00347f8805721fe012c0129103220e14440dd809b001638440888ba9009a319c0c78f930b0616348808975006a008c215834d017217a405b40438056001c012910300ae43fc20a800d1fe2012c88385110376026c00585350a7a13a428e910100da00f4966939510364bc4221895d122a233c7c9404181ea00a2015c007004a440c02b90ff220e14440dd809b001a3fc4882855f00863bdc020907d0056179402e8051039e047c6be890f00e6124488087a9220a015c87f8025220600347f89107008241f402e809b0a2206ec00380431dee014401585e51afa075c20f8bac80e7441c882862503ae322c878863080bb0094881809b00ae43fc88385110376001c0218ef7001a3fc42af8415091e12a4185910080570094881809b00ae43fc88385110376001c88280431dee00347f8855f0c4a01744268073091e00ac2df4073a20a0174426800d1fe20094881910700ae43fc020907d013614440dd800700863bdc2af8625082a002c028807305e616fc42f8491241a4404267851d248d01ce0e780251c22384c2c1858518c2440428e8975091610ac6398dc718b6032202ec0252206026c02b90ff220e14440dd800700863bdc20a800b24f2205442e879d099e0bcc88084e9005633e2020c1130322179c49b80198f261e42003d107001600642c180071dee00ac0188fc3220100c6883858501c500ae25484bb2202161488240078032441c00384a7220216140d6400780ee00642c180571c22384c00389150a3a122c338867522120d5c16e82d721fa0ecc877400780ae01dc02080190b0603140068ff121fe012c883800b00fe1dc43da802b220214744ba842b006201748dd818f000e099a018c5370f7a1772015c0c5004a440c2888ba10cc22e5c88486ad14a10066062800d1fe2015c87f804b004a440c039903d00323bdc01580410062440448a811c8063002c28e859712ea122c0188af921fa19c416e910880833bdc87f9107001a3fc488286250abe125c52588db148d00ae0068ff100ae43fc02580252206441c288848f00fe1dac3b892790fea2b4c88084a5220a189464f4019804a440c02b90ff082a441c0068ff10032123c25484bb220222e4882401980e640f4012800d1fe20064087811320fa073c05e8763172232c40b0401980e640f404890f30f12430406780c500ae43fc88381bb004a440c0068ff1001600ac87782d505ae080487e910900322b2427687b5013e02743118f6d03bd00ae039903d012243cc02b90ff220e00347f880a1010e442416e90fd03a61e6c8808093008200ac8824093801a3fc40c7819717663e4a043c0252206441c288800d1fe2034427681cf0c4641f40c880868123002c16782cb05a243f4877910901422b22039c05721fe00347f891071fae024477b80731f260bc40068ff1022200948818511091e12a404591008123470c3b88b3f0f6603140068ff100ae43fc02591070376002c03b807f109e2454247851d0a7a) (ReplayFast.packedGroup 6 0xe7c89491e9141e033419887eb104629ec541852f14f9033653d91e90032283c1268e6113460e7c8948c95025604b453182fb01aa033c06d876104c63e5c0cb8195214e420c0e480cc81ab122472b8972819f00647308c9513460e7c894812d05f629ec8f48a0f049a1c6c06c80cf08022cf45f28a8301c2035410d40e1a3d2098a067cc9513460bec8f480d9019e1d8406dc2630179036600c8c95134604ac1cf9129025a298c17d91e90e36318406681b304c6086c54180d59e321e7c406873f0b81033e09581751b45033661687a1130a184c29a40cb97de194c2be40c99e72245c2c040c59bfa010204fc225013d02ee1888054815f382c1d74011849a0c443858635044a2dd443688750fe2204c3e5835f06c2199c8a0827b03860b7435582f7002102a63a48a1080b715242d0402b80320e7c8944019817647a400c80c9001e0f2c345802b042e287410e8aa1189221b44098e37155900ae39e801981520064894800f0d162a7200cc0c9079608748f48923069e003c42c80bb0c6a006439286e71526394c4d780af14de180c01587f90c62279452f81d700b502be42c8a93019202ec31a80c5003215742a182bb015e297a064c0a9225103166ac8a7e815302a406291e91431031e27f8534818b02a48f48314818716b46e940a9a3d2248c05480ba817b19045108497092a444205dc923154e248c39e8aa2815f003c34587250dd21b8c7298576803302bc00c87250dd204ac1a189230672394c06540af82561c9437380191246184c0578d0b0e9234a2057c12b0e4a1b9c00c89230c261cf439f8d08815b289466040198e4a1ba409583432252006449191e9015330d401cc24d070e098c0034019815247a40578019007204b44424039815a02a48f48038815f394c05491e9037d02b639286e7025647a430981bf015100668f487250dd204ac1a18019015347a450e40a7825a2832050c3230909027e1108baa813b129c2cf407b92d601ec13a826f1fb9026e50c8389147d026654c89a91306284a04bcdad01ca303204ad205122e3032049c2bd11dd024621c8e66811328bc39e8a2c810f47ec61a82250c0a0bec04386f90bd2191c1958e6d0d3a250c19a86eb0e6a1a3c2bf808b0122022478591d50a4648446de4091a4564c1c90887388117005c1ce8758810f1be434e87110b9e23546c5917b041e191c1958c3505f6089439a8adf198e022448085a08107089419b812904ee1fb203fc74914cd01d64a7848f00e901f648c84cd092a3be40c48ee680e71a0c34f8c9704ba48444ec405f80be37ec0a081cd1be901b61c3822280d311440a54061812a242202ec0610fa5016e053864a80af0bac110884b1c050156112864f1ae20cca028c43b044a36ec2ac404f844a1912026c7230eb1012e61b85d50c99012630285e8808b164c6228da0805f2cf481f840a803b00bc00e8f7f0475010e0d5826b036101061ee840a807f2e0458a8b05044e2c9201ec6dd16e22ee41108be0801b0e5c00640398e7a302a018c0171caa286a015c5d3088a04fc1198037045a32f2014cc210e7a308a012cfeb1ff609ac75640198e7a2f3a00ac4972322433a006c9df13f208844e2400b86a63f8c80082751d45001e00384a70029001e00c8ef7002a001c851800b005243fc0068497004a4412006c015000e428c005800d004b14741aa400d804a00a487f800d1fe244146068142804b00ac0129106805700ac01490ff00323bdc00390a30016125c1aa9104804b00ac00c8ef7000e428c7088e13004a1e944438f92804b325401291030a2200c401490ff082a1dac40a84cf0c2e2952018c01500561214011802921fe0094881800b1c22384c27484eb00a23e4a015c51d002900a600a800b0a3a14e47098e110016005428e8007214613fc14b401981aa005600390a32202005400c8b35097a015200cce111c263bdc00c8915005213f40704029800e428c77b801922021254882862f06e900660068ff1007e00a40c78019004a440c880841700da001c851809b1c22384c09b901905fe3e4c41489d7033e1dd483e8083102e044c07b8753025e43cc10f81a5218201644894029802a001c85180290c5e18b4883802b000e428c0e58025220600347f8816502be25fc6048b67024241f41a185e709b500ae00390a3005218bc00a8e111c2600ac00390a30052002c00a81cb03e60034817862f1b0a18b47f88c09071900a600390a3002a072c00581f48033001c85180150396002c00c81f5005200642c18007214600540e58e111c260594015c099001a249488280072146072c0128ff1001607cc0b28f351ba247a4817907d226a1fec2d78e7302e2288a014c019000e428c00a81cb0016234a00cc583000e428c00a802917ce0124091862f003100a688080d9220900660548184802b440481e8019005200540068ff1207a044401291032202105c287806d000e428c04d802b203200c43cb920d25e21f0426885e5220e179c83e8039031e067c7c98045015e1d4c15081fd050e0a648774039800e428c0e4848f22ce061a018d101207a00347f88111017500ae0068ff1022203344124029a07a44040129103001a3fc477b803f005600c40149018806300ac0068ff11dee00fc00a903d022200948819101082e143c03680072146026c24a910502ce442488381c5031a)))) (q (q (ReplayFast.packedGroup 6 0x5621e8a0d224629b2008c0030d1200641c291e9192a00ac0088015044a283c188832f00a21fac52c88190c9e10cc21e8fc714c50056001868514f100468f48019070a000c342802b025600442198a0f017629e2008c0191cc2000c34288630d12245c1cf8dfb025600ac64a838523d200540088a0f14f20c4402a8493092e25d48714015800600ac342822514f100467778ee9092225d47754003802a1a2c00c8003002a0e7c1c291e9091e004200fc163005e007c5ed4011a252283c53d8a79002229fa001c01500061c4425385ea805b3f341358e9a80533a747e58fb911d64052001c015097a00648f48045005a0e7c730814504c625fc0208037002a1a2c1c2803307fe013c0019399014a0e9c02c8029225101667dd8fed07560222014c05900b600a41e78aa680b74dbc3f687ad0626093402d88cd0511016e6058c1b15ae2fe411283ab1fbd016602c8c5f0e7a3172027c04f0111016612683e317e5013e00c839f225200641cf814523d21a2c01983ff04c625fc1c2804f044a4dbc3f5831311ca20646e5802900b234a46a88af680b31cf46924033881600cc480404f92fe051404c4045813a0052020c0150e2247a42538268806700cc56f826100f500de7308015006e1c44253859d0dea154407283ba806f398400a868b005a00641cf814523d2098c1ff8037094e2b7c480859e806f12f403d402d802a1a2c2478e6100320e7c1c291e9025600b4606833913d619944a78011005500b600a868b1cc200641cf91e9086600dc19c89eb129e00b40224037802a128442b40159cc200641cf91e90df2033402c812b01c200540298037181a0ce413389eb049a1cdc05e851d163e482c4d6866504b21a84365911d1e0a125c88b40378cba1a3a011c1011b9e140c4a14015825600641cf8015004603fc2f08e3d05a63032011c01502561c448f48037004638f460682d301ba057c09080c4804700dc0708019002a008c1cf91e90672099c4f5814d0e22006420f839f070a47a437c824d0e161cdc020840b07862404894835d0aaa04843f987f70dee013c4118633129e19a432984690179010607e848d2356007c03c80b9056e362a01bc019073e1c4402d833923d200548948b690e160c441268023070a00dc20583c306be1fcc027894f0d3646bc3b0865e806f005420f80e10e6e008c07e868f0d3646bc07180848047006400a812b073e47a40118339132e44a45b4806d0cc9008e6068dad111d00563888019073e0e148f4801505be008c01b805b0672265c8948077050201040448ec30fd61f243328ecd00da029c058404180320ffc7cc83b8806f008c00c801507fe1c448f4897f006e0eec37a859d01be0c1a01bc019002a47a40118711073e02dc347801907fe1c448f486f91bfa240c0af80350aaa3c2c37b86510e6204341924023803200541ff871123d21a3c34d82c70082008c7d3801906020ffc8f486f9006600dc0af80e91e160962011c97f052a0eec37a86f30242167403780231945010600c871100b60e7c2f04015802a100c34740158e2200641cf91e9002a0a04020805b00ef265c894822100ee1fac6f58b6880ef187c70b8664808300648f4808d0df247a400c871101c20054020897f006604846fc404182560104019829c808325fc246815f120203747338089053642cc047859b02aa036403e40158e2200641cf838523d201044bf8077016e0224046812b0e2203144cb8267002a44a2062c555006a007c0658c0c816f1bd4090832901da167203bc3bf13d20ef2020c71100320e7c1c2805b132e099c894801501123e6438880190df21ca44a98041077e46bc37b85510f4100561108f3f0626199417580571f1a01dc00a896280b347a4131805880f302dc1ea80b880b303343888e61019e016406280790b3a4e642aa91e9003202342cf4079818a47a400c8711073e035403c859d0de201ec36d80ff0d1e0c1c042869b01c70b4c32f40c5a3d20064388839f01aa01e436d80c501c610142ce855101620554072cd7d0b3d038e8f4801907fe02bc202839f0e22035466286f90d1e197432a80e50b3a07e42a88dfd0f42038a072c55519c90316062859e81c7399c07180b0818b1c448f480190b3a1554046c48d1202102a03ccf3905e2023c06e81030b3a15443d08e6704a202c202cc0cd0e22398400c839f23d201e4046805880f337ec0a284870a9201e202cce61019a119c067871100320e7c1c291e90df21b6c072897f0b3617e401180df018a03bc05c80a501d627fc02c9129016218141ff9399055e0e9c01283bd01124dbc3f687ad033606641d5817105563ffa077d1e90032031406f80230db61be40778033006a048437b868f0caa08ac03d83ff0e1103be8f486f902be03a412c40c58db60e7c37c80ef02be12340748487018a1032077c39f006a2fb4243890300f5037e06e80df051a057a011c01f004603b6758815e80b31b6c03d840b041a016448082410242285a075c6db080a072c24680fd00f607d400f8adf17da02e4302808481cb03343888b1f0aa61682071c31b021211ba06cc16f1335033e0668e61019e464400c8f390e220e7c06a8e9f1ff23fdc24a8e66819f398400c839f019e0bec05e8e6681ab17ac0a240cf819e0236047808d01be41a2067ce67163e37ec7fa8e9f092e3fe2066c019070a) (q (ReplayFast.packedGroup 6 0x1c7c00382b101e214340dd826b05b607fc7148cd71e4d016600f869280770064007860703de33cc34980030b9e28146d789751466399c22e8147007600bc150818f07da1c8c85780bf103e453a00cc36d0031015e2e8800280ab1a74302804680a3453c8a585e72119013e39782c8806700cc136404d8066056a025c0330bd101260198a2a808f00cc3984045806624d201ec5ff1c950066019860703de1a7401e80190d2e02d45a8820f1a323c3c1208fa6808700bc0264041887a399a01ec033009100e68a78f2b0926455a01bca67134e44a2019c6f9042100c63308038803b3da400e82a31f3d00ae0158aea805f009461a402d8df6127200ac0150d6d00960098025225100ae89d85ba804b00941c58e4f1cda00a600780278006176467840058d36001423640258062005c01580251852026c00185d9004d009601480248057005c01680170056091400185d9015100b63a5873d180500ae012848f0053003c01480170e7a026a014c017143900968948013870e005c50e8387002e004a011c5d50005007e3918002803b3da41b282a72199006e8398462803302d4502401591da1cf44714011a2524dbc044400d95d6103a004cc7f081d000e678801b003200541cf801100962f04301800d001230d400191e90df218c4398840503d2007416c40118036006400a8603001a0324001858323d2153c0048c35073e1be40088f850c621cc42008405003a15c437386f10dea2f241dd868f0a72147c039401d8c0603242c1854f0d0a3f4c1318d5f0181006e0f790a9002b394c0068009186a000c00c839f23d20054342845d028a44a4733801b003e0074506401f8b5a40446868326803b295c0288a68803744a44a789eb044a35340288a56802b003400185831fa600641cf800d0012000c1c291e9002a0ce48948e6714ba28545358311087216b46b6401580320e7c0a2800d001230d400191e905f6006c733801d08e210cc70d80151056098412689a11fee3bf47ca825f0dbe065c20290a4803b003417d8009186a000c8f48e6708e2005412680da80370bec0048c35000647a40808761017200841308e6708e202f412680159416350c506400d9156006c00a800d0c06181c3448009186a000c2c1801923d214cc00e83ff143e098c07380c0803b002407391e90032098c1cf8145091e12c42f0840b001230d4001858323d20fb41d38025038e00746308165003e05546fe800100520a8402383630059007649e80430b1a16147da401b802a00342fd86030c0e1cb434480030b0600648f486f90036098456e821513921c8437b401b803247a40018405073e051461a807b0d16006c8944015801a18b400c839f000600240068c3523d2007420585fb0b060b7c10e86030c0e05143968689070a1be4295868b0afe2b7c232826502c6156c390802b06de44a4441830f002a0ccc52987eb123a20643b3863701ae1b3a00ec019043a0e7c00686070e5a1cbc1c283c307fe0074894852b0a66008c55b808926c20c4c3f3930f075a0a048748032801b18c48f48019080202bc0f48a64801300641cf91290006160c8f48cf10c0a013c00489ff11560042004ccf10a5a0154730804519e200dc8f480190006160c302804f186a0e7c1c286f905f601043188731080210140f484cb09fe13cc0608247005e1604095800d066e1fac3e4827d1cce1c34004402f8182416c0a2806315f617d40178015127a05b4112803d0c2e2eba017c145235a00bc09d40558032000c2c18e61008a33c48f48605186a0e7c1c286f90a523f4c4ba80a10e1e01ac593830f1cce003419787ed105a01544a780c314d1015619787eb1032399c8fd88e5125229b2022d1e90006160c6788605008a013e59e8630808b33c434c86050d160bec00185830d0a3f4c37c80410e6100de001858300320e7c8f4823d17da1a1434581631fa6014c01b80418ede1c1c2c4875e806f181434c894280671a2c11e402f932e0bac332402b8bc246b200dc94f13d6006c6c683388037160c2a3880b067d00564a789eb135a089489040118ef21dbc2c3870680133bbc87184ff0926437a001cc350056000c00d91e90032000c38780110d0a1a24730839f070a1be40048015005e00cc13389eb0622015c01b8075087a021c03f40379cc2000c00880330e1e1a1434491e900321be41cf8009005e0e144f58311044a398a019c0030d120bec73080030022005400c83850e1e089400487e90f8e09fc17282f7073e1be48f486890d0a00bc0a284531d3a3aac6f38ea7006608e47548e9900ca3ab2019c019073e1be438786890d0a002400a802f028a08941c287e90f8e09fc33886cd1d5d00be1128385012a00dc09585eb10c61fa433c866d0e6a1f1c76f8e8704fe050401987690a69005600480190e1e1a14344839f0df20054017812b006f36b46b28534805f02545288225070a1fa43e3827d04fe00cc017843b14bd00ce2a48dad0c1217ac4318bd30cda4cbc85c402f812a0e94396802f10c6017c774402f812e3a7200ac019070a29441cf866514de07b404140098d12399c004870f0d1200641cf83850df200542a4802f027a04ac187811b00aa0504219876908ea14d2017c549001208942298385181a10cc2ce864f090621dc43a830f185d005600c838523d2089400a864f10ea1fbc19b8dd916d1) (ReplayFast.packedGroup 5 0x540b48b911f5e0224030858d18020f445414015842200140148023028a00bc0078003166a3a8c3b088eb00023f3c07a900b0376235431183ed1f7a290c45081e11f5e1ec497880ab09d24784022400ba0161e2c4ba9009006a10ac1a6858f002900261088003002e2cd4014802f000a008c0a2800f1b2e2354004804900561474387804c8013084400b8029005e00140118145001e365c00186290012117483983eb010a42aa004c211002e00a4017800f000a008c0a28003166a23548408d9700aa002400c8dfd001630d200cc029005e00140118145001e365c02a88a70a61005e44685cd0422001429a803909fa006404589ff0e26005c2778501018e223491f8b61051600140148023007a1974329801d005a290c025403d800a00a40118071126226dc1218a43003a012a01cc0390033103c1088789020e14f428d8535083e0e8414589ff0d3a006201cc211111a14d4207828b04aa1a7401c85cd0116250a01cc88d0a6a0014278803d0b9a00e400b80428097013c565400980ba1e1c0244005800a07bc702800503de08fa002c04b001200142b9404b804e0842004c211004e33c4108860d009600246c540218c0a0082028c029225100861088029004605144ff82fb004100a60148210806f1d2401b40218046008436d404f8e7a2b32011c0230421010e0218050809700bc51987588027084c009404382ba010c0254023804633c2025d157211e179c8a94049803e4012023c03d0095007e7518043200d003e007800d0421003e024800f003e1782010c00f071a265400187230041007e095821103de2814303800d146600bc00f8759081e011c07f80928093008c1084045a0e60582021c4931ccd00ee2388e668073179493240338bf6392a015c51d1615008601287588027004c46c401b8876399a00cc2f1009e3e9c0828c62802b17c4725400991222ffc58e8530800b14d4002860700121a6c02280a30da6006c17880850422010c001400580121b4c3038085001a00543438e55040a001200ac009112201a4303808503de08d47c3841f05724b749b281ef0e66092c3aa934b25ed00261e98008801b176400140098c0e1a4c519802f0012007c30392dd0eb20af402340098012008c349400991220064007860703de41cc5028cf3005e28cc7338623031e0fb422e81471b5e008434980030b9e25d40b0910d001a0974004861508d60e7401580d11c5202fc10480390e3e143416b80f10376432400a400d803200ec10c86071466003c5028daf0d26000c2e78975112207bc8398cf302c24434733845d1b9200cc024802f0542016496e80b3017e003429f82090072))) (q (q (ReplayFast.packedGroup 4 0x84400185cf005200bc0028023028a002c02885a9166a3a8c000808104c6001c135826f016240040698255003d003e4e58211000604cc2e78f82801708440058685153a08440078029004600140058665028a272c01286850d12014411280411fc625dc802400f804629bc005c21100161a24000400b8422003c0058689000a014400185a90046020439e8abf16b22ca40208311005e329a007c21100161a14124400b84221a2400082110d0a001402880290046002c1128013001e0cb400a812d15e100560118cc280270844028800b044a1a14011874914d208440288225010200943428689000a00a40118013007e305c010845d180a05140489004802708440128051044a1a143948689000616a40148311066233fc6b687ed012220b42b18543002621fc0238cb880270844028822511aa00cc04f89ff196d002e3a4800b0422002401286850d1200140148023028a3f8c4bb8053009219c480687731535002e004802500a2375c1088009004a1a14344800500a2000c2d48029004618dc009864f14ce006c0a28fe3047a00846594009800a00a4011800f006d00060008211000618bc0028d568003084400280510052008c00183ed002e188c46a800f0c5205140178fcf166a402c75181bb00ce00241a5800b200e012428a87610002) (ReplayFast.packedGroup 2 0x144001800d166a00ac803801f007600044d5808108822852009c211001e160c014802f000a008c0a2800b000629ac009800d007600ac8034013804636ca007c023001e02b41088057001e008c0058051186a29ac000808100622832007c211004e003c09c8a82801f084400780290046001400185cf06a2)) (q (ReplayFast.packedGroup 1 0x3c0098543005200bc005800500a2000c2d480010ac6211c3f780110102098c00380b1207207c2000c211001e150c2c18029005e001401181450016) (ReplayFast.packedGroup 0 0x1cda08440018723000a00a4011800100121992000cc350422)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43343 : (runProg 6 (evenMask 217) (s43343,get4 s43343 0) p43343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h87 h94 h104 h111 h116 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s43343 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,Z7118,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R (R Z4797 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1638,(R Z5439 u117 117),Z1638,Z1638⟩,⟨(R u126 Z2384 126),Z6372,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z164,Z3801,Z7325,Z164⟩,⟨Z1023,(R (R Z4874 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1805,(R (R Z5649 u117 117) u127 127),Z1805,Z1805⟩,⟨Z2658,(R Z6708 u111 111),Z2658,Z2658⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4123 u84 84),Z7590,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1222,(R Z5056 u127 127),Z1222,Z1222⟩,⟨(R u104 Z1963 104),(R Z5837 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3018,Z6814,Z3018,Z3018⟩⟩,⟨⟨Z635,(R Z4700 u120 120),Z635,Z635⟩,⟨Z1392,Z5193,Z1392,Z1392⟩,⟨Z2188,Z6076,Z2188,Z2188⟩,⟨Z3380,Z6936,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3644,Z7176,(R u65 Z22 65)⟩,⟨Z875,(R (R Z4815 u12 12) u76 76),Z875,Z875⟩,⟨(R u65 Z1689 65),(R Z5500 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2427,(R Z6440 u111 111),Z2427,Z2427⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3895 u12 12) u76 76),Z7412,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R (R (R Z4893 u12 12) u76 76) u127 127),Z1076,Z1076⟩,⟨(R u116 Z1847 116),(R Z5690 u120 120),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2826,Z6737,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z427 65),Z4221,Z7639,(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R Z5091 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2016 71),(R (R Z5863 u117 117) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z3106 116),Z6839,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z683,(R (R Z4741 u12 12) u76 76),Z683,Z683⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5243 u117 117),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2238 u111 111),Z6148,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3441,Z6988,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,Z7219,(R u1 Z38 1)⟩,⟨(R Z914 u84 84),(R (R Z4836 u12 12) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1729,(R Z5541 u127 127),Z1729,Z1729⟩,⟨(R u121 Z2547 121),Z6512,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4000 u12 12) u76 76),Z7491,(R u7 Z303 7)⟩,⟨(R Z1123 u94 94),Z4924,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1871,(R Z5760 u127 127),Z1871,Z1871⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6761 u111 111),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z487 u76 76),Z4390,Z7714,(R Z487 u76 76)⟩,⟨(R Z1336 u94 94),(R Z5125 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2083,Z5972,Z2083,Z2083⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6880,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1499,(R (R Z5307 u117 117) u120 120),Z1499,Z1499⟩,⟨(R Z2265 u12 12),Z6232,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3503,Z7060,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3753,Z7272,(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R (R (R Z4858 u12 12) u76 76) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1761,(R (R Z5581 u117 117) u120 120),Z1761,Z1761⟩,⟨Z2613,Z6600,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4038 u12 12) u76 76) u120 120),(R Z7543 u111 111),(R u71 Z324 71)⟩,⟨Z1183,(R Z4990 u127 127),Z1183,Z1183⟩,⟨(R Z1920 u117 117),(R Z5799 u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2953 121),Z6794,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4608 u117 117),Z7765,(R Z541 u76 76)⟩,⟨Z1365,(R Z5167 u84 84),Z1365,Z1365⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6018 u111 111),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3326,Z6900,Z3326,Z3326⟩⟩,⟨⟨Z782,(R (R Z4779 u12 12) u76 76),Z782,Z782⟩,⟨Z1591,(R Z5407 u127 127),Z1591,Z1591⟩,⟨(R Z2293 u76 76),Z6300,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3547,Z7084,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3608,Z7131,(R u1 Z10 1)⟩,⟨(R u65 Z840 65),(R (R Z4801 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5463 u127 127),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2391 126),(R Z6392 u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R Z189 u76 76),Z3829,Z7334,(R Z189 u76 76)⟩,⟨Z1032,(R (R (R Z4880 u12 12) u76 76) u120 120),Z1032,Z1032⟩,⟨Z1815,(R Z5660 u120 120),Z1815,Z1815⟩,⟨(R u116 Z2700 116),Z6717,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4142 u84 84),Z7596,(R u71 Z368 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5066 u84 84),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z1969,(R Z5844 u120 120),Z1969,Z1969⟩,⟨(R u57 Z3032 57),Z6819,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z649,(R (R Z4712 u117 117) u120 120),Z649,Z649⟩,⟨Z1399,(R Z5205 u120 120),Z1399,Z1399⟩,⟨Z2198,Z6104,Z2198,Z2198⟩,⟨Z3386,Z6940,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,Z7195,(R u65 Z26 65)⟩,⟨Z885,(R (R Z4821 u12 12) u76 76),Z885,Z885⟩,⟨(R u65 Z1698 65),(R (R Z5507 u120 120) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2491 104),Z6460,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨Z268,(R (R (R Z3978 u12 12) u76 76) u84 84),Z7427,Z268⟩,⟨Z1088,(R (R (R (R Z4898 u12 12) u76 76) u117 117) u120 120),Z1088,Z1088⟩,⟨(R u104 Z1851 104),(R Z5699 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2830,Z6741,Z2830,Z2830⟩⟩,⟨⟨Z436,(R Z4244 u120 120),(R Z7649 u111 111),Z436⟩,⟨Z1282,(R (R Z5101 u84 84) u127 127),Z1282,Z1282⟩,⟨(R u104 Z2058 104),(R (R Z5867 u120 120) u127 127),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6844,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4745 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1447,Z5277,Z1447,Z1447⟩,⟨Z2242,Z6176,Z2242,Z2242⟩,⟨Z3447,Z7018,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,Z7240,(R u1 Z42 1)⟩,⟨Z919,(R (R Z4840 u12 12) u76 76),Z919,Z919⟩,⟨Z1744,(R Z5555 u117 117),Z1744,Z1744⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6536,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4012 u12 12) u76 76),Z7505,(R u7 Z308 7)⟩,⟨(R Z1128 u94 94),(R Z4933 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1879,(R Z5778 u127 127),Z1879,Z1879⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6768,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z491,Z4430,Z7741,Z491⟩,⟨(R Z1340 u94 94),(R Z5132 u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 Z2112 121),Z5984,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6886,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1558,(R (R Z5311 u120 120) u127 127),Z1558,Z1558⟩,⟨Z2270,Z6248,Z2270,Z2270⟩,⟨Z3512,(R Z7065 u111 111),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,Z7293,(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,(R (R Z4862 u12 12) u76 76),Z972,Z972⟩,⟨Z1765,(R Z5586 u127 127),Z1765,Z1765⟩,⟨(R Z2637 u52 52),(R Z6620 u111 111),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4044 u12 12) u76 76),Z7563,(R u71 Z331 71)⟩,⟨Z1194,Z5021,Z1194,Z1194⟩,⟨Z1924,(R Z5812 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z6798,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,Z4630,Z7799,Z599⟩,⟨Z1373,(R Z5172 u84 84),Z1373,Z1373⟩,⟨(R (R Z2162 u46 46) u58 58),Z6032,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3339,Z6913,Z3339,Z3339⟩⟩,⟨⟨Z794,(R (R (R Z4783 u12 12) u76 76) u127 127),Z794,Z794⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5416 u120 120) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6316,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3564,Z7091,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,Z7148,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R Z4806 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z5483,Z1659,Z1659⟩,⟨Z2404,Z6410,Z2404,Z2404⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3854,(R Z7359 u111 111),(R (R Z193 u76 76) u84 84)⟩,⟨Z1047,(R (R (R Z4885 u12 12) u76 76) u117 117),Z1047,Z1047⟩,⟨Z1820,Z5672,Z1820,Z1820⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6723,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4160 u84 84),Z7605,(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5071 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1992 7),(R Z5850 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),Z6829,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z653,(R (R Z4728 u120 120) u127 127),Z653,Z653⟩,⟨Z1409,Z5214,Z1409,Z1409⟩,⟨Z2217,Z6120,Z2217,Z2217⟩,⟨Z3413,Z6955,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,Z7203,(R u65 Z30 65)⟩,⟨Z899,(R (R Z4826 u12 12) u76 76),Z899,Z899⟩,⟨Z1706,Z5514,Z1706,Z1706⟩,⟨(R (R Z2503 u111 111) u128 128),Z6480,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨Z288,(R (R Z3983 u12 12) u76 76),Z7446,Z288⟩,⟨Z1106,(R (R (R (R Z4902 u12 12) u76 76) u120 120) u127 127),Z1106,Z1106⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z5707 u127 127),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z2836,Z6748,Z2836,Z2836⟩⟩,⟨⟨(R Z462 u12 12),(R Z4300 u117 117),Z7690,(R Z462 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5111 u84 84) u117 117),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u104 Z2071 104),(R (R Z5871 u117 117) u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6859,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4749 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5287,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2247,Z6192,Z2247,Z2247⟩,⟨Z3470,Z7045,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3729,Z7249,(R u65 Z63 65)⟩,⟨Z938,(R (R (R Z4846 u12 12) u76 76) u120 120),Z938,Z938⟩,⟨Z1752,(R Z5562 u117 117),Z1752,Z1752⟩,⟨(R u116 Z2587 116),Z6556,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4020 u12 12) u76 76),Z7515,(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R Z4949 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1894,(R (R Z5783 u117 117) u120 120),Z1894,Z1894⟩,⟨(R u57 Z2941 57),(R Z6776 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4504 u120 120),Z7747,(R Z515 u12 12)⟩,⟨Z1349,(R Z5142 u84 84),Z1349,Z1349⟩,⟨(R u121 Z2121 121),Z5996,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3318,Z6890,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4768 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1568,(R Z5337 u120 120),Z1568,Z1568⟩,⟨Z2276,Z6264,Z2276,Z2276⟩,⟨Z3521,Z7073,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,Z7299,(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,(R (R Z4866 u12 12) u76 76),Z978,Z978⟩,⟨Z1773,(R Z5628 u117 117),Z1773,Z1773⟩,⟨(R u116 Z2645 116),(R Z6642 u111 111),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4060,Z7577,(R u7 Z336 7)⟩,⟨Z1198,Z5036,Z1198,Z1198⟩,⟨(R u104 Z1952 104),(R Z5822 u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2961 121),(R Z6803 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z609,(R Z4640 u120 120),(R Z7831 u111 111),Z609⟩,⟨Z1381,(R (R Z5182 u84 84) u127 127),Z1381,Z1381⟩,⟨Z2173,Z6048,Z2173,Z2173⟩,⟨Z3355,Z6922,Z3355,Z3355⟩⟩,⟨⟨Z804,(R (R Z4789 u12 12) u76 76),Z804,Z804⟩,⟨Z1612,Z5423,Z1612,Z1612⟩,⟨(R Z2342 u111 111),Z6328,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3572,Z7097,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z7160 u111 111),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4810 u12 12) u76 76) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1674 1),(R Z5491 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2417,Z6422,Z2417,Z2417⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R Z7396 u111 111),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z4889 u12 12) u76 76),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5679 u127 127),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u126 Z2815 126),Z6732,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4197,Z7614,(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R (R Z5085 u84 84) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1997 7),(R (R Z5857 u117 117) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3060 121),Z6833,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4735 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1421,Z5227,Z1421,Z1421⟩,⟨Z2225,Z6136,Z2225,Z2225⟩,⟨Z3425,Z6972,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,Z7211,(R u65 Z34 65)⟩,⟨Z910,(R (R Z4832 u12 12) u76 76),Z910,Z910⟩,⟨Z1723,(R Z5520 u127 127),Z1723,Z1723⟩,⟨(R u57 Z2518 57),Z6500,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z295,(R (R Z3990 u12 12) u76 76),Z7461,Z295⟩,⟨Z1114,(R Z4910 u84 84),Z1114,Z1114⟩,⟨(R u116 (R u104 Z1861 104) 116),Z5732,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨Z2840,Z6754,Z2840,Z2840⟩⟩,⟨⟨Z483,(R Z4356 u117 117),Z7701,Z483⟩,⟨Z1316,(R Z5119 u84 84),Z1316,Z1316⟩,⟨(R (R u104 Z2079 104) u120 120),Z5960,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨Z3231,(R Z6866 u111 111),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1495 u94 94),(R Z5302 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2254,Z6206,Z2254,Z2254⟩,⟨Z3489,Z7054,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R Z7262 u111 111),(R u65 Z67 65)⟩,⟨Z943,(R (R Z4850 u12 12) u76 76),Z943,Z943⟩,⟨Z1757,(R Z5576 u127 127),Z1757,Z1757⟩,⟨(R u116 Z2598 116),Z6576,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4032 u12 12) u76 76),Z7523,(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),Z4968,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1899,(R Z5792 u117 117),Z1899,Z1899⟩,⟨(R u121 Z2949 121),Z6783,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z531,(R Z4578 u120 120),Z7753,Z531⟩,⟨Z1359,(R (R Z5156 u84 84) u127 127),Z1359,Z1359⟩,⟨(R u121 Z2128 121),Z6004,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z6894,Z3322,Z3322⟩⟩,⟨⟨Z773,(R (R Z4774 u12 12) u76 76),Z773,Z773⟩,⟨Z1579,(R Z5394 u120 120),Z1579,Z1579⟩,⟨Z2285,Z6280,Z2285,Z2285⟩,⟨Z3527,Z7078,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z157,Z3786,Z7312,Z157⟩,⟨Z987,(R (R Z4870 u12 12) u76 76),Z987,Z987⟩,⟨Z1790,(R Z5643 u117 117),Z1790,Z1790⟩,⟨(R u116 Z2649 116),(R Z6664 u111 111),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4105 u117 117),Z7584,(R u7 Z342 7)⟩,⟨Z1203,(R Z5050 u127 127),Z1203,Z1203⟩,⟨Z1959,(R (R Z5832 u117 117) u120 120),Z1959,Z1959⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6809,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z621,(R Z4664 u120 120),Z621,Z621⟩,⟨Z1388,(R (R (R Z5187 u84 84) u117 117) u120 120),Z1388,Z1388⟩,⟨Z2183,Z6064,Z2183,Z2183⟩,⟨Z3373,Z6926,Z3373,Z3373⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4793 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1623,(R Z5430 u127 127),Z1623,Z1623⟩,⟨(R Z2347 u111 111),Z6356,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3579,Z7103,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,Z7124,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1640,(R Z5442 u127 127),Z1640,Z1640⟩,⟨(R u126 Z2386 126),Z6374,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R Z165 u12 12),Z3823,Z7328,(R Z165 u12 12)⟩,⟨Z1025,(R (R (R Z4875 u12 12) u76 76) u127 127),Z1025,Z1025⟩,⟨Z1808,(R Z5650 u120 120),Z1808,Z1808⟩,⟨Z2665,Z6713,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z365 71),(R Z4124 u84 84),Z7591,(R u71 Z365 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5057 u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u104 Z1965 104),(R Z5840 u120 120),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3021 57),(R Z6815 u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z644,Z4704,Z644,Z644⟩,⟨Z1393,Z5194,Z1393,Z1393⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨Z3382,Z6937,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3645,Z7179,(R u65 Z23 65)⟩,⟨Z877,(R (R Z4816 u12 12) u76 76),Z877,Z877⟩,⟨(R u65 Z1692 65),(R Z5502 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6448,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3931,Z7413,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R (R (R Z4895 u12 12) u76 76) u120 120),Z1077,Z1077⟩,⟨Z1848,Z5691,Z1848,Z1848⟩,⟨Z2827,Z6738,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z428 65),Z4224,Z7644,(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R Z5094 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2019 71),(R Z5864 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z3117 116),Z6840,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z689,(R (R Z4742 u12 12) u76 76),Z689,Z689⟩,⟨(R Z1443 u76 76),Z5245,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2239,(R Z6160 u111 111),Z2239,Z2239⟩,⟨Z3443,Z6993,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,Z7220,(R u1 Z39 1)⟩,⟨Z915,(R (R (R Z4837 u12 12) u76 76) u127 127),Z915,Z915⟩,⟨Z1734,Z5543,Z1734,Z1734⟩,⟨(R u121 Z2548 121),Z6520,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4002 u12 12) u76 76),Z7494,(R u7 Z304 7)⟩,⟨(R Z1124 u94 94),Z4926,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1873,(R Z5771 u120 120),Z1873,Z1873⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6764,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z488 u76 76),Z4392,(R Z7715 u111 111),(R Z488 u76 76)⟩,⟨(R Z1337 u94 94),(R (R Z5126 u84 84) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 Z2086 57),Z5976,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6882 u111 111),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,(R Z5308 u117 117),Z1553,Z1553⟩,⟨(R Z2266 u12 12),Z6236,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3505,Z7061,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3754,Z7274,Z87⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z4859 u12 12) u76 76),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1762,(R (R Z5583 u117 117) u127 127),Z1762,Z1762⟩,⟨Z2632,Z6602,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4039 u12 12) u76 76) u120 120),Z7548,(R u71 Z326 71)⟩,⟨Z1187,(R Z5001 u127 127),Z1187,Z1187⟩,⟨(R Z1921 u117 117),Z5800,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2954 121),Z6795,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4610 u120 120),(R Z7767 u111 111),(R Z543 u76 76)⟩,⟨Z1366,(R (R Z5168 u84 84) u117 117),Z1366,Z1366⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6020 u111 111),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3328,Z6903,Z3328,Z3328⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1600 u87 87),(R (R Z5412 u117 117) u120 120),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R Z2294 u76 76),Z6304,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3548,Z7085,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3609,(R Z7134 u111 111),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R (R Z4802 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5470 u120 120),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2393 126),Z6400,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R Z190 u84 84),Z3830,Z7342,(R Z190 u84 84)⟩,⟨Z1038,(R (R (R Z4882 u12 12) u76 76) u127 127),Z1038,Z1038⟩,⟨Z1816,Z5665,Z1816,Z1816⟩,⟨(R u116 Z2706 116),Z6719,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4144 u84 84),Z7598,(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5068 u84 84),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z1975,(R Z5846 u127 127),Z1975,Z1975⟩,⟨(R u57 Z3033 57),Z6822,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z650,(R Z4716 u117 117),Z650,Z650⟩,⟨Z1403,(R Z5207 u127 127),Z1403,Z1403⟩,⟨Z2204,Z6108,Z2204,Z2204⟩,⟨Z3388,Z6942,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3653,Z7198,(R u65 Z27 65)⟩,⟨Z887,(R (R (R Z4822 u12 12) u76 76) u117 117),Z887,Z887⟩,⟨(R u65 Z1700 65),Z5510,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z6464,Z2493,Z2493⟩⟩,⟨⟨Z269,(R (R (R Z3979 u12 12) u76 76) u84 84),Z7437,Z269⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z4899 u12 12) u76 76) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u116 Z1852 116),(R Z5701 u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2831,Z6744,Z2831,Z2831⟩⟩,⟨⟨Z440,Z4248,(R Z7664 u111 111),Z440⟩,⟨Z1288,(R Z5102 u84 84),Z1288,Z1288⟩,⟨(R u104 Z2061 104),(R Z5868 u127 127),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 Z3197 126),(R Z6845 u111 111),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4746 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1461,Z5279,Z1461,Z1461⟩,⟨Z2243,Z6180,Z2243,Z2243⟩,⟨Z3449,Z7037,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,Z7241,(R u1 Z44 1)⟩,⟨Z922,(R (R Z4842 u12 12) u76 76),Z922,Z922⟩,⟨Z1746,(R Z5558 u127 127),Z1746,Z1746⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6538,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4014 u12 12) u76 76),Z7508,(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R Z4934 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1885,(R Z5779 u117 117),Z1885,Z1885⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6769,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R Z492 u76 76),Z4434,Z7742,(R Z492 u76 76)⟩,⟨Z1341,(R (R Z5135 u84 84) u120 120),Z1341,Z1341⟩,⟨(R u121 Z2115 121),Z5988,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6887,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1560,(R Z5312 u127 127),Z1560,Z1560⟩,⟨Z2271,Z6252,Z2271,Z2271⟩,⟨Z3515,Z7068,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,Z7294,(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R (R Z4863 u12 12) u76 76),Z973,Z973⟩,⟨Z1767,(R Z5614 u120 120),Z1767,Z1767⟩,⟨(R u116 Z2640 116),Z6628,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z4046 u12 12) u76 76) u127 127),(R Z7565 u111 111),(R (R u71 Z333 71) u87 87)⟩,⟨Z1195,Z5031,Z1195,Z1195⟩,⟨Z1931,(R (R Z5813 u117 117) u127 127),Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z6799,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z602,Z4632,(R Z7800 u111 111),Z602⟩,⟨Z1375,(R (R Z5177 u84 84) u127 127),Z1375,Z1375⟩,⟨Z2164,Z6036,Z2164,Z2164⟩,⟨Z3351,Z6918,Z3351,Z3351⟩⟩,⟨⟨Z798,(R (R Z4784 u12 12) u76 76),Z798,Z798⟩,⟨(R (R Z1605 u87 87) u127 127),Z5418,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6320,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3568,(R Z7092 u111 111),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R Z7149 u111 111),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z4807 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R Z5484 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2406,Z6412,Z2406,Z2406⟩⟩,⟨⟨Z194,Z3858,(R Z7367 u111 111),Z194⟩,⟨Z1049,(R (R (R Z4886 u12 12) u76 76) u120 120),Z1049,Z1049⟩,⟨Z1822,Z5673,Z1822,Z1822⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6724,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4171 u84 84),Z7608,(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R Z5072 u84 84) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1993 7),(R (R Z5851 u120 120) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z6830,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z654,(R Z4732 u127 127),Z654,Z654⟩,⟨Z1412,Z5216,Z1412,Z1412⟩,⟨Z2219,Z6124,Z2219,Z2219⟩,⟨Z3415,Z6961,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,Z7204,(R u65 Z31 65)⟩,⟨Z907,(R (R Z4828 u12 12) u76 76),Z907,Z907⟩,⟨Z1712,Z5516,Z1712,Z1712⟩,⟨Z2507,(R Z6484 u111 111),Z2507,Z2507⟩⟩,⟨⟨Z292,(R (R Z3984 u12 12) u76 76),Z7449,Z292⟩,⟨Z1108,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1108,Z1108⟩,⟨(R u104 Z1857 104),(R Z5713 u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2837,Z6750,Z2837,Z2837⟩⟩,⟨⟨Z472,(R Z4304 u120 120),Z7691,Z472⟩,⟨(R Z1312 u58 58),(R (R Z5112 u84 84) u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u104 Z2074 104),(R (R Z5872 u120 120) u127 127),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u64 Z3219 64),(R Z6860 u111 111),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z705,(R (R (R Z4750 u12 12) u76 76) u127 127),Z705,Z705⟩,⟨Z1484,(R Z5288 u117 117),Z1484,Z1484⟩,⟨Z2248,Z6196,Z2248,Z2248⟩,⟨Z3471,Z7046,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3732,Z7250,(R u65 Z64 65)⟩,⟨Z940,(R (R Z4847 u12 12) u76 76),Z940,Z940⟩,⟨Z1753,(R Z5563 u120 120),Z1753,Z1753⟩,⟨(R u116 Z2589 116),(R Z6560 u111 111),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4022 u12 12) u76 76),Z7516,(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z4953,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1895,(R (R Z5785 u117 117) u127 127),Z1895,Z1895⟩,⟨(R u57 Z2945 57),Z6779,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4524,Z7748,(R Z517 u12 12)⟩,⟨Z1352,(R (R Z5145 u84 84) u120 120),Z1352,Z1352⟩,⟨(R u121 Z2123 121),Z5998,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,Z6891,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4770 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1574,(R Z5348 u117 117),Z1574,Z1574⟩,⟨Z2279,Z6266,Z2279,Z2279⟩,⟨Z3522,Z7074,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3782,Z7300,(R u71 (R u65 Z126 65) 71)⟩,⟨Z981,(R (R (R Z4867 u12 12) u76 76) u127 127),Z981,Z981⟩,⟨Z1787,(R Z5631 u127 127),Z1787,Z1787⟩,⟨(R u116 Z2646 116),(R Z6644 u111 111),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4068,Z7578,(R u7 Z337 7)⟩,⟨Z1199,(R Z5046 u127 127),Z1199,Z1199⟩,⟨(R u104 Z1953 104),(R Z5828 u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2962 121),Z6806,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z615,Z4644,Z615,Z615⟩,⟨Z1384,(R (R Z5183 u84 84) u117 117),Z1384,Z1384⟩,⟨Z2175,Z6052,Z2175,Z2175⟩,⟨Z3357,Z6923,Z3357,Z3357⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4790 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1614,Z5425,Z1614,Z1614⟩,⟨(R Z2344 u111 111),(R Z6340 u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3574,Z7098,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R Z7167 u111 111),(R u65 Z19 65)⟩,⟨Z859,(R (R Z4811 u12 12) u76 76),Z859,Z859⟩,⟨(R u1 Z1675 1),(R Z5496 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2423,Z6424,Z2423,Z2423⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,Z7398,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R (R Z4890 u12 12) u76 76) u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5682,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u126 Z2816 126),Z6733,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4201,(R Z7615 u111 111),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R Z5087 u84 84) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5860 u120 120),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3071,Z6835,Z3071,Z3071⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4736 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1424,(R Z5231 u117 117),Z1424,Z1424⟩,⟨Z2230,Z6138,Z2230,Z2230⟩,⟨Z3427,Z6976,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z7216,Z35⟩,⟨(R Z911 u84 84),(R (R Z4833 u12 12) u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1724,(R Z5531 u127 127),Z1724,Z1724⟩,⟨(R u121 Z2535 121),Z6504,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z296,(R (R Z3992 u12 12) u76 76),(R Z7465 u111 111),Z296⟩,⟨Z1115,(R Z4913 u84 84),Z1115,Z1115⟩,⟨(R u104 Z1862 104),(R (R Z5751 u120 120) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2842,Z6756,Z2842,Z2842⟩⟩,⟨⟨Z484,(R Z4360 u120 120),Z7705,Z484⟩,⟨Z1317,(R Z5121 u84 84),Z1317,Z1317⟩,⟨(R (R u104 Z2080 104) u120 120),Z5962,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6870,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1496 u94 94),(R Z5303 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2256,Z6208,Z2256,Z2256⟩,⟨Z3498,Z7055,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,Z7265,(R u65 Z68 65)⟩,⟨Z958,(R (R Z4853 u12 12) u76 76),Z958,Z958⟩,⟨Z1758,(R Z5577 u117 117),Z1758,Z1758⟩,⟨(R u116 Z2599 116),Z6580,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4034 u12 12) u76 76) u117 117),Z7524,(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z4971,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1902,(R Z5793 u120 120),Z1902,Z1902⟩,⟨(R u121 Z2950 121),Z6786,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z535,(R Z4580 u120 120),Z7755,Z535⟩,⟨Z1361,(R (R Z5161 u84 84) u117 117),Z1361,Z1361⟩,⟨Z2131,Z6008,Z2131,Z2131⟩,⟨Z3323,Z6895,Z3323,Z3323⟩⟩,⟨⟨Z774,(R (R Z4775 u12 12) u76 76),Z774,Z774⟩,⟨Z1580,Z5397,Z1580,Z1580⟩,⟨Z2289,(R Z6284 u111 111),Z2289,Z2289⟩,⟨Z3531,(R Z7079 u111 111),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z160,Z3787,Z7320,Z160⟩,⟨(R Z992 u52 52),(R (R Z4871 u12 12) u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1791,(R Z5644 u120 120),Z1791,Z1791⟩,⟨Z2651,Z6672,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z361 71),(R Z4108 u117 117),Z7587,(R u71 Z361 71)⟩,⟨Z1205,(R (R Z5051 u117 117) u120 120),Z1205,Z1205⟩,⟨Z1960,(R (R Z5834 u117 117) u127 127),Z1960,Z1960⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6810,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z623,Z4668,Z623,Z623⟩,⟨Z1389,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1389,Z1389⟩,⟨Z2185,Z6068,Z2185,Z2185⟩,⟨Z3375,Z6928,Z3375,Z3375⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4794 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u64 Z1626 64),Z5432,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u126 Z2377 126),Z6360,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3581,(R Z7104 u111 111),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,Z7129,(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R (R Z4799 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1649,Z5458,Z1649,Z1649⟩,⟨(R u126 Z2388 126),Z6376,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R Z166 u12 12),Z3824,(R Z7329 u111 111),(R Z166 u12 12)⟩,⟨Z1027,(R (R Z4876 u12 12) u76 76),Z1027,Z1027⟩,⟨Z1813,(R (R Z5651 u120 120) u127 127),Z1813,Z1813⟩,⟨(R u116 Z2694 116),Z6715,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4131 u84 84),Z7593,(R u71 Z366 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5058 u84 84),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u104 Z1966 104),Z5841,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3030 57),Z6817,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z646,(R Z4706 u127 127),Z646,Z646⟩,⟨Z1394,Z5200,Z1394,Z1394⟩,⟨Z2194,(R Z6092 u111 111),Z2194,Z2194⟩,⟨Z3384,Z6938,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3647,(R Z7185 u111 111),(R u65 Z24 65)⟩,⟨Z879,(R (R Z4817 u12 12) u76 76),Z879,Z879⟩,⟨(R u65 Z1694 65),(R (R Z5503 u117 117) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z6452,Z2461,Z2461⟩⟩,⟨⟨Z247,(R (R Z3974 u12 12) u76 76),Z7416,Z247⟩,⟨Z1079,(R (R Z4896 u12 12) u76 76),Z1079,Z1079⟩,⟨(R u104 Z1849 104),(R Z5692 u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2828,Z6739,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z430 65),Z4230,Z7645,(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5096 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2022 71),(R (R Z5865 u117 117) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3120 u128 128),Z6841,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z693,(R (R Z4743 u12 12) u76 76),Z693,Z693⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5246 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2240 u111 111),Z6168,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3445,Z6994,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,Z7223,(R u1 Z40 1)⟩,⟨(R Z916 u84 84),(R (R Z4838 u12 12) u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1740,(R Z5547 u117 117),Z1740,Z1740⟩,⟨(R Z2556 u117 117),(R Z6524 u111 111),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4003 u12 12) u76 76),Z7497,(R u7 Z305 7)⟩,⟨(R Z1126 u94 94),Z4928,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1876,Z5772,Z1876,Z1876⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6765,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4418 u127 127),(R Z7727 u111 111),(R Z489 u76 76)⟩,⟨Z1338,(R Z5127 u84 84),Z1338,Z1338⟩,⟨(R u57 Z2089 57),Z5978,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6884,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1554,(R (R Z5309 u117 117) u127 127),Z1554,Z1554⟩,⟨(R Z2267 u12 12),Z6240,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3506,Z7062,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3755,(R Z7275 u111 111),Z88⟩,⟨(R Z969 u87 87),(R (R Z4860 u12 12) u76 76),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1763,(R Z5584 u120 120),Z1763,Z1763⟩,⟨(R Z2634 u52 52),Z6614,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4040 u12 12) u76 76) u120 120),(R Z7549 u111 111),(R u71 Z327 71)⟩,⟨Z1189,Z5012,Z1189,Z1189⟩,⟨(R Z1922 u117 117),(R Z5801 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2955 121),Z6796,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4619 u127 127),(R Z7773 u111 111),(R Z544 u76 76)⟩,⟨Z1369,(R (R Z5169 u84 84) u120 120),Z1369,Z1369⟩,⟨(R Z2160 u58 58),Z6028,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3331,Z6905,Z3331,Z3331⟩⟩,⟨⟨Z787,(R (R (R Z4781 u12 12) u76 76) u120 120),Z787,Z787⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5413 u117 117),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2295,Z6308,Z2295,Z2295⟩,⟨Z3550,Z7086,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3610,Z7136,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R Z4803 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1657 u128 128),(R Z5480 u127 127),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 Z2394 126),Z6404,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3833,Z7354,(R (R Z191 u76 76) u84 84)⟩,⟨Z1044,(R (R Z4883 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1817,(R Z5669 u120 120),Z1817,Z1817⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6720,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4148 u84 84),Z7601,(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5069 u84 84) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z1977,(R (R Z5847 u117 117) u120 120),Z1977,Z1977⟩,⟨(R u57 Z3034 57),Z6825,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z651,(R (R Z4720 u117 117) u127 127),Z651,Z651⟩,⟨Z1405,Z5208,Z1405,Z1405⟩,⟨Z2207,Z6112,Z2207,Z2207⟩,⟨Z3390,Z6948,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R Z7199 u111 111),(R u65 Z28 65)⟩,⟨Z895,(R (R (R Z4823 u12 12) u76 76) u120 120),Z895,Z895⟩,⟨(R u65 Z1701 65),Z5512,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2495 104),Z6468,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z270,(R (R (R Z3980 u12 12) u76 76) u84 84),Z7440,Z270⟩,⟨Z1103,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),Z1103,Z1103⟩,⟨Z1853,(R (R Z5704 u117 117) u127 127),Z1853,Z1853⟩,⟨Z2832,(R Z6745 u111 111),Z2832,Z2832⟩⟩,⟨⟨Z459,Z4272,Z7669,Z459⟩,⟨Z1302,(R Z5107 u84 84),Z1302,Z1302⟩,⟨(R u104 Z2067 104),(R (R Z5869 u117 117) u120 120),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z3198 126),Z6847,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5284 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2244,Z6184,Z2244,Z2244⟩,⟨Z3456,Z7039,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3725,Z7244,(R u1 Z45 1)⟩,⟨Z926,(R (R Z4843 u12 12) u76 76),Z926,Z926⟩,⟨Z1749,Z5559,Z1749,Z1749⟩,⟨(R (R Z2584 u52 52) u58 58),Z6544,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4016 u12 12) u76 76),Z7512,(R u7 Z311 7)⟩,⟨(R u7 Z1135 7),(R Z4936 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1888,(R Z5780 u120 120),Z1888,Z1888⟩,⟨(R u64 Z2887 64),Z6770,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z493,(R Z4467 u127 127),Z7744,Z493⟩,⟨Z1346,(R (R Z5137 u84 84) u127 127),Z1346,Z1346⟩,⟨(R u121 Z2117 121),Z5990,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6888,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1562,Z5321,Z1562,Z1562⟩,⟨Z2273,Z6256,Z2273,Z2273⟩,⟨Z3517,Z7069,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,Z7297,(R u7 (R u1 Z101 1) 7)⟩,⟨Z975,(R (R (R Z4864 u12 12) u76 76) u117 117),Z975,Z975⟩,⟨Z1770,(R Z5616 u127 127),Z1770,Z1770⟩,⟨(R u116 Z2642 116),Z6632,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z334,(R (R (R Z4047 u12 12) u76 76) u127 127),Z7567,Z334⟩,⟨Z1196,(R Z5032 u117 117),Z1196,Z1196⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5815 u120 120) u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z6800,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z605,(R Z4633 u117 117),(R Z7812 u111 111),Z605⟩,⟨Z1376,(R (R Z5180 u84 84) u120 120),Z1376,Z1376⟩,⟨Z2166,Z6040,Z2166,Z2166⟩,⟨Z3352,Z6919,Z3352,Z3352⟩⟩,⟨⟨Z799,(R (R Z4786 u12 12) u76 76),Z799,Z799⟩,⟨Z1606,Z5420,Z1606,Z1606⟩,⟨(R (R Z2320 u46 46) u61 61),Z6322,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3569,Z7095,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,Z7154,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R Z4808 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),(R Z5487 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2407,Z6416,Z2407,Z2407⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,(R Z7374 u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R (R Z4887 u12 12) u76 76),Z1054,Z1054⟩,⟨Z1827,(R Z5677 u120 120),Z1827,Z1827⟩,⟨Z2735,Z6727,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4180 u84 84) u120 120),(R Z7609 u111 111),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z5073 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1995 7),(R Z5852 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3058 121),Z6831,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z657,(R (R (R Z4733 u12 12) u76 76) u84 84),Z657,Z657⟩,⟨(R Z1415 u12 12),(R Z5221 u127 127),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2223,Z6128,Z2223,Z2223⟩,⟨Z3422,Z6964,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,Z7207,(R u65 Z32 65)⟩,⟨Z908,(R (R Z4829 u12 12) u76 76),Z908,Z908⟩,⟨Z1713,(R Z5517 u117 117),Z1713,Z1713⟩,⟨(R u57 Z2509 57),Z6492,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z293,(R (R Z3986 u12 12) u76 76),Z7454,Z293⟩,⟨Z1109,(R Z4904 u84 84),Z1109,Z1109⟩,⟨(R u116 Z1858 116),(R Z5714 u120 120),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2838,Z6751,Z2838,Z2838⟩⟩,⟨⟨Z473,Z4308,Z7693,Z473⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5114 u84 84) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R u104 Z2077 104) u120 120),Z5956,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u64 Z3220 64),Z6863,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,Z5292,Z1485,Z1485⟩,⟨Z2250,Z6200,Z2250,Z2250⟩,⟨Z3472,Z7049,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,Z7253,(R u65 Z65 65)⟩,⟨Z941,(R (R (R Z4848 u12 12) u76 76) u127 127),Z941,Z941⟩,⟨Z1755,(R Z5565 u127 127),Z1755,Z1755⟩,⟨(R u116 Z2590 116),Z6568,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4024 u12 12) u76 76),Z7518,(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z4962 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1897,(R (R Z5787 u120 120) u127 127),Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z6780,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4544 u120 120),Z7750,(R Z518 u12 12)⟩,⟨Z1355,(R Z5151 u84 84),Z1355,Z1355⟩,⟨(R u121 Z2125 121),Z6000,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3320,Z6892,Z3320,Z3320⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4771 u12 12) u76 76),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1577,(R Z5362 u127 127),Z1577,Z1577⟩,⟨Z2280,Z6268,Z2280,Z2280⟩,⟨Z3524,Z7075,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3783,Z7301,(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R (R Z4868 u12 12) u76 76),Z982,Z982⟩,⟨Z1788,Z5632,Z1788,Z1788⟩,⟨(R u116 Z2647 116),Z6652,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4080,Z7581,(R u7 Z339 7)⟩,⟨Z1200,(R Z5047 u117 117),Z1200,Z1200⟩,⟨(R u104 Z1954 104),(R Z5829 u120 120),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2963 121),Z6807,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z618,(R Z4646 u127 127),Z618,Z618⟩,⟨Z1385,(R (R Z5184 u84 84) u120 120),Z1385,Z1385⟩,⟨Z2177,Z6056,Z2177,Z2177⟩,⟨Z3359,Z6924,Z3359,Z3359⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4791 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u64 Z1615 64),Z5426,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2345 u111 111),Z6348,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3575,Z7099,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7174,(R u65 Z20 65)⟩,⟨Z864,(R (R (R Z4812 u12 12) u76 76) u127 127),Z864,Z864⟩,⟨(R u1 Z1677 1),(R Z5498 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2425,Z6428,Z2425,Z2425⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,Z7400,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1074 u117 117),(R (R (R Z4891 u12 12) u76 76) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5683 u117 117),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u126 Z2818 126),Z6734,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4214,Z7629,(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5088 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5861 u120 120) u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6836 u111 111),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z679,(R (R Z4738 u12 12) u76 76),Z679,Z679⟩,⟨Z1427,(R Z5234 u127 127),Z1427,Z1427⟩,⟨(R Z2236 u111 111),Z6142,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3428,Z6978,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,Z7217,(R u1 Z36 1)⟩,⟨(R Z912 u84 84),(R (R (R Z4834 u12 12) u76 76) u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1726,Z5537,Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z6506,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z297,(R (R Z3996 u12 12) u76 76),Z7468,Z297⟩,⟨Z1118,(R (R Z4918 u84 84) u120 120),Z1118,Z1118⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5754,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z2848,Z6757,Z2848,Z2848⟩⟩,⟨⟨Z485,Z4364,Z7708,Z485⟩,⟨Z1322,(R (R Z5123 u84 84) u117 117),Z1322,Z1322⟩,⟨(R (R u104 Z2081 104) u120 120),Z5964,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6871 u111 111),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1497 u94 94),(R Z5304 u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2259,Z6212,Z2259,Z2259⟩,⟨Z3500,Z7058,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3750,Z7268,(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z4854 u12 12) u76 76),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1759,(R Z5578 u120 120),Z1759,Z1759⟩,⟨(R u116 Z2602 116),Z6588,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4035 u12 12) u76 76) u117 117),Z7539,(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R Z4975 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1908,(R Z5795 u127 127),Z1908,Z1908⟩,⟨(R u121 Z2951 121),(R Z6790 u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z538,Z4590,(R Z7756 u111 111),Z538⟩,⟨Z1362,(R (R Z5162 u84 84) u120 120),Z1362,Z1362⟩,⟨Z2136,Z6014,Z2136,Z2136⟩,⟨Z3324,Z6897,Z3324,Z3324⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4776 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1582,(R Z5400 u120 120),Z1582,Z1582⟩,⟨(R Z2290 u76 76),Z6292,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3545,Z7082,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3789,Z7322,(R Z162 u12 12)⟩,⟨(R Z994 u52 52),(R (R (R Z4872 u12 12) u76 76) u117 117),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1793,(R (R Z5647 u117 117) u120 120),Z1793,Z1793⟩,⟨Z2655,(R Z6692 u111 111),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z362 71),(R Z4112 u120 120),Z7588,(R u71 Z362 71)⟩,⟨Z1206,(R (R Z5053 u117 117) u127 127),Z1206,Z1206⟩,⟨(R u104 Z1961 104),(R Z5835 u120 120),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6811,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z625,(R Z4684 u120 120),Z625,Z625⟩,⟨Z1390,(R (R Z5190 u84 84) u120 120),Z1390,Z1390⟩,⟨Z2186,Z6072,Z2186,Z2186⟩,⟨Z3376,Z6932,Z3376,Z3376⟩⟩,⟨⟨Z811,(R (R (R Z4795 u12 12) u76 76) u117 117),Z811,Z811⟩,⟨(R Z1627 u30 30),Z5435,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u126 Z2380 126),Z6364,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3585,Z7107,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3606,Z7130,(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R (R Z4800 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5459,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2390 126),Z6380,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3825,Z7333,(R (R Z188 u76 76) u84 84)⟩,⟨Z1030,(R (R (R Z4879 u12 12) u76 76) u117 117),Z1030,Z1030⟩,⟨Z1814,(R Z5652 u127 127),Z1814,Z1814⟩,⟨(R u116 Z2695 116),Z6716,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4136 u84 84),(R Z7594 u111 111),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5065 u84 84),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z1968,(R Z5842 u127 127),Z1968,Z1968⟩,⟨(R u57 Z3031 57),Z6818,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z647,(R Z4707 u127 127),Z647,Z647⟩,⟨Z1396,Z5201,Z1396,Z1396⟩,⟨Z2196,Z6100,Z2196,Z2196⟩,⟨Z3385,Z6939,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,Z7194,(R u65 Z25 65)⟩,⟨Z882,(R (R Z4818 u12 12) u76 76),Z882,Z882⟩,⟨(R u65 Z1695 65),(R (R Z5505 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 Z2464 64),Z6456,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z267,(R (R Z3976 u12 12) u76 76),Z7419,Z267⟩,⟨Z1082,(R (R (R Z4897 u12 12) u76 76) u127 127),Z1082,Z1082⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z5698 u117 117),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z2829,Z6740,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z431 65),(R Z4240 u117 117),Z7646,(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R (R Z5098 u84 84) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2057 104),(R Z5866 u120 120),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6842,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z696,(R (R Z4744 u12 12) u76 76),Z696,Z696⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5264 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2241 u111 111),Z6172,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3446,Z7009,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,Z7227,(R u1 Z41 1)⟩,⟨Z917,(R (R Z4839 u12 12) u76 76),Z917,Z917⟩,⟨Z1743,Z5551,Z1743,Z1743⟩,⟨Z2560,Z6532,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4010 u12 12) u76 76),Z7502,(R u7 Z306 7)⟩,⟨(R Z1127 u94 94),Z4929,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1877,(R Z5773 u127 127),Z1877,Z1877⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6766,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4420 u127 127),(R Z7731 u111 111),(R Z490 u76 76)⟩,⟨(R Z1339 u94 94),(R Z5128 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 Z2095 57),Z5980,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6885,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1557,(R Z5310 u120 120),Z1557,Z1557⟩,⟨Z2269,Z6244,Z2269,Z2269⟩,⟨Z3509,Z7064,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R Z7291 u111 111),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R (R Z4861 u12 12) u76 76),Z971,Z971⟩,⟨Z1764,(R (R Z5585 u120 120) u127 127),Z1764,Z1764⟩,⟨(R Z2635 u52 52),(R Z6618 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4042 u12 12) u76 76),Z7553,(R u71 Z329 71)⟩,⟨Z1193,Z5013,Z1193,Z1193⟩,⟨(R Z1923 u117 117),(R Z5808 u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2956 121),Z6797,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z545,(R Z4620 u127 127),Z7778,Z545⟩,⟨Z1372,(R (R Z5171 u84 84) u127 127),Z1372,Z1372⟩,⟨(R (R Z2161 u46 46) u58 58),Z6030,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3335,Z6906,Z3335,Z3335⟩⟩,⟨⟨Z788,(R (R Z4782 u12 12) u76 76),Z788,Z788⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5414 u117 117) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2310,Z6312,Z2310,Z2310⟩,⟨Z3563,Z7088,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3611,Z7145,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z4804 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5481,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2402,Z6408,Z2402,Z2402⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3835,Z7355,(R (R Z192 u76 76) u84 84)⟩,⟨Z1046,(R (R Z4884 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1818,(R Z5671 u127 127),Z1818,Z1818⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6721,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨Z387,(R Z4154 u84 84),Z7604,Z387⟩,⟨Z1235,(R (R Z5070 u84 84) u120 120),Z1235,Z1235⟩,⟨(R u7 Z1990 7),(R (R Z5849 u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z6826 u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,(R Z4724 u120 120),Z652,Z652⟩,⟨Z1407,Z5209,Z1407,Z1407⟩,⟨Z2210,Z6116,Z2210,Z2210⟩,⟨Z3412,Z6949,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,Z7202,(R u65 Z29 65)⟩,⟨Z897,(R (R (R Z4825 u12 12) u76 76) u127 127),Z897,Z897⟩,⟨(R u65 Z1703 65),Z5513,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2498 104),Z6472,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z272,(R (R Z3982 u12 12) u76 76),Z7445,Z272⟩,⟨Z1105,(R (R (R Z4901 u12 12) u76 76) u120 120),Z1105,Z1105⟩,⟨(R u104 Z1855 104),(R (R Z5706 u120 120) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2833,Z6747,Z2833,Z2833⟩⟩,⟨⟨(R Z461 u12 12),Z4284,Z7689,(R Z461 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5110 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u104 Z2069 104),(R (R (R Z5870 u117 117) u120 120) u127 127),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 Z3207 126),Z6856,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4748 u12 12) u76 76) u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5286,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2245,Z6188,Z2245,Z2245⟩,⟨Z3469,Z7043,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3727,(R Z7245 u111 111),(R u65 Z62 65)⟩,⟨Z928,(R (R (R Z4845 u12 12) u76 76) u117 117),Z928,Z928⟩,⟨Z1750,Z5561,Z1750,Z1750⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6548,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4018 u12 12) u76 76),Z7514,(R u7 Z312 7)⟩,⟨(R u7 Z1137 7),Z4941,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1893,(R Z5782 u127 127),Z1893,Z1893⟩,⟨(R (R (R Z2901 u40 40) u52 52) u54 54),Z6771,(R (R (R Z2901 u40 40) u52 52) u54 54),(R (R (R Z2901 u40 40) u52 52) u54 54)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4500 u117 117),(R Z7745 u111 111),(R Z514 u12 12)⟩,⟨Z1347,(R Z5138 u84 84),Z1347,Z1347⟩,⟨(R u121 Z2119 121),Z5992,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,Z6889,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1566,(R Z5324 u120 120),Z1566,Z1566⟩,⟨Z2274,Z6260,Z2274,Z2274⟩,⟨Z3519,Z7072,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,Z7298,(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R (R (R Z4865 u12 12) u76 76) u120 120),Z976,Z976⟩,⟨Z1771,Z5617,Z1771,Z1771⟩,⟨(R u116 Z2643 116),Z6638,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4052 u84 84),Z7568,(R u7 Z335 7)⟩,⟨Z1197,(R Z5035 u127 127),Z1197,Z1197⟩,⟨(R u104 Z1951 104),(R Z5820 u120 120),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2960 121),Z6802,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z606,(R Z4636 u117 117),(R Z7827 u111 111),Z606⟩,⟨Z1378,(R Z5181 u84 84),Z1378,Z1378⟩,⟨Z2171,Z6044,Z2171,Z2171⟩,⟨Z3353,Z6920,Z3353,Z3353⟩⟩,⟨⟨Z800,(R (R Z4787 u12 12) u76 76),Z800,Z800⟩,⟨Z1611,Z5422,Z1611,Z1611⟩,⟨Z2339,Z6324,Z2339,Z2339⟩,⟨Z3570,Z7096,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,(R Z7155 u111 111),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),Z5488,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2413,Z6420,Z2413,Z2413⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,(R Z7380 u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u87 87),(R (R (R Z4888 u12 12) u76 76) u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1833,Z5678,Z1833,Z1833⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6728 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4184 u84 84),Z7611,(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),(R Z5081 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1996 7),(R Z5856 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z6832,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z663,(R (R Z4734 u12 12) u76 76),Z663,Z663⟩,⟨(R Z1419 u12 12),Z5222,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2224,Z6132,Z2224,Z2224⟩,⟨Z3424,Z6967,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,Z7208,(R u65 Z33 65)⟩,⟨Z909,(R (R Z4831 u12 12) u76 76),Z909,Z909⟩,⟨Z1714,(R Z5518 u120 120),Z1714,Z1714⟩,⟨(R u57 Z2512 57),Z6496,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z294,(R (R Z3988 u12 12) u76 76),Z7457,Z294⟩,⟨Z1112,(R Z4905 u84 84),Z1112,Z1112⟩,⟨Z1859,Z5719,Z1859,Z1859⟩,⟨Z2839,Z6753,Z2839,Z2839⟩⟩,⟨⟨Z476,Z4319,Z7696,Z476⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5115 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u104 Z2078 104),Z5958,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u64 Z3221 64),Z6865,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,(R Z5297 u127 127),Z1487,Z1487⟩,⟨Z2253,Z6204,Z2253,Z2253⟩,⟨Z3488,(R Z7050 u111 111),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,Z7256,(R u65 Z66 65)⟩,⟨Z942,(R (R Z4849 u12 12) u76 76),Z942,Z942⟩,⟨Z1756,(R Z5571 u127 127),Z1756,Z1756⟩,⟨Z2596,Z6572,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4026 u12 12) u76 76),(R Z7519 u111 111),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z4963 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1898,(R Z5788 u127 127),Z1898,Z1898⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6782,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z519,Z4548,(R Z7751 u111 111),Z519⟩,⟨Z1358,(R (R Z5154 u84 84) u120 120),Z1358,Z1358⟩,⟨(R u121 Z2126 121),Z6002,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z6893,Z3321,Z3321⟩⟩,⟨⟨Z758,(R (R Z4772 u12 12) u76 76),Z758,Z758⟩,⟨Z1578,(R Z5387 u120 120),Z1578,Z1578⟩,⟨Z2282,Z6272,Z2282,Z2282⟩,⟨Z3525,Z7076,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3784,Z7303,Z141⟩,⟨Z984,(R (R Z4869 u12 12) u76 76),Z984,Z984⟩,⟨Z1789,(R Z5640 u120 120),Z1789,Z1789⟩,⟨(R u116 Z2648 116),Z6660,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4092,Z7582,(R u7 Z340 7)⟩,⟨Z1201,(R Z5048 u120 120),Z1201,Z1201⟩,⟨Z1957,(R Z5831 u127 127),Z1957,Z1957⟩,⟨(R u121 Z2964 121),Z6808,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z620,(R Z4648 u127 127),Z620,Z620⟩,⟨Z1387,(R (R Z5186 u84 84) u127 127),Z1387,Z1387⟩,⟨Z2180,Z6060,Z2180,Z2180⟩,⟨Z3372,Z6925,Z3372,Z3372⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4792 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u64 Z1616 64),(R Z5427 u117 117),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2346,Z6352,Z2346,Z2346⟩,⟨Z3577,Z7100,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7175,(R u65 Z21 65)⟩,⟨Z866,(R (R Z4813 u12 12) u76 76),Z866,Z866⟩,⟨(R u1 Z1678 1),(R Z5499 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2426,Z6436,Z2426,Z2426⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,Z7404,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z4892 u12 12) u76 76),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u104 Z1845 104),(R Z5686 u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6735,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4218,Z7633,(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R Z5089 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5862 u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u116 Z3105 116),Z6838,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z680,(R (R Z4739 u12 12) u76 76),Z680,Z680⟩,⟨Z1433,Z5242,Z1433,Z1433⟩,⟨(R Z2237 u111 111),Z6144,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3430,Z6982,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z7218,(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R (R (R Z4835 u12 12) u76 76) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1727,(R Z5538 u117 117),Z1727,Z1727⟩,⟨(R u121 Z2542 121),Z6508,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z298,(R (R Z3998 u12 12) u76 76),Z7490,Z298⟩,⟨Z1121,(R (R Z4920 u84 84) u127 127),Z1121,Z1121⟩,⟨(R u116 Z1864 116),(R Z5758 u120 120),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2850,Z6760,Z2850,Z2850⟩⟩,⟨⟨Z486,Z4371,(R Z7709 u111 111),Z486⟩,⟨Z1328,(R (R Z5124 u84 84) u120 120),Z1328,Z1328⟩,⟨(R (R u104 Z2082 104) u120 120),Z5968,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6878 u111 111),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1498 u94 94),(R Z5306 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2264 u12 12),(R Z6224 u111 111),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3501,Z7059,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,(R Z7269 u111 111),(R u65 Z70 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z4856 u12 12) u76 76) u120 120),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1760,(R Z5580 u127 127),Z1760,Z1760⟩,⟨Z2611,(R Z6592 u111 111),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4036 u12 12) u76 76) u117 117),Z7542,(R u71 Z322 71)⟩,⟨Z1182,Z4983,Z1182,Z1182⟩,⟨Z1919,(R Z5798 u117 117),Z1919,Z1919⟩,⟨(R u121 Z2952 121),Z6793,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4603,(R Z7763 u111 111),(R Z540 u76 76)⟩,⟨Z1363,(R (R Z5164 u84 84) u127 127),Z1363,Z1363⟩,⟨Z2151,Z6016,Z2151,Z2151⟩,⟨Z3325,(R Z6898 u111 111),Z3325,Z3325⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4778 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1585,(R Z5402 u127 127),Z1585,Z1585⟩,⟨(R Z2292 u76 76),Z6296,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3546,Z7083,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3792,Z7324,(R Z163 u12 12)⟩,⟨(R Z996 u52 52),(R (R (R Z4873 u12 12) u76 76) u120 120),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1799,(R Z5648 u117 117),Z1799,Z1799⟩,⟨Z2656,Z6700,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z363 71),Z4116,Z7589,(R u71 Z363 71)⟩,⟨Z1207,(R Z5054 u120 120),Z1207,Z1207⟩,⟨(R u104 Z1962 104),(R (R Z5836 u120 120) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6812,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z629,(R Z4699 u120 120),Z629,Z629⟩,⟨Z1391,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1391,Z1391⟩,⟨Z2187,Z6074,Z2187,Z2187⟩,⟨Z3378,Z6933,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1637,Z5436,Z1637,Z1637⟩,⟨(R u126 Z2382 126),Z6368,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3589,Z7114,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43343 ok43343)

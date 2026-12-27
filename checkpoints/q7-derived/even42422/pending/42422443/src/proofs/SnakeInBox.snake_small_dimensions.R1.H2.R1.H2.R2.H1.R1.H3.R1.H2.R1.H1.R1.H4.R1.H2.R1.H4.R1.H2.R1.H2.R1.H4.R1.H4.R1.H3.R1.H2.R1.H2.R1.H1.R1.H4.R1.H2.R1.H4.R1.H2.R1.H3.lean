import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s22666 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105562780467216) (lf 57349) (lf 57349)) (node (lf 1515657) (lf 1004417075240370184) (lf 1515657) (lf 1515657)) (node (lf 16174948497) (lf 9002893894868871446548) (lf 16174948497) (lf 16174948497)) (lf 3162371)) (node (node (lf 1138699) (lf 8322285596) (lf 1138699) (lf 1138699)) (node (lf 7583670289) (lf 972882534013272102) (lf 7583670289) (lf 7583670289)) (node (lf 778319) (lf 9002812842170206535722) (lf 778319) (lf 778319)) (lf 3178821)) (node (node (lf 3422724115) (lf 8855256906177794457646) (lf 3422724115) (lf 3422724115)) (node (lf 35738222026781) (lf 6272631650169745866760) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040943787) (lf 9002920942854914785348) (lf 16040943787) (lf 16040943787)) (lf 3539325)) (node (node (lf 270359) (lf 16107044960) (lf 270359) (lf 270359)) (node (lf 44535120453701) (lf 7969732107153134878732) (lf 44535120453701) (lf 44535120453701)) (lf 16712130775) (lf 16107462768))) (node (node (node (lf 1204363) (lf 864770299735310352) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 1004411577950584844) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728709) (lf 7969741127546529169444) (lf 1728709) (lf 1728709)) (lf 3326221)) (node (node (lf 1155085) (lf 117659287601196) (lf 1155085) (lf 1155085)) (node (lf 1089971177395601554) (lf 1098976173398679602) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990885) (lf 7674692309255023198258) (lf 1990885) (lf 1990885)) (lf 3342667)) (node (node (lf 1243008891726479364) (lf 927837189072076846) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 532543) (lf 7969759126551875895304) (lf 532543) (lf 532543)) (lf 7449927727) (lf 107212047974416)) (node (node (lf 8191210140627507527822) (lf 927841585239539766) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328513094792527882) (lf 7748461250260765179916) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712130745) (lf 927847087293972544))) (node (node (node (lf 13221568645) (lf 9150666003643397701648) (lf 13221568645) (lf 13221568645)) (node (lf 368677) (lf 1004417076045676564) (lf 368677) (lf 368677)) (node (lf 1098997070428668052) (lf 7674692301558441803812) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3260709)) (node (node (lf 5301723143) (lf 8855301941074556616748) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651826838) (lf 1004417079266902084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852564517) (lf 7305793459875714990136) (lf 7852564517) (lf 7852564517)) (lf 3490139)) (node (node (lf 14563860629) (lf 12214829110) (lf 14563860629) (lf 14563860629)) (node (lf 1153027620231119008) (lf 7305757404690416893960) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16175194321) (lf 878307491996762156)) (node (node (lf 1368227) (lf 927847084676726848) (lf 1368227) (lf 1368227)) (node (lf 114362766885004) (lf 6789140490831622602772) (lf 114362766885004) (lf 114362766885004)) (lf 8658067573) (lf 1080981569252753494))) (node (node (node (lf 11208417415) (lf 786460) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 909832139095752740) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348809) (lf 7969930278730879074340) (lf 53332287348809) (lf 53332287348809)) (lf 3162419)) (node (node (lf 44531361882121) (lf 1080958476085887020) (lf 44531361882121) (lf 44531361882121)) (node (lf 1531963) (lf 1004421478118785104) (lf 1531963) (lf 1531963)) (node (lf 16577781959) (lf 9002983986652628320312) (lf 16577781959) (lf 16577781959)) (lf 3342701)) (node (node (lf 972878685320413320) (lf 14362001480) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1613957) (lf 6051198665889813790732) (lf 1613957) (lf 1613957)) (lf 9224480056519836713138) (lf 878307492130979886)) (node (node (lf 10846928735012479320070) (lf 1117024657037197408) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1712209) (lf 7453313349478921994260) (lf 1712209) (lf 1712209)) (lf 1958111) (lf 7084324422609508073488)))) (node (node (node (node (lf 90119) (lf 9664462864) (lf 90119) (lf 90119)) (node (lf 58827831861259) (lf 1098983321566609416) (lf 58827831861259) (lf 58827831861259)) (node (lf 12470404365078690807826) (lf 7748542319452104507412) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3293443)) (node (node (lf 5033271307) (lf 6715398563727063498796) (lf 5033271307) (lf 5033271307)) (node (lf 1369155863667114000) (lf 1004410480452206634) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 12987084341976450662432) (lf 7231970447087142141994) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3293509)) (node (node (lf 10403094675) (lf 864786790799114286) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860061) (lf 7231862342004387381256) (lf 68723570860061) (lf 68723570860061)) (node (lf 1126030764498567338) (lf 7969939303522319876164) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3441023)) (node (node (lf 1319055) (lf 16107143280) (lf 1319055) (lf 1319055)) (node (lf 44535120453641) (lf 7674593209172499939340) (lf 44535120453641) (lf 44535120453641)) (lf 16577781975) (lf 16644333688))) (node (node (node (lf 872488965) (lf 963849490866438160) (lf 872488965) (lf 872488965)) (node (lf 8633913991695749628042) (lf 1004421473555382284) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14161584277) (lf 7674611236765148987428) (lf 14161584277) (lf 14161584277)) (lf 3293461)) (node (node (lf 9887652997286160605194) (lf 11543740460) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 31339772796967) (lf 1004421476508172344) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 9002893911361545863218) (lf 1990887) (lf 1990887)) (lf 3211601)) (node (node (lf 1237015) (lf 1080959575597514798) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 7305712368694143107080) (lf 1581247) (lf 1581247)) (lf 16175194319) (lf 89619862126608)) (node (node (lf 6509830173) (lf 864793389479493690) (lf 6509830173) (lf 6509830173)) (node (lf 129206509461643) (lf 7305757406889440149516) (lf 129206509461643) (lf 129206509461643)) (lf 17249018073) (lf 105564055797824))) (node (node (node (lf 11074183301) (lf 11677319196) (lf 11074183301) (lf 11074183301)) (node (lf 3020201997) (lf 860278799299035172) (lf 3020201997) (lf 3020201997)) (node (lf 65426781003799) (lf 7674728330355460833316) (lf 65426781003799) (lf 65426781003799)) (lf 3211559)) (node (node (lf 11745239183) (lf 94564443029548) (lf 11745239183) (lf 11745239183)) (node (lf 171528109367350) (lf 1004421477313478724) (lf 171528109367350) (lf 171528109367350)) (node (lf 1876133) (lf 7453376419664914595896) (lf 1876133) (lf 1876133)) (lf 3408225)) (node (node (lf 10805747849) (lf 131953878499386) (lf 10805747849) (lf 10805747849)) (node (lf 614467) (lf 7969840191345168711688) (lf 614467) (lf 614467)) (lf 7852679251) (lf 963877534184423468)) (node (node (lf 1315075282931302404) (lf 1116998268757999680) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 100949364644900102929465358) (lf 7674584206371291693076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1056879) (lf 131952334995552))) (node (node (node (lf 1122313) (lf 864791188308672540) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260774) (lf 945860936114782244) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711885015) (lf 9002812839971183280166) (lf 16711885015) (lf 16711885015)) (lf 3424567)) (node (node (lf 5436088337) (lf 102266258800686) (lf 5436088337) (lf 5436088337)) (node (lf 103916399648939) (lf 5460866824533992112136) (lf 103916399648939) (lf 103916399648939)) (node (lf 2040039) (lf 7969876248729490063420) (lf 2040039) (lf 2040039)) (lf 3277173)) (node (node (lf 6107127827) (lf 16643981384) (lf 6107127827) (lf 6107127827)) (node (lf 56630687899719) (lf 7674512144379207122956) (lf 56630687899719) (lf 56630687899719)) (lf 1675405039932162148) (lf 1116999921649516590)) (node (node (lf 12282355879) (lf 860264503768612872) (lf 12282355879) (lf 12282355879)) (node (lf 62128917192783) (lf 9002839851673342902292) (lf 62128917192783) (lf 62128917192783)) (lf 8658067577) (lf 774698307187736592)))) (node (node (node (node (lf 1106053) (lf 7084369458605781860368) (lf 1106053) (lf 1106053)) (node (lf 96218878664843) (lf 1004392886252634124) (lf 96218878664843) (lf 96218878664843)) (node (lf 14430134419) (lf 7969930269934786052116) (lf 14430134419) (lf 14430134419)) (lf 3227913)) (node (node (lf 11476770955) (lf 783720899605282860) (lf 11476770955) (lf 11476770955)) (node (lf 11289920813158002606098) (lf 1098983323848310826) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 876645) (lf 7674737340853250474026) (lf 876645) (lf 876645)) (lf 3260743)) (node (node (lf 14161207443) (lf 9150449847353957941294) (lf 14161207443) (lf 14161207443)) (node (lf 68723570745373) (lf 7969732104954111623176) (lf 68723570745373) (lf 68723570745373)) (node (lf 1639378441600843820) (lf 7748569368537659473990) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 878296495001272336)) (node (node (lf 1269903) (lf 7600923349557583544374) (lf 1269903) (lf 1269903)) (node (lf 48933166948361) (lf 7674611223571009454092) (lf 48933166948361) (lf 48933166948361)) (lf 2039929) (lf 1015875))) (node (node (node (lf 1409392645) (lf 927820694518611984) (lf 1409392645) (lf 1409392645)) (node (lf 3020251149) (lf 860278798225293332) (lf 3020251149) (lf 3020251149)) (node (lf 1777813) (lf 7305739405685070168100) (lf 1777813) (lf 1777813)) (lf 3490077)) (node (node (lf 11610988683) (lf 819749696624312364) (lf 11610988683) (lf 11610988683)) (node (lf 65424633258007) (lf 972882535489667132) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925315) (lf 9002947954557074407474) (lf 1925315) (lf 1925315)) (lf 3227987)) (node (node (lf 1499287) (lf 1080959576402952238) (lf 1499287) (lf 1499287)) (node (lf 1581121) (lf 7231952413996934955016) (lf 1581121) (lf 1581121)) (lf 16040911055) (lf 1116982327450206224)) (node (node (lf 1319057) (lf 927847081589669952) (lf 1319057) (lf 1319057)) (node (lf 14027415693) (lf 7969876222341210996748) (lf 14027415693) (lf 14027415693)) (lf 8389615675) (lf 1116999922857476160))) (node (node (node (lf 2617319431) (lf 1080959575597105180) (lf 2617319431) (lf 2617319431)) (node (lf 103915460059277) (lf 860285396368900132) (lf 103915460059277) (lf 103915460059277)) (node (lf 135804250415303) (lf 7453376408669798318116) (lf 135804250415303) (lf 135804250415303)) (lf 3162411)) (node (node (lf 11745222791) (lf 7896134299634698403884) (lf 11745222791) (lf 11745222791)) (node (lf 12953526455) (lf 1004418178912763974) (lf 12953526455) (lf 12953526455)) (node (lf 7986798631) (lf 7674755362948341383224) (lf 7986798631) (lf 7986798631)) (lf 3514795)) (node (node (lf 14564139157) (lf 113262583201856) (lf 14564139157) (lf 14564139157)) (node (lf 1663171) (lf 7748515291257270468616) (lf 1663171) (lf 1663171)) (lf 16577896691) (lf 1080958479508570156)) (node (node (lf 10773348923200854310916) (lf 113256140750920) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 131405666967751) (lf 7969741118750436147220) (lf 131405666967751) (lf 131405666967751)) (lf 2105583) (lf 9663905808))) (node (node (node (lf 9740205138888510980100) (lf 105557948629020) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362461229) (lf 1098983323445657636) (lf 4362461229) (lf 4362461229)) (node (lf 67626072629275) (lf 7969822193439333613606) (lf 67626072629275) (lf 67626072629275)) (lf 3506491)) (node (node (lf 114908697043081) (lf 117659421818926) (lf 114908697043081) (lf 114908697043081)) (node (lf 138001394393259) (lf 7674476113383164837896) (lf 138001394393259) (lf 138001394393259)) (node (lf 136355549855972) (lf 7969930291925018607676) (lf 136355549855972) (lf 136355549855972)) (lf 3424633)) (node (node (lf 12550627467) (lf 131955220676686) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 6272631652368769122316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 136355885498596) (lf 13087801408)) (node (node (lf 8486322024707295297670) (lf 1004392885984198664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750363153) (lf 7674692292762348781588) (lf 53331750363153) (lf 53331750363153)) (lf 8658034801) (lf 6715398548333900709904)))) (node (node (node (node (lf 1138823) (lf 8855256889685120040976) (lf 1138823) (lf 1138823)) (node (lf 129204227498123) (lf 860288693293219852) (lf 129204227498123) (lf 129204227498123)) (node (lf 1777875) (lf 6789149506826970382372) (lf 1777875) (lf 1777875)) (lf 3195149)) (node (node (lf 11476885643) (lf 102266124582956) (lf 11476885643) (lf 11476885643)) (node (lf 133602945163411) (lf 1004417078058942514) (lf 133602945163411) (lf 133602945163411)) (node (lf 942187) (lf 6936804531906789441586) (lf 942187) (lf 942187)) (lf 3457353)) (node (node (lf 7748434236364146507923) (lf 1080959575597318190) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886450362) (lf 7969741112153366380552) (lf 12886450362) (lf 12886450362)) (node (lf 7584211047) (lf 7748569370736682729546) (lf 7584211047) (lf 7584211047)) (lf 9664225296)) (node (node (lf 1564823) (lf 9150449851752004452406) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 7231952416195958210572) (lf 1663051) (lf 1663051)) (lf 113643749955258445950812216) (lf 1080971125167358006))) (node (node (node (lf 4630683653) (lf 963849491537641488) (lf 4630683653) (lf 4630683653)) (node (lf 4094009387) (lf 860290892853379092) (lf 4094009387) (lf 4094009387)) (node (lf 2007237) (lf 9002839860469435924516) (lf 2007237) (lf 2007237)) (lf 3522847)) (node (node (lf 774698310208405636) (lf 7600923344060025405484) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135801968418983) (lf 909834889686761540) (lf 135801968418983) (lf 135801968418983)) (node (lf 958565) (lf 7453331383668640809016) (lf 958565) (lf 958565)) (lf 3424599)) (node (node (lf 12282159239) (lf 12214403126) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 7748461248061741924360) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1974385) (lf 11544059948)) (node (node (lf 319523) (lf 1116998268757803072) (lf 319523) (lf 319523)) (node (lf 1712325) (lf 7969903243938975268876) (lf 1712325) (lf 1712325)) (lf 138004951548090) (lf 113260637192270))) (node (node (node (lf 10134560903) (lf 12885426204) (lf 10134560903) (lf 10134560903)) (node (lf 103365704237196) (lf 882810541331480612) (lf 103365704237196) (lf 103365704237196)) (node (lf 9076798002144061571222) (lf 7748542328248197529636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211569)) (node (node (lf 1187857) (lf 963864884700430380) (lf 1187857) (lf 1187857)) (node (lf 1581241) (lf 1099000917913403462) (lf 1581241) (lf 1581241)) (node (lf 1892551) (lf 7748569360841078079544) (lf 1892551) (lf 1892551)) (lf 3342691)) (node (node (lf 972865490509791368) (lf 131954281152576) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1459205866317692932) (lf 7969885227341442498568) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 16577880243) (lf 107213927448620)) (node (node (lf 1368103) (lf 136347495694408) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 9002812830075578630164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056431) (lf 79171279880208))) (node (node (node (lf 1122439) (lf 131948912115740) (lf 1122439) (lf 1122439)) (node (lf 7583834159) (lf 860290894061338662) (lf 7583834159) (lf 7583834159)) (node (lf 1826911) (lf 7969876236634862157862) (lf 1826911) (lf 1826911)) (lf 3440961)) (node (node (lf 936836693155233932) (lf 11677958190) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9224227824150619963546) (lf 6936642379230459625480) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876619) (lf 9002902928456405270596) (lf 876619) (lf 876619)) (lf 3187075)) (node (node (lf 85835946946058649289785356) (lf 131955757547606) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 963883583311200390) (lf 7231862344203410636812) (lf 963883583311200390) (lf 963883583311200390)) (lf 8121147479) (lf 14362894422)) (node (node (lf 1368201) (lf 882810539452432392) (lf 1368201) (lf 1368201)) (node (lf 12396716473473078771728) (lf 7453367392674450538516) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 8657838145) (lf 8855220860888101011472))))) (node (node (node (node (node (lf 90117) (lf 9664266256) (lf 90117) (lf 90117)) (node (lf 101166211170440) (lf 1004418174752014344) (lf 101166211170440) (lf 101166211170440)) (node (lf 131955422773392) (lf 7674737328758622568468) (lf 131955422773392) (lf 131955422773392)) (lf 3187075)) (node (node (lf 1006739467) (lf 1117024657037197340) (lf 1006739467) (lf 1006739467)) (node (lf 7583834129) (lf 1098983323579875366) (lf 7583834129) (lf 7583834129)) (node (lf 1827031) (lf 7231952432688632627242) (lf 1827031) (lf 1827031)) (lf 3195205)) (node (node (lf 5570207763) (lf 9150404811357684154414) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311931) (lf 6567779555349635563528) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846250187) (lf 7748569367438147846212) (lf 16846250187) (lf 16846250187)) (lf 3359103)) (node (node (lf 86441664369572614215221262) (lf 16643981408) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933166964805) (lf 9002749775282748817420) (lf 48933166964805) (lf 48933166964805)) (lf 16712130743) (lf 16107044931))) (node (node (node (lf 1597579) (lf 8855301925681393827856) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810658) (lf 1004413776973873164) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 2007251) (lf 6789167521225479897124) (lf 2007251) (lf 2007251)) (lf 3457297)) (node (node (lf 15944059559941) (lf 11543511084) (lf 15944059559941) (lf 15944059559941)) (node (lf 1089973376418857106) (lf 860290895269298232) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1876163) (lf 9002857882564526833714) (lf 1876163) (lf 1876163)) (lf 3359055)) (node (node (lf 151734483853316) (lf 963865984212058158) (lf 151734483853316) (lf 151734483853316)) (node (lf 516155) (lf 6789203534629336137736) (lf 516155) (lf 516155)) (lf 7449731119) (lf 927831143100301328)) (node (node (lf 1318945) (lf 8855401025763917086774) (lf 1318945) (lf 1318945)) (node (lf 12175328519691862294538) (lf 7969822179145682452492) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 17249018101) (lf 927848738507571264))) (node (node (node (lf 10000375941) (lf 1116971880747565072) (lf 10000375941) (lf 10000375941)) (node (lf 499757) (lf 1004418175557320724) (lf 499757) (lf 499757)) (node (lf 1761367) (lf 7969840206738331500580) (lf 1761367) (lf 1761367)) (lf 3309861)) (node (node (lf 5301985295) (lf 9150449846254446313516) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 945863686705791044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778560549) (lf 7674728341350577111096) (lf 6778560549) (lf 6778560549)) (lf 3539291)) (node (node (lf 12416376969) (lf 105565599039546) (lf 12416376969) (lf 12416376969)) (node (lf 1597507) (lf 7453331357280361742344) (lf 1597507) (lf 1597507)) (lf 17248952529) (lf 94568939323436)) (node (node (lf 1400995) (lf 963875879816708160) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 6936714443421567451156) (lf 1695823) (lf 1695823)) (lf 8389566525) (lf 1080981571400237142))) (node (node (node (lf 13355901063) (lf 16107044892) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 1004413778584485924) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526963769431) (lf 9002947946860493013028) (lf 66526963769431) (lf 66526963769431)) (lf 3195187)) (node (node (lf 5435957261) (lf 1116987273641721900) (lf 5435957261) (lf 5435957261)) (node (lf 33539064487979) (lf 1099000918584492112) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577781927) (lf 7305793462074738245692) (lf 16577781927) (lf 16577781927)) (lf 3285391)) (node (node (lf 1269787) (lf 737352) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 6789068428839538032652) (lf 1630279) (lf 1630279)) (lf 2007157) (lf 107214061240366)) (node (node (lf 10847144912193109418018) (lf 1117024657305698416) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 53331750412361) (lf 7674674278363839266836) (lf 53331750412361) (lf 53331750412361)) (lf 1958079) (lf 774698305577123856)))) (node (node (node (node (lf 155655) (lf 131951059927056) (lf 155655) (lf 155655)) (node (lf 90068884478223274941366282) (lf 1099000913752653832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470512451469747699730) (lf 7969903248337021779988) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3318163)) (node (node (lf 5033517067) (lf 6862972516317008347180) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 909832139498405930) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450596896) (lf 7674692304856976687146) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3342661)) (node (node (lf 12013707411) (lf 7600923345159537033262) (lf 12013707411) (lf 12013707411)) (node (lf 35738221912093) (lf 7305649318299359805448) (lf 35738221912093) (lf 35738221912093)) (node (lf 8389533797) (lf 9002956971651933814852) (lf 8389533797) (lf 8389533797)) (lf 3506559)) (node (node (lf 1564833) (lf 16644014200) (lf 1564833) (lf 1564833)) (node (lf 48933166964745) (lf 6789167508031340363788) (lf 48933166964745) (lf 48933166964745)) (lf 16577781943) (lf 16643981379))) (node (node (node (lf 1409359877) (lf 79171280240656) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 1098983321835044876) (lf 1417261) (lf 1417261)) (node (lf 16443400341) (lf 7969759141945038684196) (lf 16443400341) (lf 16443400341)) (lf 3326229)) (node (node (lf 9887652997285959254020) (lf 7084369473998944649260) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339772796951) (lf 1098983324787834936) (lf 31339772796951) (lf 31339772796951)) (node (lf 1892547) (lf 7969885250431186681906) (lf 1892547) (lf 1892547)) (lf 3244369)) (node (node (lf 5838921751) (lf 1116988373153349678) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 7969795155348894924808) (lf 1564859) (lf 1564859)) (lf 16175194287) (lf 107212048171024)) (node (node (lf 4362346513) (lf 9150449853951027707962) (lf 4362346513) (lf 4362346513)) (node (lf 1053955576127045770) (lf 7674692288364302270476) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 17249018041) (lf 107215269396544))) (node (node (node (lf 13221798021) (lf 819750793317302300) (lf 13221798021) (lf 13221798021)) (node (lf 4094009357) (lf 1004393987374891044) (lf 4094009357) (lf 4094009357)) (node (lf 103367511432038939215151126) (lf 7748515306650433257508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227943)) (node (node (lf 13892722831) (lf 1080958476085690412) (lf 13892722831) (lf 13892722831)) (node (lf 1405189058732695606) (lf 1098986074036666436) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16443547813) (lf 7674737348549831868472) (lf 16443547813) (lf 16443547813)) (lf 3440993)) (node (node (lf 14563942549) (lf 136351925076026) (lf 14563942549) (lf 14563942549)) (node (lf 680003) (lf 9002857859474782650376) (lf 680003) (lf 680003)) (lf 7852679219) (lf 107213927170092)) (node (node (lf 1315106069726666786) (lf 105561438552128) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 100949364644900102929432590) (lf 9002749779680795328532) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 115457138689183988937637950) (lf 131954482479200))) (node (node (node (lf 40133315338245) (lf 1080963973643681820) (lf 40133315338245) (lf 40133315338245)) (node (lf 1071961176664260750) (lf 1004418176631062564) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1777879) (lf 6936804525309719674918) (lf 1777879) (lf 1777879)) (lf 3178809)) (node (node (lf 82209907356971112272592904) (lf 105564793733166) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 103916399648923) (lf 6051162634893771505672) (lf 103916399648923) (lf 103916399648923)) (node (lf 1974501) (lf 7674737350748855124028) (lf 1974501) (lf 1974501)) (lf 3309941)) (node (node (lf 3959644171) (lf 1015880) (lf 3959644171) (lf 3959644171)) (node (lf 47833655336967) (lf 7748299120674179547148) (lf 47833655336967) (lf 47833655336967)) (lf 1675407238955417700) (lf 13087719478)) (node (node (lf 11745419399) (lf 1004379691844468744) (lf 11745419399) (lf 11745419399)) (node (lf 53331750412305) (lf 7231970434992514236436) (lf 53331750412305) (lf 53331750412305)) (lf 8658067569) (lf 8855211853688846254096)))) (node (node (node (node (lf 1138821) (lf 819734301850910736) (lf 1138821) (lf 1138821)) (node (lf 129204361732267) (lf 860280996711710732) (lf 129204361732267) (lf 129204361732267)) (node (lf 16309182611) (lf 9002947938064399990804) (lf 16309182611) (lf 16309182611)) (lf 3293449)) (node (node (lf 13624254603) (lf 8855220876281263800364) (lf 13624254603) (lf 13624254603)) (node (lf 11289920815357025861650) (lf 882810542271004722) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 942181) (lf 7969885246033140170794) (lf 942181) (lf 942181)) (lf 3293511)) (node (node (lf 12013756563) (lf 927837185985019950) (lf 12013756563) (lf 12013756563)) (node (lf 106115557187757) (lf 9002749773083725561864) (lf 106115557187757) (lf 106115557187757)) (node (lf 1639378441198141484) (lf 7969930297422576746566) (lf 1639378441198141484) (lf 1639378441198141484)) (lf 878297594512916496)) (node (node (lf 1564827) (lf 7896071254737473241142) (lf 1564827) (lf 1564827)) (node (lf 48933703852041) (lf 7231925394598193938444) (lf 48933703852041) (lf 48933703852041)) (lf 66528440393785) (lf 1597564))) (node (node (node (lf 2483134469) (lf 8855364976076177129488) (lf 2483134469) (lf 2483134469)) (node (lf 368683) (lf 860280997248581652) (lf 368683) (lf 368683)) (node (lf 16443449541) (lf 7453313358275015016484) (lf 16443449541) (lf 16443449541)) (lf 3522845)) (node (node (lf 9731940485) (lf 8855256905078282829868) (lf 9731940485) (lf 9731940485)) (node (lf 93696104730989123407855638) (lf 1098983325056270396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990851) (lf 9002983983354093436978) (lf 1990851) (lf 1990851)) (lf 3277139)) (node (node (lf 1761431) (lf 1116988373421981742) (lf 1761431) (lf 1761431)) (node (lf 4362575929) (lf 7305739390291907379208) (lf 4362575929) (lf 4362575929)) (lf 16040911023) (lf 1116999919636250640)) (node (node (lf 1581217) (lf 963875879145504832) (lf 1581217) (lf 1581217)) (node (lf 1663173) (lf 9002893890470824935436) (lf 1663173) (lf 1663173)) (lf 8255135803) (lf 105564056027200))) (node (node (node (lf 4764803079) (lf 1116988373152940060) (lf 4764803079) (lf 4764803079)) (node (lf 103915460010125) (lf 1004400584444756004) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311441649815) (lf 7674737337554715590692) (lf 119311441649815) (lf 119311441649815)) (lf 3244331)) (node (node (lf 13892706439) (lf 927836087681400876) (lf 13892706439) (lf 13892706439)) (node (lf 1515703) (lf 972886383981690950) (lf 1515703) (lf 1515703)) (node (lf 6912794663) (lf 7748542339243313807416) (lf 6912794663) (lf 6912794663)) (lf 3539297)) (node (node (lf 14563942537) (lf 117660629778496) (lf 14563942537) (lf 14563942537)) (node (lf 1728707) (lf 7969876220142187741192) (lf 1728707) (lf 1728707)) (lf 16846332147) (lf 1080971124496269356)) (node (node (lf 11611185285) (lf 1080977167783411784) (lf 11611185285) (lf 11611185285)) (node (lf 114912858267791) (lf 9002758786880050085908) (lf 114912858267791) (lf 114912858267791)) (lf 2105567) (lf 864770297587531792))) (node (node (node (lf 1188989884648439812) (lf 927847081589604380) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3154485265) (lf 1099000915631702052) (lf 3154485265) (lf 3154485265)) (node (lf 12765696389844703002650) (lf 7231970444888118886438) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3522875)) (node (node (lf 114909770817677) (lf 11677728814) (lf 114909770817677) (lf 114909770817677)) (node (lf 138001260109995) (lf 7969624018563054534664) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925227) (lf 7674737355146901635140) (lf 1925227) (lf 1925227)) (lf 3449251)) (node (node (lf 102264984453258) (lf 136353267253326) (lf 102264984453258) (lf 102264984453258)) (node (lf 127008023109831) (lf 6567779557548658819084) (lf 127008023109831) (lf 127008023109831)) (lf 2023543) (lf 589859)) (node (node (lf 1368229) (lf 860278797419986952) (lf 1368229) (lf 1368229)) (node (lf 62127843385361) (lf 7969840197942238478356) (lf 62127843385361) (lf 62127843385361)) (lf 8658034785) (lf 7084333429808762830864)))) (node (node (node (node (lf 1204359) (lf 864770298124697616) (lf 1204359) (lf 1204359)) (node (lf 102816082649227) (lf 860290892316508172) (lf 102816082649227) (lf 102816082649227)) (node (lf 14564352197) (lf 6936723459416915230756) (lf 14564352197) (lf 14564352197)) (lf 3244301)) (node (node (lf 13624369291) (lf 105564659515436) (lf 13624369291) (lf 13624369291)) (node (lf 133603213598867) (lf 972882534818578482) (lf 133603213598867) (lf 133603213598867)) (node (lf 106994141370981130044981282) (lf 7231952437086679138354) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490121)) (node (node (lf 1220629) (lf 1116988373153153070) (lf 1220629) (lf 1220629)) (node (lf 12685099180) (lf 6789167505832317108232) (lf 12685099180) (lf 12685099180)) (node (lf 7584211023) (lf 7969930299621600002122) (lf 7584211023) (lf 7584211023)) (lf 13087408144)) (node (node (lf 1826967) (lf 864791192335286326) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 7305739392490930634764) (lf 58829979639883) (lf 58829979639883)) (lf 13872528070710259286072) (lf 1080966176089964602))) (node (node (node (lf 4630814725) (lf 9150548910053085855760) (lf 4630814725) (lf 4630814725)) (node (lf 3020251149) (lf 882810540257738772) (lf 3020251149) (lf 3020251149)) (node (lf 1613973) (lf 7231970443788607258660) (lf 1613973) (lf 1613973)) (lf 3178789)) (node (node (lf 3154255887) (lf 7896071249239915102252) (lf 3154255887) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 1004413780731969604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 827461) (lf 7674692312553558081592) (lf 827461) (lf 827461)) (lf 3473751)) (node (node (lf 14429642887) (lf 12214599734) (lf 14429642887) (lf 14429642887)) (node (lf 869299194305118368) (lf 7969822176946659196936) (lf 869299194305118368) (lf 869299194305118368)) (lf 925807) (lf 13087637548)) (node (node (lf 352291) (lf 7896134310629814681664) (lf 352291) (lf 352291)) (node (lf 14027366541) (lf 7748569336651822268428) (lf 14027366541) (lf 14027366541)) (lf 8389615733) (lf 113262784675918))) (node (node (node (lf 13355786375) (lf 589852) (lf 13355786375) (lf 13355786375)) (node (lf 103365704188044) (lf 1004410480049553444) (lf 103365704188044) (lf 103365704188044)) (node (lf 9076798002144061472918) (lf 7969903257133114802212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244337)) (node (node (lf 1140973581) (lf 8855401020266358947884) (lf 1140973581) (lf 1140973581)) (node (lf 16711688377) (lf 972888583004946506) (lf 16711688377) (lf 16711688377)) (node (lf 1892519) (lf 7969930289725995352120) (lf 1892519) (lf 1892519)) (lf 3178861)) (node (node (lf 972878685320429716) (lf 136352327729216) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11953940559313576148996) (lf 7969903241739952013320) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16846315731) (lf 11678277678)) (node (node (lf 56628540203047) (lf 1080977167783559246) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125297806) (lf 6936804515414115024916) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023663) (lf 6420241635954756255760))) (node (node (node (lf 9731907717) (lf 1080977167783411740) (lf 9731907717) (lf 9731907717)) (node (lf 7583686673) (lf 882810541465698342) (lf 7583686673) (lf 7583686673)) (node (lf 794719) (lf 7969885243834116915238) (lf 794719) (lf 794719)) (lf 3506497)) (node (node (lf 936836693155233928) (lf 6863008546213539004462) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9224227823600260169882) (lf 7231790284410349322248) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876587) (lf 7674755369545411149892) (lf 876587) (lf 876587)) (lf 3219847)) (node (node (lf 10478020867438799962132) (lf 14362312790) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1035941177349128326) (lf 7305649320498383061004) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147447) (lf 1597530)) (node (node (lf 12416491657) (lf 1004410478170505224) (lf 12416491657) (lf 12416491657)) (node (lf 16174948559) (lf 7674728321559367811092) (lf 16174948559) (lf 16174948559)) (lf 17249018097) (lf 9150368766067990708240))))) (node (node (node (node (node (lf 155653) (lf 113259361976336) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 972882532000006152) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 7969885233938512265236) (lf 1728595) (lf 1728595)) (lf 3219847)) (node (node (lf 1812045835) (lf 136347764326428) (lf 1812045835) (lf 1812045835)) (node (lf 1369155863667130412) (lf 860290894329774122) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1827023) (lf 7674674290458467172394) (lf 1827023) (lf 1827023)) (lf 3227973)) (node (node (lf 5570453523) (lf 819750798014988334) (lf 5570453523) (lf 5570453523)) (node (lf 33539064438813) (lf 6789140484234552836104) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846250155) (lf 7969930296323065118788) (lf 16846250155) (lf 16846250155)) (lf 3383707)) (node (node (lf 1319067) (lf 1015904) (lf 1319067) (lf 1319067)) (node (lf 40136939708425) (lf 6789149493632830849036) (lf 40136939708425) (lf 40136939708425)) (lf 16577880279) (lf 16107724912))) (node (node (node (lf 1597587) (lf 9150449830861283524624) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 1004417075508805644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728661) (lf 6936741473815424745508) (lf 1728661) (lf 1728661)) (lf 3178773)) (node (node (lf 24740957921293) (lf 131952938975276) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061901273685835922) (lf 882810542673657912) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1876131) (lf 7674728338052042227762) (lf 1876131) (lf 1876131)) (lf 3440975)) (node (node (lf 1220755) (lf 9150548926545760272430) (lf 1220755) (lf 1220755)) (node (lf 516151) (lf 6936777487219280986120) (lf 516151) (lf 516151)) (lf 16175194347) (lf 927848735286345744)) (node (node (lf 2214830097) (lf 1080963973644025910) (lf 2214830097) (lf 2214830097)) (node (lf 15772278987) (lf 9002839847275296391180) (lf 15772278987) (lf 15772278987)) (lf 16712114393) (lf 963875884313002048))) (node (node (node (lf 11074117765) (lf 11543085084) (lf 11074117765) (lf 11074117765)) (node (lf 368653) (lf 972882532805312532) (lf 368653) (lf 368653)) (node (lf 48934106587207) (lf 7305793448880598712356) (lf 48934106587207) (lf 48934106587207)) (lf 3326245)) (node (node (lf 9731956875) (lf 927836086473392172) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 1004418178778546244) (lf 1515577) (lf 1515577)) (node (lf 2007269) (lf 7969876246530466807864) (lf 2007269) (lf 2007269)) (lf 3318163)) (node (node (lf 14563860617) (lf 12482838586) (lf 14563860617) (lf 14563860617)) (node (lf 565315) (lf 7674692286165279014920) (lf 565315) (lf 565315)) (lf 140753663541456) (lf 107213927022636)) (node (node (lf 1466531) (lf 9150548936441364922432) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 7231862348601457147924) (lf 44535523139655) (lf 44535523139655)) (lf 14020102025499227619388) (lf 117660831416406))) (node (node (node (lf 13356032135) (lf 16643981340) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 936853736860024868) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526426882121) (lf 7969939285930133831716) (lf 66526426882121) (lf 66526426882121)) (lf 3277107)) (node (node (lf 2214731785) (lf 9150666019036560490540) (lf 2214731785) (lf 2214731785)) (node (lf 94905178124558541550665754) (lf 972892981051457618) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15503777959) (lf 7674728343549600366652) (lf 15503777959) (lf 15503777959)) (lf 3482023)) (node (node (lf 3959660571) (lf 786504) (lf 3959660571) (lf 3959660571)) (node (lf 47834058006599) (lf 6936642381429482881036) (lf 47834058006599) (lf 47834058006599)) (lf 13724936103172250681444) (lf 107214061436974)) (node (node (lf 10847144907794593103878) (lf 122608700391487) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62127843434569) (lf 7748461254658811691028) (lf 62127843434569) (lf 62127843434569)) (lf 9445859000902036996286) (lf 7600833256674315042832)))) (node (node (node (node (lf 155659) (lf 136349106503696) (lf 155659) (lf 155659)) (node (lf 90068884532266470469812234) (lf 860268902083624972) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470512453668770955282) (lf 9002920916466635718676) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3326211)) (node (node (lf 9597722763) (lf 7084333445201925619756) (lf 9597722763) (lf 9597722763)) (node (lf 63225878470707) (lf 945860936517435434) (lf 63225878470707) (lf 63225878470707)) (node (lf 106390194929471083827036192) (lf 7674728333653995716650) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3162439)) (node (node (lf 14161191059) (lf 864786792409727022) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311917) (lf 7453223270889304653832) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389533741) (lf 9002983993249698086980) (lf 8389533741) (lf 8389533741)) (lf 3539327)) (node (node (lf 1826977) (lf 7084387493895012302902) (lf 1826977) (lf 1826977)) (node (lf 48933703852101) (lf 6936741460621285212172) (lf 48933703852101) (lf 48933703852101)) (lf 16577650871) (lf 16644595832))) (node (node (node (lf 2483101701) (lf 1080943082922901520) (lf 2483101701) (lf 2483101701)) (node (lf 3020251173) (lf 860277698713649172) (lf 3020251173) (lf 3020251173)) (node (lf 1777861) (lf 9002812838871671652388) (lf 1777861) (lf 1777861)) (lf 3375389)) (node (node (lf 9887652997286160605188) (lf 819749695013699628) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 65424767508531) (lf 882810542942093372) (lf 65424767508531) (lf 65424767508531)) (node (lf 1892515) (lf 9002902918560800620594) (lf 1892515) (lf 1892515)) (lf 3293521)) (node (node (lf 1237139) (lf 95665833902126) (lf 1237139) (lf 1237139)) (node (lf 1564855) (lf 9002812823478508863496) (lf 1564855) (lf 1564855)) (lf 16040943823) (lf 1080953530431176720)) (node (node (lf 6509830161) (lf 102262903668794) (lf 6509830161) (lf 6509830161)) (node (lf 14027415749) (lf 7969840193544191967244) (lf 14027415749) (lf 14027415749)) (lf 9445854497302812229816) (lf 1080969474624847936))) (node (node (node (lf 7231862348606289805445) (lf 95662343831580) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059301) (lf 860280998322323492) (lf 103915460059301) (lf 103915460059301)) (node (lf 103367511432038939215052822) (lf 7969876235535350530084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3260711)) (node (node (lf 11745222795) (lf 1116987273641525292) (lf 11745222795) (lf 11745222795)) (node (lf 171531867521081) (lf 1099000917779185732) (lf 171531867521081) (lf 171531867521081)) (node (lf 15369543845) (lf 7969885253729721565240) (lf 15369543845) (lf 15369543845)) (lf 3473761)) (node (node (lf 12416360585) (lf 12483264570) (lf 12416360585) (lf 12416360585)) (node (lf 1614019) (lf 7305793433487435923464) (lf 1614019) (lf 1614019)) (lf 7986896947) (lf 94568939520044)) (node (node (lf 10773348923200854310916) (lf 9150666030031676768320) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912858300615) (lf 6789149498030877360148) (lf 114912858300615) (lf 114912858300615)) (lf 2105595) (lf 1117024659922944112))) (node (node (node (lf 1188959098322862084) (lf 102261024309276) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1071961176664227982) (lf 972882533879054372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711885015) (lf 7453313359374526644262) (lf 16711885015) (lf 16711885015)) (lf 3277113)) (node (node (lf 114908697059469) (lf 11677532206) (lf 114908697059469) (lf 114908697059469)) (node (lf 138001394393267) (lf 6789032397843495747592) (lf 138001394393267) (lf 138001394393267)) (node (lf 2040037) (lf 7969885255928744820796) (lf 2040037) (lf 2040037)) (lf 3342709)) (node (node (lf 6107389979) (lf 117661569302606) (lf 6107389979) (lf 6107389979)) (node (lf 56630687948871) (lf 7969660049559096819724) (lf 56630687948871) (lf 56630687948871)) (lf 16712114419) (lf 13087752250)) (node (node (lf 12282290311) (lf 1004384089891045384) (lf 12282290311) (lf 12282290311)) (node (lf 62127843434513) (lf 7305757411287486660628) (lf 62127843434513) (lf 62127843434513)) (lf 8658067553) (lf 9150359758868735950864)))) (node (node (node (node (lf 1204357) (lf 7896026197850478526480) (lf 1204357) (lf 1204357)) (node (lf 102815948431499) (lf 1004396184787566604) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605092909203) (lf 7969939277134040809492) (lf 133605092909203) (lf 133605092909203)) (lf 3326217)) (node (node (lf 11476787339) (lf 9150368781461153497132) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 1004410480989077554) (lf 102816619585683) (lf 102816619585683)) (node (lf 876647) (lf 7969930282029413957674) (lf 876647) (lf 876647)) (lf 3342663)) (node (node (lf 14161240211) (lf 963865983540854830) (lf 14161240211) (lf 14161240211)) (node (lf 105565801365676) (lf 6789149491433807593480) (lf 105565801365676) (lf 105565801365676)) (node (lf 1639378441600794668) (lf 7969939304621831503942) (lf 1639378441600794668) (lf 1639378441600794668)) (lf 9663963152)) (node (node (lf 1826971) (lf 864791190456238134) (lf 1826971) (lf 1826971)) (node (lf 12101460473106039095304) (lf 9002812825677532119052) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 66528305946681) (lf 878307492667850806))) (node (node (node (lf 4630618117) (lf 9150512881256066826256) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 860288693830090772) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564237461) (lf 7674674287159932289060) (lf 14564237461) (lf 14564237461)) (lf 3359007)) (node (node (lf 11611021453) (lf 9150404810258172526636) (lf 11611021453) (lf 11611021453)) (node (lf 135802102669491) (lf 891820491177246788) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929278100447367282850) (lf 7231970454783723536440) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342675)) (node (node (lf 12282159251) (lf 102266795671606) (lf 12282159251) (lf 12282159251)) (node (lf 4362543137) (lf 7453313342881852227592) (lf 4362543137) (lf 4362543137)) (lf 16040714415) (lf 1597468)) (node (node (lf 12953329809) (lf 105559559307328) (lf 12953329809) (lf 12953329809)) (node (lf 13624713357) (lf 7674737324360576057356) (lf 13624713357) (lf 13624713357)) (lf 16846315707) (lf 131952334995528))) (node (node (node (lf 4765048839) (lf 12214255644) (lf 4765048839) (lf 4765048839)) (node (lf 103365704237220) (lf 860288694903832612) (lf 103365704237220) (lf 103365704237220)) (node (lf 9076798002144061571270) (lf 7969885242734605287460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309867)) (node (node (lf 13892968591) (lf 8855364991469339918380) (lf 13892968591) (lf 13892968591)) (node (lf 16711622839) (lf 1004421477447696454) (lf 16711622839) (lf 16711622839)) (node (lf 1958119) (lf 7969903268128231079992) (lf 1958119) (lf 1958119)) (lf 3162467)) (node (node (lf 14564139145) (lf 12885639232) (lf 14564139145) (lf 14564139145)) (node (lf 1613893) (lf 9002893888271801679880) (lf 1613893) (lf 1613893)) (lf 16443662515) (lf 1116987276527599660)) (node (node (lf 15369347237) (lf 1117005965339246664) (lf 15369347237) (lf 15369347237)) (node (lf 131405532717255) (lf 6936741465019331723284) (lf 131405532717255) (lf 131405532717255)) (lf 2105535) (lf 79169669267472))) (node (node (node (lf 9731907719) (lf 105559559241756) (lf 9731907719) (lf 9731907719)) (node (lf 7583686701) (lf 860285396503117862) (lf 7583686701) (lf 7583686701)) (node (lf 12765696389844702937114) (lf 7674692302657953431590) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3350935)) (node (node (lf 720655664502898824) (lf 131953073193006) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7010609527555859234970) (lf 6051198663690790535176) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 909419) (lf 7748524331441874059332) (lf 909419) (lf 909419)) (lf 3506553)) (node (node (lf 18143888187405) (lf 13825441870) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393151111) (lf 6789140486433576091660) (lf 118211393151111) (lf 118211393151111)) (lf 8121147507) (lf 1597512)) (node (node (lf 12416508041) (lf 1004400582565707784) (lf 12416508041) (lf 12416508041)) (node (lf 62128917192721) (lf 9002857866071852417044) (lf 62128917192721) (lf 62128917192721)) (lf 8658034753) (lf 783705504831881232)))) (node (node (node (node (lf 1335431) (lf 7600923328666862616592) (lf 1335431) (lf 1335431)) (node (lf 129205167055019) (lf 882810539720867852) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443449555) (lf 7453232293481722200100) (lf 16443449555) (lf 16443449555)) (lf 3260685)) (node (node (lf 13624500363) (lf 11543314476) (lf 13624500363) (lf 13624500363)) (node (lf 837769598262853778) (lf 1098976173398417458) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1892581) (lf 7969822200036403380274) (lf 1892581) (lf 1892581)) (lf 3162443)) (node (node (lf 151734483853330) (lf 95665833705518) (lf 151734483853330) (lf 151734483853330)) (node (lf 12886450348) (lf 6936741458422261956616) (lf 12886450348) (lf 12886450348)) (node (lf 7584210991) (lf 9002956978249003581520) (lf 7584210991) (lf 7584210991)) (lf 878301992559493136)) (node (node (lf 1564815) (lf 927841584031531062) (lf 1564815) (lf 1564815)) (node (lf 50033081278475) (lf 7453313345080875483148) (lf 50033081278475) (lf 50033081278475)) (lf 16712130805) (lf 105564055601216))) (node (node (node (lf 9463472261) (lf 1080943082923098128) (lf 9463472261) (lf 9463472261)) (node (lf 4094009381) (lf 1004410478975811604) (lf 4094009381) (lf 4094009381)) (node (lf 2007189) (lf 7305757420083579682852) (lf 2007189) (lf 2007189)) (lf 3195173)) (node (node (lf 5301739535) (lf 864785692495446060) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 936856480001851455) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 827429) (lf 7969840217733447778360) (lf 827429) (lf 827429)) (lf 3490135)) (node (node (lf 14429905047) (lf 131953610063926) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231151800) (lf 9002839845076273135624) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1056881) (lf 878301994438541356)) (node (node (lf 417827) (lf 927847082797678656) (lf 417827) (lf 417827)) (node (lf 1712269) (lf 7969930265536739541004) (lf 1712269) (lf 1712269)) (lf 68727732084797) (lf 1080977171206242382))) (node (node (node (lf 11208351879) (lf 13825064988) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 891817740586237988) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 9002920925262728740900) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309873)) (node (node (lf 1140973577) (lf 9150548925446248644652) (lf 1140973577) (lf 1140973577)) (node (lf 16711688377) (lf 1004418179583852624) (lf 16711688377) (lf 16711688377)) (node (lf 16040911047) (lf 9002947957855609290808) (lf 16040911047) (lf 16040911047)) (lf 3244397)) (node (node (lf 972878684649324680) (lf 12885917760) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11953940559313576148996) (lf 7969930263337716285448) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16846315699) (lf 13087653934)) (node (node (lf 56628003266567) (lf 1117005965339394126) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092566125265038) (lf 7231952420594004721684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023647) (lf 94567664025616))) (node (node (node (lf 1122437) (lf 1080981565829988380) (lf 1122437) (lf 1122437)) (node (lf 4362444817) (lf 1004410480183771174) (lf 4362444817) (lf 4362444817)) (node (lf 778331) (lf 7748569350945473429542) (lf 778331) (lf 778331)) (lf 3522881)) (node (node (lf 936836693155217544) (lf 7084369475098456277038) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1548349) (lf 7674512142180183867400) (lf 1548349) (lf 1548349)) (node (lf 7181262891) (lf 7748542345840383574084) (lf 7181262891) (lf 7181262891)) (lf 3391869)) (node (node (lf 10478020867438799962124) (lf 786522) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1035945575395639430) (lf 7453223273088327909388) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7986798647) (lf 1597536)) (node (node (lf 1515685) (lf 1004411577682149384) (lf 1515685) (lf 1515685)) (node (lf 14027448465) (lf 7748515297854340235284) (lf 14027448465) (lf 14027448465)) (lf 17249018049) (lf 100065222246416))))) (node (node (node (node (node (lf 286725) (lf 117657408552976) (lf 286725) (lf 286725)) (node (lf 32438747504683) (lf 1004421473286946824) (lf 32438747504683) (lf 32438747504683)) (node (lf 63228026216531) (lf 9002902902068126203924) (lf 63228026216531) (lf 63228026216531)) (lf 3285391)) (node (node (lf 2885787659) (lf 95669054717996) (lf 2885787659) (lf 2885787659)) (node (lf 1369155862459154448) (lf 882810541734133802) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 12987084341976450662480) (lf 7969822195638356869162) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3260741)) (node (node (lf 10134659219) (lf 7896044228741662457902) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860077) (lf 6936714436824497684488) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772246187) (lf 9002947964452679057476) (lf 15772246187) (lf 15772246187)) (lf 3408255)) (node (node (lf 1319063) (lf 136355548954736) (lf 1319063) (lf 1319063)) (node (lf 48933703852103) (lf 6936723446222775697420) (lf 48933703852103) (lf 48933703852103)) (lf 16577880247) (lf 16643981347))) (node (node (node (lf 7158066364012550996100) (lf 927820693310603280) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 972882532268441612) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16443400389) (lf 7231889378995314442276) (lf 16443400389) (lf 16443400389)) (lf 3277077)) (node (node (lf 9887652990688889487364) (lf 136350985551916) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1499191) (lf 972882535221231672) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 7969876243231931924530) (lf 1925351) (lf 1925351)) (lf 3457359)) (node (node (lf 1220741) (lf 95665833852974) (lf 1220741) (lf 1220741)) (node (lf 516143) (lf 7231925392399170682888) (lf 516143) (lf 516143)) (lf 16175194343) (lf 963877532305375248)) (node (node (lf 4362346525) (lf 7600923351756606799930) (lf 4362346525) (lf 4362346525)) (node (lf 13893197963) (lf 7231970430594467725324) (lf 13893197963) (lf 13893197963)) (lf 16712114361) (lf 963877535526600768))) (node (node (node (lf 13221601413) (lf 864785690750451740) (lf 13221601413) (lf 13221601413)) (node (lf 4094009381) (lf 1098983322371915796) (lf 4094009381) (lf 4094009381)) (node (lf 65426915254343) (lf 7453367401470543560740) (lf 65426915254343) (lf 65426915254343)) (lf 3162407)) (node (node (lf 9731956871) (lf 963864884029227052) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023607) (lf 972885277557686335) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876165) (lf 9002893914660080746552) (lf 1876165) (lf 1876165)) (lf 3375457)) (node (node (lf 14564139159) (lf 12483035194) (lf 14564139159) (lf 14564139159)) (node (lf 581699) (lf 7748479262460251439112) (lf 581699) (lf 581699)) (lf 1990771) (lf 927848737165393964)) (node (node (lf 1351717) (lf 1080969471202164800) (lf 1351717) (lf 1351717)) (node (lf 61028331806791) (lf 7453223277486374420500) (lf 61028331806791) (lf 61028331806791)) (lf 1056887) (lf 131954482479194))) (node (node (node (lf 7305658333200028598407) (lf 1015836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855780147877691534) (lf 1004417077119418404) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526963769417) (lf 6936741474914936373286) (lf 66526963769417) (lf 66526963769417)) (lf 3309875)) (node (node (lf 5435957257) (lf 100067235512366) (lf 5435957257) (lf 5435957257)) (node (lf 94905178124558541550600218) (lf 1098997069152944216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1974503) (lf 7748515319844572790844) (lf 1974503) (lf 1974503)) (lf 3178869)) (node (node (lf 6107144219) (lf 16107044936) (lf 6107144219) (lf 6107144219)) (node (lf 56630151028807) (lf 7231790286609372577804) (lf 56630151028807) (lf 56630151028807)) (lf 13724936103172250681444) (lf 1080971124630487086)) (node (node (lf 10847144912192639614982) (lf 118760074371160) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535523123217) (lf 7969822183543728963604) (lf 44535523123217) (lf 44535523123217)) (lf 2105473) (lf 7895981161854204739600)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9664692240) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 860277698176778252) (lf 102816082665643) (lf 102816082665643)) (node (lf 16309215443) (lf 7748569341049868779540) (lf 16309215443) (lf 16309215443)) (lf 3211529)) (node (node (lf 10403029131) (lf 783720897994670124) (lf 10403029131) (lf 10403029131)) (node (lf 11289920815357227327522) (lf 972882534281707562) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 843877) (lf 7969876238833885413418) (lf 843877) (lf 843877)) (lf 3211591)) (node (node (lf 12013723795) (lf 8855301942174068244526) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311901) (lf 7674584199774221926408) (lf 68723839311901) (lf 68723839311901)) (node (lf 1639371844128374828) (lf 7969903275824812474438) (lf 1639371844128374828) (lf 1639371844128374828)) (lf 774708755769425936)) (node (node (lf 1269911) (lf 864791188845625398) (lf 1269911) (lf 1269911)) (node (lf 44535120437257) (lf 7231889365801174908940) (lf 44535120437257) (lf 44535120437257)) (lf 9150697582724241866934) (lf 1335420))) (node (node (node (lf 4630585349) (lf 1116971880478736400) (lf 4630585349) (lf 4630585349)) (node (lf 4094009387) (lf 1004392886789505044) (lf 4094009387) (lf 4094009387)) (node (lf 2007257) (lf 6936804524210208047140) (lf 2007257) (lf 2007257)) (lf 3391773)) (node (node (lf 9731940491) (lf 7896026213243641315372) (lf 9731940491) (lf 9731940491)) (node (lf 65424767508503) (lf 945860937725395004) (lf 65424767508503) (lf 65424767508503)) (node (lf 1990891) (lf 9002920932959310135346) (lf 1990891) (lf 1990891)) (lf 3162451)) (node (node (lf 1237127) (lf 9150666020136072118318) (lf 1237127) (lf 1237127)) (node (lf 1564847) (lf 6936804508817045258248) (lf 1564847) (lf 1564847)) (lf 16040943791) (lf 1080971122617221136)) (node (node (lf 6510092321) (lf 1116994970491748410) (lf 6510092321) (lf 6510092321)) (node (lf 1712331) (lf 7674728317161321299980) (lf 1712331) (lf 1712331)) (lf 8389615707) (lf 1080971125838446656))) (node (node (node (lf 1105927) (lf 95663954444316) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 1004396186398179364) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441748167) (lf 9002893903664964468772) (lf 119311441748167) (lf 119311441748167)) (lf 3309863)) (node (node (lf 13892706443) (lf 94566322077740) (lf 13892706443) (lf 13892706443)) (node (lf 12953526455) (lf 1004417079401119814) (lf 12953526455) (lf 12953526455)) (node (lf 7449927719) (lf 9002902921859335503928) (lf 7449927719) (lf 7449927719)) (lf 3490145)) (node (node (lf 14563844233) (lf 12885491776) (lf 14563844233) (lf 14563844233)) (node (lf 1630403) (lf 7674728314962298044424) (lf 1630403) (lf 1630403)) (lf 7718199347) (lf 107213927219244)) (node (node (lf 1315106069256880132) (lf 1116998269026631744) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912858300559) (lf 6936723450620822208532) (lf 114912858300559) (lf 114912858300559)) (lf 2105591) (lf 131954482577520))) (node (node (node (lf 9740205138888510980100) (lf 1116994970222805020) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959233624260750) (lf 1004421475165995044) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2040025) (lf 7674674288259443916838) (lf 2040025) (lf 2040025)) (lf 3359035)) (node (node (lf 88520417976457) (lf 113261375242286) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916399583387) (lf 6936606350433440595976) (lf 103916399583387) (lf 103916399583387)) (node (lf 2040049) (lf 7969903270327254335548) (lf 2040049) (lf 2040049)) (lf 3252619)) (node (node (lf 12550627475) (lf 13825212494) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 9002677717688710758412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712114405) (lf 12886237248)) (node (node (lf 15503646887) (lf 860277697908342792) (lf 15503646887) (lf 15503646887)) (node (lf 62128917192777) (lf 7453331363877431509012) (lf 62128917192777) (lf 62128917192777)) (lf 8658067521) (lf 95667175669776)))) (node (node (node (node (lf 1597573) (lf 819734303461523472) (lf 1597573) (lf 1597573)) (node (lf 129205167038635) (lf 860285394758287372) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089988771729391762) (lf 9002983966861419020308) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3178765)) (node (node (lf 13624270987) (lf 100067101294636) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 1004411580500721714) (lf 133603213631667) (lf 133603213631667)) (node (lf 942183) (lf 7969939289228668715050) (lf 942183) (lf 942183)) (lf 3424585)) (node (node (lf 14161436819) (lf 95663954657326) (lf 14161436819) (lf 14161436819)) (node (lf 105565801365676) (lf 6936723444023752441864) (lf 105565801365676) (lf 105565801365676)) (node (lf 1957999) (lf 9002983994349209714758) (lf 1957999) (lf 1957999)) (lf 10939924496)) (node (node (lf 1237135) (lf 8855301946572114755638) (lf 1237135) (lf 1237135)) (node (lf 12101460473106039078920) (lf 6936804511016068513804) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 13872528070710259515480) (lf 1080963977066709046))) (node (node (node (lf 2483200005) (lf 927820696397660176) (lf 2483200005) (lf 2483200005)) (node (lf 3020251173) (lf 1004403881905946644) (lf 3020251173) (lf 3020251173)) (node (lf 16443449493) (lf 7969822192339821985828) (lf 16443449493) (lf 16443449493)) (lf 3490079)) (node (node (lf 11610988677) (lf 864785691287486508) (lf 11610988677) (lf 11610988677)) (node (lf 100617327796375) (lf 1004411581708681284) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876069) (lf 7305757431078695960632) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 14429642899) (lf 105565330604086) (lf 14429642899) (lf 14429642899)) (node (lf 8657575993) (lf 7674674271766769500168) (lf 8657575993) (lf 8657575993)) (lf 8855513644349823500462) (lf 105564055535644)) (node (node (lf 303139) (lf 1080969471201968192) (lf 303139) (lf 303139)) (node (lf 1663117) (lf 7969885229540465754124) (lf 1663117) (lf 1663117)) (lf 16846250171) (lf 131954482479176))) (node (node (node (lf 9597689991) (lf 12482723868) (lf 9597689991) (lf 9597689991)) (node (lf 95119165653132) (lf 860290893927120932) (lf 95119165653132) (lf 95119165653132)) (node (lf 8191327264458147414166) (lf 7674755351953225105444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326251)) (node (node (lf 7600842263877932630150) (lf 9150512896649229615148) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622839) (lf 1098987173548294214) (lf 16711622839) (lf 16711622839)) (node (lf 2023655) (lf 9002920936257845018680) (lf 2023655) (lf 2023655)) (lf 3309923)) (node (node (lf 828750302433935496) (lf 12885688384) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1459221259681833026) (lf 7674737322161552801800) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 16577880275) (lf 1116999921515298860)) (node (node (lf 1026915284114751620) (lf 131948912312392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8781650092566125297862) (lf 9002776801278559600660) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056439) (lf 927820693310242832))) (node (node (node (lf 9731907719) (lf 1116998268757737500) (lf 9731907719) (lf 9731907719)) (node (lf 4362461201) (lf 860288695038050342) (lf 4362461201) (lf 4362461201)) (node (lf 104576584825607806998102042) (lf 7674728331454972461094) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3375425)) (node (node (lf 936828446616682632) (lf 136351119769646) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9224227824150620029082) (lf 6789068426640514777096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007723) (lf 7969885260326791331908) (lf 1007723) (lf 1007723)) (lf 3539321)) (node (node (lf 33537050976269) (lf 14362083414) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575865442498) (lf 6936714439023520940044) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8121147495) (lf 13826023502)) (node (node (lf 1515687) (lf 846751500964691976) (lf 1515687) (lf 1515687)) (node (lf 12396716465226540187664) (lf 7305793440084505690132) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8657969249) (lf 783705506442493968)))) (node (node (node (node (lf 1597575) (lf 7896071233846752313360) (lf 1597575) (lf 1597575)) (node (lf 129205167022219) (lf 1004410478438940684) (lf 129205167022219) (lf 129205167022219)) (node (lf 14564352149) (lf 7674593222366639472676) (lf 14564352149) (lf 14564352149)) (lf 3293453)) (node (node (lf 7453250302387237781643) (lf 113261241024556) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089973376620322978) (lf 1098983324385181746) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1925349) (lf 9002839868166017318962) (lf 1925349) (lf 1925349)) (lf 3195211)) (node (node (lf 151734014066692) (lf 9150512897748741242926) (lf 151734014066692) (lf 151734014066692)) (node (lf 1564735) (lf 7674611221371986198536) (lf 1564735) (lf 1564735)) (node (lf 7449927759) (lf 9002983999846767853648) (lf 7449927759) (lf 7449927759)) (lf 878307490117713936)) (node (node (lf 1826959) (lf 100062001168438) (lf 1826959) (lf 1826959)) (node (lf 58829979607051) (lf 7674674273965792755724) (lf 58829979607051) (lf 58829979607051)) (lf 16712130777) (lf 107215269199936))) (node (node (node (lf 10000343173) (lf 1116971880478933008) (lf 10000343173) (lf 10000343173)) (node (lf 3020201997) (lf 1004411578487455764) (lf 3020201997) (lf 3020201997)) (node (lf 16443285653) (lf 7453331372673524531236) (lf 16443285653) (lf 16443285653)) (lf 3227941)) (node (node (lf 5301723147) (lf 864785692898099244) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651925142) (lf 936856487451033668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852564549) (lf 9002857885863061717048) (lf 7852564549) (lf 7852564549)) (lf 3391835)) (node (node (lf 10134659209) (lf 136351656640566) (lf 10134659209) (lf 10134659209)) (node (lf 1153027620231151776) (lf 7231970428395444469768) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 925777) (lf 864785697394393132)) (node (node (lf 1351843) (lf 9150512907644345892928) (lf 1351843) (lf 1351843)) (node (lf 1613965) (lf 9002947933666353479692) (lf 1613965) (lf 1613965)) (lf 8389615677) (lf 1080977173353726030))) (node (node (node (lf 13355835527) (lf 14362001436) (lf 13355835527) (lf 13355835527)) (node (lf 3154468903) (lf 1004411579561197604) (lf 3154468903) (lf 3154468903)) (node (lf 1777753) (lf 7748569349845961801764) (lf 1777753) (lf 1777753)) (lf 3326257)) (node (node (lf 1140957193) (lf 963864886579478572) (lf 1140957193) (lf 1140957193)) (node (lf 2039993) (lf 972891881539829840) (lf 2039993) (lf 2039993)) (node (lf 16040911015) (lf 7969939296925250109496) (lf 16040911015) (lf 16040911015)) (lf 3309933)) (node (node (lf 972878685320429704) (lf 13825065032) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1459221259480481796) (lf 7969939270536971042824) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16309182643) (lf 878301994572759086)) (node (node (lf 56628540137479) (lf 1080981565830070358) (lf 56628540137479) (lf 56628540137479)) (node (lf 8781650092016033906830) (lf 7305739396888977145876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023615) (lf 6715389541134645952528))) (node (node (node (lf 1187977) (lf 131948912312348) (lf 1187977) (lf 1187977)) (node (lf 7583834157) (lf 945860936248999974) (lf 7583834157) (lf 7583834157)) (node (lf 778327) (lf 7969939287029645459494) (lf 778327) (lf 778327)) (lf 3547567)) (node (node (lf 1204243) (lf 819750796135940142) (lf 1204243) (lf 1204243)) (node (lf 35738222026797) (lf 9002677715489687502856) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040943819) (lf 7969903274725300846660) (lf 16040943819) (lf 16040943819)) (lf 3416479)) (node (node (lf 10478020867438799912972) (lf 16107044954) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8486466157489704943750) (lf 7674584201973245181964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7986667575) (lf 16107044899)) (node (node (lf 1351817) (lf 1004413776705437704) (lf 1351817) (lf 1351817)) (node (lf 132505178595473) (lf 7969876226739257507860) (lf 132505178595473) (lf 132505178595473)) (lf 17248952513) (lf 102264245534736))))))
set_option maxRecDepth 524288 in
private def p22666 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c14351466f8e0a19ba371c6e30dd119b6371866c8d571bbc355465b8dde196a30dc6ef0c351aa637d86a88cb31bec32c449b8df2126a300c6f90c011abe37c86ae8b971c342e547038e0e172a36cc70b0b951b5e38485ca8dab1c0c2e5449b8daa126a31cc6d9093518de36b849a830718dc0c146358c72060a306c6350305003e306800e8c13182400746018c02003a0e8c1b709720742172c32305c90b9e19182e688ef11f423b447388fa11ca225c47f0895113623f844c879712041e543a386920e8a206c34b0819122623d8488890f11ec2434df9835e37e26e7c4831b9d37a60e18de89b7f06fc6df4db7835a36da6e5c4fd1b950d6e2af835a9acb0d146b24d7b897a35ea1b8c34706e135461978d5084d30cbc134426f865e09ba1efc48507bd08860e18220844b070c11242238386088a1d5c351075534b60e28d2c87b312141ec43d7890a0f5a1eec48507b90af619682bc85830cb416042c3865a0b0a17dc32b05f50bd619582f483e307040f842278386089a14ec1c505390a860e282a0882f0d4c20b437d869e0df222ec48308b9116e241845a88b3120c22c42bb865a0aea15fc32d057d34a60668d28854b0714152429f838a0a7a151c1c5054508a60e1822886ff0d3c1bf437b869e0dea1bbc34f06ed0de61a7837888ab120c22a44578906115a19ec32906790cee194833a9bb7070c6ed4d5f8906357a6ccc1c51b3135b61968d6c9c2313142b84e0f8dce15a2706c3bd04ad382e0818dbc9c1312a42b846bd8da21af2334c6f30cd1381e0d880fa9c0b15a41ae8e038d121baa700c1011b7937fe0d9833e9bfb18a43754dfb81a20334013435d868a0d726fcc47b0bf212226fbc16502f518ce0d486d302f619fc3194df58362055a246c47b091937ce2938525096937c61968131057537be36586f18de61bc26f6c0fd0d0136f61a28039023e36f41ae4deb86a60d342204de986a2141c25a42f786560bda6f3c185031e055a6f2c4fb010e126c10586d90caf19d432b44e3831a066c0ab44df89c6137c2f24291837a0a426f1c27b1221184e36286129bc306c40af4ddf82620b026eec34f09b20dea17cc32b05f1376e283809d044d09b6197826c83af06fc26581d6971b090c1198b8c9bb309a46ebc5330a5e12d2106c1bb010e0832359c6b31986180e11d86028d6713ec0dd80870d6608346eacd3f0c2d374e07180e715d937462f585c49b9f04cc22c4dcd806a371a6e5c1bb011608326e4c1bf04a636fa6e3c4bb06bd180e25d84fb068a06ec04380350c051a2636286889b8b06140c7815e9b87132c2b84dc1820600dc6b08d599ab2047a314c6c50c5136fe02281d69b7b1a2c315c6750c5536ee06480f89b7317bc19c4db788f617dc1fa848a9b6b06d419f46b3810e36122d5c4b90d6516862d085ab0bc91986045820a81fb1be433040f781fa062407b4db3897a12e46274161897212ec683415d82ba061c0b0435b822e105a159c325056501be017835b00de36c630786829b5f00bc0148bae9b5b00bc1ad4dab869e017c06a837e9b531b24317c6ff0c5d369e099815e86830ca41a04da5836a03f26d1c16708e90f6e24280d507b5368633d86cf8da21b3a6cfc043020e009a6cec13103660b440af4d9b865616dc29285e49b33157c08b82a09b2f03246cac1b501e90dc6269805506e1364e0e68d9180e2363631e860f8df6183a6c5c52b0a89182e3058d8a83a3091c0e8460b8c86182c3448d8c9b1f13e466a4d8d898e33142648345186e00ec25b835e9b17131c66284c9186e00ec0db84b7039d362602980729b0f1b7431f4d85805203840534d838d1a1a026c0c50f1aff126c36d86f90da935f61d98cd49af706dc019824903a135e627c850e9aef13ec11d850e9aeb170c2884d738366056a6b8c6850dbb1bbc36e4d6f84be321a6b5c5c30ad519466b586508c07083432886030d020d7a6b6c58d027a0afa6b3c08f1acd35ae37c86809ad3037c59d4d67811a04fe0a4813f0341359625f803906bd358e08181209ac313040e84d5f8b1a04f422c4d5d8352060c24486350e0a1b1a6adc34b0a92040c2064d598c82189e37186268d3b1a7437c86168b3b16742d185e49aaf0fec6aac5290a89354e0c4818704da176c1604d518a5609b26a7c241048a2baa6a6c0910171352e27885158b3e16a42f245118a2a12442884d4589f2144a003c007000a3512083c109020e06826a4c2331a790f6e29a83da84d70cbc1354d47890a14d41ef47af838a1eba6a2c54b0521350e24283da8d271b143494d418df21a72346c6030d1934fe37c86509a7b001c00184fb04151ace2e185128d1f04cc0d046078c0e1aca332c6070cc91816302868e9a77133469a46498c921bec3314d398df61922133c32f04cd34de26484c716f1191e37c86468ca71bbc3294d35837e075a311c6e50c4534ce09b813b004d34c609c8135004d34be097812d004d0cfe194833e9a5b042c1504d2b80ee01ec0134d298baa1744108826a9a4f09145c047af8216155415041cd836e07323b3c1c109520a5c0f8471f8e261ebc38f827b0ec11c4e389876704ee1cba692c10b004e12cc151471384f20a0c3894d2380ba01840d047fb84f20a0c3fd4359868a0d62574cd2315d200a40168b6095d3348c57a803315d1348e0158031006e2baa690c1af0671) (ReplayFast.packedGroup 6 0x349a73cc3230b62146c36a4e77827a117273ac5790b31044608a811103411d9e2e68544856f1d9c15b4e738a6a03541ee4e71897e0d747018564856704ac1594e6f939226e41f189be9cdb246c1f1891e93ab275441a83e3105d27561f883eb13a939ae0928127004d39a601e80b89ccf01440f34e578a6a395a732c267032e0b0a731c505044d0f261e48e618d4e1b3272fc10b0539397609e845a9cb704cc22d40bb817a02ec48f4e599bf609b272bc0d504d9393e13d8894856715fc1594e4987b6376c4064db99b72057c0ae81271a5d36e603c807d1a5e36e40134e0f9c1e1a9271fc12b0afe368a70dc46b08b5261e16783410b9e17444c34dd9808602e24c5c21104d5260e0f4826904ce176c4c1498783d209b44c1c1970581256e314865491ef1394032837c8f170c4c3c548a7841e203606a8dd88f0f029c310868a81b7036c47b81b11019036e47b880d01b6260c4c38db512b61e1c1f0898b016a229a4c5c8f7101a036c4c189871b6a256c3c383e11315260e70d878691ef23dc4c14e318b6e085c17c4e23865638fa02cc03f00b2009a6ddc19101f523de7118786914f229c13888f7019201fc07d498b81ee36ec47b82711c9e229a3c3c7871315219610a8e488f0f219471880db0f0e229c1888e530482310472ac4c91b7d394e1228baa8f0f1e1c71880db016a393c07b4e518d721b2a727c1ff04b5393635b8e4b8d8e1232718c787080238c2724c295004d36d62ff8db485cf05941734e478266117c22d4e31930e1e1c718895b04fe09e445388f71c8b02d449f4e319c621e1a173c30905cd38c606d81b51c610ade15b82a09c8718843704e418b0a179271fc5b505ee15662ac85e4867f17fc19f41d78092075a71ec0491a6938ee2e8826c9c7319ec367848c9c6f16dc17c4e3382ca0c040be4dff834a252c0bdc30902f51e1e3c38864929717b4245478b9bfe083c2e685d105f20644714478793062034719895b131617e40d280db0f161e1c18782830916261c13e8277114e05ec47b894b0a56083c13481f304a938ce0d98e329c6b0594173c5b105cd38ce06d8e3185b20cea347c4830d1d11ce34d84729c4f1a643664e0f8d7211326e8c26704da14bc1134da5898600ec1ab81cf1aab1914345497380fe06c428c8969832e055a3c6cd3105811e2606183ca8dfb028428c40db9316036c453831d0a1a261c290c5ff02ff06cc71340db81b6261c0bf8401016a01fc07b417f81b6261c432898b130606a44068521063205fc4ad85ed05fa1e343c4896907e2122c36982770cfa23dc37e852b1b16083c16282691c5217340f981f9032206240cb82fb04ae055c08580b71bf505fe4ad880d130617b40d482fd07c2122c36486d304ee18bc33e88f70dfa0b142958e29041e09a40cb818903520bf40f981f904ae055c050811b02fd15f623083650afe04ac2264521930e08ac2f681a905fa1e2c3c385ff0626252c0bd8d5512d105ee2d88165064617b40d4847b0d8e1b24337862f0dd20b9c172817b02fa1714690808709f6152c080850f0db634fc07e849b04160a442be85210da9036e432898b1306036c4ad8283101a02d44ad8283101a09e447b893f8192146603f82b1836203d206dc22b0626252c06d82b1101a02d403f8da485630c4c4a585b102ca0c8c2f681a908f60bf43c587871b6e1b1c364866f0c5e1ba417382e502f6374469084fb0a96040428c8e0e81b716c40b283230bda06a423d82fd07c2122c36386c90cde18bc37482e705ca05ec0be8dd11a42021c27d828b0a9600c40808973101a0b6406d853b0c1a1b5409482b10ae60afc49f4e2f82620afa28cc0fd09360a442be85190da925ce3c5878701b20ff405389730c2e146c07e849b0daa38b62be82909c5716d40b7829b05f538a6107826a9c4f0b641a042bb852a0aea712c189032e0562711c3f112d1388626c83d69c3f059c2d784749c3b09246bd8d870a25386e4c183ef12d13866064826a9c2f36a40be4e159b42122a709c16502f9381628d8365079537961b283949bbf14ac1354dd98a6a09aa6aac48b07c20fbc1f189871aaa25ca6e3c6070d0d37060cb815e8caf195c31c4db9824a056a02cc05700b206826d6c6090c6d368e0c186d89b2712fc7024d618bda12226aec52b04d1354e33986d29a4b045c2af82a29a4312e42e246b384761aca386c1bb1bc91c2e23d8d5c8e130cb46ef4707865e3762037c34500dd1c160168d928dff071469246fd864236e237dc1b71b811be61a28dc68de70d146d6466189fa1982377c5ff0a891b9623e8da28da3062c6a946c5806e35820e4c1b70391082e0dd820a891711ec24541e78372079a0f1c1b903c507960dc81e483c306e40f043a186920e820e7c1b7039d072e0db81ca852706f4149428f837a0a3a360c3211a410ce619083388cff00e41ac4357868a0d5a1afc34506bd102e1a5840a86df0d1c1b744098696102223ac47d08e90f2624083c88c6b19fc31a467d8cfe19f2339c67f0ce5060e36881828c631b44318469b8da21b0233ac6d10d35003e33a800e8cbf19d432f46458cea1912310c6750c41185633a86148c131b1430446ad8d8a1ab230fc6c50c3d1a9e37286a68d331b9434c46b98de61ae234bc6f30d2d1ba637f86fc8d7f1bfc35f46d58e0a1b52306c7050c191ade38286b68d47)) (q (ReplayFast.packedGroup 6 0xa7c01083190a8d1b7e77a86df0a25151e19584af065e08a4526865714ae097c195832f065223a4475830311f1076e32b832b065a0cbc779829d053e008425784a10452076c5158a911b922acc12f854703fa2aaa2a3c32f06523bba0edc32b065a0a7414f84a1095e0cbc01082290a8e03fc7758eed0cae286450681db1b9228743c88a1283b73bac196832b053e1284257832f053a00841148a19141a151c07f8eed1d76076c5438a8d1d9a2a120edc65709f6076c2e18aad0f23097c01c832d065e0ca42b3c8e714f223aa0edc65703720cb4197832911f225744a0879103b60b1c24d86e70acd283632b832f141a28cc6e48eff147128667758a1903fa28d250cc32b065a0a7414f84a1095e0cbc010822901fe3bb475d8657143228745438dc91dfe2ab250cc657065e28646e48aa3155e2a3477fc25f0b8623e250cc1fd14312a8e76681fd15453b3601c832b0652170c6b5894d12ba1bac1808ecc9dfb093c53b4efb8c8e0792777c33311d53bb625c84bb1ddd3b6e1458eed0986130476d4eed9dda3b0e01d8ec29df313ec2874ef786be35c42874ef58d123592779c32b065a2a0a776ceeb143a3bb451d4ef180a201b2776cebb15860a2c776822b1de22a1c55fcee909e60ef4773853f157d35ae2a48d6a9de3195c01b828b1d762b0c776822b039a18ec69f81b904be19841db8ab89ddf0a2c76d4eed94ee2a1c11686fb1db53bae195832d1cbd3ba6195832f1db10a9601082a49dcf072c772cd870a1d3b16762863a93d327a40178029143927a64fc803513d1243e139827d121d29d653a86de9dc3053c5364ed38c2e3b166a083a094eb187c76b4a5d84f60a0c4844a0995ca27ce081811e8caf27cc0fc8199031607dc0ab89f303f207cc50486570982297453a89f91dbe3b0e0e78ebd0c8529d65048657098200b40e78a750cae00b452e8a090982190c344835f0c86187c01689f31d8a2ad47618389157e0ef450e80df0d26029a53ac657005a297450484c113e60cb419784db03e2013c0e786430c261a2403886f301be039c50e83bd157d29764f98435031607e40fb819902bd195e50489f3065a0cbc26d81f1009e07dc0fc81f31d8a06640c58a5d0cae29d452c465793de12fc76f838506ba1a2c30a80710cae039c1de8a6495af06640c5815e941327cc0fb8199031607e453a8a0913e607dc0fc8ed3159528264f981f703f22b5c7698a0895af27cc7628ee1070a0e44569843715ad3b8677084c3065a27cc19781f303f23b7c26d81f1009e3b3a771c1cd0c861a2437c4ee193e607cc53889f303ee07e47694edf807600bc4f74ed38332062c21b815e9d8708ac1168ec3150d372e2d284f08d27021c0448a871da62ae232bc0df141d18de349863689fb13f432b8dca9dbb1f74443827711353b0e195832d065e088c76182209d9f3b3c1ae4edb86560cb45658a8315253b6604882289daf021c0534ed58d121bca769c32b065e3b46283809d04513b3e345861500e53b3631481209d971af42264ec98816181c3484ec79b1a0732304c6090c853b16196832f09cb139403281f09d87129c00c81f09d8318ec321863f1a82187c36e83a1014e0fb42874ebf80b60df275ec68906bd3aee195832d1d73045c2af82a49d6f072451880a69bfb0ffc07d4a7786560cbc53b4a79858e047c6fe856894eb10d40af49f394f227ca524c95904ee23d24f9c9f3149207fc53a8eb58332062c0ab4a838aaa0a7a53cc43d15060cac1948e9b14f2170c4ae88671d5f0c044a64e99810e02aa53dc0df014d083617184fb041929d64f981fd149128c630d863e93e729d410089f3005a29ec0a88a311d3235647574a81814e00240364a7b950229ec53a8eb3840206640c58eb188760562757ca75040227cc756c02d1d4312f40e74e9f8332062c0ac4a8194ea08044f9802d0986073c32186290d123a7c540839106b93a7e0a88ea094ff05dc42bc85910ae0c0c4334a778122088253aca7514f63ab406d8a77083610cc21a8a7f150628c40818e9e9d3b00dc74e4a7794ee06640c58a8102b6165421f8a829d5b06642ea818b0bbe3a8e237815b087e16b253ac4c30076073c321862914ea3a865188e99023d29d601d84c3039e190433686430d1218ec3578ea114ea071c751814f04053aae26c837c9d4729dc2ea85df15023a8c5418ea98b5a3a9e2ca80da9d472a0475180db08560d7453f84651d4b153c082840a9d4729dc19583290b220b34199831914f13a86195832d053e0a7472f855501fe28c45418e9f806e130474ecd59039d3a6e195832906313a66195832d01fe040414e8a749d2f190437185689d2b11bc2d64e93864616c436a49d3929e0c0c4a249d193a63a4c4e883ed10553a4e1fa83e9104d274e41689d307d6275a6aac03b06ae35540e6455d89520dec2ae4e9183860704134455d882a11722acc55d0ab13a3e4ca898f07e220424c5c0271bf6262a746c03703913a2e3008625023d1aee09981588d4f06b405e83c90919172605e86bb0d6e1a9c36383cb0b9239f2744c1b306753a1e01684c100e63a166c681ce9b63014401780731b620d62741c0c5018e009a740c1650b620b9273ec1ad07e2123271ac1b505b70b6c73e42078622081c71a4e7f8c8a18e273ec5fd0681367e04881c31b3d39ee0d481671c2f385c2444d278482) (q (ReplayFast.packedGroup 6 0x34f40e6490f9922243c648827f05022002313c4d30c4d3e9615082f699233d8c4524b1f991a32441c28b1e9f4722ac14187de85d7044c17546598cb218f40e64e1b8266386a7d0c03314623b5a7cfc033015228c651881cc9f3b0dec06882669a5705bc69547f98ff209fc14082750fe5208e411827f0502206a7cdc24516f13e661228b7e9f1f3e3c13f827512113e5e2bd8f958be63d327c9c411004d3e467c88f9307260e345844f9398920e445874f91962231841c78c4c9f1f246413889b69f1b01440374f69819a3da25b8c24504662dc27c5c23318513e267c483389ef72c3c7bd8c489f1310dc2cd4f878ba205fa7b9c1911ee6099a47ac80b04e623d2229c06308a60df2175c2eb0545243e4ac827d1015208e416827d136d1fe6487882304e21fe27c2c0e317013e0e5bf80df161d030600880c09f030eec07d4f7d9efa3e04584838316153e061c58391188938e60d78e389e273c4c3f14f7f80fe3d3a7becb11189a0e1462a4f7b870a314a7bcc053070a01ba7bbc3d11eeb01946ee4dd59baa3b5a713ce2709193dce17780991ba13dc617782269edf178c2f082a1053e0bac08781a09edb06bc7a64f6b83523d327b4c09104cd3d9e1b2844c9ecb06bc2338e389ec71f74141889a9e8b3d147b0c19701e93d7e7ad85371ebb032c7034f5b8192381a6d0cdf91b421b0271cc5f91c721b027acc8b704f2223a7abc1b506813d56029806e9ea7230c14187ec9ea3221c13d87dc9e9f3d3c13d82790fc13d3e44682830fb53d362338f4b9d9a12327a4c1e915453d1e30f8a849e8b127c24e85e31e6a03d478680c90a6d02b62bd859a815302b400180a89e87188434586609e83016c6ee4f3f87d6235236bc6d70b353cf606482669e771fac79cc27711253cde44d830f10893cd60c2819101e93cce02d837a9e630ff429b4f2f806a2aca5bbc243048a2dda796c1011e013c460168f109dcf12f47734a398a9e28e2534c03314d113f61a484fc93173a444c547678bb21d9a386c23b0e1929e625c8a788b930f9c2e44f2b89863552353c3eb0d4d0ade03082b69e2f00dc0e74d45806a0d7a11cc4bb1a89083611c820c9c0b0f94702420b8476082a740c5ff068104e609c8f16954704c45514dcd86123a024a5c1a9129519861a28dcc837706ec33046c5836e1b12360c5f90d8108f611e822d1915082e04384fb04153ca66e882209e4f0e9c06783d89cbb163472e4f2589aa135c2f24f238992080a790c091011a09aa4e8c48b1cc20f2a418c83113a13c7e2ed85d90ac237ca78ec4ab094613c2419c833071e0e2467b483396b20e045a9455d803604dc2ae4831906620c41f383f313b520c6419883107ca20f2419c3f107de0f8c4194f1b89ba0dea78cc05f03413c5e0f682c09e2b26f41f389b4934326841f3899e977b2ef407380e315e52ef65ae80df17793c4e1408283116d3c46763806c9e1f15641514f0d890a032c0d04f0b8a5a12d2784c0bd07da146c1e54f078122089a555c5fd15553c160d683eb129538ce0d38e329e0709fc14187e89e03152c1484eff8906258277bc02b1b113bd600d82a09ddf00dc08f4eed81220892774c4f909353b8e34683709dc308c40718ed69d9f0f147674edf87722b3a76dc5970daf1bc436b4ecf80aa134c1b74ecd9bde166a265c25309953b0e24184851ab13b0625482a0883b10743454ea984b2075a750c4851cef02746f6c5070755030600c80b8817f02fc06086008997132c6df4d6b89060d6a6b1c61b0c2106060c0848c83cb097c0f2435b86a60d6a6acc05b06f12ace27c8aaf89763bda555c1b305ba0d02551c2d30581189e02a81e48c3b022427c8ec082430484313861c9523040c313811e951b0f0c1d04a858112029a1d0c08909f20e8253ccd6b02ee1bac3148d6294e3107435a4a699ab235ea532c58d1ced28e60828293091e073251ac03b09860d7a519c159145b08040ad4a19800e2864515c4c31d85286600381db147600dc7508a93147619260808497806e3562249c4c10a96073c148848f81fa18ea0f1c4970c76073c249848f052219240f144978c8e03f424b4a13950e097c32b4935820a24d2507c4c300763b8a506c645039924d62a7840c8f2329dc543451389f6144a333c3031135151e32b832b065e151a21bc67d0ded001e0ed8a51141e3a6c0038a2d14ae296432b832b065e10dc526854785c6199a21bca570202151a003c1db14b2001c21b8a548ccf097c474454794ee08ac77484f309761e4221bc4bb02a229b432b814d13de3b7c02883911d9d107e25f8039083e1a2c1af441f82021076315811e81e30cac1968329126a24dc1808854800f12ec528841d145a0b142ea85df000e0414534842b14e2107c7548a6c800f28b432b82a901e2001c2a3843714e1151e32b82a90a96151a003c65705523b7c21b8a710a96001c07e86e70ad216547704437885610dc5348a6d0a9e0e341488ded06ad03c632b82a9141e2994078832d065e0ca449b88e704ee1ff2078c2c50cae07640788202883b294432b82a90cce29a401c810102360b140cc818b023e18940ad80fd0522152c20e8a70892f078c24b82908ccf00e408086570552153c2a3c2911d7a199a0edcedb03b6151a3c8c03906560ca41af868b0d0a18ac36e81210a260c3c18489428a8f0cac1968329053a) (ReplayFast.packedGroup 6 0x81c4c64789835217cc05686f50d9e12223abc4670e851d560c28dba847b21cc43883e310e908be11e8c41045e30a203dcd351b7e01ec07b430583220bea103c2070ce2091431883048e9f059c385474d803203446e8470f84663092238c24517190b560e181c1038a399214cc29909de0b5209ec5db027235b409e8f1b130e117216ac2990e1e0b544498aab1e721fac470847111b601fc4658aab1182145c0d784610bf21d0c7ae88d48e870f8c1b2878909190a6638782d5127e145c2ed8743112a23943aa87570a5237cc46b85c711ba1d3445688cd053222d447184611ce90a6603f81b11be6176c09882d31c5e055c2a08299024e3a0c703474d9c261d0e61182d5127e1d4c3a18ecb036201fc72585411c0e065c06380c5115e05643a6874f1cd51d0e49f8753003a176c29285270e8614a461182d51e0606c403f85411c0e065c45d88af116222fc46988d91bae2322457c01d0bb6149429387430a52145c2f988b9115e15e4468859b0dea1b3c6fc48d1858e225a457c1af0be6234446388af07c615ec1638f4c91770b4c2188156917322e445b83e311753c0e6118ecb85aa3b723c4ce610f113a561f8892c803b149c29485db0b8e04cc2358fd508b637cc00e837a9ceb030c1f18e0e9c9701fc09882d31bc11d0e3a184671f96171c334474391921d143a18463096a171c4634e138e1e14844724dd78bea15ec765857e9177223445c88bb1f7a22aa447c88f116d308e290875291bf07040df8202919f22243efc2770fbd230e0d683eb091922f60cb80fa9167100407b48ad9f8e230a172c67105c9103e2078458908f36fc71e89728e1f0b547c38f7f0e1e24fc42382df08de3f3c0ae8de109aa38f409781f10405211e29c8753927e1ada3a0c1c1038a0af2388c5011dd91b4635f87028d6f135427845bd8a623c2a16ac2d50da216f429587530ea21ada145c1af05151b4629a852b05aa24fc3a887531bae17442ed817f1e92230445985c711b61b4447288e10fd606ac611828a8da317442ed856d05be3a52145c5f9058e118c246828b0d95171e2358710889b02f41b285c90796113435185c71c9516661f38e0e85171bc414585631ce90b5649f8f8705aa1d343a788bf1e06166435bc0c90a6614d42f185e10362146403f82df08e20ddc05780b31a5e055c083802708ab07ac03342d588aa14bc299893f0ba2176c387844b05aa117c23384610d6e11c43a482df0e82375a35bcfd10e22237216ac70f04ba3e1c22a8e13127e16f42ed85350d6e0b540d78fa70d961ae423888a10afa227a16ac07f112e03240f482d504061b447e946b791723d2423888ab1176211c2be81a90d6e1b1c7d347418ada16b2387cf871ec516f649f85998a6614ac278445591923e1c22a8f130192112c28c807f05be1d1405780b31a5e11bc6f04471826601fc16f846d1bc111567c384550b3211c44668463118d16667c3825d1c2511c649f85330a5e11c438785f7116e06bc7d386cb0d8e1d0446686f1064211ec28b857b058e1b5471c85990ac616f414588de8e83176c7a488ac8e1f112c3a284b488e314bc2998535127e176c7a98fa90e1e3d247d1847108c622ec14187e688e315ec1f485f708e20a0c0d782c70fce3e9c36586f10516158c2cc4471864a0fa42fb847b0a2e1f8445d81ad017a1a9c0958fa70d8e1b543068471117911567c3852f0a6614d449f85db0e82233c225873f08be1152467c45f0a5e14cc49f85db0e221c3a3a0cf8704ba384c7c385f708f6145c2ed88b7119a0c840d78f491f4e22b436586c70af60b1c37886d50b3238e42de88ce8e7f12d40998353069e1172387c70f05061cfc3a084b488ab103c09dc45908aa04ec1bd4fd586a60d3c22a4fd39b7e03d24c3c1c506a6157c25a42cf859e261c0f486d09fa31d543ab84b48cd31d343a784b48aff0b1c056428b8afe04ac2ec85db0d7219a41454fcf82620b5c6f04fcd9f96238c23088dc9f97119c23288d89e7b0f9c05e8e0e8897070c0e08f3c856734cc22d428b88960acc202828b0ac11c462078dce8e1f1c4438784b49f930d8c4e8493f89d624fa7dfcfc904e23efa7e4c90904e6206a7e3c7ed04ee2252447c88f04ee1f8a448c8910fd13e2e1208f8a9217242c1f189089f8b3bb411280950a313f0e06b81a09f8306a43e94fbf921209f43fa4ecb8dea0d940958eca9ed715ec2f98f6a925b1f941f187e292430254112491d924224741f1892c9f7b030c707c12b06ca15fc7074fbb8af63d325b8c24116e1224645f827711213ee62bd8e928c673da46e8448b8c66122a79fc27505021fba611cf3f0fd508c61188b75045a2e2a118c23f0462308a7d8cfb1050209ec4484fb18fee09d43f44e0f9c1e0f2a7acc30f1b41384e7098891119214d41f288d29c270fbc1f48f590a6a2312182c1a9060a384a70ac5f91c2a1b027d3c5f709191fe63fc8f4f0fd63ce679c88c09d0b3a14036493f9f4e01fc49f4f5f82260682798c4c5098e2d5249fcfa71e623ec449f4f31893e3d7c24e8f311f4d3d7e7af8fa69f6f097c0dd4fb580a23c427d9c04f00d93ec67d383bd1ebf127c24e8f5e9ebb0ff47ae4ec580763b140e64faf827a0b027d6c03b039d3eae323863b03953bee77d863a9f5322e414187e49f4f3e1c4874d3d870a3552648c4fb0a1e1b6c3708d3f0c8a)))) (q (q (ReplayFast.packedGroup 6 0x1e260d2852908be145c3678f1508d61a92367c57b0be61bdc05689b10dea1b3c461475790e221d443481ad0af61bde2f983f11e9919e6294845f0a2e11ac33c46c1835609dc22f82c501b62124360857b11fe3d6448246c18f3a241a19cc2c506711af6407830f0fa119f629480db0afe206c408881d10421f4c1f18f6a8aff1d5c4078f590fa10ce6294845f0a2e11ac3eb87ef0672206c408881f103a39d441043398bea15fc37b867d0d7a0ce436081a70fb11af62fa857f0dea1af43ab8789102a1fac1f18f590fa91f5e412883f13aa17e442347b18f6209dc3b447898fae0c3c41b45998186166221bc0bb086e09dc3c489bf07ce26e221bc0bb1206246c48f859912490ce62fa8339086e15fa3cfc76304ee1e7a3fac27712011fc613c87f08e631cc43f747a794920a0c13d88ea8e63202c13c88008dff12dc3d0873105b21fec37f87a707e211ac3fa473185b211ac3d087310dfe1fec3fa88d710151fd622f82c505a621523d3ca5d12311cc640d87f510591bfe39886fe896f12dc16c82068e632104141885e840f1e843fb84eb040e1cc43d38829136a09dc48b48298f4e11944148277003a270a414c01d12451e9e3d38277003a1e523d3c01d0f4d1cc6398882b08ca007441c473188c6119c00e8828840f1fdc398883d040e26e413b891a907b24ac13b89c8840f11841038277003a2712398c5db105e1cc441f873308c237cc2e3883a8fef1fec3fb883d1082119c48c4841938e09dc494483d850609ec486846712111fde3fb883d08ce20b23fbc7f708ce206c3fac2790fe91fee42087fb139a09dc49747fb8ff6378a420c9a910812256763807290bf09ec48648558be620540d6848d0d961bc42cd80ad0af2217c1418992902b17cc2bf86f50d9e12340d78fc08aff166c0568579102912de16c84b6882f105c22044b7896e13ac00e807b04561e8426a820103fa12dc2a0852906ee0efc2bf484f9e2a20823abc8090ea709dc479457f9176225440144b789aa01ec2ed88551e3a13c425280b1016e12dc69982b308b20dd47c944b785a608040fe8855116a22e426a84f1096e0f0c16287a100f608ac3ab875307a20f542bf8f911182235c42f8959117e241c0d3884e91af0fbc1f986ff8dfe20823a9c2c511ae217c4ac88bf120e26dc0d788330ea5235e11583bd11ad26de1628e390dfd235e45d88d68eaf1d5c3fd8de310491fde3fb8279104126a63fd882493472c441c48c5491af14fc4cd489591ae039c44a457f9336235c073882f1036204c41585f51bf237bc2bf499b9a0a3cac6304919923209dc4db49998c3e029a4bdc4f91dcd25d62f489ca927f10041e047a180fe1e8248ec5e30bc2043c7af42c382e234aa0fac2bf03ea0b0a48ace270729244601d803717fd0ce62fa8338917b21d44d483091395219643288b311791d5e3ab89cc921717cc2fa89c6909f368442749078bea3e22471c02f1565238625d8f8c91bb014c38248db805a36440e448d989763d5246bcb111e562d4a117c061045d2356029805118f523462088458918308ac5ae8d051a36347c01684f91d8a0734045863f192a1b7412885ab19e1217e2bc857b13451d5e3ab885f1eb2278a45fc86312b20c3c4c448bd8a0208a245dc83316ba34141c28d129173131435b48b5898e1ada459c021054522c626e8376915f061c7b0485f90be21da44acc611a262d7468284bd1a790ace7ea82b29127061c45e465d8c261972441c1c3037e095a3a9c75313ad1e9e233846312291e8e05a80f68f2b119c23189b28ec31e9c3ca879f0f461d842328e7490bf214c13c8882909f213c43f48558bc617642f085d11e4a1adc24f8536909f09e442747a180f602d43d04847835e123436586b90fd63d6442a885f10ba15f442d47eb928225ac4bd857d12e91e9625d806e8cf319e44e446a5921a270c4de80c30d491e860d888b31e8a1ada3cec30f11f11e264dc89c5137e383c4cc422f8bc617642f085d1045d1d5e4f089c904f224aa3a9c279122d1bfe4c0827911e51a964da89bd1c1e265233dc579030115562aa8dc2879706bc3a1418186ca0f2c35286a30d721b1c0c08f668cf324444dc89c5137e39d44cc4677811e02340d0463180be0dea26fc501044909ce04c81a0845f137c0f8407b80f61d4a103c01d124901ee03d852b0ba205fc14c820711d609f43f74207853209cc138880080f7149c295893f036201fc03d8847040615047038197018e378445d81f080f7174449f852b05a60b14103807f0a4a3f14294817f05321764200875700f6381c07b8317018e02841178ddd123a1bfc18686770c6239b233bc52b11e518c62f485170bb61b0433c867b0cee1bc4318879d0afe391c3c4479d909638cc47d478988f617a42bd857f1d26118c48346ff92162432103c07f0a5614947e281b10a4e17440bf8299127e17642ed8207108e080c2a08b711c0e065c06380c502ae07c43ab80b30dfe38ba103c0db0ba214ac03f85251f8a05fc2ec82070eaf10047038191063a0be211ec951129e39d44a942078ba205fc18b893f0a5606c416982c5053209c403f85251f8a14a4200807b1c0e08bc0cb80c7018a08f44ab893f053209c429482070f3a06a42948517003a1d5c3c4479d8f460f8c3cf47578be61e743d287570f411e26735815908be1e22103c2711336) (q (ReplayFast.packedGroup 6 0x155e2ad85570bc919662c285e50ab61172318cddd09b218c40328d50850b196414245538d561a122a8c5530aa217922fdc5fb1b1520d65548aa703410b5e16b87089057065c1ee469d950a1a741d048298b063d22412c5f7035a0fd424647a78b02116a254c4a9094213c2074c0e9199d1cc63d387309047129c24f84f0904323dc13685351161207e2648e3c84df0704137445580f2115240ec13102ad205610184db09e112b626c84f0894b12b425284f09023204441188b69023204441187e290230a0c41188ca900f12a431847fb8a363cf202fc37d00be350a333c8990cce22a23fbc4c302063a72352c0df0c1308fc091c6a500d9047609180050239072630481c889bb0d3c26e47f590e6269c18489c085170a2c45e47f380563bc23f8c03114f10ade08782b68e6717cc399440f8b0a103a3f5c5f1121515762c2855c8b1b16347d744dd89ba12d23eccd7106ad1f4e3e982490476309a3e9cb8f046e2de23d0c05b1e351e7e77186808ecb032407a453789ba0f4429b4761915e05623afc9990ca91d5e02a8dac8e7f070c0df82548dff34bc6fa46a59b1a072233ec103097e36f22e3c4bb1ef1137e13184de8b3334bc0af4575838a15d22bfcb79070a2dea293c03715f5145e25d8db289ab2c6c11b8b04889b09047cc43cb834e1d5a1e4c5db09ba04ec458433999122c741c78c8a846b08d47d0428b85160c0c187886c851726b41808880847b19d4338422f821a15820a1c94b1aa60b9a061c0c306060c3c43740c3910a0c044d740bb929e09dc476406b80f601ac2e8817f0bb6030c10380bb03e62a8a09cc5c70e7d030e0a185990ba205fc035807b0bb602ec1698e2f02721f4c14b8883018502ee0a185d102fe1d4c06d81430176166429485d102fe08f414587d9051614a42e8817f035a17cc28b85db12a202f4117428b8a5209dc37f8529035a17cc28b85db11de02f42358fc908b508f606d81430b3217440bf828b0a52145c11e428b8286036c33c827711e2118c33e422f93a20d8c70d42078632096a0a1c1430b3213ac00e414381b6145c3d085d102fe16642948809100e118c1e540c38fd61fc46f940bb8b3214a4293852500f601ac44185d102fe04cc09880bb0186036c27587d3096a145c3a9847b0be606b40a1895d0d4a25444a986c707d6118c246414384ee23c447788e707d60a2a05dc131045e04cc0cb8187031e1664294807b00d6220c2e8817f0f42176428b81430672030c10381d3049a0bec7b784b30fe60e6405d83c90cf225742f4875312a2254c23186a68793145c03d87a10ba205fc2cc852900d6030c098822f0286081c0ff85410f5502ee37b89d50175081e09881331106095c101821500fa34bc26a87650ebe1d82061c1310266166429485d102fe1e8428b86cf040e030a19cc25b03a615fa05dc6f7089a0ce43cf80bb0792252a2bfc131025a063c441825905ee085415084b31a5d050e0a18147058a04cc2cc85290ba205fc03587a10a2e15041038bbd018715fc06147f3831e065c04f8d2e8fe3075412b45998ba205fc2cc47eb852e220c174886503a6096a3ecc3eb07e226c23cec79d10091f5e13b88e68fa71d7413b87708f630fac4d847ab9ba62e7c06f8b368f3f20d448f8277137d0ce619c88428f3b0f8c401478980aa079a37fc3f107d6244a2bbc5770dfd08f64a7823d08ca254a3b2c72b0eca09dc3d547538ea6255a399c5f512e91bde41e883e8d4b24dc7dc89428cfb09dc4248f5911f119ee0d7848c8aef1bdc14187f48aeb247401344d58f621cca226c87704ee214a19cc93304ee273a035c5d102fe01aa0c0c8f304f6260209ec5f30af2118c7a540e9967a0e14663406b8672176c074813909aa1e8428b859909d615042928529027a0dec33d8aa31c5e081c0f981f9130e01ac0c0867d01b506060d58277066e113447988ed11e223bc1f88579017a0602226c0bb107a249448f891b13aa0d94226818108923442035c52900f608ac28b879d0f3e01ac4da89b1136617cc2bc8ecd118501ae03589bd1e2a1e244e1406b8be60fc43528b37199630d42ba85770af201ac1a381b7097a26ec0e686a71dd218ea3cfc9c5137226fc73787888f3b14a413b879d11e623b447885790d491e7641e8925123e246c4ea878986ca332a33ec957129e23ac4a989510be606b43a1467b867203a42cc8529027a1e8428b82070795030e412881b0fe62074410881f01860f8c2f9867a8797036c404880110061fbc40288070be60f2a2ccc7a70f421cc221bc31904a903a610380e8847b166449b40e98cfa1e843d384eb01d210dc33c85290a2e255c4758937003a08f233cc277058e239a074c529086e1e2407485290a2e007433c4789835609dc2fa88f311ce23b447783eb1f7510de2948517003a10da37bc6f7132d19f63d086cf0cfa1cc2367c80101b60b1c3fe44b78af612da074cf151d1e03a4367475f84ee1e7c3af87650af60b1c35245978daa16ec2cb47578af60b1c483413d89aa13ac292852902791bfe40887f110311bde13d88fc86730b6419c46c187ce2772352c1ad0ded19e635281ad0be61b3c4c7899111fa1d0c4c944b78bea3db219cc6ff096e0b143d082d306721b0433c459991d6253c4a8859912a519e6294845f0a2e19e43ab81a50f1226544c7899111fa17cc3a1846b1325) (ReplayFast.packedGroup 6 0x12c4255834f06a602943a38759090202f4167873d064a19a41f5894b0d8e059c3068129025605fc3a4817d8b9e11720b3c1670e950296290871b12360a0405287bf0f9e0c443e381a502ce05f431786c91e0a1f2a48fc17b129524760998456923714d448d45c986ca15f423085c892370d3c1a880d507bd246629483d6921b03546a3490b861e215a484ceaf10ad241e6e3840c920b126428749038a7e050a2a9c55307ed081e107820692032acc530448b8352122a47fc46b1b9d23f61f189808f4314a43d048fb8cee3f0a468cf8518c122062e783408b0316044684547819e151a412cfb719191e1e33080350f0d1b6e6ea80f0885712bc21546d99ade31c22ddc54b052501ae295806a8b37096c04882548a8f0ea46a144d1819209b21ffc0cb0a520ffc6a144cf826616042368458899702f42308e051cc22092239c2170b6e0bea215c2130e0d01ce0288072879b0f347ba43a3879a0dea1bac1e904d90b5e2c182d6863f15e4232859a841b0b6474441df82ca0c240be41dd8a520dd41ee41698bfa2202055c237097a097c29f8c90801f0ca40078ab106560c62007c0ab148a003c0f1832b06520efc53f8a268157003c21d81e2801f0cac196800f15ce02ac5418a9a8157003c57380ab151e05a40ee8a6d0996151c55841dd81562a3c25d803b02d202841aa81c71432003c57382371d362ac417181dc82d302ac5478a2702d229b40ef8e9b1561077e1068d3f02ef18ec6bd4169944e00d40558a8f001e2b9c0b48e9b156205dc7548a4482d308ec32b8e990243185c69f80f184be082a055c0ab006a00ec5138efd14d902ae74d8ab1065e0cac7688adb001e2b9c25d8657033206740c58193024205a451380ab14da07f441a82a901e102ae044824b09f235ec70e86430c3e02ac18481dd885628e45724169865e0cac7688adb09f23bf453b8a6d04563b9c29f83bd15bd048674d8ab1065e0cac7688adb06aa2914080812101423bf450c4121944e092c0448177024202aa007c4bb068a0cac19781dd151e3b4456d84f90db6289c01a866101121a0434586871a8218ac37183a307420f0c0078a4509f2195c0b48a9b1d7628220b4c0fd0372152c080849b0c02077c780400f8cae06e44f3831f1dd62a6c2a5849b09a613442678ad31e822814028800f020a05a42b4856b0bd216ec23986d88db729dc77e822b141e29b20eec6db084a077457246db948a23ec33086db11fe2a6a47dca4506aa076c20f8a9a8db7040420ec0390839077647e8a6d11fe2a6c2a584bb0cae041447d81dd06be1984513825f1a9234fc36d890083bb13ec25d83450cae06e434086851a7e126c36e8901144e021c10581dd006a1802480c4fb046616ac6e48ab091ff13ec25d8355068a195c0dc8eeb1d76076c5228ae5006a021c33081030a921a043008d3f0936077410548fd846e283a47dc49f099229b4507832b065e08ac11b8223151d23c6726857c9087120c720403f807e210a477c5ff0679233e1f5894a84e7088404a8272910f12f44384291820a0a42274c4e909da12d2438c0330d270924438426f838609ba152c1b900a23a2a0f1c65706560cb419781e3054a2a1c5098693143a076c549888704a62ab417188fb055207f45524887854a078c1958329086d1bf615488e68d270a940f180a104ae07fc1528a871426082c32a861f0d2602840f1822b13f227a453d42a5854a287437e80df13f2221c1528a1d0dfa037c4fc88cf065e0cac7688ab90cae35ec31d86471a82189c1d08ab507863d02467c2a5143a1bf413d80df13f20a9450e81e304560cbc1958ed1157213e43f8888783fe29623f8c4bd1dca35ea37ec2a5143a0cbc1958ed11572078c11586fd14b21e466bd80331e8e190a37ec32f06563b4455c82a5143a13e40f1822b049a2ab43c88a9303fe27a437e8a851596188437085aa8f230cac1968eb91de63bac5618acb0fe228ea37ec32f06563b4455c82a5143a1a4c1a481e30456195c0dc89f913d2014454286170c0204140808ac3085628ea152c1e3049e296411584bd157d078e0f1824504661e4450e41e3919e078c55282a5110e195c0ce832d065e22241548a930dfa076a467c1e3154a0a94443819d142629dc28c4887865e0ca47a7888709de3cea152c65706560cb41978329111a22ac50982a90446088454984af0549221e196832f1f8e0b1c46741e383c629dc50e8245033a062c1978329110e3d3c10080f4910f078c53b8a1d048a0cac197822309e63b9c0fe8a5883c72a1c5098233065e221a0f0c1e30c76002c32381e091af148c7de40f9833e063424280f910611d5e0dc87569187120c24288ae9183143c50686e0917f022406f803304823ada45ec4c30722355245ccefb039915be16c8d728adb15bc2b684b4916f06a470b48af89b20dda442c1b5067519263248e8c91030b7419e487589b23afa439c5d10a521adc10085ac90e318746bd486f8a52350a23ec47b08fa25f2436c6b709e213641ee458589ae161425a48698d521a7a123c2470b5521961258d7490bf19146bd485584821b12429c249141d211e25e8f169087043401342918a9e0a4203ac0751bc1210626181cc8097012c69d483d83fa05723d3c46d0f4d20de0d78e148b13348c0f8445b8b12116a178c2f11cc51aae2ac829e8ab72cac5948383164d))) (q (ReplayFast.packedGroup 6 0x1c6c6d080c906ea0b1c3b5436b80fe37d21b4c5230e8508b6235822c86a30c246fb434d873a1802193c3270ef21df4230877486870a0c13d80a50ee22aac3b4432788be08b216bc1f905ad0b2e1908327014a1d72116c34f06a624720f0c1950bc9022e3b58a650ef1008e0f08023002e05346f540238046022c1a68353186e331466f8ce10986153c2b486ed0c8a04120f0c43d03c20d4c1a6802317ce337c0458c370fee33120f0c5a701b504162618fac8047022c00f822b004612c41a98351020a029416582250cd603f41488c65045a325a082c3510686007c00b8271020a07e41b4410581160d3c1a981e118ca041462a41e1898600ec0f08fac86d3022c1a98c2118fe130c148848f1f590d46154808b003e005c0fc824118410d0e00b834d09fa0d341a98d09069e33dc00b82910cc634e428f840683cf160c15e41058522198c69c851e803f007c045c1ff002d007e045801f06a21c7a045c01f141e007c3ba834f18aa0e0463084bb077a2e0401a84a309560d7c559868b0a7218842788a8515560a0c3b8401f869a313425e8353069a342400f81050a9e31340db835119fe0d3c67b87750686022c48881cd0c761abc49a840b06d20dac1cf849a81170d342068d0d069e33dc00b808b198a07e46268c791f56079a206c353069a342400f8c4d06a233fc1a78cf70eea0d0c260840d17fe022c66281cb06a60d3468480170c7603f414884fd8552101e0fc8c788117053400b401f869a0d0c3ba834f19ee0d4467f83531a12313465384071a1a10342a484c1036e12cc01282a105462994170877906d213f4647834d0966329c01282a305d233a45ff80170116053400f440d8a9213040db80370d8a040c31d86450d5e102c206836906d618e41cfc39f0c01101e1a6843d189a24443ba84b3004a0d3c1a982a114ca0d4c1a8834d1a1233fc1a78cf706861dec3bc840706d206dc25e84f91cfe07320f3c05509a6079c15382a90f5e329a38fca0f18b51c3648589088e032aac3b8408b802e0d34662814d17fd007e1998e890ee1005e00f84a3069a005c045822b048234d4626408b869a0d4400f8cff01160d3c25584f9094613c429c8b5306a6342467b8343024631340f98c790372134c3808d0d0a9212e46c04701811612cc2518570824700b409146db805a13e41208123897a2302045c34d003e022c62684ef15561b6c12081228db70d3400f8b5301b2039c38f8d051236100a091c01f069a2d4c016834f19ee014c0914669814e048630c860f00d9022e1a6801f16a60d4467f84a3002e07f40f98cc518f2022c6748d351b9208ac1268bb1191e00a406f81211509156e01684d3117106f611f8f2a817f17b470b401f8eea0d3c1a8801f070a00bc687855b0a7202fc6768243156502fe00f8385017e0d3c0de455b803e0e141a78f1d017e07f4666808b19da06f60f98c7b069e00bc25180171a6a08ac6e4824d176e324c06f86da81170bf419987710bfa0cf200fc0bf03e60d445ad834f16b202fc00f84a3002e2c6428f864b0dba022c29c84bb09f2143c1158d3481170d3c5ac8b190a3e193433684a3002e3c740fe8b3b1a6a12cc012876b0116160c15e875d0546083c4c140bf803e0d3c1a68f7d0cd202fc0de83851632147c323863b048221020dec0bf0ab606f4101455b869e0d44687834d1efa130c33484a3095613c429c824109f23b9442041bd869a0d3c7be83531a2a19a42d38d170a9206f205fc1f7069a0d3c7be84c30cd2007c1a880bf070a343c666876b0e02073c0f48f1d0c821d74336808a817f0d3c5ac8b3b069a0d3c7be84c30cd2007c45d84a309560d4c3b581cf14ca07a432087790eba19b41b2877701160fec278408b8b2213bc16582790f09007e1a7834d003e12ac1a982a70e1a3df405f8b59011607c40fb891b014a2cec163877701b60d94267877881170d3c1a684b3054e0094150870d1efa02fc2ad84c30cd2022a386c4b3054e009415081f303fa1c3205fc353069e0e1468a84b3054e00941508cab0a9e00bc1a68833017e1c340dec4c3069e0d446878701039e3c7432085910b4e1b8c39e40bf89860d4c1a783851a2a12cc1538025054232ac08281bd06a2343c017801f068612ac0f881f71236029466682c701b61ddc38081cf0f0a18ec267851b017e383c3bc473d8ad2345a045c35316be04142a7835116b60d3c5ac81b709620d0c58c81cf00aa18ec300864701fa022c044862705262c84579825d05c23b62386c34f0e1a0e146558ccd055231ea386c34d069e156c59d82a916311c0629c86d3848225ea334c02f00762c4228fc4d30f1111ee16380da88bb07a44c18df1041e0a8a16dc38517690afe25184ab09e214843b8428d87f60d3c1a88918814b02943b881b505b6148478e416785a205f4174833a814b1cd43b8871b1236029405e8776814b02943c5871b02ce12cc01282a30ed605f60d982d10262220415f4167923605f43c5816702ca1db20bec47b09021eea0b3c78b034a246c0b386d315560a34094812b02fa1ddc467877c851b0c9430681830c5a19c43b687930e020c9448d825d068616c418481df05ce3734146877701b617a42bd8d210b96147c3864167864a069431a81290256059a0bec34f06a61f140be817e82cf0d3c1a9817f0b9e11743bc40a58e36069448d84b30946) (q (ReplayFast.packedGroup 6 0x1c5c321810515920efc6bd8a288e2f2b843928a6f140e1c4c30988c315aa014c016807101c228a46d283bf15911c4e38b88c307721c4c56a419f833e1c944f887230ac61cd43a889fb00761ce42128a030a921cfc2c8874a8e73158c39a875113f627b422084050e8e1ce23a8c72513e210ec21089ed140600dc2a481030e8a102c22288c313f91d160818a708e6b066c0c687351d6227ea39ac3550e691c8e505843d087227b44fd87230e6b0e0c39a47238e4a27c42618a0b0846382c501419f8e46067c0c68745014203d406f88028e8b1c8c3ab87450ea21d6c1e28759143e0ecc511475b8eb60efc3aec3bd15811d6e50f83b914491d661df83b715751d5e242895e8ea30654391874b0b4e1644392802f0ea229cc3628d928ea31c8c6d2474b890625843a4c96508c6036a3a2c8c30e461c9452f87451b4a2ada3a2c19b031a3ac2391c38b07261cd44618ede832b066c0c68723033e066c0c68195146e1d1421888348e8f12fc700472583fa138e0cd818d0e4a138a3a2c19b031a117c0af47438206107238bc8c30e2e1cd456a473f93f6364c505473d890612144b7836512ed1cee1a28347156d1ce624189f506b6280a39bc1f714f91cd646189fd07222ada397c68d0e191cb6217843915911cae01680728e53037c3ed472794162b341c28ad88e4b10c40af47238236055a390ca6b13e628ba38fc1ff02ad1c7615482908e37090409147178e2e281c1c28ac88e271c4c503838915c11c5e1c5838313f51c4e1c5838714011c063808ac1070a2802386c44506e11c1e5258a5f14b628445358a6f0cc211143cf470187020e244fd46ff95763a8454446c58a92152c3628a6a8ddb13e427d8a631d42293a36ac3871d9d1b462b584990b551b166b58a52883b10746b246b98992372223bc14d0b59111e514823f14dd0f1e22283c5088e0f1c36884768cf715242a5866b958a35ac54a40d3819e034c25846638206102a31cc26f0e2e09dc13d87810a421dba31bc1c503820b4c6f845f380c63c622dec09d0a0e08922cec0d3004d002e1ed8f7480030004005811e86df18dc1b74599897a3ed22c2cc4d162200bc5598c5a8b0723ac4a78951126e235c4a941c9836e07222c0c4db0382078200bc0171cb110ae00b842a807f005c01f44e9802e13a22b6c0170ad915f600b85848af3005c3c64575802e16622a3c0170dfd148e00b85748587005c161451d802e16f227ec0171e3d12d600b898a8967005c74144b1802e39aa255c0171b3d016600b80588947005c6dc448f802e37ca244c0170e0d121e00b8d3088d3005c697445d802e34ca013c017004d115600b84b4881b14fc55941e1802e1674282856c8327064c0f040bf835202fa203c3310e19059e0d98166863f17c418f43ed81a21152165c46105950e7e2348580873b17e433d41dd81a607721bac4bf1a890da62ff8d8a80eb04bc03a427f812209fa1a9c52d0a8d0d3e00b825d04de37ea1a1c46106d10cde1288d4c8197032c6a1433583860d0c19b81bf03820cd41a18337037e070c1a7824118490d3e12f826e86870d0c19b820d061a0c4439b4343866e09bc10682710f650cde39f8738866b319c11b8c1a864f04cc3d3430584ce0b562e88189068109be3ad834304de112c19a834f07d60cdc396426f8eb609bc225871684df1d6c137876f1f0e3a42137c3430eb60c1414182e1066206fc0e1834f066e09bc17e8255064d09be13781bf0382070c74882670bb6065c16a8797106e0b1416382030f9a3d043d387b50b921f02182c75b050607140e081c31d22357413385d9060a1e6a1a7c26f0382070c6ae87bc86871d6c19b87c908963a4439485d1050605fc3d443378382070c6ae43358eb609bc19b83350e510cde3ad826f07ea0fb43dc433587d21c8a193c7510f5a0bfc3cd426f81aa14d413742f189de01aa16bc0b5110502b62f980ac84f30bdc17a85051dd9022e0658dfc804b22ec0458025071a0e0c5ab408b804a2d341c38b4e804b0e2c1c9839119e5008e184895c803f005c0cb80cf01a6057c01f815a802f09e400b84b3004a0a840458591064e008c00f82df19390b2e2918e7484ff09441784017802e0b5c045401781160c9c2378016803f022c00f870084f311bc045401f84fe246c00f8337066a09e4045859106a60dd441882cb06861efc2678829069d0b2e48d82791062022c19383530e4a1cac39784cf10523e9c39382cb0e3909fe00f808b09de1c4a00fc337066a09e4045832706a6007c267807f002e13bc2cf839d1e92246c0648e0707c20e7c13f873a873f1efc1a7c3270f321f2c47887c2859739442be401f81160c9c115846f003d09e6045834f1c6a1dc413c874504fe0b2a13cc34f011638d43b883750f6e09e4722876286eb13bc045434f811616443908343059713bc3db42bf89a6040c3ab428d8b060b02116c5f3090d02964ad811e81171e4c19382bf0966009406d85e9045a1de43be8775051a1d7448d80a50eee06bc1f1848d0d961ae42be876b01160b1422e408b92361ddc05281af0bd20f8c0458f4c851b08b43bc847f064e1dd43be834f011617a4165873503520da424487770d8e1b5428e828d0f090d3e2d7877a81170d3c1a985790af6022a15fc2bf0e760c4439a42bf857e0dd41cec73b04e21d721bac07b0e7609f419380db0efa) (ReplayFast.packedGroup 6 0x14942a243658fc61f9c3f287e906ca118468945818f3a20222b4cc0f16d6221c60443e3913a228c1f1889e89570a4c15043e9977e318c2558d1c87cb0fa42b483e511f915a61f4897107de25ba2acc5030755155e360883e8aa3204c1f5899c8a2b1ec440d44e389f20d2425c85491afe35e215fc347057d0a3e154828e857f152425c8089006213e415f448598b6315c62c8c5d183a31441c3844502061524764870c829b12140a644ab820629a2242c46708ca25da1f4c96712be0fa44b244639f9a23344638463119105c60b8816f004d120e230895288f300a453d4477826a0462223c18912d109f6196813102d906ae0d5828304ee09f44c488f91152111c06d896b0bea261423383f11cfa1b2c3788477066611e44c2896b08ce3d24056894088f315cc7ca44778f1e3d9416282c712823d244c185870b16084c2758454888f0a0c2778988888337a41e044258a92198a20ec09902d9102616f815c81f303e42f9440581f216020f0c0f903c10f1e07c86aa873b03e447d439b81f21452139c0f904e50db607c865886b703e4787434d81f219da1a2c0f90aad0d0607c855085bb03e42c4413f81f204fa149c0f90ab108de07c84aa822303e4088405981f201620d0c0f91c45067e07c85a0833703e46cd419581f2359a0c6c0f91a95041e07c810682ef03e42f2416d81f2068208ec53f0e3503e6242819501f20d5408e816d02ee02847a0819f031a28bc52f842508620e040fc870682ef05dc0cd819f945603e20cdc0f90976047407c8195090a3d040cd83810525066e0ca81f9090a06547a0819f03360a4a0cfc18d1495066e1db818d023a03e453183571b063b3a0bbc195033603e408e83e106aa283c11b8a151d420f020b6c16d02ee19fc07c416d833e0634345862b02da03e401c811b14e6108c390419f832a07fc0b688c305ba03e425f8681068a065436286ed03f2292c0dc819e85bb05b4149c18d14bd05de07c8039023a0654241848507020e346ac8ad5085e2b646b2841f0d162a5c315835b13e62b420b6c11d01f206542418485020a190c344817707020e346ac8ad5085e359456c411d852604740ca816d03fe0ef416e824114210b76122816d82da0a4c08eca41023a106456e8103085e2b8c20e80f8852710c408e41fb8a920afa0b6c0f9032a05b450783af03fe298a0b6c3bd01f20654507816d033707fc508416d81f23d0c07c8089006a121405380d9080614e4559411d823a2b841de816d032a07fc223416d81f2065408e8a0f02d906360ff819482ef369407c416d83fe29ba08ec0f902da0e0c08e844502ee10940ca845f03360634516417782ee290c22f81950ba6177421e84770e9105de0ca845f0336063408d8a2c82db03e40ca84851e822b3c1de8a210cc206542428f410d1619146bd81ff14bd047e1878836823b03e41c18efe81f304741dc85e10ba6151408e811f077e0ee407c411f823a05b41dc8ae1023e108456e416d885a047208fc11f023a0ee45718549077e28940ca8ec3159e111421d8a41020600c43a2840a82ab361c6bc411d8bc2174c242811d12ca257c0aa8ac107d215144b34155832a07fc08e83bd02aa2aec75087d304ae22720aac3bd143e047c566819503fe296c260811d090a257c7618ab7090625841b6877312c61cec33d839b093605da08ec195023a2b247618ab70e7a01a42e9818d090a05540b6836503f60e5c34c86cd073a0d044a841fb832a04745648ec3156e05540b683650e7a12141f8807f100905b60ca811d1d862adc39e8485090625b41f1819500d2174c0c683970d321b341ce834112a5047608f81950ba6120c2ee848508be04746ac8ab70e7a119c06d82df0b590476241811d029b25942318960823b117c08f85d30bba04742d680da823b047c22f8965090a120c0ca8d59156e2b3433d89e5058a05342208a3d080a19ac4b180db12c2257c16e81ff129e296c0fd85f9020211e437386eb01fa18a4149811d02da0c042d983c7106d07ee2608568833f134c24d411f8336063408f872d08be10f40ad411f887206540aa8ac9029a28f40fd8a5b08462b140818eef0c4a1abc01b81b7023e287c1db8abb0696120c2428f41156e1114204896d09c60d3208fc42308722b1421e8a3d020600c4217819f069606540cd818d02b6047c0fd862514b606dc30084e3887206542428f41156e015439b419f8112021c37f4195832a0b1427141958e4a1c040cf8195085a296a0cac7250e0227c40cf81951186297c1c28151145e10bc20c8a730cfa29aa380c19f032a1c5c39a870102a206f41aa8385085e1064461872715a21d0c51f47018e6a1c5c3808739070a230c51047399b4a1cd60cf81950e6a10b40a88a3c8e6b1c5c380819f0e6a10b450f4735885a35ec3218629005a10644f98ac48e47226c6d088a28e2f1c044f5871713f60ecc4ff88870772280238bc70110a627aa380c7010e2e0ef45004717833e1c040ca87250e2e0ef45334717877e1d740a888c30e2e0e1451f84190fee2b4238bc4c302a20ef45208e0b15ba108c6b58ae30e8e2a62380c3e1077e1c94461871713f6296c55b80530e02039c12088da8e2f230c1f083bf0e4a1c5c4f889fd0e02369238bc72501ce0e3c461871311b2297a389c38f1b49067e0cf87130e4a29bc38b83b91b4a2b2238bc72514de))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc1388e53071e0e4c1228451085a2eb2292c245175111461228ba687ff2cbc65a8385196d0da665d8b2f071e32d219fcb2f196a0e4465e40fb8316067407d433d963632141c78c82828305040a5816c86770cec19e81891c750b0e02880e70f490a56794822505ee12bc1504271848a2bba065c0cb175503be1228b868197038c06f8b4480ef189c76a864e801715a41de85690a4a0244115800b1cd2032c077800b0ad21494048822b019218cc03b826c81df07e4005c2c30ad2149404882410196002c72b8271067e03bc31882431bda2c1c14a80e7104d0cfe0658e5710610b0e1208243188109c67ad80ca80170904065800b0bf60da4077827104862c1c62080e7105e206c0f481f710260b1c61740ef8ad209040658243160e31041c78389187630f41da80ee830b12ec2a986f2801715a412080cb04e2002c26d822b019615a42928091102207a40fb833b067a06142e685fd017213c400a849f09423e9478342718a4a09c4065400b84862c1c620838f071230ec0058c3c853702446ec4005800a09e60fc8e5681df0f6c31840778bb20cd401e80ef00ee0b0c29182f680170ed4005427184c2381a119c29b08a9067e6758b45070a3392065c22b019609040cf8233065236d419f85ff030a2ddc29287111dda02441108d4d033609e400a82b5095508ce121824116ee067c065822b046630942de8eed012208840fb820118362c1c028827101b20ffc2d984a7097601bc1c2838f072230f46208c4306ee150c228819a84e309040658b77045608cc6128eed04022c1c0488221033e3efc13885b3877e30ea138c4a7070a0e3c1c88c3d1882310c2a182710335067e121824116ee032c1158a57046630943888eed094e127c282819f09e10a5661f83c5187909c622883fb06ed032e11582430a4a16f42d980d90482177458385690406032c1dd8c3b04e20ffc7ba85c7187909c612082430ad2032c1dd8c3b0a4a08ac7768505093e129c38885dd160e295c2d988851f1e06342f240cb8bba080c11585250ad21c441208243160e16f461f85b3110a310406582951eea09c461e45e58722310a138c3c5122609c44d845dd80fe16ce292822b0b66080c26d824116ee3bb424f85e50456149412185b3040609045bb809104423bb458387f91f7e0a5462083bb0a8630ec0cd8391070a310c2ee8c3c852b0e3c1c48c3b052a30f22f2c8ef067a17f427845dd88a223da14ac04700ca0a522d9c22b0a4a15a40488e688ad309045bb455187e2255a14aceed0122129c14a82208a4b090c120870e89831d9c17c442782a605140b64295866a009c0f8816f052a09e21a4c10b004d06e603f8005800a13bc1a481ff03f206e47a08041084e130455580b91ed21fe228ac63909ce138a002c3bf0009125e257829e800b1454290800486df0a5410f8026800b0ee40024365912e11ec44d41fb892e3a32002c1b903f200141a4851500fe18e427381ff1e82131c27181fb00f615120fdc5cf0a4a07ea15fc2bf06dd07ee210842d076607ec47f83648a4b0c74248844c89830ee4260451580fe0efc418840303fe07e40dc8f4109830ecc22681fa86cb0afc1b2449190620b144778484869301fc31c8349084e0f8400281f9098e174c273852109c6121629286cf07e227542a882c70a290d260ff83bf069110ce2e785db0a890fa6096811886930ecc11581f903723d040fdc43908420ee4216843300620fa42488485183e314c62f834903f5124601886fb1a2231f468e8d19097213e43c8805509a61fc413d88b8888b0624251443396fe2efc37d8bba884f01fc418428d851a0b0426b84f0800b080400241ab901e06ac4ae42bf884e0afc46244279d2a0f9c469436586ca0dbe49687e8800b0ecc00242bf87d62322002c42703f206e47a08421077e0ee421682bf03fe00146648c31110e2e6a002c36f186631b466a8cd3098200121b7c347078a13e425c843316ea2e145d18ba1036e015426983870a920dba219c3c507421a8434f86450c0a215460c86d5186d0afe6378cd1173e332c15f8cd883f7022427c84b903f5109e0ff83b3084e10e41dc8cdc884f06e421c83bf18722e9466b8037097a1a4a0dcc3bf1e8207fc10081f9037211141dc856908762f345ef8bc116c62fa46bd8433084e18ec5f3849117c915a65f1843f19b911160dc8201088a0ee421d8be2888b06e410084450876155e1d98be089230e1c3974445837208040ff844508762f02222c1b904021304438843b06e30efc5b1423f847e1242002c549088a0e1c0028370837310ec1dc842d037112462d984910be506e60ff8421037230445e48439077e0ecc609844d0ad106e62f2842100fe18e40fc8f41098e174c21c83bf076620c40dc84e700d615141c385ff0bba247427185570aa20b1c3ca45b381c600cc51885b28be7038c0448ed30b6517967a085e50872301a2abc5570c7207e441884e700d61bbc27189b5058e267a2f2c07f1e82300c2e98c050b2a27542abc5570bb9178629f86d28bbb27544ec45d389de20c22b4c5950ad116ce0198a848ad313042b481cb0a923a5a0dcc53f0371001634a86910c8a181c00245a1849213e43f84589829a036a002c40b000a073a292c84f0d9e11ec4d044e39546173c2c3852508a906e66028bd11816305c60a8b6d09a606e412284e28a4b) (q (ReplayFast.packedGroup 6 0xb4352429984921fc2119c00b053105be0b782328c0b15840b1c0c70c72058a09fc095013204fa220c4af088117d61d583c08be726144ab830f10c117962e1895c832715042a181928ba7095c11485c784ae0ba412d45798e8215e22aec38b1981140e6c785028a8f0d1422c45258432095a119c33504660be2291c11302d914365428e431af1140e6628ba319aa12ec01a850f1c862a12247c9571276036c1e5886088bb0a742ae829e818f01fc0634233842e08cc17b40238046250a088c5e302211006257850504ca05da16bc45d08b1058e247816281170b5c04540c78802031a27ec85b129e0c3c4b540c78f46022e200808a815b37bc056408b811601fc46f8e07018a031c258844689db3dd426c858d06ed0f8e66d8ccd198a30dc0d7c3811e55022e29082df03620b14005820105a6022c06d88a3113a226c0d7889707c63e5a26fcf3711510bae17588a281d30ffc2e180e889af29d46bb44d18bae18aa1c3c4d1070e0e4c1c48cec89a32d14678838b19d50bae44d88a91eb2211213ec27d05d637c2243c389188911c625d87d90a1d066e25384af0b1e066a226c18f013e121a204c859061a219a1e9c03916c102fe09b80be8223148c013811109f90dfe0168e8480c7018c099837e830b0e3c0c24337866e314c630838b161d0e1e5a0838716910b6e5d782db15e10f162348027020e056a19bc9a307260e1c58542238a0a088a14ac605070e0e3462242818a0a05da13ac3c5074221a41fb426f95da0924582426589ae163a122c38f0f490906223826682fb06cc74040f385de38ba057c14f01e501ee04c8f70801702bc115817d04ea01ec555881100160904132846d08e2035472b882103f239cc6a383ad04890996005824102fa02bc115807b1556204413a8d2704ca395c0fc8d4f07220e4c14a83b908990996005824102fa02bc238424180f60b7c115846f04dd002e03d82df09da09d4197817d015e002c1158dc90482198c20188311f1609fc26f839b04063dcc1328426848308ac00580af04ea01ec27682df1b9205f45558811066e07e40f584091bb202447908281101a3c6c120433784063da47344281845602bc03d82750776011c1da8d4d07b6174c7c5426f899207fc71e815c848707dc0ae407b84ea05f4057824303fa07dc72b847104ea08ac03d824303ee09b40668197031209a40058f73015e18e46ec82d314660a0413780470b8d09be115827500f6090c0fb826d01a2395c6ee817d05b208040fe826e85030ba414f84af1e0d09be057822b080620c43198810848709d40be80af09a2090c2818625036613441218b7104ea080c13084db02fa02bc005822b104611c427884c7050209bc093804c850309841978ddb044e351c04c83d2848708ac03d8275015e002c12181f9007a0cdc1344243845602bc03d82751e423764312817f02ba117c0be82430bce02840be800b05fa143414085248a1b02bc405850d101d140e0fc8e5708e11346115807b04ea13240ff81f31c7a104e223826c87fb379c40e866a859706cc1948d9d1b8a19aa13ac17d015e17d20dac521063905f6290862482c7142422a40f382a2080a076c4130ac102fe2088456815f08ac3128e3500f6151c05784d10a421464411881f0cf902be2a38625001608ac02180af05b203242818568815f151c021862505b201fc46f81b5015e15d422f846900161ae4101817f0bce1484050832905fa05f41f080ed01e60ff40838163004e07b423582cb04ea21244798e7b017e249a165c00b05fa1a4416588b713be17cc4d288d713b50b2e43f85e510f619fc165887c8d2324a449880bf10a105f60da83291c0e1d54259866b021605f22a3c6250a8e0b644b944d19b2e07e426845478c4a01fc16c88df016702cc05785468aa70bec2da85528ae313141a085708cff212c13a886a848b09146a7467d92422dc233dc0c7096119de7918dc9040519ae26d82dc89bf09fc04884df0735198e197880d0a6a09fc1cd465984c6080a120c2411ef916b62ed85d10b5916de2da85b709d1116e26c845a8b670cac0bb819b0b6518ce1208f7a8c5714242be462584560c7400546078c0e2cc41c68b368c0f0e441c98cc28c03331466d838f167515fe2eb8600848b0914120857e8c0b31341c08c548c03142417745fb874e350a2fcc2210446004c24f8d348beb3cfc47a42b7856e0bea2f9c91704ea275a2f2c84d04ea21e22eec5dd1a6a004400a8ec106f5177624e84a11dea0dea079c0f301da05b207cc0f906f1113e22788b08b8f106c08c80168b6716d422a458b895e089a2b4ce190ba23d5a2a9c5b708a914964318e7b12fd140e0d9826f06350bbe2c5858708a909be12e826f065e086c177846902d911c6201883108991146281817687a71a3c47b429584823e6a138c361004d090e40482811301067e0bb82fb0526163a077c19f01de2d041c08b3e81df0e241c78ce28017002c115804b0ad203bc23884c903fe07cc0fe8d351c7a00440098015044a129c282824308a209c42d983850aa614946ee837d07a616346f382948b6708ac077856908e216f4005804b03fa16cc477893f1f7d16ce077820d1f1d03be2b4822b0016012c12e824308a213240ff81f31a6a38f41388e5701de00446ee8525070a189c32786131dee09145b24569801608ac72a45538016) (ReplayFast.packedGroup 6 0xd45bf416f930a2184184894681d3113428740c389de05bc2a0833d01860cb40748df10216150c1ad80c70c7213ac38482ef042e175c1d78508833f036c4ab82c7127505f623380da818703a42188dc515ae030c074833d02de139c275817d0a82150c0638639033e049425585530631067e1de8258818703a4218816f02fa031c0cf80c304060cf412684e709d608ac2a085430c7214e46e282bb03423544768858904c9067e0b78203067a093c074819f0862140a0cfc589018711ac0b7817d033e1aac06386cf018604cc101833d049a139c275822b0a82150c31c853915ae37142a381a10a0e09963978cef1692238c67440c3826605bc101833d049a093c27384eb045605f42a08543018e18e429c845f15ae37142a381a109e6099406184670be5099617b83910daa2bba0cfc46b033d06ae59780df172d067e099816f04060cf4126824f09d608ac0be85410a86031c31c853915ae151c283819f0dde1bb45cc802f0dcd067e27e8c6b165e32d419f88e081d3067c0b780c70c7213ac3848203067a03a41268541075e15fa05dc0bb1005067e074816f02fa150c2a0833d09d6139c1018319049a057475a8de7018e18e42a982ed08d6067a074c16f088e35446f384e709d60cf40be85410a86031c31c81a1051603a42c68709103a0bbc0d183bd04b2141c1ef81ab01861a4420385f30e6623ac3fa834312a506ae0b7817d067a08ac2a18541018e18e427584e701d21c246f381a11be234941de82ef04b2081427983e10a720a943e881ab0ffe050c40440e98516031c31c816f0a86150419e84eb09ce379c0d0815d1d6a15c42238d5108be05f41f083c701d21b3c132836d077a0964768836886db04cc1b6426582de05f42a1854102ba3ad42b880c70c7213ac273833d1bce068414583c701d2111c6a886390d9e117c1f0846b04ca0da61ef80db0cf2160a074c3690d22101c074895c86d332645ed83ff196a1d1c65f428b82de0a2c0ae41a183421b04243428b88d60a2a19ec33d103e080a19ec4471aa205f4063833980163b72152c2a500062abc17bcb3f01be2e9a152c2a5155e0b6e01c802f15f10a2e1fd88ae82df05bc19c82030e460a2c27384c902fa031c31c82db0d9e0bdc1268319086610c46e28bbd0aa636646e7858885ef031c36784c901961cbc06386390866096410b81390b1210c45de42db818e1eac4018607086218020b7c06b04060ce40e987230516139c26484471aa2057422f8eb51bce05f40638639067a1aac367816f05fa093418c854505c2154c2f38d990aaa123c1f8816105ee0d8c16d8b1f01be180c5a742f787e206b448a8daf01be2e445b48b8917762efc12f81030a92159a0b7c0c70d9e18e406583330e5e21643b3816f09820bdc0d282150aaa12ac23480270bce019c2f9836307e2245406f85e5177d0cf611580c70a721eac27e83cb06d2093418c833d05c213ec37586b30daa2cc21e5c7d51026206c1e5882e86730a2c063800b0e461c843d587dc8197032c07180e715dd0b0e005888e85171cb40be82c30e4e1c8c10186ab049e357406386cf04a61cd472f872f05160ce463a8ca104be1bf239ac24f04a613042188dc48e5b05f416187270e46080c355824f1aba031c3678253045614e46f384c105161cb4397c3330047008c42b472d86722fc467284fb00722aba145c0e707e20a2c479833904be2c5a161c2030e4e094c127817d05851c9e72a82028e4b0bbc384472388661c22390c52106c9107604a841c8d57036c49c82c7129d121e0d086aa87030e042438b0887030e041c78b0a8e2f0d346ec471182160d6a387cd6917451af62ae8b3b0d7a33122a8c551100114161cc890c85e70bcc28247078cce1c8a380cb5301be2ec237fc25f0fdd1bbe06f86ec8a0714e428146bd870a333234ac3b119a90b0e11580c70a720b0c1b4833d0be613ec27e83f119861a5459b44fd8d7a2002161c4fd05851bb65988aed1e5e2cd2281c00b16762e8c06f83af0a050a0653b82811e0d1bae5768b99171600bc36946e795662e7236ac035155d1b4e27d8aae889b35c41ae434b832e1132152cce717d62cfc639834b02060a92362c02f00762c122a3c45b08aa15f42a346c1842e1152161ccbb18d62cbc1618cb48d2b00bc557467f99b6039c122455d8d2a157459845b9816e013202fc05f115d030e061867e8a0b14142dc445189b20f7a0f0c1c303c10aee0c48dc084cb1154132845082f705ec15d46ab9c6e1152352c43b07810af617782bc8d3f00bc01c8af68d33031c401469587220e0c5994693821e0a8a33fc67f13560c244e7469193a625aa33fc0c310ed19f62ed857e8a471274704410f821e148a335c96b128a050c42d4207840e095a27fc24d0675114627f845085ab0f6416a83d686230c44185895c8cc7171c1514633807618ca11ecde5047a0b9a220c4a7093e11021e9c03507a518ce019803716cd15e673b83c089430bbc2bc447189f211c2165c1f905950dbe0e1836e89130e2c6c4440d8016103200fc189003d005e74880168857127c21543ed80163d3a1cfc44b09110a260058288850f002c14342bb8352358209ac135057504be09783ec826f04dc1cf408b811618e2225c44b0c71089e17484a1049a127c459822688ff11fc71f42a580560a92315c5db10e50a1600582848c4b))) (q (ReplayFast.packedGroup 6 0x250a02cc0750c7201642ba41cf897e15aa0adc189032e056a0d7c00b058615fc233889081f70d2c33e82c081a7002c38240c5898a372a02dc02d039d01160628c69045e03ec1128cb1018a31a40228c2d153e01d431c81af1952131c21a81b90c5602ac64080d300b604fa069c63901a506be07d8045185a36941128cb1071a091207dc045185a002c07d8a0f195103ee0d782251962131c11c8075037221d431c820105d603ec0c483a510de0a2a08ec4f9023908e60628c69045f2cb41128cb101ce0114616800b0b3106be0228c2d097a01146168225196232b400580c518d206bc654805509a62f6401b88b904ba04845968075037208041d9891905aa1cc2090c00b01ce04820aac4bd001605540824225808a30b41dc8a2b195103161128b9503f203145964225845e08e41128cad00a60114616800b097a1c140738cb107760992112c065044a136c0058a9f1eea0df40fb827e847307dc11c8cad00ca136c1be8f75044a002c54f827f993e35b4272844d01aa14d413f809104a20a145ec80751bb10a166b68069023605746f38133073605b40d9836484730e141c48ca9077632c2117c1f91659089611784db044a07e459681f7008a30b46d28385195a01942728d6d06f908960228c2d007612f4651800b15422a7412e81f703f207ac0e68c9f165a190431f83330e26089433686dd050a3694658853d0a760e1465682c9059a05642bd8edb195e16fc11c42258016011445e8c2c82430e2438240c581be0114616800b005a35ec32186130c3e2a02022c045018a08ac129824d172a32040ff8b2d0052037c76b86171a7e03c409040c5808a031435c8b94818b012c65481fd006a07fc264881f03e62cb469a8bd918d2004c005823301be1fcc308861b014e3b5c0448c81195e141c2098224808b07f47448045194607f464f800b0666226a022c0c5172a0114117c3bf195101160fe8e89018a2e541aa8147049e07cc26481ff008a08bc120c0b50e6108be0fe822f0481031606281ff165909160a78cb2818b0314090c1f318d10316014822b018a32a406f8051048a32c40908a85075e32ba062c0df005207cc63480c50c22186c54282f2818b014406f80c485e70ecc657409b8136109a0a3c1fd028d0b7610a835e85a73a647218512800715240068003120e0d7a168c4b11c490ade72b8630856313bc3fc42a58d260a8c0108056846f0a7414f80210b15085631983d28363095c2cd82150631001e0f18a0f000d05de6628a0f186d056626c83a28173010c048825100ea02e20a3c1f303fe030a09ec02d1129035e44487df1155015e02b80d681f70dcc09c40f985260bcc0bb40ef8382019401340c5805201b203fc1d90cae20746f382dc80eb01fc03a813103620314196834d018e0b4c1b58637096207b4791828c80eb01fc06280b500e902ce25c86de80eb02cc03a8335018a06c407788931c0e03ec0ac834d0cf503be1de80c4816710c40598e55018902ce0628075066a02cc28c80c508de11ac03a81b1028e0b6406482c50142286422f82d1027a1d5407c80ee827b031c1f080db091e1fac71c833f027901d603f80c5016a0ac415280c503620c74194847b00ea0aec0af8dc5046e05fc2b486770b9a0adc18d447b88620ac2188c47b12790ac603f82b085d711ac099815a85630a940ae846f018a031c25280b2854b167406240f58622137a062c07f018a06c44b980f511be0a92062c07f05b20314092812705d606fc15842eb818a049409382b103860cd412b831c85a3162417540c980162272062c1fd03621d840d880c90eca14640a3804d0ace0b446ca8f3511060ac40628419092e04622b3c0c90a32051c0268f3511060ac412d84190232171c18c40c988de11ac22f82c50362031c16c882301ee03d41f080c5019208941758b710acd176e0af843502ad167605a859c8a3310ec28c459d85b20c72241c483129d14662168518892f171c24b85d285f7063c18e831905f6070c10a84688a3301fc712807f03623e0428c413d827a38e424680ad1325165e2d987108823008420882d68aff002c456457183d2395a204c5710fd90c4618884088ae3002c72788e48acf226c23185599c72228a284c50912ad04fe09f84b087fb07e41fe41398afa04e21c0c3811ef510ae225842a8aab026c2ac4349838a0d22271c5e90b2d022e04584e289a3176c26844018a0210021feceb507f911fe192847e8a8f019410142eb85d6151c204455380163d44452454786220baa284c1ad1001140e6a183d90a620df2259c55f022e140a145c4b30516259a281c0cf0a3a350a069c0d307b90db60f5836c896b07ac25a44fd896a07c2260c80312ce09ec47644b38966202c1f8898089670fcc1f78808895708441e3449d99ca283c6204487804e033c2fd40f99e1a03e2240c02d00d9113619e84e4880f120473c433d901a0cf21bcc82101a203541bc439f873e38ac1e3433d867a3dd424e8f9c87eb15f472d43cb96aa037c5d943c7869e099a1b6c26309690da60f5802686b736ac136434392ae0a0c4c0433f8352216219ec80d1eea0e7c4038266845f09a41cf82670bb617641a7810b045d0bde1a7826a856312cc15842ef9006253c14189668047101c01142ed97f63cac5e440cf819e1672152c0c50cf50a2e40183f512c909967958ca88343) (q (ReplayFast.packedGroup 6 0x2fcc26c81fd099207cc061846f09e101ce25d86f30d1618540178a2b178607cc0398bce83b70e1446e41d997aa16f45f7419d913a253c185885a8333083c1cf418b8a52017c48c4047808e0ed407783d8820b01e403e8170816b07ac1e3400f816a075a003c007085a003c7598006801f041400381990baa062c2ef8ea3001d04160038199031607f40ff85da801f001c263865703b2178c0ce85d5040606e40f7854510d9001e0038105001d02be03a8402801f003c122825b00ea0cbc1948368801f003c03a832f0652078c2f185d506961fe41f68a4d0a8a05541d78a8a801f0cbc32b81d90652002c0f1832b1da229dc03a834b07da0ac40d7800f015e08541b94105840a001c122825905ba001c1028245001609640f1865706560cbc12f888b020a076c50d82e3142d0416195832f0cae097c4458329111a12ec01a8235020a295c18182d2820b195c195832f0652097c078888d111634fc180863b020a295a16ec0750695001e00382dd03fa06640c5871e85bb0dac50c80a100ea002c0f1832b065a0cbc19482571da20df42bb82dd1de60e4c1008a0f06b90e4e2178e9e85bb01d428b8a1901420f0400581e305ba283c3408a611a822a34201437d8a720cbc195836b1432028412b8ed103c600d40058373941e24021b5c32b06520c5a1a5c32f0652051c3fc4235898600d40e6863f0dba18ec69f834b0469001e03a832f0652001c1b4c1470e610d7632b8a5105522952003ceeb03c6001c01a800b048a195c5078a5106ba0544007820113de0e446d8435d8cae29541548a550016078c195832d065e0ca403a85770a7213bc1b2825715663b44530434f9d7a19521a6c0750d9d0d2e6bb833f84f6082a199c07501150c360b48022860f0c942bd86d683cb014c26981e485ff037c28642f98b8612e436840b385f2126405942f9897215ac701866085eb12e4286853f07722fc209dc13b179200ac58742f380ea0a2a000c0011e21000e25f800285c312ec6bc42cd802a10420cac245032908561aa8214800b01d4002428f818e1452146c075090903a625d80e8838b07142594241848a1c5a02fc4d900bd02ee03a80ba844725944af83e507d61a620f7c4c7058606e41d681ee837f19ac4b2411180ae04420c6c45908ae13841bd413b805a00dc57e40779d3a28ac5ee406f8a623882022c06f00ee0bd460084bb06ba1a2c30a804515fe0a3c5e5806f00ee07cc09d406f80de305c17a8c0107220b3209dc07317a501de17a8c01005e0b32037c06f182614fc00582f518020b8409d804515fe232c07382f301ee20b2037c28f179601bc0f98bd280df01bc1478bcb05ea30040228aff0992076403b81bf0276291c0fe8385180e136422984f1051a167c111824d02d206342ec850109ba0f4422785370ac20ddc107845c831b04ec1478bcb099213c40df8bf5148e06342db802284471364119818d0b6e088c3a68e571bb901be1478bcb05ea30040228aff0992014403b84bb00de037c5b7824f1b7d01de5eb82f917a60bd4600804515fe00bc25d800b04be01dc603833d04822dbc043820b01be1d7a120c04515fe0bd4600813b051e2f2c26484bb17a601dc60384d909e236fc09d825302d2090203bc38500ed0be614781f317950a3e14782f58772304c0228aff02760bd417c8bcb05fe07dc5e9800b01ce166217fc13b008a304c17a844700ea131c237886d10610be603a84c708de20c443681fd088d0bd6022815d05ea07f45e542f5808a05740fb8bd315fe304c60b83930e56183c31e8d7b077e2dba09dc13b180228ac17c42758976135a09dc04515fe0bd45b780df0052002c13a84d9077210cc1d98421085a303434e83c3027622ba13ac04515fe301c13a83890772304a13ac04515fe301c02982f516de037c014800b04ea304c1d68c0d00e2358c5424275808a2bfc60382f516de037c29c82750766303217ac3bf05ea0be60a38bca85eb011457f800b097a00b40e6863f0dba14e417a8d7918190bd617a83b518010bd60228aff001612f401681cd0c7e1b7429c87131af2304c1d88c0c85e712ec11582e1005e03a427d8bd7049e1c4c5e542e1871e0b3657f8045859a0114147ca2b180101161798c13037207fc0fc82011796395c5e98be9001612f40e5863f0dba18ec07e800b179612f429f80ab1af2143c5eb8c0d093213cc1d385bd1da20ed42e982e1051e0112179c2f318020eec0dc83ad16de0f0c0ff8c0d07422f2c42f86a085e707fc5158bca85ab0ebc48642cd83fe2f2a161c3fb03710b0637d8d02853b16041f383f112dd099e44d83650ab109966ef84e703e107be35b845109e1022e40f8253041a02c40458731049e18e4021826503de0644084836904cd09960458731049e06240f9826683df022c39880430c7211a4122816d024a0d3a045c08b049e13240a384e7076a0eec21f84330ece0992045c1fd03fe0b04085824f04a618e46e281f3018613340f784e70776022c14e42c1829e10d40f980c283df0be40f785b51a590a1633e8e2e800f002c0034245848a0cbc194827f80ea1cc2132c4290c0909162f185d5048a178c2ea80a1001615141dd8006848b15141dd814684732604063880883df0bd4718829708aa07bc392422f913a227c3ee8897114a1fec4504225844a257445482ff129908963338307061a) (ReplayFast.packedGroup 6 0x136005852100c213bc1b2804c80c311ac2a0854303f207fc046806100c902360a28153029e01e403e80c70c7212bc12c82351c1a0ca40138119032204146a8822880cb14840ff854309d613bc27380c70c7211540cd8303086d01860a981f9040207fc27584e7018e18e43928aa31be2161c21585d700c2085c1fd82a480c3031c31c87250856054c12b825502c6023c02b827c809b148410083e103f2117c277800b09d6031c03e80610afe2244032808d012e015c17a804d07f615542b9819280af0f3c02b408d801618e407d80d7015a08b2032c14502a6031c31c832904e6041417a83fb00ad018627384ef09d601ac10081f90a86053c0a2815300fa117c00582691aa2005c0c88061026a1c1a030c0c70c720bac20c8303023208d422a404d8016031c29080bb0afe22441968f94808f150c1f084ef00ba07cc27581f703f2139c1d780610bae15cc0ae85211bce01347ba806b0016031c20c846b00ca08d42c3808d06ca011a046c15d08be111c026825b05fa0c6417d8e2902ae02ec0d1848f0b06036c7ca82c70fae1b3a032c5d7018e18e422a858f02c607a40f682b508ee009c10c833880c301740fc84ef09d607dc0ae845f0a42111c2a183e100d6002c0f984e7018e18e42d9806101f2095c6ef833880c338bc18c802304b6099a02ec4310085011e07a889d063a0ffa021c04703ee07e415d8521024e0494030804306da02ea021c1f903ee010c023800b00ba148406387e3033a06d40d540619bbe02ea02ec00b008e010c0f984ef018e18e429086ab113a07b40d884b0808f002c00ec4eb03ee07e427380c70c720aec02e84b1008e23dc7ba801d02720ea41fd8d42808f011c03080c70c7201742588125024e07e4021809f0a4213bc273854100ca3974060406583e613bc0d88462808f031c31c805d096207e4275804303e6139c032808d013a095c3ee8bbd075a011a046c4e709d607e4063863900ba12c4032808d013f10ec012408d8086031c31c805d096213bc27581f703f20aec6e2809f09ce14840308125024e07cc2a18541011a115411a80f3018313f41b2408d8a4214e42798219043e0c541128c4302462d22032c0c70c7223dc7ba813907f60d4a030c0c70c7201742588081008607cc0fb81f900c22e8c59d8c37011a35ec45f80530c863354666861f079a361466d4061818e18e402e84b1024a049c0fc852109d607dc15d8dc5008607cc27380610262019420781391ada0a8c331831d03dd01960f984ef03623f32030c1f104ca14ac009809d04360c540118cb9165e30bc45f8b9680bb07e427781f7008607cc027806100ca0174046855d0852115c2c4408d97462cec3878c370066182202ec0c709de01940f681f90a42010c0f9819f0d9e05f45de83b9008f3df45078700808713bc0fb80c7008623dc0468019003607ac0f6805d018208ac165858903e607e429c80d3017607cc27781f703f214e407483bb008e0cdc09084f902462d741468b3a82432d6c68783891a3503a67be8a0f16a61b6c67f408d818e18e404684b081a70ec41da802501a50236046809104ca0bc40488093011a13ac06386390cfa377c02188f703e607dc0fc84e705960a1418585cd0a86058c14b83190046095400583871139010e02184eb03ee139c063863901d2061c0c48121031a0244049826509a239746af8d6d09da071429485430615063602180c70c72009c086818d05ae0e6c1fd886e8243010c06386390032019415983bd086503a60fb81f91b4d034e06980e91e562d4c67b871b097a014c27c8121053a33fa074cb11189a315401780e900a613e43d28c5b01ce0a761d8899a81a7349c0698b811622313462a80df11b1034e7958b530e0233dc25e805301a5088e14e8222873f283c64d864917b90ae6398820f121d0ad615a82b904050e764e1879513890e6e2be83a503190c1e23e8306872711f46d1438b88fa138a1c1c47d1d25060e23e818286fb11f4306437388fa18d21b5c47d0b950da623e870286bb12e40224245898a091422a4359898a12b2007c00f0115023e046808f05e90d2e06f806c813700d41ac4097812e026a1a2c05302410d065988f2b16090cbe0358544821f043c013432d908a069c0d287e0865701bc75f891880b30edc62b4007800e016204dc00701350ca6003841c854b001c15240f9800e03e2185c0070b2d04fe003813e83c3001c0f0410f800e043a181c00708010c0600383c48283001c0a042f5800e109a16ec00708090b4e003839c8563001c1cd4273800e09ca149c007108509660038344848b001c1a04239800e1a3a11ac0070525041e003810682db001c0b642158352252c6d481de83df0dbc71b40218ea608e2009c013004207620f1c013004212aa0ecc4b5002d02ce2e180b281c3092c2d5407380e60e2c1c18b3e80e7338c1c88b40800b01cc5f5800507762fc40f78bc3076a17845f7400583de2f0c0398beb16ca038457c81b90786096c0fc80051af62f3c31d8d3f1a8203c41d081d881c307bc5e18d7b0c86187c0f18bf103de2f0c1248d85001200cc070861300d907be0398beb03de0efc5b241ef80e62fac1d9807317d607fc57c802903c62fc4073800b17de0bd421c804483c701cc1dc8bea80e701cc5158bc280e701cc0ff8af880e70d540348a2b178601cc1c2839117da)))) (q (q (ReplayFast.packedGroup 6 0xfec0008043001a139c04480171622007e1dc8146802f002c06f802908f21864307806d009e0dec46a4013801605740fb81fd18422e0462d8b1115d2022406f80510cd1003600b83b909ce00340098377002e0004031843308421162009c017001a007400084eb09ce004c0638639027207741a983a509623894437401d89ce000406386391d7e06e403c807d05861e8400e8486801b005c00080c70c7200340dc8201058614a4793844507b90036000800d002e10a448e8012801b0004712815d03ee007c0c380671aa207f42908017018e18e40098e5b08660eec00680bf04e1003627781b10019007e00086bb002500760638639017e0b3479985cf1aad005e00e807d00f207e4023814709d6139c00084ef018e18e4035801f06f60fd405f8017004e00340588524803f13bc035807d00f207e410081470a4213ac2738001018e18e46ab83fb0072121c2e78dcf003e0184437401d808e148427584e7018e18e409c801d0176008431883fb01aa0e94437402189de01ac00080bf004201140938016804307dc011401d808e139c27580c70c7204e427980010016051c29c801d1dce3df200ec00b003a07dc29084ef0a720adc010401d8002030c00e815c808f0134009c4ef0a4200040638639001601ac023846300260de409782d10962090c6a8404d89de148400080c70c7208040fc800b08c6011c0f184451aa1011e05d804708c2119c1ce883b04ee2492023c04708ca1bda023c39d107209dc49140458a4238946a880ba8073395c0064023800207e402e815c8043036c2338020801b031c29081ae800310b40a380230a7210c420c842f0002003401c8517077a0ebc574800b039a18fc36e80451af233f437d8d00808b35e45fc40399456003600083af0002150c2168147085e145c20c8431004614e46ab83bd15d2011c006835f0d021a2c34286470d5e188432f86dd15d2002c5598aaf0a222c3462c8c5d178e2df460e849509ee13d42e0842501be029c04280830152399c14481a708fd00360058b09188e0bfc5bc4001885a051c2178517083210c429c800b007200045e28c4b189e1524081800d0886102c35886dd008a35e462340458a7210b40a38039004600045848c4901ce10c45e284191896040c2178c4f0a920034221840b0d6a197c143825d0d621b74273800b0ece10cc28b84eb1df20edc03b8c26801b10b40a38039004600045848c4901ce139c02c84ef00d6002c3b38433085e106427580c706ee062c75588f706b6006404687dc800300e4218842d004600040168526800300e402c800b085a051c2178517083210c40118539039a18ec321863f0d5e184c36e804d0002341c0228d0b01ce040c0068443120a102a006cfb31d550006011842d08621064217800b0072051c28b804d00b200045fd8bfd0a92039c00581cd0c86187c31d86af0bc22fe400684431d56013c788400d881600346c283b716cd000600581cd0c8618a43208a911a06039c000404d95f62d4437d8b548073002c507807109de0cbc2ff800b085a1d9c219842f083210c40a3802309d6139c29c805701760e3c5898af500723594559868b161a18841db804c80af015c02c404d801602ec1c78aeb0da6038c0538b0101020132038c4e7001610b43b38433028e10bc28b84190862008c275853902762acc62b86d300e20edc614825d00ef0274026407186be0edc3458f830cbe0a1a02cc4ef065e17fc005842d028e10bc28b84190862008c27584e70a7201dc04780bb04ba01c41ab8a0f0d16197c14380971f0611c402c40978016039c0718aeb08e20edc5864071865e17fc28b808f0176097429c8071012e341c67c834516a901c65848bc5188a3124073802b00a60a1c32e8070812f0cbc2ff808f00d6002c063853901820d1c04b82ed02762d3c68180530246040c0e484f309f202041d58cfa812f02ec0058517057e16e40ec80ff068a3a7457d408f80160e04507808f015a025c060ccf50df62fda056c00b013f0b045fd409787122bec37d8b50811f341c67c838916a901de19785ff0ece10cc06389191ce60e9c1db8077067102361db8077809a095a02bc46b06f101362de8de90a0e0132011c42d004501362e9856080470134275842f00fa01e40a9814503fe015c01182570652031c31c80270ece10cc0fc84e700ee395c12b83c1088237a42e980ec80ef01340a9814503fe015c0118257065211042fa402382a601e403e842f09d6023c03b8023018e18e4294852b022101de0268433083606e41da88ff0655008e02b804d03f210bc10081ff09d613bc01140658d561b3c1f8819e8047145c03e8079018e18e40478433154605140a9814f0a4208ac1db82eb08320cac0328077020a10dc128828d004501de11582d304d2066412884910047008c24e406580fa01e431c802701fe08ac046811305a609a40cc825100ee088c032408d8c720fa4082839f04460c64032c0231881018608b8415022a11546f48473086d015e026843303f22a8c0fc80570a42031c00583391cae0afa02bc52109de036c005889b113a0d9445184b7112d01361de814502a601e403e806107c207e4100806908be13ac063863900ca01343928df1001602346ae80fb012e015c087408d9be20814194836f0442395c44e88a11132227c454823d108901960fc82010b1a) (q (ReplayFast.packedGroup 6 0x312463b8cc304063d0467986270c9a191c332863b108e2fec09380d7007e329438e8d0281cf0004071c0750aa500a60ff8029169e132463b8233191a09a412f8dbf00162ebc03a8728805307fc5a784c903e607f472a8baf01c600a471e8bfa81c70f042de82fd067603d2014c11b01be002c034802918ee339407182030fe609343088233088e186c1368a850b7a33ea071c0df001631dc0fe85991891035e085834906520f1a063cf31141e2c4a046c30504d101ae00085a700d5012e000806e801f003c1df804b0119003e025800f0119012e1dc842f001e2bb406386bd098a136402c8b310096035c58a80e307a2108c1e440e3806a078458d86f90ca203c206bc4c509b201640f98f7705ba095a025c04b01ae0ee400080e28097012c21781d703e62c540058001114a14fc59b82331662003c34f8aed0df21a040638d3f0d7a03c426c835903c22c6a071cb370016036629f88a481af2c140078aed10a62cc2007cb31001e28ac582400f801e1a7c1db83bd166a103459b40cf90a62c12063cb3101361a1436e868b0c421a046a08035075e2cd41d083c300162a1417080d90a72100a046c0c701ee1eac59b853f15da2cc400580cf141e023458240cf80022cc4416838d086200ba046cb31011a2c6c00680cf167a02cc597824d01a7000445240cf966210bc0178001071a20b2063cb370a7e002c3d58aed07661a9459a800d0062143425c843916790316000827e8183002c48f40bf99f6209463b40bb848a168c03340b5812a02741ef404790ea011a01cc46f016a38a40688038816b14bc2d685330ad902c61898168815b146c2fb86a6815705942d883928013260c1088008814f124c1488d1c812f152c2e181ce803b11ac00e408f802202d2046c035047609d2044c1c3027d020663b851f19e501f640b83ef103101de18889588077002c204403380ee00ec0198bae80ef0684624407185b201be03a890e808b112c09384b1024a0112026c5a9009a167c140406b89523842033c4c500b1015e26c84528083132426c8058805f00bc033800b077205da017c02f167601d431c806b198a06e402080010766015c037804f0a5a15b42d6406b805e2cec0fc8cdb0a7e002c1aa802f167601d431c860b18e2019c61b83e30156055426c88751e82321c66a805907aa395c0008ed11bd216dc14985fd0e61019e01781ff167500be0358cc500e207cc63880510cfe01c40338077049e00ba03bc07100ce182c6df402f8d2a321c03881f30db201ac66284bb005e002c1a781ba80e301ac005817680d70efc033405780ae013a033c00b00ce30dc5d18029097a01ac6bd83b919b618746be406b998a019c61b84bd00162e8c03480df117e1c4c0ed8cd519b633342a3815880cf002c5d180690e1e019c662806b190e00a40388a8519aa39dc1d783c319b614fc0c240718052186430781f31de231c2035c0291dae185c69f81f301e231c2033c00107720bcc66d4065960a283c598406386c216e2030c4db00b1017e253849f00b101764c48981155620a449e80751016218c02f845f08da259c4bc800b121e172402e820f101a25c202fcaab05be01d440587830efe0bcc005805f1bfe252202fc959061e17bc03a894b00161b2445282b90dd2017c2e285630b5a38a413481f90575017e2d7897e80bb26243bf89490f0605ea015c03100562bba02cc00109e1015e1eb8d4300be04dc067404f898e22d471084f0809b16dc158404791ee080a022c32905ed00e606684b102b5008e192832106462632006c03917c600341dc8bdc801b00e45f1800d077a2d8a006c02315ee00d41aa803917c601141c28bdf075e2f8433086810d16350431083a10786003406c800b150901160de8bc103e62f3406f88e0808701d431c403980722f741b8804315ee00e45ee81ff03722f041e1823f0aad010e021803907662f72021c00b00722f745f0808908f21884370853f09f210e41ae850e807300e41c780e70e2623845e081f3179900e657b8023801607fc5078bc0804316942918001018900362018f750019007603a8639027213641fa40178016037c7da401385aa100a006cf410185002621584a080030024005800d000214e41df83b7077a051c0098585141e33fc682811d16a5004e00483bf028e0ef4000800b001a148427584ef018e08040fc828f02ee004c0328c608027002c50780651a090026005800d0a42000427780c70a72004c00b8433065e179c00e81c7141e0ecc5d88ac71a0a00cc14c84bd1af6038c27d86430c7e3e7c64786130c3e1ab432d86dd1cee029c14382890a220f0c00480850106097418783f909023b442de8da10e162d4c2e386cf025207d200ec0130766005c009800b001a13ac2738001018e18e429c8147189a2e044688c610cc21b5401a86d30d0613cc61586a9027239dc1e183f7052a3afc7c84017875e004e277806b0016003427584e70002031c31c85390026283c00b8bb919fe12f414c84f302720ee400e401f81be120200ecd1b0316017c0dc8d0f068a2d6a00bc00b0026283c277806b001a000429c801d176213e4091801715e5007600985390b41004e277806b001600340008539002607fc5c08c5b09f21b54626801783720b0c00e83d68027000400680130d4a005c00f8c5a802f000400680130d4a005c00f8b80802f) (ReplayFast.packedGroup 6 0x2d2c02084a916820134002803f00560aa459282a1053e005469a81991d1209fa015cb2f162e01d428f802b0c9a2c943328f2c807f07f419a803e8057002c44b802b053e1ff40e9819904f6239a026c037007601045a08001095200845a581fd165e07cc58b8075086a022c59f8aef009a147c327868906e9013615382a91a5a2c9201dc03700022d2441e803b16960d64016843f00e500ee5a4803703fa3a9c597403782d207cc000800300ea00dc2014003800600b2015ce8900ed000e0158003164a01345838b4500ea07f459781f300022c5c154805503ce00ea02ac4c9066a017c15e893c8007000c015c53f1689000e0268b0700060ccc00080f70196202a001cb4500562cfc001802116920e34016400380562cfc16d8055076e00ac59f82db169600145a28d6500aa0e643458621009a2c1c26489f7066a2bbc065800b0a7e3b843c380a9155e2c74042808302ea13cc27b805b06e61b0c3728003168e157c2bc898700ae147426c882a80b72d2c0028b4500562cfc6b286850dba0b6c3408055001614fc28885c1155e13dc27a84f315de032c3c3808507321abc0268b07099227dc0948057168e10946ad844908ea1afc1b440578abe045c4c3841908b6105a02acb45167e10345a1402b800a2d14005853f077e2bbc01580cb07662d0c28684b908722d2a029c00113110136026805194562cfa026c3bf15de071c5a2824904b6000406c4047844e34d201fc05f03e61324392403d80ea200a01dc07d07e20fcc4d240379cae1cc2019c2df08de0ee421d803302ba056c21080790766133c281403383720572016c0750059006e00d807903b21964047402d805a0004177400983a607540f48008805b1484005889d005a083418984c1101a081414581be805b05fc1068aab0192130441882d90626036c2f381b30c720b3c694885b12ca00b44b581a912721234363857b12be259c2038944805b117c251402981361bcc576401d898e017c00e4027898e018200fc43b002f00dc66181f7004e007c014833d18ee00cc5a7805104ba01ac0b081fd1892016c005802d1172125431f86dd1a0e005c5d78251048e339201bc01f058a00dc0f98047004e00a401d880d0422007c0198b4f058a00dc0f98c49097a016c31d86af088600f4077803f021604346528ea51a0500fe1628037004e00a401d880d0422007c01e80ef01fe07cc624800b03f62fea01ec01f004e00a4162803703e600cc09385b88077007c1628f75006f00a400f8027006613641018f2303a6066419e8059049a0c34672403384f23d02013c0c5005200cc000803b03f2083418982c5003e009c023858d18ee312400584bd03961904336833105922aac15484a9006d00ee0138c490066002c25e81cb0c8219b419882c5003e080c27282a7059100ce661800100ea0b64398402783e631dc014800103fe2d3c03a8731041a094c1268baf191a037c37f401f8002007c01382d91985009e1628029004e002c744817f15560c4c2e781ff189207e425484bd18ee1c2414f81cb194a18ec15486470101009e0148001004e07cc0fe8c771986007c19880330c9a19b47448aab05920c4c25482a7055200de14f8ca4806700040138029003e07cc63b8b4f19e60794646824d0419007e00f827e804f312425e800b169e00b40e686430c2633cc2448d050042341c2188419013d007e00f825d19e600a400581f303fe31dc5a780510c4e193c32586130ca6009c12783b7017d009e5d78daf0695007e624825d19e6002c25e801f198607dc1008c77169e01442ad401f989212f4097801f014239cc679802900160b1401b8b4f00a604f475680250c7634fc01980b7169e312401680531d5a190c309806d01ca03740108d070c7603f425e800b027a0b1410181b7068e01d431c8abd004e00ec07f811b02960d2408681c9020e329468180a704c2153c15585bb191a08240b582e309360df41b3862d02f22172019c25d0052002c1088093006500ee6248bfb097a01d431c802701fe3a7201bcc49097a097403a86390052002c01e81f918ee078c269805508d222e401f803702922fea019cc8d037633ea00fcc4900662ebc12e8cf3001612f40e6863b0c86191c309862718ee07e45a78053003d00a60058001114a01d4026802903ee1fe47d881f3189212f466181f9169e3ab431f86dd00ae3234289853b157a21144a586cb0d8e1bc40d982cb15560ff421e845f0076341c2c9838a80af01342de802909b607e40fb80010782024403a87f91bb206cc03f404d805207e45a7805719e6014c03a81f703e63124119804d04d606240cb8447048218945d7404d805207e45a7805719e6014c73981e903d607dc0f98c490016000445281c104c2013410e821b009606cc74480d700f6117c01082391a0e0584450853b1d0e0dfc44b8f3d113d013601481f9169e015c679805300ea07cc62481f7000207041198625175e0a6c783815d093e013440a405780ae06cc0254057805207ac0fc81f70382025406a805701a208cc13583db013a035e180812702b9035604a802903d607e40fb81c102da03447248171024e055a068cf750051025601481eb01aa3772014c233001631dc0148c4901ce097472b826904da06240cb80d1012a00fc035820102c22d3c028802d1172134c6ee8cf2807f395c12e80750c72))) (q (ReplayFast.packedGroup 6 0x212400688e880070004001802c801b36dc364862f0d8e19bc0d681df06a2050c6e680a3020202941054003801a001c555820d05b2007c12880030031007e16c817f0ba201f2006c0071cae078c215820d05b202340068251040600cc00f85f480370974062401386260832000c0450002005c00580d30022014c009802500460c4c01a80c1006d004e000820d002d000602980370662031400980250046002c008811f123e0b140008035001e260a009c33100960312008c027008200a400882c5130a06cc430801b002625bc01f8e890626251c13d88f31cae203401781eb040a0b9c338869b00b60bac4be83790a0a387a00dc03f034a2182009c03f017a00a428d80110026251c430898502de17ac010893b059e006a010c5b102ca0c8c01082af055a060c17240218b620c8c1b580210ce60aac6e640138f16006a008c01105b20102008c01b0082002c4518013002206cc017815700ae074c031402f801605fc69488a280270104005817f11461744093812503b2006a008c03b007e036c01489650022117c034804508d625dc18f86f50cea0e546f2827b06c625bc47980131ce5004606d802f029a004417581b3008100460ff81490022016c04481950462095c451403b805200fc555802d8506005a013c00b114500860d280aa801b13fc046400383f207dc006800301be002c0f980210076011c12b8205041e013400a8903007d003600581f303d2003401d834d04ae1e2c10280450009003606f800701b607cc0fc84db00ce009c02481e903d6095c130820f053e00345818b091626107c2ca8af500862c42006c1e9009207cc0fc8257041e0a7c00584db00ce016401380c701b6002c507800d164d006601381f300322e645158b74803307a40f98257041e012414f84db0426098c03a81eb03f208ac01384db00b200640168a2b172500b606d802704c200b451583ca805b165451586491762010c5b34019805a34dc5758b8316e6107c1c88b6108622e02006c22b0b2a28ac3248b53001a2bea008c011003201e402f401d803a014a000c00100ed012e000805c802700040094049800212a2022c00105e501060008044806f0004431403580022522010c001004100a60008980804b00043bf402380021e0a00fc001015d00761418046803700040c0803e801f0004040400d82a2049c00d826100850016023803f002a050c0264003800a2cdc00183b9166100160078005000610ec5984005800a00340018b31167a12e41f08aed00620ecc59a87ab001614fc286400580060efc5984003803e0014199800f160a1b1459e8a350d1619140e88003017213545074005800a2cd427c801f06aa2bb400e800f0cc22cf434286dd01c2000c0118040800b0edc57680cf06aa007c1db801d009210c40178029164600140018025071a0ebc59b402986aa007c0078b3d15da198434386e3003a025c0118002804b0d54576824b068207cc1aa801d097600a434286dd15da007c0078b3d01c213e459a809d09ee13d427984990b862c5406180490d0e1b8c34086470d1a00d401b80971ce22c8c2f884c9004a01b45998d990a3e2ce43868306806f219421e8b3c8047093440f401f86aa008c01b800d1662007c001804b003a093420f8b2305d208dc2fc82cf062d007e0068b31003e2bb4025c037166200340078b3d1aca002c34386850dc61b7435c82f9000500de0058064804b198434286dd0d0e1b8c25d84c9006e000c1268e3d001a107c59182e90bf2395c012403789b203842e1849909e6159401b859109510106582826f141d008e0078b3c803b2c6c5988aed010e13ec11d86610daa1e1c3408d3f067d005e4a7800112ae01cc020806f04fe018402780df002e0cf4107894300d6216200bc8590082255c037827f00c2013c0118953064e012c039807b091a1b1c351895900e2229c4a880af1e120e1400e801680e301044ab806f04fe0184027807301be250c035c21512b9008e020895700de09fc030804f009603744ac84cb12a215c4453893700462164095874f12a9018622f84670906036c0998327081e0cf41098060809f09fc037804f12a2229c406820510b2250c039895702862572027c957009601cc03d848d0d9a188c365869700820f0c05e80eb014200044ac80af015a0e641e08355072d012e2f6895c808b0d0c01f400f80d6003a00fc24b0165001e00080710002038c022804b009e06cc0008233031e065c096813304d609b40fc815d024e001c1bc80b5003d0116027804b036608cc2b7815f00f20112027c04b0466013c073808d00fb09ac0fc81eb019a016c223404f8002038c025804f02ce117c005800108d601f41bc80131ce5013e025831b1d11010e09381410132042403f8172804b13b42ee401f87ca02bc00f8355004900ce1d98033037200041dc804e804b009401640098086002203ac043017500e60218038802701d4009408180ea0ae203fc04302e101f603a822e80f701d4284407380ea1542036c0430941018602184e880bf010c2ba405b808612c202bc04308d1015603a871880a301d438a404d80ea1ffa023c075101d010603a8800807f01d4404403b80ea1f7201bc04308a900ae03a87ee804301d4405401580ea1f42002c24d008d000e0018005160e0ee40284005899207cc0fe8001162e2cbc01b803b0042) (q (ReplayFast.packedGroup 3 0x14062800b058a001c01c80008017003c002c00700260006001804700020114008801512961b1c337800d00aa01442fb800b009a00140b2830909f6122c285853b070600c46e6854d1dae040430b80fd1c5a126a007c003008a004400b8047023e0052006c0030022003406d801b001e00640088003002a3d6400e400f80320cc4062800d00060114162834d1306081400780048037119c01e40198006005c0238011000600540038045042a004c026400d8022000c00a8045008e085402680110006001c02280b1002e006c08f802b058a00e2001c003018a000413d800311f2001c106831300060044000804504f6) (ReplayFast.packedGroup 0 0x1a0284001800700160b1400280c500020d3400482068003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22666 : (runProg 6 (evenMask 217) (s22666,get4 s22666 0) p22666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  intro h24 h26 h54 h76 h84 h88 h90 h100 h102 h106 h110 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22666 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4815 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6004,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u102 Z2072 102),Z7136,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3317⟩,⟨⟨Z194,(R (R (R Z5189 u78 78) u112 112) u126 126),Z194,Z194⟩,⟨(R u24 Z1198 24),Z6274,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7422,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3632⟩,⟨⟨(R u1 Z414 1),Z5440,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1503,Z6749,Z1503,Z1503⟩,⟨(R u113 Z2739 113),Z7747,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3879⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1819,Z6912,Z1819,Z1819⟩,(R u127 Z3050 127),(R (R Z4410 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4855 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,Z6068,Z1070,Z1070⟩,⟨(R u110 (R u106 Z2167 106) 110),Z7183,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,Z3380⟩,⟨⟨Z247,(R (R Z5334 u26 26) u90 90),Z247,Z247⟩,⟨(R Z1285 u90 90),Z6447,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2527 113),Z7581,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3670⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z5487 u126 126),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6788,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z2824 63),(R Z4012 u100 100)⟩,⟨⟨(R u79 Z757 79),(R Z5628 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1894 u38 38),Z6976,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u116 Z3106 116),Z4522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4901,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u54 (R u24 Z1089 24) 54),Z6144,(R u54 (R u24 Z1089 24) 54),(R u54 (R u24 Z1089 24) 54)⟩,⟨(R u106 Z2186 106),Z7241,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3493⟩,⟨⟨(R u15 Z318 15),Z5370,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1392,Z6544,Z1392,Z1392⟩,⟨(R u49 Z2550 49),Z7643,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3739⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5520 u26 26) u90 90) u126 126),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1657 u88 88),Z6830,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u116 Z2891 116),Z4272⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5731 u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1973 102) u118 118),Z7041,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,(R u54 Z3188 54),Z4682⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5111 u26 26) u78 78) u90 90) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,Z6202,Z1167,Z1167⟩,⟨Z2247,Z7273,Z2247,Z2247⟩,Z3553⟩,⟨⟨Z366,(R Z5412 u112 112),Z366,Z366⟩,⟨Z1447,Z6636,Z1447,Z1447⟩,⟨(R u113 Z2634 113),Z7681,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3817⟩,⟨⟨(R u76 Z617 76),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6884,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z2961,Z4328⟩,⟨⟨(R Z938 u20 20),(R Z5869 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2030,Z7110,Z2030,Z2030⟩,(R u127 Z3260 127),Z4788⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4822 u26 26) u90 90) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1043,Z6026,Z1043,Z1043⟩,⟨(R Z2105 u42 42),Z7146,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3325⟩,⟨⟨(R u1 Z201 1),Z5314,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 (R Z1208 u20 20) 24),Z6312,(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨(R Z2477 u46 46),Z7434,(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3639⟩,⟨⟨(R u65 Z437 65),(R Z5454 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1510,Z6754,Z1510,Z1510⟩,⟨(R Z2750 u118 118),Z7754,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3883⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5585 u26 26) u90 90) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1825,Z6925,Z1825,Z1825⟩,(R u127 Z3061 127),(R (R Z4414 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4862 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1075,Z6084,Z1075,Z1075⟩,⟨(R u106 Z2171 106),Z7195,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3418⟩,⟨⟨(R Z271 u38 38),(R (R (R Z5339 u26 26) u90 90) u126 126),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1343,Z6476,Z1343,Z1343⟩,⟨(R u113 Z2531 113),Z7596,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3690⟩,⟨⟨Z512,(R Z5503 u112 112),Z512,Z512⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6809,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2840 127),(R Z4034 u112 112)⟩,⟨⟨(R u15 Z762 15),(R Z5659 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1913,Z6983,Z1913,Z1913⟩,(R u116 Z3114 116),(R Z4538 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5088 u26 26) u78 78) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u54 Z1095 54),Z6170,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2205,Z7250,Z2205,Z2205⟩,Z3500⟩,⟨⟨(R u79 Z334 79),(R (R Z5378 u100 100) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),Z6552,(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7652,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3759⟩,⟨⟨(R u76 Z602 76),(R (R Z5529 u26 26) u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6834,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2920 49),Z4292⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5748 u112 112),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2001,Z7046,Z2001,Z2001⟩,(R u63 Z3234 63),(R Z4710 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5116 u78 78),Z141,Z141⟩,⟨(R Z1177 u88 88),Z6210,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2271 106),Z7331,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3575⟩,⟨⟨(R u24 Z373 24),(R (R Z5419 u26 26) u90 90),(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1478,Z6713,Z1478,Z1478⟩,⟨(R u116 (R u84 Z2682 84) 116),Z7692,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,Z3847⟩,⟨⟨(R u15 Z631 15),(R (R (R Z5549 u26 26) u90 90) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1773,Z6894,Z1773,Z1773⟩,(R (R Z2989 u26 26) u42 42),Z4364⟩,⟨⟨(R u84 Z948 84),Z5954,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2038,Z7117,Z2038,Z2038⟩,(R u63 Z3265 63),(R Z4795 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1052,Z6036,Z1052,Z1052⟩,⟨(R u106 Z2113 106),Z7153,(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3353⟩,⟨⟨(R u65 Z226 65),(R Z5323 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1259 u26 26),Z6346,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2510 49),Z7454,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3647⟩,⟨⟨(R u65 Z447 65),Z5462,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1520,Z6759,Z1520,Z1520⟩,⟨(R u54 (R Z2777 u38 38) 54),Z7776,(R u54 (R Z2777 u38 38) 54),(R u54 (R Z2777 u38 38) 54)⟩,Z3988⟩,⟨⟨(R u79 Z748 79),Z5600,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1833,Z6939,Z1833,Z1833⟩,Z3071,(R (R (R Z4419 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4879 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1079 24),Z6106,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u110 (R u106 Z2175 106) 110),Z7229,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3456⟩,⟨⟨(R u102 Z283 102),(R Z5348 u112 112),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1357,Z6514,Z1357,Z1357⟩,⟨(R u113 Z2535 113),Z7617,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3701⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5507 u126 126),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1606,Z6819,Z1606,Z1606⟩,(R u127 Z2849 127),Z4042⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5709 u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1954 102),Z6996,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u63 Z3128 63),Z4548⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5099 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1110,Z6182,Z1110,Z1110⟩,⟨Z2223,Z7257,Z2223,Z2223⟩,Z3517⟩,⟨⟨(R u79 Z343 79),Z5391,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1426 76),Z6580,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2609 49),Z7660,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3763⟩,⟨⟨(R u76 Z607 76),(R (R Z5534 u26 26) u90 90),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6842,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2940 113),Z4302⟩,⟨⟨(R Z889 u26 26),(R (R Z5764 u100 100) u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2009,Z7063,Z2009,Z2009⟩,(R u127 Z3250 127),(R (R (R Z4754 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5138 u78 78) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u24 Z1184 24),Z6230,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2315,Z7338,Z2315,Z2315⟩,Z3595⟩,⟨⟨Z392,(R (R Z5425 u26 26) u90 90),Z392,Z392⟩,⟨Z1482,Z6724,Z1482,Z1482⟩,⟨(R u116 (R Z2694 u100 100) 116),Z7713,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3860⟩,⟨⟨(R u79 Z658 79),(R (R Z5563 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1789,Z6902,Z1789,Z1789⟩,(R (R Z3013 u90 90) u126 126),(R (R Z4380 u26 26) u90 90)⟩,⟨⟨Z969,Z5964,Z969,Z969⟩,⟨Z2048,Z7121,Z2048,Z2048⟩,(R u63 Z3269 63),Z4800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1059,Z6054,Z1059,Z1059⟩,⟨(R u110 (R u106 Z2163 106) 110),Z7176,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,Z3373⟩,⟨⟨(R u65 Z237 65),(R (R Z5328 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1277,Z6424,Z1277,Z1277⟩,⟨(R u49 Z2518 49),Z7567,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3656⟩,⟨⟨Z455,(R Z5470 u100 100),Z455,Z455⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),Z6774,(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨(R u63 Z2811 63),Z7797,(R u63 Z2811 63),(R u63 Z2811 63)⟩,(R (R Z3995 u26 26) u90 90)⟩,⟨⟨(R u79 Z752 79),Z5606,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,Z6972,Z1871,Z1871⟩,Z3094,Z4460⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4890 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u54 Z1085 54),Z6126,(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z7237,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,Z3467⟩,⟨⟨(R Z294 u78 78),Z5365,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1382,Z6538,Z1382,Z1382⟩,⟨(R u54 (R u49 Z2546 49) 54),Z7635,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,Z3719⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1629,Z6823,Z1629,Z1629⟩,Z2859,(R (R Z4258 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5715 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z7011,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,(R (R Z3175 u109 109) u126 126),(R Z4634 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5104 u26 26) u78 78) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z6194,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2238,Z7266,Z2238,Z2238⟩,Z3546⟩,⟨⟨Z353,(R Z5404 u112 112),Z353,Z353⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6600,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7667,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3774⟩,⟨⟨(R u76 Z613 76),(R (R Z5539 u26 26) u90 90),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6851,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u113 Z2953 113),(R Z4312 u126 126)⟩,⟨⟨Z917,(R (R Z5784 u100 100) u112 112),Z917,Z917⟩,⟨Z2025,Z7106,Z2025,Z2025⟩,(R u127 Z3254 127),(R (R Z4764 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z5154 u78 78) u100 100),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u24 Z1191 24),Z6250,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2401,Z7357,Z2401,Z2401⟩,Z3616⟩,⟨⟨(R Z403 u88 88),(R (R (R Z5430 u26 26) u90 90) u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1497,Z6737,Z1497,Z1497⟩,⟨(R u54 (R u49 Z2706 49) 54),Z7740,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,Z3866⟩,⟨⟨Z692,(R (R Z5574 u26 26) u90 90),Z692,Z692⟩,⟨(R Z1813 u100 100),Z6907,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u63 Z3024 63),(R (R Z4400 u26 26) u90 90)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5990,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z2054 u38 38),Z7129,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u63 Z3274 63),Z4810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4816 u26 26) u90 90) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1017 84) u88 88),Z6008,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R (R Z2081 u100 100) u112 112),Z7138,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3318⟩,⟨⟨(R u1 Z195 1),(R Z5190 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1202 24),Z6290,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7424,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3633⟩,⟨⟨(R u1 Z415 1),Z5441,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1504,Z6751,Z1504,Z1504⟩,⟨(R u113 Z2743 113),Z7748,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3880⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1820,Z6916,Z1820,Z1820⟩,(R u127 Z3051 127),(R (R Z4411 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4856,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1071,Z6072,Z1071,Z1071⟩,⟨(R u110 (R u106 Z2168 106) 110),Z7190,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,Z3395⟩,⟨⟨Z258,(R (R (R Z5336 u26 26) u90 90) u112 112),Z258,Z258⟩,⟨(R Z1286 u90 90),Z6450,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2528 113),Z7587,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3680⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),(R Z5495 u112 112),(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6806,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z2826 63),Z4018⟩,⟨⟨Z758,Z5640,Z758,Z758⟩,⟨(R Z1896 u38 38),Z6977,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u116 Z3108 116),Z4524⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4903 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u54 (R u24 Z1091 24) 54),Z6148,(R u54 (R u24 Z1091 24) 54),(R u54 (R u24 Z1091 24) 54)⟩,⟨Z2189,Z7243,Z2189,Z2189⟩,Z3495⟩,⟨⟨(R u15 Z320 15),Z5371,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1393,Z6546,Z1393,Z1393⟩,⟨(R u49 Z2551 49),Z7645,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3741⟩,⟨⟨(R u76 Z599 76),(R (R Z5521 u26 26) u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1659,Z6831,Z1659,Z1659⟩,(R u116 Z2902 116),(R Z4274 u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5739 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,Z7042,Z1977,Z1977⟩,(R u54 Z3195 54),Z4684⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5112 u26 26) u78 78) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,Z6204,Z1168,Z1168⟩,⟨Z2248,Z7277,Z2248,Z2248⟩,Z3555⟩,⟨⟨(R u24 Z369 24),(R Z5413 u112 112),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1452,Z6652,Z1452,Z1452⟩,⟨(R u113 Z2635 113),Z7688,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3823⟩,⟨⟨Z618,(R (R (R (R Z5546 u26 26) u90 90) u100 100) u109 109),Z618,Z618⟩,⟨Z1765,Z6889,Z1765,Z1765⟩,Z2965,(R Z4332 u100 100)⟩,⟨⟨(R Z939 u20 20),(R Z5872 u126 126),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2035,Z7111,Z2035,Z2035⟩,(R u127 Z3261 127),(R Z4789 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4823 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1046,Z6028,Z1046,Z1046⟩,⟨(R Z2107 u42 42),Z7147,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3326⟩,⟨⟨(R u1 Z213 1),Z5315,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,Z6318,Z1235,Z1235⟩,⟨(R Z2478 u46 46),Z7437,(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3641⟩,⟨⟨(R u65 Z440 65),Z5456,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1514,Z6755,Z1514,Z1514⟩,⟨(R u54 Z2764 54),Z7758,(R u54 Z2764 54),(R u54 Z2764 54)⟩,Z3885⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5586 u26 26) u90 90) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1827,Z6934,Z1827,Z1827⟩,(R u127 Z3062 127),(R (R Z4415 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4864 u100 100) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,Z6098,Z1076,Z1076⟩,⟨(R u106 Z2172 106),Z7197,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3420⟩,⟨⟨(R Z272 u38 38),Z5341,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1344,Z6490,Z1344,Z1344⟩,⟨(R u113 Z2532 113),Z7600,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3691⟩,⟨⟨(R u15 Z531 15),(R Z5504 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6813,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2841 127),(R Z4036 u112 112)⟩,⟨⟨(R u15 Z766 15),Z5661,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1923 u109 109),Z6985,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u116 Z3115 116),(R Z4540 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5089 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u54 Z1096 54),Z6172,(R u54 Z1096 54),(R u54 Z1096 54)⟩,⟨Z2212,Z7251,Z2212,Z2212⟩,Z3501⟩,⟨⟨(R u79 Z335 79),(R Z5379 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1416 u20 20) u26 26),Z6566,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2576 113),Z7653,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3760⟩,⟨⟨(R u76 Z604 76),(R (R Z5530 u26 26) u90 90),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6838,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2921 49),(R Z4296 u109 109)⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R (R Z5749 u112 112) u126 126),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2002,Z7052,Z2002,Z2002⟩,(R u63 Z3247 63),(R Z4712 u112 112)⟩⟩,⟨⟨⟨Z154,(R Z5124 u78 78),Z154,Z154⟩,⟨(R Z1179 u88 88),Z6212,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 (R u76 Z2272 76) 106),Z7332,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,Z3581⟩,⟨⟨Z375,(R (R Z5420 u26 26) u90 90),Z375,Z375⟩,⟨Z1479,Z6714,Z1479,Z1479⟩,⟨(R u116 (R u84 Z2686 84) 116),Z7698,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,Z3848⟩,⟨⟨(R u15 Z632 15),(R (R (R (R Z5550 u26 26) u90 90) u100 100) u126 126),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1774,Z6895,Z1774,Z1774⟩,(R (R Z2990 u26 26) u42 42),(R (R Z4372 u26 26) u90 90)⟩,⟨⟨(R u84 Z949 84),Z5956,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2039,Z7118,Z2039,Z2039⟩,(R u63 Z3266 63),Z4796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4828 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1053,Z6042,Z1053,Z1053⟩,⟨(R u106 Z2119 106),Z7157,(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3357⟩,⟨⟨(R u65 Z227 65),Z5324,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1260 u26 26),Z6410,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2511 49),Z7456,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3649⟩,⟨⟨(R u65 Z449 65),(R Z5465 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1528,Z6763,Z1528,Z1528⟩,⟨(R u54 (R Z2778 u38 38) 54),Z7777,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩,Z3992⟩,⟨⟨(R u79 Z749 79),Z5602,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1836,Z6961,Z1836,Z1836⟩,Z3075,(R (R (R Z4420 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u54 (R u24 Z1080 24) 54),Z6110,(R u54 (R u24 Z1080 24) 54),(R u54 (R u24 Z1080 24) 54)⟩,⟨(R u106 Z2176 106),Z7230,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3458⟩,⟨⟨(R u102 Z286 102),Z5349,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1364,Z6530,Z1364,Z1364⟩,⟨(R u113 Z2537 113),Z7626,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3703⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5508 u126 126),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u24 Z1617 24),Z6820,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u127 Z2850 127),Z4044⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5711 u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z7000,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,(R u63 Z3140 63),(R Z4550 u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5100 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1119,Z6184,Z1119,Z1119⟩,⟨Z2224,Z7258,Z2224,Z2224⟩,Z3521⟩,⟨⟨(R u79 Z344 79),(R Z5393 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6582,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u49 Z2610 49),Z7661,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3764⟩,⟨⟨(R u76 Z609 76),(R (R Z5536 u26 26) u90 90),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6843,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2943 113),Z4304⟩,⟨⟨(R u84 Z902 84),(R Z5765 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2010,Z7067,Z2010,Z2010⟩,(R u127 Z3251 127),(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5140 u78 78),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 Z1185 24),Z6232,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z2318 u46 46),Z7343,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3596⟩,⟨⟨Z394,(R (R (R Z5427 u26 26) u90 90) u112 112),Z394,Z394⟩,⟨Z1491,Z6726,Z1491,Z1491⟩,⟨Z2700,Z7734,Z2700,Z2700⟩,Z3861⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R (R Z5564 u26 26) u90 90),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨Z1808,Z6904,Z1808,Z1808⟩,Z3018,(R (R (R Z4381 u26 26) u90 90) u100 100)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5966,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2049,Z7123,Z2049,Z2049⟩,(R u63 Z3270 63),Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4849 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1063,Z6058,Z1063,Z1063⟩,⟨(R u106 Z2164 106),Z7177,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3375⟩,⟨⟨(R u65 Z238 65),(R (R Z5329 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1280,Z6430,Z1280,Z1280⟩,⟨(R u49 Z2524 49),Z7568,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3658⟩,⟨⟨Z459,(R Z5471 u100 100),Z459,Z459⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),Z6781,(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R u63 Z2814 63),Z7798,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R (R Z3996 u26 26) u90 90)⟩,⟨⟨(R u79 Z753 79),(R Z5607 u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,Z6973,Z1885,Z1885⟩,(R Z3096 u52 52),Z4502⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4892,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u54 Z1086 54),Z6130,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z7238,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3488⟩,⟨⟨(R u15 Z308 15),Z5367,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1388,Z6540,Z1388,Z1388⟩,⟨(R u54 (R u49 Z2547 49) 54),Z7636,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,Z3721⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1653 u88 88),Z6824,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u54 (R u24 Z2863 24) 54),(R (R Z4260 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5726,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1963 102),Z7016,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u54 Z3182 54),(R Z4636 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z5105 u26 26) u78 78) u90 90) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z6196,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2240,Z7267,Z2240,Z2240⟩,Z3547⟩,⟨⟨(R u24 Z356 24),Z5405,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u84 Z1438 84),Z6610,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7668,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3810⟩,⟨⟨(R u76 Z614 76),(R (R Z5540 u26 26) u90 90),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R Z1735 u38 38),Z6858,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u113 Z2955 113),(R (R Z4314 u26 26) u90 90)⟩,⟨⟨Z935,(R Z5832 u112 112),Z935,Z935⟩,⟨Z2027,Z7107,Z2027,Z2027⟩,(R u127 Z3257 127),Z4784⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5169 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u24 Z1192 24),Z6254,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7365,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3618⟩,⟨⟨(R Z404 u88 88),Z5431,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1499,Z6738,Z1499,Z1499⟩,⟨(R u54 (R u49 Z2707 49) 54),Z7741,(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,Z3868⟩,⟨⟨(R Z694 u46 46),(R (R (R Z5576 u26 26) u90 90) u126 126),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1814 u100 100),Z6908,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z3025 63),(R (R (R Z4404 u26 26) u90 90) u109 109)⟩,⟨⟨(R u84 Z1010 84),Z5992,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z2059 102),Z7130,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u127 Z3295 127),Z4811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4818 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z6010,Z1023,Z1023⟩,⟨Z2083,Z7140,Z2083,Z2083⟩,Z3320⟩,⟨⟨(R u1 Z199 1),(R (R Z5192 u78 78) u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 (R Z1204 u20 20) 24),Z6306,(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7427,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3635⟩,⟨⟨(R u1 Z426 1),(R Z5442 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1508,Z6752,Z1508,Z1508⟩,⟨(R u113 Z2744 113),Z7749,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3881⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z5583 u26 26) u90 90) u112 112) u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1822,Z6920,Z1822,Z1822⟩,(R u127 Z3056 127),(R (R Z4412 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4857,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1072,Z6076,Z1072,Z1072⟩,⟨(R u110 (R u106 Z2169 106) 110),Z7191,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,Z3412⟩,⟨⟨Z261,(R (R Z5337 u26 26) u90 90),Z261,Z261⟩,⟨Z1287,Z6454,Z1287,Z1287⟩,⟨(R u113 Z2529 113),Z7590,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3683⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z5497,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6807,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2834 127),Z4020⟩,⟨⟨(R u15 Z760 15),(R Z5647 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1900 102),Z6981,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u116 Z3111 116),Z4530⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5074 u26 26) u78 78) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u54 (R u24 Z1092 24) 54),Z6150,(R u54 (R u24 Z1092 24) 54),(R u54 (R u24 Z1092 24) 54)⟩,⟨Z2191,Z7248,Z2191,Z2191⟩,Z3496⟩,⟨⟨(R u79 Z328 79),(R Z5374 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1394,Z6548,Z1394,Z1394⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7647,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3756⟩,⟨⟨(R u76 Z600 76),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6832,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2909 u88 88) u118 118),(R Z4276 u100 100)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5741,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,Z7043,Z1978,Z1978⟩,(R Z3200 u46 46),(R Z4692 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5113 u26 26) u78 78) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1171,Z6206,Z1171,Z1171⟩,⟨Z2250,Z7278,Z2250,Z2250⟩,Z3559⟩,⟨⟨(R u24 Z370 24),Z5415,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1470,Z6654,Z1470,Z1470⟩,⟨(R u113 Z2636 113),Z7690,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3830⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5547 u26 26) u90 90) u100 100) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1770,Z6890,Z1770,Z1770⟩,(R Z2986 u42 42),(R Z4356 u112 112)⟩,⟨⟨(R Z940 u20 20),Z5914,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2036,Z7112,Z2036,Z2036⟩,(R u127 Z3263 127),Z4791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4824 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1048,Z6030,Z1048,Z1048⟩,⟨(R Z2108 u42 42),Z7151,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3327⟩,⟨⟨(R u65 Z221 65),Z5316,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1248,Z6326,Z1248,Z1248⟩,⟨Z2479,Z7446,Z2479,Z2479⟩,Z3642⟩,⟨⟨(R u65 Z441 65),(R Z5460 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1515,Z6756,Z1515,Z1515⟩,⟨(R u54 Z2768 54),Z7762,(R u54 Z2768 54),(R u54 Z2768 54)⟩,Z3886⟩,⟨⟨(R u79 Z746 79),Z5587,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1829,Z6935,Z1829,Z1829⟩,(R u127 Z3063 127),(R (R Z4416 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4865 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1077 24),Z6102,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z7226,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3451⟩,⟨⟨(R Z273 u38 38),(R Z5342 u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1345,Z6494,Z1345,Z1345⟩,⟨(R u113 Z2533 113),Z7604,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3694⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5505 u112 112) u126 126),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6817,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2846 127),Z4038⟩,⟨⟨(R u15 Z767 15),(R (R Z5704 u112 112) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1951 102),Z6987,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3120,Z4542⟩⟩,⟨⟨⟨Z87,(R (R Z5092 u78 78) u100 100),Z87,Z87⟩,⟨Z1107,Z6174,Z1107,Z1107⟩,⟨Z2214,Z7252,Z2214,Z2214⟩,Z3503⟩,⟨⟨(R u79 Z340 79),(R Z5380 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),Z6568,(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨(R u113 Z2577 113),Z7655,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3761⟩,⟨⟨(R u76 Z605 76),(R (R (R Z5531 u26 26) u90 90) u126 126),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6839,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2927 49),(R Z4298 u112 112)⟩,⟨⟨(R Z887 u20 20),Z5750,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2004,Z7056,Z2004,Z2004⟩,(R u127 Z3248 127),Z4722⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5134 u78 78) u112 112),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1180 u88 88),Z6214,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u76 Z2278 76),Z7335,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3585⟩,⟨⟨Z383,(R (R (R Z5421 u26 26) u90 90) u100 100),Z383,Z383⟩,⟨Z1480,Z6719,Z1480,Z1480⟩,⟨(R u116 (R u84 Z2688 84) 116),Z7700,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,Z3849⟩,⟨⟨(R u15 Z634 15),(R (R Z5560 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1782,Z6896,Z1782,Z1782⟩,(R u106 Z2994 106),(R (R Z4376 u26 26) u90 90)⟩,⟨⟨(R u84 Z951 84),Z5960,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2040,Z7119,Z2040,Z2040⟩,(R u63 Z3267 63),Z4797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4832,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1057,Z6044,Z1057,Z1057⟩,⟨Z2125,Z7158,Z2125,Z2125⟩,Z3359⟩,⟨⟨(R u65 Z232 65),Z5325,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,Z6412,Z1273,Z1273⟩,⟨(R u49 Z2514 49),Z7469,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3651⟩,⟨⟨(R u65 Z450 65),(R Z5467 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1547 u78 78) u90 90),Z6767,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u54 (R Z2779 u38 38) 54),Z7782,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩,(R (R Z3993 u26 26) u90 90)⟩,⟨⟨(R u79 Z750 79),(R Z5604 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1843 u52 52),Z6970,(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3087,Z4428⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,Z6122,Z1082,Z1082⟩,⟨(R u106 Z2177 106),Z7231,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3460⟩,⟨⟨(R u102 Z289 102),Z5350,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1371,Z6534,Z1371,Z1371⟩,⟨(R u113 Z2540 113),Z7633,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3706⟩,⟨⟨(R u79 Z550 79),(R (R Z5509 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u24 Z1623 24),Z6821,(R u24 Z1623 24),(R u24 Z1623 24)⟩,(R u127 Z2852 127),(R (R (R Z4136 u26 26) u78 78) u90 90)⟩,⟨⟨(R u79 Z792 79),(R (R Z5713 u100 100) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1957 102),Z7002,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3163 127),(R Z4578 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5102 u26 26) u78 78) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z6186,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2236,Z7260,Z2236,Z2236⟩,Z3524⟩,⟨⟨(R u79 Z346 79),Z5394,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u84 Z1429 84),Z6584,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7662,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3765⟩,⟨⟨(R u76 Z611 76),(R (R (R Z5537 u26 26) u90 90) u109 109),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1712,Z6847,Z1712,Z1712⟩,(R u113 Z2947 113),Z4306⟩,⟨⟨(R u84 Z903 84),(R Z5766 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2015,Z7071,Z2015,Z2015⟩,(R u127 Z3252 127),(R (R Z4758 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5144 u78 78) u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u24 Z1186 24),Z6242,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2319 u46 46),Z7346,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3613⟩,⟨⟨(R Z400 u88 88),(R (R Z5428 u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1494,Z6731,Z1494,Z1494⟩,⟨(R u54 (R u49 Z2701 49) 54),Z7735,(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩,Z3863⟩,⟨⟨Z682,(R (R (R Z5565 u26 26) u90 90) u126 126),Z682,Z682⟩,⟨Z1809,Z6905,Z1809,Z1809⟩,(R u63 Z3019 63),(R (R (R Z4384 u26 26) u90 90) u100 100)⟩,⟨⟨(R u84 Z1004 84),Z5980,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2050,Z7127,Z2050,Z2050⟩,(R u63 Z3271 63),(R Z4803 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4851,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1064,Z6062,Z1064,Z1064⟩,⟨(R u106 Z2165 106),Z7180,(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3376⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5330 u26 26) u90 90) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1282 u90 90),Z6445,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2525 113),Z7573,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3661⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R (R Z5472 u100 100) u126 126),(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u126 126),Z6782,(R (R (R Z1552 u78 78) u90 90) u126 126),(R (R (R Z1552 u78 78) u90 90) u126 126)⟩,⟨(R u63 Z2815 63),Z7822,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4000⟩,⟨⟨(R u79 Z754 79),(R Z5609 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1886,Z6974,Z1886,Z1886⟩,(R u116 Z3099 116),(R Z4514 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4898 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1087 24),Z6132,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z7239,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,Z3489⟩,⟨⟨(R u15 Z309 15),(R Z5368 u109 109),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1389,Z6541,Z1389,Z1389⟩,⟨(R u54 (R u49 Z2548 49) 54),Z7638,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,Z3722⟩,⟨⟨(R u79 Z557 79),(R (R Z5518 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1654 u88 88),Z6828,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u54 (R u24 Z2874 24) 54),Z4264⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5728 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z7017,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,Z3184,Z4638⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5107 u26 26) u78 78) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,Z6198,Z1129,Z1129⟩,⟨Z2241,Z7271,Z2241,Z2241⟩,Z3550⟩,⟨⟨(R u24 Z359 24),Z5406,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u76 Z1439 76),Z6632,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2632 113),Z7672,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3813⟩,⟨⟨(R u76 Z615 76),(R (R (R Z5541 u26 26) u90 90) u126 126),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1736 u42 42),Z6864,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 Z2956 113),(R (R Z4316 u26 26) u90 90)⟩,⟨⟨Z936,(R Z5833 u112 112),Z936,Z936⟩,⟨Z2028,Z7108,Z2028,Z2028⟩,(R u127 Z3258 127),(R (R Z4785 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5180 u78 78),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u24 Z1196 24),Z6256,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7377,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3619⟩,⟨⟨(R Z405 u88 88),Z5432,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1500,Z6741,Z1500,Z1500⟩,⟨(R u49 Z2719 49),Z7742,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3874⟩,⟨⟨(R Z695 u46 46),(R (R (R (R Z5577 u26 26) u90 90) u109 109) u112 112),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1815 u100 100),Z6909,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u63 Z3036 63),(R (R (R Z4408 u26 26) u90 90) u112 112)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z5996,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u102 Z2060 102),Z7131,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u127 Z3297 127),(R (R Z4813 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4820 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1025,Z6012,Z1025,Z1025⟩,⟨Z2095,Z7144,Z2095,Z2095⟩,Z3324⟩,⟨⟨(R u1 Z200 1),(R (R Z5313 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 (R Z1205 u20 20) 24),Z6310,(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨(R Z2475 u46 46),Z7429,(R Z2475 u46 46),(R Z2475 u46 46)⟩,Z3637⟩,⟨⟨(R u65 Z434 65),Z5448,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1509,Z6753,Z1509,Z1509⟩,⟨(R u113 Z2745 113),Z7753,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3882⟩,⟨⟨(R u79 Z743 79),(R (R Z5584 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1823,Z6921,Z1823,Z1823⟩,(R u127 Z3057 127),(R (R Z4413 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4860 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1074,Z6082,Z1074,Z1074⟩,⟨(R u106 Z2170 106),Z7192,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3417⟩,⟨⟨(R Z270 u38 38),(R (R Z5338 u26 26) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1341,Z6474,Z1341,Z1341⟩,⟨(R u113 Z2530 113),Z7592,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3684⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R (R Z5502 u109 109) u126 126),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6808,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2837 127),Z4028⟩,⟨⟨(R u15 Z761 15),Z5655,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1901 102),Z6982,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u116 Z3112 116),Z4532⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5077 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u54 Z1094 54),Z6166,(R u54 Z1094 54),(R u54 Z1094 54)⟩,⟨Z2197,Z7249,Z2197,Z2197⟩,Z3498⟩,⟨⟨(R u79 Z331 79),(R Z5376 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1401,Z6549,Z1401,Z1401⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7651,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3758⟩,⟨⟨(R u76 Z601 76),(R (R (R Z5528 u26 26) u90 90) u112 112),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6833,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2912,Z4284⟩,⟨⟨Z864,(R Z5747 u112 112),Z864,Z864⟩,⟨Z1983,Z7045,Z1983,Z1983⟩,(R u63 Z3233 63),(R Z4700 u109 109)⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z5114 u26 26) u78 78) u90 90) u126 126),Z139,Z139⟩,⟨(R Z1176 u88 88),Z6208,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2259,Z7296,Z2259,Z2259⟩,Z3560⟩,⟨⟨(R u24 Z372 24),(R (R Z5418 u26 26) u90 90),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1471,Z6686,Z1471,Z1471⟩,⟨(R u116 (R u84 Z2680 84) 116),Z7691,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,Z3842⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5548 u26 26) u90 90) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1771,Z6891,Z1771,Z1771⟩,(R Z2987 u26 26),Z4360⟩,⟨⟨(R Z941 u20 20),Z5935,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2037,Z7113,Z2037,Z2037⟩,Z3264,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4825 u26 26) u90 90) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,Z6034,Z1051,Z1051⟩,⟨(R u106 Z2112 106),Z7152,(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3352⟩,⟨⟨(R u65 Z225 65),(R Z5317 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1257 u26 26),Z6330,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u49 Z2509 49),Z7448,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3644⟩,⟨⟨(R u65 Z446 65),Z5461,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1516,Z6757,Z1516,Z1516⟩,⟨(R u54 (R Z2776 u38 38) 54),Z7771,(R u54 (R Z2776 u38 38) 54),(R u54 (R Z2776 u38 38) 54)⟩,Z3986⟩,⟨⟨(R u79 Z747 79),(R Z5598 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1831,Z6936,Z1831,Z1831⟩,Z3068,(R (R (R Z4418 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4866 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1078 24),Z6104,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u110 (R u106 Z2174 106) 110),Z7227,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,Z3452⟩,⟨⟨(R u102 Z277 102),Z5346,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1351,Z6510,Z1351,Z1351⟩,⟨(R u113 Z2534 113),Z7611,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3697⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5506,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6818,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2847 127),Z4040⟩,⟨⟨(R u15 Z768 15),(R Z5707 u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u110 (R u102 Z1952 102) 110),Z6994,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,(R u63 Z3127 63),Z4544⟩⟩,⟨⟨⟨Z88,(R (R Z5098 u78 78) u112 112),Z88,Z88⟩,⟨Z1108,Z6176,Z1108,Z1108⟩,⟨Z2217,Z7256,Z2217,Z2217⟩,Z3505⟩,⟨⟨(R u79 Z341 79),(R (R Z5381 u100 100) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u84 Z1425 84),Z6576,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2607 49),Z7659,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3762⟩,⟨⟨(R u76 Z606 76),(R (R (R Z5532 u26 26) u90 90) u100 100),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6841,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2932 49),(R Z4300 u112 112)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5752 u126 126),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2007,Z7057,Z2007,Z2007⟩,(R u127 Z3249 127),(R Z4728 u126 126)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5136 u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1181,Z6216,Z1181,Z1181⟩,⟨(R u106 (R u76 Z2284 76) 106),Z7336,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3589⟩,⟨⟨Z390,(R (R Z5423 u26 26) u90 90),Z390,Z390⟩,⟨Z1481,Z6720,Z1481,Z1481⟩,⟨(R u116 (R u84 Z2691 84) 116),Z7707,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,Z3854⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1788,Z6900,Z1788,Z1788⟩,(R u106 Z3005 106),(R (R Z4378 u26 26) u90 90)⟩,⟨⟨(R u84 Z952 84),Z5962,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2047,Z7120,Z2047,Z2047⟩,(R u63 Z3268 63),(R (R Z4799 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4834 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1058,Z6050,Z1058,Z1058⟩,⟨(R Z2135 u109 109),Z7166,(R Z2135 u109 109),(R Z2135 u109 109)⟩,Z3372⟩,⟨⟨(R u65 Z233 65),(R (R Z5327 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1274,Z6416,Z1274,Z1274⟩,⟨(R u49 Z2515 49),Z7474,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3654⟩,⟨⟨(R u65 Z452 65),(R (R Z5469 u100 100) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1548 u90 90) u126 126),Z6768,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨Z2806,Z7790,Z2806,Z2806⟩,(R (R Z3994 u26 26) u90 90)⟩,⟨⟨(R u79 Z751 79),Z5605,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1844 u52 52),Z6971,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R Z3092 u52 52),Z4458⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4882 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u54 Z1083 54),Z6124,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u106 Z2178 106),Z7233,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3465⟩,⟨⟨(R u102 Z292 102),(R Z5363 u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1381,Z6536,Z1381,Z1381⟩,⟨Z2541,Z7634,Z2541,Z2541⟩,Z3716⟩,⟨⟨(R u79 Z551 79),(R (R Z5510 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u24 Z1624 24),Z6822,(R u24 Z1624 24),(R u24 Z1624 24)⟩,Z2855,(R Z4146 u78 78)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5714 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z7004,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,(R u127 Z3165 127),(R Z4580 u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5103 u26 26) u78 78) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1125 u88 88) u118 118),Z6190,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2237,Z7265,Z2237,Z2237⟩,Z3525⟩,⟨⟨Z349,Z5395,Z349,Z349⟩,⟨(R u76 Z1430 76),Z6598,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7666,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3773⟩,⟨⟨(R u76 Z612 76),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6849,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R u113 Z2952 113),Z4308⟩,⟨⟨(R Z915 u90 90),(R (R Z5783 u100 100) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2024,Z7081,Z2024,Z2024⟩,(R u127 Z3253 127),(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z5146 u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u24 Z1190 24),Z6246,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2321,Z7355,Z2321,Z2321⟩,Z3614⟩,⟨⟨(R Z402 u88 88),(R (R Z5429 u26 26) u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1496,Z6736,Z1496,Z1496⟩,⟨(R u54 (R u49 Z2705 49) 54),Z7736,(R u54 (R u49 Z2705 49) 54),(R u54 (R u49 Z2705 49) 54)⟩,Z3864⟩,⟨⟨Z688,(R (R (R Z5573 u26 26) u90 90) u112 112),Z688,Z688⟩,⟨(R Z1812 u100 100),Z6906,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u63 Z3023 63),(R (R Z4392 u26 26) u90 90)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5985,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z2053 u38 38),Z7128,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u63 Z3272 63),(R Z4809 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4853,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1069,Z6064,Z1069,Z1069⟩,⟨(R u106 Z2166 106),Z7181,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3378⟩,⟨⟨Z244,(R (R Z5332 u26 26) u90 90),Z244,Z244⟩,⟨(R Z1283 u90 90),Z6446,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2526 113),Z7577,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3663⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z5486,(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1553,Z6786,Z1553,Z1553⟩,⟨(R u63 Z2823 63),Z7826,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z4008⟩,⟨⟨(R u79 Z755 79),(R (R Z5613 u100 100) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1891,Z6975,Z1891,Z1891⟩,(R u116 Z3105 116),(R Z4516 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4899 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1088 24),Z6136,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u106 Z2182 106),Z7240,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3491⟩,⟨⟨(R u15 Z315 15),(R Z5369 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1390,Z6542,Z1390,Z1390⟩,⟨(R u49 Z2549 49),Z7642,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3735⟩,⟨⟨(R u76 Z593 76),(R (R Z5519 u26 26) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1656 u88 88),Z6829,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u54 (R u24 Z2875 24) 54),Z4270⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5730,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z7021,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,(R u54 Z3186 54),Z4640⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5109 u26 26) u78 78) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1130 24),Z6200,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2242,Z7272,Z2242,Z2242⟩,Z3551⟩,⟨⟨(R u24 Z365 24),(R Z5407 u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6634,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u113 Z2633 113),Z7673,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3816⟩,⟨⟨(R u76 Z616 76),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6869,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u113 Z2958 113),Z4320⟩,⟨⟨Z937,(R Z5857 u112 112),Z937,Z937⟩,⟨Z2029,Z7109,Z2029,Z2029⟩,(R u127 Z3259 127),Z4786⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z5187 u78 78) u112 112),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u24 Z1197 24),Z6270,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7383,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3620⟩,⟨⟨Z406,(R Z5439 u112 112),Z406,Z406⟩,⟨Z1502,Z6747,Z1502,Z1502⟩,⟨(R u113 Z2738 113),Z7743,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3875⟩,⟨⟨(R Z697 u46 46),(R (R (R Z5578 u26 26) u90 90) u109 109),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1817,Z6910,Z1817,Z1817⟩,(R u63 Z3037 63),(R (R Z4409 u26 26) u90 90)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z6000,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2066,Z7132,Z2066,Z2066⟩,(R u127 Z3299 127),(R (R Z4814 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22666 ok22666)

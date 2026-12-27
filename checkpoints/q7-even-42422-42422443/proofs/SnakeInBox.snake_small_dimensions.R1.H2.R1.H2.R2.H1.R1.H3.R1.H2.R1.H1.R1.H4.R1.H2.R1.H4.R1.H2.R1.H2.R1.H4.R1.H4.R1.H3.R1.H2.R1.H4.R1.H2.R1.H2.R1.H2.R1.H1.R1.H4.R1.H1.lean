import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s32890 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 108859436499014) (lf 57349)) (node (lf 1319065) (lf 9297861653864642740240) (lf 1319065) (lf 1319065)) (node (lf 1941707) (lf 8043744285419708792884) (lf 1941707) (lf 1941707)) (node (lf 16040943791) (lf 8560090965708674318344) (lf 16040943791) (lf 16040943791))) (node (node (lf 900799099506311300) (lf 3539321) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1974417) (lf 1134990677302935576) (lf 1974417) (lf 1974417)) (node (lf 135804116164807) (lf 882780300131205128) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295481) (lf 828739305035202572) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1187977) (lf 878300893853155356) (lf 1187977) (lf 1187977)) (node (lf 33539064487979) (lf 9298086840443081441308) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 1062972119015325738) (lf 1843423) (lf 1843423)) (node (lf 974959) (lf 846770194340085802) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 963877534855512118) (lf 3959660571) (lf 3959660571)) (node (lf 1459221259480481796) (lf 136352864600136) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 909835982755938374) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 7748542339243313807416) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 1324114369164140550) (lf 1116971880478507024) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 61028197556295) (lf 7896134315027861192776) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194345) (lf 882780299661443080) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624500363) (lf 1335363) (lf 13624500363) (lf 13624500363)) (node (lf 3825639475) (lf 9150485864056349065240) (lf 3825639475) (lf 3825639475)) (node (lf 66526963769369) (lf 1004396184787566604) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315186360) (lf 8707754992490189996044) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12147957907) (lf 12080930868) (lf 12147957907) (lf 12147957907)) (node (lf 1126003273486450842) (lf 12214255660) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 942183) (lf 97864320278578) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 8707908131370195288106) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537051025421) (lf 963880284506996808) (lf 33537051025421) (lf 33537051025421)) (node (lf 118211393167559) (lf 131956428636256) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621465828) (lf 990902975072010314) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211559) (lf 8560172059089269456956) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1613957) (lf 3539297) (lf 1613957) (lf 1613957)) (node (lf 129204361715851) (lf 8855446040869469945872) (lf 129204361715851) (lf 129204361715851)) (node (lf 1843401) (lf 9150548944137946316878) (lf 1843401) (lf 1843401)) (node (lf 16846315731) (lf 8707908112678497615880) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 963877532305375248) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 98966515908636) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191345281055680184474) (lf 1044912086343999500) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 801731999043043366) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 16912769148) (lf 3691192343) (lf 3691192343)) (node (lf 12685107357) (lf 100067638165556) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 122607895478328) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 882803389405626418) (lf 3162371) (lf 3162371))) (node (node (lf 14832607389) (lf 1008923975214694486) (lf 14832607389) (lf 14832607389)) (node (lf 57730333745221) (lf 1135006070465789996) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 122610311200856) (lf 15906726059) (lf 15906726059)) (node (lf 3408183) (lf 1062952873400926268) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 11068532865973856059404) (lf 102264782405656) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16309248211) (lf 9298167939321234718810) (lf 16309248211) (lf 16309248211)) (node (lf 113038991888536552793096246) (lf 8707628891700623392780) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1187857) (lf 900827138058944536) (lf 1187857) (lf 1187857)) (node (lf 31339772813337) (lf 7895990175650529263644) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053766813) (lf 1044957720237375526) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180221) (lf 1062940779310055462) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 48929945346057) (lf 927848737299611694) (lf 48929945346057) (lf 48929945346057)) (node (lf 2105529) (lf 131953610063926) (lf 2105529) (lf 2105529)) (node (lf 15906676933) (lf 1004411581708681284) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 846777890921480248) (lf 3178765) (lf 3178765))) (node (node (lf 1826971) (lf 1135030264486920288) (lf 1826971) (lf 1826971)) (node (lf 1044945627757707400) (lf 1135043453861691436) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177963) (lf 6936606350433440595976) (lf 16175177963) (lf 16175177963)) (node (lf 3260741) (lf 945863681672626244) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155655) (lf 3490127) (lf 945866980207509578) (lf 155655)) (node (lf 1368227) (lf 102264245534736) (lf 1368227) (lf 1368227)) (node (lf 15906463885) (lf 8265123228703135580212) (lf 15906463885) (lf 15906463885)) (node (lf 8855513644349823500462) (lf 8117396129536604045320) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 30240126951443) (lf 7600869289869380583448) (lf 30240126951443) (lf 30240126951443)) (node (lf 999917328870719638) (lf 1004413776705437704) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305946681) (lf 846753701665669132) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570453523) (lf 963877533110681628) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 9150548916650155622428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 1004406082942500914) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 846770196219133994) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 1116999922186387510) (lf 6107389979) (lf 6107389979)) (node (lf 13490495621) (lf 131955220676686) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642343) (lf 122608834773062) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359007) (lf 1044936275599753272) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3178845) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 7600869285471334072336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12322920488879339913230) (lf 8043744296414825070664) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974509) (lf 882780301540491272) (lf 1974509) (lf 1974509))) (node (node (lf 15944059559941) (lf 10939924496) (lf 15944059559941) (lf 15944059559941)) (node (lf 7852171315) (lf 9150512885654113337368) (lf 7852171315) (lf 7852171315)) (node (lf 12691900403601495359512) (lf 882782499154460684) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 140754200363192) (lf 1044912086343942156) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10537345157) (lf 13423370312) (lf 10537345157) (lf 10537345157)) (node (lf 33539064504365) (lf 14362001452) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892581) (lf 882806688410271800) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 7305739413381651562546) (lf 8658034785) (lf 8658034785))) (node (node (lf 10478164998020239958042) (lf 1117002671837872200) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8486466157489772093634) (lf 138554572243056) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664621449416) (lf 1062960569982378058) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3309867) (lf 891816086218522684) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764917767) (lf 3309923) (lf 4764917767) (lf 4764917767)) (node (lf 1053944578863022218) (lf 85772107743256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1843345) (lf 9150593980134220103758) (lf 1843345) (lf 1843345)) (node (lf 68727597867123) (lf 6789149493632830849036) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301723147) (lf 1008913528579162128) (lf 5301723147) (lf 5301723147)) (node (lf 101717107957911) (lf 113260167282716) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 76973599350796) (lf 1810525) (lf 1810525)) (node (lf 68727732084829) (lf 828753596807315494) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10268893331) (lf 109962102112300) (lf 10268893331) (lf 10268893331)) (node (lf 12685058205) (lf 117659824472116) (lf 12685058205) (lf 12685058205)) (node (lf 7315726437) (lf 1004411581171810364) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 891810588660383794) (lf 3227907) (lf 3227907))) (node (node (lf 270351) (lf 1135024766928781398) (lf 270351) (lf 270351)) (node (lf 12101532535098123534344) (lf 1117002666804314156) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16846250155) (lf 14966227032) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 990895279899902012) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594819598) (lf 119856968712216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728709) (lf 9298276029010826690656) (lf 1728709) (lf 1728709)) (node (lf 16712130743) (lf 7231925394598193938444) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224996691971784716) (lf 963877532842246168) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1405189058262892568) (lf 8264952078723155656732) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 16980386013) (lf 1004400584847409194) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606910140) (lf 6936804527508742930474) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10330573028833030774806) (lf 837768497676632116) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 581699) (lf 113262180548666) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 945863680263340100) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 846777892800528440) (lf 3375377) (lf 3375377))) (node (node (lf 999887088542466190) (lf 1135043456478969976) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12175256455500754599946) (lf 7600959377255090946100) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980517101) (lf 8707493781512778776584) (lf 16980517101) (lf 16980517101)) (node (lf 3211591) (lf 107759924871236) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 120954064437336) (lf 1138821)) (node (lf 160535408967724) (lf 119856431841296) (lf 160535408967724) (lf 160535408967724)) (node (lf 1941725) (lf 9298239976024551850036) (lf 1941725) (lf 1941725)) (node (lf 13577380161132323242088) (lf 7305757404690416893960) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 11289920815357093109778) (lf 8855247886883911794712) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 53332287348809) (lf 1004423672310235144) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950943288) (lf 846753703544717324) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1466515) (lf 1080953531236483100) (lf 1466515) (lf 1466515)) (node (lf 103916399583387) (lf 9150566931048665137180) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600517664) (lf 1004413779524010034) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2056439) (lf 8707746001783609655338) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 1008908582051905594) (lf 14698127515) (lf 14698127515)) (node (lf 56630151028807) (lf 123159664394326) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282160193960349040712) (lf 1062958370959122502) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522847) (lf 8707854095871248138296) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3342685) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 8855247882485865283600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893165199) (lf 8265123239698251857992) (lf 13893165199) (lf 13893165199)) (node (lf 1990771) (lf 8707754990291166740488) (lf 1990771) (lf 1990771))) (node (node (lf 9887652997285959254020) (lf 878300893047848976) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11363716799950966136882) (lf 9298122867041077215256) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 67626206978123) (lf 909804096918732812) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 990868891620835340) (lf 8255135803) (lf 8255135803))) (node (node (lf 1253509) (lf 14362894422) (lf 1253509) (lf 1253509)) (node (lf 68723570860077) (lf 16643981356) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876131) (lf 1004413779926663224) (lf 1876131) (lf 1876131)) (node (lf 17249050849) (lf 828760195756130354) (lf 17249050849) (lf 17249050849))) (node (node (lf 14832345243) (lf 981897981551394894) (lf 14832345243) (lf 14832345243)) (node (lf 8486466157489704943750) (lf 819754091852234796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960523) (lf 122609640079442) (lf 7449960523) (lf 7449960523)) (node (lf 3408175) (lf 891816088097570876) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208302727) (lf 3260777) (lf 11208302727) (lf 11208302727)) (node (lf 7315234859) (lf 8043483061248158040088) (lf 7315234859) (lf 7315234859)) (node (lf 63228026216531) (lf 9298140915524447191126) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724918087124272316468) (lf 6789167508031340363788) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731956871) (lf 1134996725959720976) (lf 9731956871) (lf 9731956871)) (node (lf 100617327796375) (lf 131951865233436) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 1004403883113906214) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 8707709970787567370278) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 117660831105068) (lf 12282159251) (lf 12282159251)) (node (lf 1135011022429913244) (lf 136351522422836) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7852630117) (lf 990895278490615868) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 945853786067976242) (lf 3293443) (lf 3293443))) (node (node (lf 778255) (lf 1080983770423492698) (lf 778255) (lf 778255)) (node (lf 110514274869385) (lf 1117010363385823276) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722712109) (lf 120954064461916) (lf 62129722712109) (lf 62129722712109)) (node (lf 3506491) (lf 7453376426261984362564) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205143287027277828) (lf 3228021) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11745419407) (lf 138548666662936) (lf 11745419407) (lf 11745419407)) (node (lf 48934106587207) (lf 127558314950719) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 7231952416195958210572) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956877) (lf 1080971123154092056) (lf 9731956877) (lf 9731956877)) (node (lf 16711622839) (lf 7896107269240841109532) (lf 16711622839) (lf 16711622839)) (node (lf 1810589) (lf 1004410480452206634) (lf 1810589) (lf 1810589)) (node (lf 1153060608667254972) (lf 7748461266753439596586) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 12416393367) (lf 963877534721294388) (lf 12416393367) (lf 12416393367)) (node (lf 1630403) (lf 131953878499386) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 990899676537126980) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 882806687940509752) (lf 3522833) (lf 3522833))) (node (node (lf 2214797329) (lf 6641512492847125954576) (lf 2214797329) (lf 2214797329)) (node (lf 14698537163) (lf 8855337974269622157364) (lf 14698537163) (lf 14698537163)) (node (lf 7584211051) (lf 765686709349597192) (lf 7584211051) (lf 7584211051)) (node (lf 3342663) (lf 8707908145663846449220) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 8707908158857985982556) (lf 1138823)) (node (lf 1368103) (lf 138548129792016) (lf 1368103) (lf 1368103)) (node (lf 15906414733) (lf 8265105217603160948794) (lf 15906414733) (lf 15906414733)) (node (lf 1657395039200723048) (lf 8560136001704948105224) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 7896044216647034552344) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106505241) (lf 74774576095240) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955257345633878072) (lf 8560172032700990390284) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12013756563) (lf 1335340) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109979) (lf 9298239962830412316700) (lf 138001260109979) (lf 138001260109979)) (node (lf 1153045214564941984) (lf 1004423675128807474) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023647) (lf 1044928579018358826) (lf 2023647) (lf 2023647))) (node (node (lf 14698111115) (lf 1116999922454822970) (lf 14698111115) (lf 14698111115)) (node (lf 98530627489893313900199942) (lf 123159932829786) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803301) (lf 945866978798223434) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260709) (lf 7305793462074738245692) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783114616842) (lf 9150548910053085855760) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1974479) (lf 9150593976835685220424) (lf 1974479) (lf 1974479)) (node (lf 7986896947) (lf 1062924286098604040) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321394720901) (lf 900827137522073616) (lf 86321394720901) (lf 86321394720901)) (node (lf 103366442524850) (lf 9150593950447406153752) (lf 103366442524850) (lf 103366442524850)) (node (lf 120410684874907) (lf 76972190007308) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 6789167522324991524902) (lf 16980598971) (lf 16980598971))) (node (node (lf 1482885) (lf 16107462768) (lf 1482885) (lf 1482885)) (node (lf 68723570810909) (lf 109962840309806) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892515) (lf 1004423675531460664) (lf 1892515) (lf 1892515)) (node (lf 2105593) (lf 8707709977384637136946) (lf 2105593) (lf 2105593))) (node (node (lf 14832378013) (lf 1080977173353726030) (lf 14832378013) (lf 14832378013)) (node (lf 40136939708425) (lf 963869282075574316) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 1062964968028889170) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 8707809062073997606972) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 3260781) (lf 11208417415) (lf 11208417415)) (node (lf 4094009357) (lf 10200907800) (lf 4094009357) (lf 4094009357)) (node (lf 12470512453668770955282) (lf 9298239994716249522262) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147479) (lf 7748398199865981878284) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 10939990040) (lf 11745222791) (lf 11745222791)) (node (lf 1107986675685277846) (lf 900805692213264412) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16980353243) (lf 1004413778718703654) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419772) (lf 990883183661350950) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429905047) (lf 131952334995500) (lf 14429905047) (lf 14429905047)) (node (lf 1548473) (lf 113261912113206) (lf 1548473) (lf 1548473)) (node (lf 958565) (lf 1062972120223285308) (lf 958565) (lf 958565)) (node (lf 3178761) (lf 8707908135768241799218) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 1080987068958376032) (lf 1319055) (lf 1319055)) (node (lf 15638012101) (lf 1080987063388209196) (lf 15638012101) (lf 15638012101)) (node (lf 13429788193594314408036) (lf 127558315049064) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187370117) (lf 3277175) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384938639) (lf 963853888912719896) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 1004393985495842824) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440393833) (lf 828739303156154380) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731940489) (lf 10940022812) (lf 9731940489) (lf 9731940489)) (node (lf 136901614280857) (lf 9150485866255372320796) (lf 136901614280857) (lf 136901614280857)) (node (lf 794719) (lf 122606955724842) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 8707691958588081111082) (lf 1056863) (lf 1056863))) (node (node (lf 12416393353) (lf 1135006073083625524) (lf 12416393353) (lf 12416393353)) (node (lf 1459221259681833026) (lf 117661166649416) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15638257831) (lf 1062957271447494724) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 882806689819557944) (lf 3424537) (lf 3424537))) (node (node (lf 10805813393) (lf 7379400270195359711248) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 8265069185507607035956) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 6936777487219280986120) (lf 16175194347) (lf 16175194347)) (node (lf 3195211) (lf 945864781184254022) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 8560280150977884684358) (lf 90117)) (node (lf 15100813465) (lf 9664036880) (lf 15100813465) (lf 15100813465)) (node (lf 1663117) (lf 8265105214304626065460) (lf 1663117) (lf 1663117)) (node (lf 16040911055) (lf 801715508247674888) (lf 16040911055) (lf 16040911055))) (node (node (lf 900803497552822404) (lf 3187075) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16107552912) (lf 7379481339386699038744) (lf 16107552912) (lf 16107552912)) (node (lf 118211661586583) (lf 1004410478170505224) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122649) (lf 7231970430594467725324) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1319057) (lf 837759151358033948) (lf 1319057) (lf 1319057)) (node (lf 94902964506261946789871642) (lf 8043744272225569259548) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827035) (lf 93466273767466) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 8117414162626811232298) (lf 909407) (lf 909407))) (node (node (lf 6107144219) (lf 1008906383028650038) (lf 6107144219) (lf 6107144219)) (node (lf 1646789) (lf 138551887888456) (lf 1646789) (lf 1646789)) (node (lf 15503777959) (lf 1004413780866187334) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 909828285704781880) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3293529) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 7895990169053459496976) (lf 100617059360903) (lf 100617059360903)) (node (lf 43435743043599) (lf 8043708267617806041160) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974511) (lf 8117450172732132589576) (lf 1974511) (lf 1974511))) (node (node (lf 7453250302387237781643) (lf 878285499884830736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 9298059816646293913624) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426767385) (lf 1004400582834143244) (lf 66526426767385) (lf 66526426767385)) (node (lf 140754200477880) (lf 891789699818504204) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1253523) (lf 12215148598) (lf 1253523) (lf 1253523)) (node (lf 1126003273486385306) (lf 12482723884) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 942187) (lf 122607492825138) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 1062942978333311018) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569869) (lf 981894683016511560) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023060679) (lf 136354475212896) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110461640) (lf 1004423676739420234) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309863) (lf 8707746011679214305340) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (node (lf 837765199679471754) (lf 9150593946049359642640) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1974473) (lf 8265123242996786741326) (lf 1974473) (lf 1974473)) (node (lf 16846315699) (lf 1044909888126124040) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973579) (lf 981874338628845584) (lf 1140973579) (lf 1140973579)) (node (lf 93694038668630720082395158) (lf 100066027552796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675162) (lf 1044957718492545036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 8707664934791293583398) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 16913031292) (lf 5838675991) (lf 5838675991)) (node (lf 16980091067) (lf 102266661453876) (lf 16980091067) (lf 16980091067)) (node (lf 1990819) (lf 882808887433527356) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 8707746006181656166450) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730829) (lf 1008923977362178134) (lf 121508719730829) (lf 121508719730829)) (node (lf 48933166948361) (lf 963880277192015916) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 127558314950744) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 103361878360124) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271623) (lf 3441009) (lf 13745036271623) (lf 13745036271623)) (node (lf 1433647) (lf 109961363914776) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 9298239996915272777818) (lf 14698569875) (lf 14698569875)) (node (lf 16712130803) (lf 765688910251900940) (lf 16712130803) (lf 16712130803))) (node (node (lf 9346855575561) (lf 927831143637172248) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136309) (lf 7379508363183486566428) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843421) (lf 1062972118746890278) (lf 1843421) (lf 1843421)) (node (lf 141304224653501) (lf 6789203553321033809962) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 31338296188937) (lf 963877534318641198) (lf 31338296188937) (lf 31338296188937)) (node (lf 140750106329248) (lf 136351656640566) (lf 140750106329248) (lf 140750106329248)) (node (lf 129757943210180) (lf 909834883244310596) (lf 129757943210180) (lf 129757943210180)) (node (lf 3244301) (lf 8117414170323392626744) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 1117024662070427760) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 8043618184630142189620) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 7231754255613330292744) (lf 16980484331) (lf 16980484331)) (node (lf 3293509) (lf 990899676335767620) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155659) (lf 3539279) (lf 8707854105766852788298) (lf 155659)) (node (lf 1400995) (lf 109960827043856) (lf 1400995) (lf 1400995)) (node (lf 1810629) (lf 8855419039062914973748) (lf 1810629) (lf 1810629)) (node (lf 1974385) (lf 8707691939896383438856) (lf 1974385) (lf 1974385))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 32439150206995) (lf 7896017195049270280216) (lf 32439150206995) (lf 32439150206995)) (node (lf 1108007568553951382) (lf 1004418174752014344) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926621024345) (lf 8117414146134136815628) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10109185075051814371347) (lf 981874339434151964) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 103916399648939) (lf 9298122869240100470812) (lf 103916399648939) (lf 103916399648939)) (node (lf 70925010313305) (lf 882803389875388466) (lf 70925010313305) (lf 70925010313305)) (node (lf 2105591) (lf 7305793452179133595690) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 927843788759089210) (lf 10537361555) (lf 10537361555)) (node (lf 1876165) (lf 136353267253326) (lf 1876165) (lf 1876165)) (node (lf 66528037642341) (lf 1004423676470984774) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408159) (lf 1062950674377670712) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3244381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 7896017190651223769104) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893198023) (lf 8265105225299742343240) (lf 13893198023) (lf 13893198023)) (node (lf 17248952553) (lf 891787498916200456) (lf 17248952553) (lf 17248952553))) (node (node (lf 24740957921293) (lf 13087408144) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094107701) (lf 8043744270026546003992) (lf 4094107701) (lf 4094107701)) (node (lf 12691900407449987383320) (lf 1004410478438940684) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2056315) (lf 1062926485121859596) (lf 2056315) (lf 2056315))) (node (node (lf 12147990681) (lf 13825761358) (lf 12147990681) (lf 12147990681)) (node (lf 33539064504349) (lf 14630469676) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 1004410481391730744) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 7748461271151486107698) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280076) (lf 1135017070347386952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7896134315035445444742) (lf 138555109113976) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 1062972121162809418) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 8117459208518689669180) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 4765048839) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 702645107706527768) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1974417) (lf 9298167932724164952142) (lf 1974417) (lf 1974417)) (node (lf 68727329415221) (lf 6936723446222775697420) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5301723143) (lf 1080953530431176720) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669491) (lf 117658213859356) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 122604942688268) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084797) (lf 7231970444888118886438) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10268893319) (lf 109964249595948) (lf 10268893319) (lf 10268893319)) (node (lf 16980091061) (lf 119858847760436) (lf 16980091061) (lf 16980091061)) (node (lf 7852597349) (lf 1004413780195098684) (lf 7852597349) (lf 7852597349)) (node (lf 3252619) (lf 8560181060790966075442) (lf 3252619) (lf 3252619))) (node (node (lf 221207) (lf 1008926174237950042) (lf 221207) (lf 221207)) (node (lf 12101532535098123517960) (lf 1135017065582231596) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15772246187) (lf 1044957723861254236) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 8707908141265799938108) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9739988966106397196292) (lf 3539313) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 123155503644696) (lf 11745452199) (lf 11745452199)) (node (lf 1810629) (lf 9298276037806919712880) (lf 1810629) (lf 1810629)) (node (lf 16577880279) (lf 7305712370893166362636) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784712) (lf 981891931351760920) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12416639157) (lf 8855247889082935050268) (lf 12416639157) (lf 12416639157)) (node (lf 15101304989) (lf 1004403883382341674) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606779068) (lf 7231952432688632627242) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 84628054252200188107210760) (lf 900827139937992756) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 614467) (lf 117660227125306) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1004418178778546244) (lf 7047274567) (lf 7047274567)) (node (lf 3408145) (lf 7305793459875714990136) (lf 3408145) (lf 3408145))) (node (node (lf 2214830105) (lf 1135043458626453624) (lf 2214830105) (lf 2214830105)) (node (lf 12175328513094792527882) (lf 7896107282434980642868) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484325) (lf 6936741458422261956616) (lf 16980484325) (lf 16980484325)) (node (lf 3227975) (lf 8560280149878373056580) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3293523) (lf 1062977062656868440) (lf 1204357)) (node (lf 160535408902148) (lf 123154966773776) (lf 160535408902148) (lf 160535408902148)) (node (lf 1810573) (lf 8265105215404137693238) (lf 1810573) (lf 1810573)) (node (lf 13577380161132323242088) (lf 7453331357280361742344) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403029131) (lf 3359103) (lf 10403029131) (lf 10403029131)) (node (lf 102816619602099) (lf 9150395792063801491480) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526963769431) (lf 1044909887320743944) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 7305793435686459179020) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1728659) (lf 1080971123422527516) (lf 1728659) (lf 1728659)) (node (lf 138001394393259) (lf 8855446047466539712540) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095537184) (lf 1004418177570586674) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056431) (lf 8560181056392919564330) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 1008913531397734458) (lf 12550627475) (lf 12550627475)) (node (lf 56630687948871) (lf 131955757547606) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196222757368004680) (lf 1062972120894373958) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178789) (lf 990893080876646456) (lf 3178789) (lf 3178789)))) (node (node (node (lf 106501) (lf 3318163) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 9297969740255699828752) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 9150566955237920948296) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 891787500795248648) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720907) (lf 819744752043212816) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416622771) (lf 8265123213309972791320) (lf 12416622771) (lf 12416622771)) (node (lf 51133398212635) (lf 1004413776973873164) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 8707908114877520871436) (lf 16980599027) (lf 16980599027))) (node (node (lf 1482905) (lf 14631067738) (lf 1482905) (lf 1482905)) (node (lf 68723570860061) (lf 16912449580) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 1004418177973239864) (lf 1925351) (lf 1925351)) (node (lf 2105597) (lf 7231970451485188653106) (lf 2105597) (lf 2105597))) (node (node (lf 103914386186381) (lf 1008919577168183374) (lf 103914386186381) (lf 103914386186381)) (node (lf 1646665) (lf 837768490630152236) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 990907373118521426) (lf 7449960491) (lf 7449960491)) (node (lf 3457327) (lf 7748542341442337062972) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898317) (lf 8264843990133075312664) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618214931) (lf 8855446079352376918102) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936101522781798452) (lf 6936741460621285212172) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892722831) (lf 1135014318145765392) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418983) (lf 136349911810076) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846489067610) (lf 1004406082137194534) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329366077) (lf 882796792335859750) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642899) (lf 119857706909740) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 138550545711156) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1004423675799896124) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 1044932977064869938) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 1117012567442522202) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638012103) (lf 1008926169741606956) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930661) (lf 122610311397468) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522875) (lf 7748524331441874059332) (lf 3522875) (lf 3522875)))) (node (node (node (lf 84122371432583) (lf 3277173) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040452263) (lf 810731499300421656) (lf 16040452263) (lf 16040452263)) (node (lf 65426915254355) (lf 14966227007) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577650871) (lf 7305739392490930634764) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956877) (lf 1116999920173121560) (lf 9731956877) (lf 9731956877)) (node (lf 136901614297241) (lf 8043681221830785957916) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980353181) (lf 1004411579963850794) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 828755795830571050) (lf 1056891) (lf 1056891))) (node (node (lf 101715094462601) (lf 981891933230809140) (lf 101715094462601) (lf 101715094462601)) (node (lf 1663171) (lf 136351925076026) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1004423676336767044) (lf 16040927463) (lf 16040927463)) (node (lf 3391763) (lf 8117450199120411656248) (lf 3391763) (lf 3391763))) (node (node (lf 6509830169) (lf 9150269686876188377104) (lf 6509830169) (lf 6509830169)) (node (lf 13893197963) (lf 9298059832039456702516) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 8560054936911655288840) (lf 7584211023) (lf 7584211023)) (node (lf 3424585) (lf 1044942873474957380) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1044956067614490716) (lf 1204359)) (node (lf 1324087980348203014) (lf 810727101253910544) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 15906611341) (lf 9150548933142830039098) (lf 15906611341) (lf 15906611341)) (node (lf 1657395039200706664) (lf 8707709954294892953608) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 8929061900174174208146) (lf 7600959361861928157208) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526426882073) (lf 122604674252808) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775456441) (lf 8707745985290935238668) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 548908) (lf 14161240211) (lf 14161240211)) (node (lf 138001260044443) (lf 9298275991627431346204) (lf 138001260044443) (lf 138001260044443)) (node (lf 843877) (lf 1044957721042681906) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 1062942977796276266) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 1135009371618508858) (lf 14698373275) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 131956025983066) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 1004418179181199434) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309861) (lf 7748515319844572790844) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122437) (lf 3473761) (lf 1122437) (lf 1122437)) (node (lf 10994736881380184383498) (lf 8265123208911926280208) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1695889) (lf 9298167929425630068808) (lf 1695889) (lf 1695889)) (node (lf 7718199347) (lf 74774576037896) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537279629) (lf 927831143100301328) (lf 10537279629) (lf 10537279629)) (node (lf 1499191) (lf 9298167903037351002136) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 122604942458892) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 6936741474914936373286) (lf 16846315739) (lf 16846315739))) (node (node (lf 810733705035399300) (lf 16107724912) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 68723570745373) (lf 123156980039726) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 1044957721445335096) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 846774594265645106) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914654638221) (lf 1117005968225271886) (lf 103914654638221) (lf 103914654638221)) (node (lf 57730333745223) (lf 981883680853491756) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 1062972121699680338) (lf 16040960235) (lf 16040960235)) (node (lf 3375413) (lf 945859283626115132) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (node (lf 7315365933) (lf 95667712540696) (lf 7315365933) (lf 7315365933)) (node (lf 14698602707) (lf 9298276023513268551766) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 765688908372852748) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 13087473688) (lf 13892706439) (lf 13892706439)) (node (lf 1107986675685179542) (lf 981870486713892892) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832853149) (lf 1004418176765280294) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658288700) (lf 1044926379995103270) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7896026202252887867526) (lf 138549404860460) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548449) (lf 117659958689846) (lf 1548449) (lf 1548449)) (node (lf 827461) (lf 103361878417468) (lf 827461) (lf 827461)) (node (lf 3211529) (lf 1044932977870307378) (lf 3211529) (lf 3211529))) (node (node (lf 1826977) (lf 1117015863829921888) (lf 1826977) (lf 1826977)) (node (lf 13490495625) (lf 1117015860944044076) (lf 13490495625) (lf 13490495625)) (node (lf 13429734148749317144620) (lf 129750157590623) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178821) (lf 8707755023276515573828) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110511187435657) (lf 3424633) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071952929991475342) (lf 1008889885857513496) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103366625961301253300994070) (lf 1004396184519131144) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440393817) (lf 8117396131735627300876) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 9731940489) (lf 13087506460) (lf 9731940489) (lf 9731940489)) (node (lf 16711622809) (lf 9298059818845317169180) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 990885382885965866) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 828755797709619242) (lf 1007735) (lf 1007735))) (node (node (lf 101715631349897) (lf 1135006070465912884) (lf 101715631349897) (lf 101715631349897)) (node (lf 1459205866317692932) (lf 119860189937736) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040911047) (lf 1062972120760156228) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 7453376419664914595896) (lf 3490073) (lf 3490073))) (node (node (lf 1319069) (lf 8043483056850111528976) (lf 1319069) (lf 1319069)) (node (lf 8634058124478159274122) (lf 8855364995867386429492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 7231925392399170682888) (lf 16175194343) (lf 16175194343)) (node (lf 3244363) (lf 990900775847395398) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 8707908146763358076998) (lf 155653)) (node (lf 1319057) (lf 98965710602256) (lf 1319057) (lf 1319057)) (node (lf 13624713357) (lf 8855401024664405458996) (lf 13624713357) (lf 13624713357)) (node (lf 16040911023) (lf 6936804508817045258248) (lf 16040911023) (lf 16040911023))) (node (node (lf 900803498022609030) (lf 3219847) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1466419) (lf 6862999526919656341528) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 1004411577682149384) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077785) (lf 7305757406889440149516) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1204243) (lf 900827138327379996) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665770) (lf 8265105201110486532124) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827031) (lf 122606955954218) (lf 1827031) (lf 1827031)) (node (lf 909375) (lf 8560136020396645777450) (lf 909375) (lf 909375))) (node (node (lf 3959644179) (lf 1008913531129298998) (lf 3959644179) (lf 3959644179)) (node (lf 15369576645) (lf 117661569302606) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266164902) (lf 1004418178912763974) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 945857082723811384) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 6715425569931664982032) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556239) (lf 8265069196502723313736) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175177961) (lf 8560172030501967134728) (lf 16175177961) (lf 16175177961))) (node (node (lf 1155085) (lf 734172510832263184) (lf 1155085) (lf 1155085)) (node (lf 4094074931) (lf 7896134288639582126104) (lf 4094074931) (lf 4094074931)) (node (lf 12691900407449987498056) (lf 1004403881369075724) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905708339384) (lf 945832895347048460) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1286291) (lf 12483584058) (lf 1286291) (lf 1286291)) (node (lf 1126002723126591642) (lf 13422362668) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942147) (lf 1004406083345154104) (lf 942147) (lf 942147)) (node (lf 8658067553) (lf 6936804531906789441586) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478020867438799962124) (lf 1008916280780783688) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 118210990497927) (lf 138553498501216) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117020816129425608) (lf 1044946171204460618) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326247) (lf 882808888842813500) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 2617319431) (lf 2617319431)) (node (lf 1053944579064422562) (lf 9298167898639304491024) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1646737) (lf 9298140911126400680014) (lf 1646737) (lf 1646737)) (node (lf 16309182643) (lf 1062924286635638792) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 981891930814890000) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 102265050841116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 1062926485121916940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 801732000922091558) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838659603) (lf 98966985670700) (lf 5838659603) (lf 5838659603)) (node (lf 139100906021045) (lf 109963242962996) (lf 139100906021045) (lf 139100906021045)) (node (lf 8929278100447367282850) (lf 1004410481660166204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 882803391284674610) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615939724) (lf 1080981569252753494) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259970569) (lf 981894675969933356) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 129749620613208) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 8560280145480326545468) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40133315338247) (lf 3457393) (lf 40133315338247) (lf 40133315338247)) (node (lf 11142112669538808283150) (lf 113259898847256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8929206034056095482002) (lf 9298276025712291807322) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 6789203536828359393292) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 927848735823216664) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136281) (lf 7896017197248293535772) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980386013) (lf 91267250511910) (lf 16980386013) (lf 16980386013)) (node (lf 139104127525053) (lf 6936777505910978658346) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 48932092846089) (lf 1008913530592428078) (lf 48932092846089) (lf 48932092846089)) (node (lf 1597507) (lf 138550679928886) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1004413780731969604) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 8560136028093227171896) (lf 3293453) (lf 3293453))) (node (node (lf 1826967) (lf 1135039058432458864) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 8855274923874838855732) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091621) (lf 630578720528236552) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342661) (lf 1044942872669519940) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 9518817189505810874372) (lf 3162451) (lf 1044956066809086040) (lf 9518817189505810874372)) (node (lf 1466531) (lf 113259361976336) (lf 1466531) (lf 1466531)) (node (lf 1941701) (lf 9298140896832749518900) (lf 1941701) (lf 1941701)) (node (lf 62129856946281) (lf 828737106011947016) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033271307) (lf 3441021) (lf 5033271307) (lf 5033271307)) (node (lf 63225878454323) (lf 8043591147639215128600) (lf 63225878454323) (lf 63225878454323)) (node (lf 1108007568553853078) (lf 74773166751752) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66527500640313) (lf 8560136003903971360780) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237139) (lf 1008895937198424092) (lf 1237139) (lf 1237139)) (node (lf 103916399648923) (lf 8265123215508996046876) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555800609) (lf 1004410480989077554) (lf 53332555800609) (lf 53332555800609)) (node (lf 2105583) (lf 882798991359115306) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 963877535123947578) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 138552290541646) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 1044943972181205062) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473695) (lf 101162855104568) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3277149) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 8043591143241168617488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 9150548940839411433544) (lf 16040714443) (lf 16040714443)) (node (lf 1974505) (lf 8117459179931387346952) (lf 1974505) (lf 1974505))) (node (node (lf 9887580933094851559428) (lf 89619861700624) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7852204085) (lf 8265105198911463276568) (lf 7852204085) (lf 7852204085)) (node (lf 1794139) (lf 891789698409218060) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 76973599293452) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286297) (lf 13826023502) (lf 1286297) (lf 1286297)) (node (lf 68723570860085) (lf 15033172012) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990885) (lf 1004411580903374904) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 828760193877082162) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361549) (lf 963883580894396494) (lf 10537361549) (lf 10537361549)) (node (lf 8486430125394151096454) (lf 810743593928343596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 111058459811914) (lf 7315742795) (lf 7315742795)) (node (lf 3506477) (lf 8560181066288524214332) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 4094009387) (lf 6641530511643681980440) (lf 4094009387) (lf 4094009387)) (node (lf 1080987069697294480) (lf 8265123247394833252438) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 68727597867061) (lf 747674509863337996) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301985295) (lf 1080971122617221136) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 119857237147676) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 1004396186532397094) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019261) (lf 7305757421183091310630) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12282175639) (lf 113260637044780) (lf 12282175639) (lf 12282175639)) (node (lf 16980091037) (lf 123157382692916) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 1004418178241675324) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 891810590539431986) (lf 3260675) (lf 3260675))) (node (node (lf 221199) (lf 1008926176385433690) (lf 221199) (lf 221199)) (node (lf 13490512069) (lf 1008919572671741996) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023324234301610) (lf 1062970465587028060) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440955) (lf 1044938475428446268) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205138888510980100) (lf 3178869) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452175) (lf 131951596797976) (lf 11745452175) (lf 11745452175)) (node (lf 14765670596) (lf 122608700391487) (lf 14765670596) (lf 14765670596)) (node (lf 16577880247) (lf 801717707270930444) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971768328) (lf 1008895936929988632) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 136901614297269) (lf 9297969746852769595420) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103322218653) (lf 1004406082405629994) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513899808129212) (lf 7305739408983605051434) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10330573028833030774792) (lf 927840490224205876) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 680003) (lf 119859250413626) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 107758515585092) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 7453367412465659838520) (lf 3457297) (lf 3457297))) (node (node (lf 2214830097) (lf 83572547584016) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519691862294538) (lf 8043681235024925491252) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135039063399416036) (lf 7231889363602151653384) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260743) (lf 8707854102468317904964) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 127551134302296) (lf 1335429)) (node (lf 160535408967684) (lf 131951059927056) (lf 160535408967684) (lf 160535408967684)) (node (lf 1941645) (lf 9150548930943806783542) (lf 1941645) (lf 1941645)) (node (lf 1657386792662171752) (lf 846751502642413576) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 6863008549520194945170) (lf 9297969744653746339864) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348761) (lf 1044957718224109576) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643491687329514818043960) (lf 7748515293456293724172) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013723795) (lf 1116982328255512604) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 9150593952646429409308) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 122607492595762) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 891806192492920874) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 1080966176089964602) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990151) (lf 136353804124246) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 108859436556358) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195173) (lf 8707908139066776682552) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 8265069165716397735952) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695945) (lf 9298140907827865796680) (lf 1695945) (lf 1695945)) (node (lf 7852679219) (lf 8560199052099731406856) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940491) (lf 878301992559493136) (lf 9731940491) (lf 9731940491)) (node (lf 12685058227) (lf 9150566928849641881624) (lf 12685058227) (lf 12685058227)) (node (lf 104576584825608357357961242) (lf 945832893937762316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 1044912087149379596) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286277) (lf 15033720928) (lf 1286277) (lf 1286277)) (node (lf 33538661785629) (lf 98967723868206) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990887) (lf 101161445818424) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 846774592386596914) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805813389) (lf 1008919579315667022) (lf 10805813389) (lf 10805813389)) (node (lf 48933166964805) (lf 900818886352863276) (lf 48933166964805) (lf 48933166964805)) (node (lf 8255266891) (lf 1004423677276291154) (lf 8255266891) (lf 8255266891)) (node (lf 3506479) (lf 8560199080687033729084) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 9150287705672744402968) (lf 59927477723179) (lf 59927477723179)) (node (lf 12470512453668972421186) (lf 9150593984532266614870) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250566708) (lf 7231889365801174908940) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11745222795) (lf 734172511369134104) (lf 11745222795) (lf 11745222795)) (node (lf 828762948696850582) (lf 138548935098396) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1567305453124927516) (lf 1004410480183771174) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727329235005) (lf 8117450189224807006246) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 123156241842220) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 102266795671606) (lf 516151) (lf 516151)) (node (lf 893029) (lf 1044957721713770556) (lf 893029) (lf 893029)) (node (lf 3326211) (lf 97864320221234) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 1135026963804553306) (lf 1319067) (lf 1319067)) (node (lf 13490512009) (lf 1117012562409111596) (lf 13490512009) (lf 13490512009)) (node (lf 62129722662957) (lf 1062977062656868447) (lf 62129722662957) (lf 62129722662957)) (node (lf 3277117) (lf 891820484265033796) (lf 3277117) (lf 3277117)))) (node (node (node (lf 110510650499207) (lf 3309941) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040452239) (lf 900803493190008856) (lf 16040452239) (lf 16040452239)) (node (lf 48934106587159) (lf 630578720997998600) (lf 48934106587159) (lf 48934106587159)) (node (lf 9150697582724241866934) (lf 7453313345080875483148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187983) (lf 1134996726496591896) (lf 1187983) (lf 1187983)) (node (lf 12416622745) (lf 8265042150715703230492) (lf 12416622745) (lf 12416622745)) (node (lf 16980353181) (lf 1004413778987139114) (lf 16980353181) (lf 16980353181)) (node (lf 1056887) (lf 8117396148228301717546) (lf 1056887) (lf 1056887))) (node (node (lf 10805780617) (lf 1008905283517022260) (lf 10805780617) (lf 10805780617)) (node (lf 1728707) (lf 138550948364346) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1044942872669577284) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 8560172056890246201400) (lf 3375385) (lf 3375385))) (node (node (lf 6509830161) (lf 85771570872336) (lf 6509830161) (lf 6509830161)) (node (lf 15772377291) (lf 7896134304032744914996) (lf 15772377291) (lf 15772377291)) (node (lf 7584210991) (lf 8707628889501600137224) (lf 7584210991) (lf 7584210991)) (node (lf 3457353) (lf 1062957271984472132) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335431) (lf 3178841) (lf 1062977063193772136) (lf 1335431)) (node (lf 1324114369164197927) (lf 900799095143497744) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1062970471896088716) (lf 9298140900131284402234) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132507192107241) (lf 846751504521461768) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 7896107267041817853976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769417) (lf 1004393985764278284) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956185273) (lf 7748524300655548481548) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161436819) (lf 1597484) (lf 14161436819) (lf 14161436819)) (node (lf 846779546229620890) (lf 11677319212) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 876645) (lf 1062972119552196658) (lf 876645) (lf 876645)) (node (lf 1153058960071049438) (lf 93466273710122) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 8043618171440365453450) (lf 927851485340483656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821732469624815622) (lf 136354072559706) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803273) (lf 111057050468426) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326245) (lf 882808886963765308) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380318601226) (lf 9150566924451595370512) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 16174932169) (lf 9298276015816687157320) (lf 16174932169) (lf 16174932169)) (node (lf 16577880275) (lf 8560280116893024223240) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246853) (lf 927848735286345744) (lf 10537246853) (lf 10537246853)) (node (lf 31339772796967) (lf 9298275989428408090648) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 990868890211549196) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 8707628905994274553894) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 16644333688) (lf 1237015) (lf 1237015)) (node (lf 11658900734476825231388) (lf 131953073193006) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1925315) (lf 1062950674377728056) (lf 1925315) (lf 1925315)) (node (lf 2105585) (lf 7305793456577180106802) (lf 2105585) (lf 2105585))) (node (node (lf 12684861581) (lf 1117005970372755534) (lf 12684861581) (lf 12684861581)) (node (lf 48933166964745) (lf 1008905279020367916) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846266603) (lf 115456506216511) (lf 16846266603) (lf 16846266603)) (node (lf 3424565) (lf 990895278289256508) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 7315234829) (lf 98966247473176) (lf 7315234829) (lf 7315234829)) (node (lf 16309215443) (lf 8855446081551400173658) (lf 16309215443) (lf 16309215443)) (node (lf 7986896951) (lf 8117333081340843999244) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892968591) (lf 878297595049787416) (lf 13892968591) (lf 13892968591)) (node (lf 1107986125593821334) (lf 1008892084880769052) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353243) (lf 122606687289382) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 1062940778773020710) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1253401) (lf 878300895061114926) (lf 1253401) (lf 1253401)) (node (lf 2105533) (lf 119858981978166) (lf 2105533) (lf 2105533)) (node (lf 15906709733) (lf 122608163913788) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 1062947376379822130) (lf 3293449) (lf 3293449))) (node (node (lf 1269911) (lf 1117015865977405536) (lf 1269911) (lf 1269911)) (node (lf 128106595131529) (lf 1135030259721961516) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788191944845590572) (lf 129757338304620) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3195205) (lf 891820486144081988) (lf 3195205) (lf 3195205)))) (node (node (node (lf 684626317392527492) (lf 3449251) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433745) (lf 1080947480969183256) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215151126) (lf 1004403881100640264) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393785) (lf 8560117989505461846028) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10805715085) (lf 89620667007004) (lf 10805715085) (lf 10805715085)) (node (lf 1116994424628740248) (lf 8265069172313467502620) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 778327) (lf 1004423674591936554) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 7231970447087142141994) (lf 1007727) (lf 1007727))) (node (node (lf 828750302635278472) (lf 900827140072210486) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11953940559313576148996) (lf 123158724870216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 107759924928580) (lf 16040911015) (lf 16040911015)) (node (lf 3522841) (lf 891813887195267128) (lf 3522841) (lf 3522841))) (node (node (lf 15100813469) (lf 8264843985735028801552) (lf 15100813469) (lf 15100813469)) (node (lf 1663173) (lf 9150512901047276126260) (lf 1663173) (lf 1663173)) (node (lf 16175194319) (lf 7305712368694143107080) (lf 16175194319) (lf 16175194319)) (node (lf 3260747) (lf 1044943972181147718) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 1044943972986585158) (lf 90119)) (node (lf 1843361) (lf 100065222246416) (lf 1843361) (lf 1843361)) (node (lf 14832722061) (lf 9298122882434240004148) (lf 14832722061) (lf 14832722061)) (node (lf 16040714415) (lf 828737104132898824) (lf 16040714415) (lf 16040714415))) (node (node (lf 900803498022609028) (lf 3375485) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 32439284441139) (lf 7379508360984463310872) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951430) (lf 909801897895477256) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 7748479264659274694668) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570256915) (lf 927848736091652124) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550665754) (lf 8855401011470265925660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 1004403883919212594) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 8707709972986590625834) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644171) (lf 1080971125167358006) (lf 3959644171) (lf 3959644171)) (node (lf 15369576645) (lf 123159127523406) (lf 15369576645) (lf 15369576645)) (node (lf 1908841) (lf 108858027212870) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 990893079266000952) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 127005338427527) (lf 6862999522521609830416) (lf 127005338427527) (lf 127005338427527)) (node (lf 12322920488879339945998) (lf 9150512912042392404040) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175177961) (lf 8707745983091911983112) (lf 16175177961) (lf 16175177961))) (node (node (lf 15944059559947) (lf 878287698908119056) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325524299827) (lf 8265069170114444247064) (lf 64325524299827) (lf 64325524299827)) (node (lf 12691792317210438467608) (lf 1004406080392364044) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153058410315186360) (lf 990868890010189836) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1482899) (lf 13423108168) (lf 1482899) (lf 1482899)) (node (lf 1548349) (lf 13825065004) (lf 1548349) (lf 1548349)) (node (lf 13060808272824844976194) (lf 882806686598291512) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658034801) (lf 7231952437086679138354) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164982626875817996) (lf 1080973874818842696) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 118211393151111) (lf 136355548954736) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465800) (lf 1044957722653294666) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3162411) (lf 7453376421863937851452) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3260771) (lf 4764803079) (lf 4764803079)) (node (lf 1053937981793255562) (lf 9298275985030361579536) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1974497) (lf 8855446074954330406990) (lf 1974497) (lf 1974497)) (node (lf 1126035163082014898) (lf 6272640659568023879692) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5301739535) (lf 1008895936393117712) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957927) (lf 109961632350236) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 1062972117002059788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 7231952430489609371686) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 102265520603180) (lf 5838921751) (lf 5838921751)) (node (lf 139100906021021) (lf 113261777895476) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 891816085010505788) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 7748524321546269409330) (lf 3219847) (lf 3219847))) (node (node (lf 270363) (lf 1117010368419266646) (lf 270363) (lf 270363)) (node (lf 57730333745161) (lf 1008916274136809516) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846250187) (lf 129757338239064) (lf 16846250187) (lf 16846250187)) (node (lf 3211577) (lf 8707854098070271393852) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13745036271621) (lf 3482023) (lf 13745036271621) (lf 13745036271621)) (node (lf 11142328850567594852366) (lf 117657945423896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810643) (lf 9298240000213807661152) (lf 1810643) (lf 1810643)) (node (lf 16712130775) (lf 6936777489418304241676) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224988445433233416) (lf 963859940656201752) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279119897) (lf 8043591149838238384156) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101304989) (lf 122606687518758) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606910172) (lf 801734199945347114) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10330573015638421454856) (lf 1116999921649516590) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 565315) (lf 109963645616186) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 945863679390810175) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 8707709980683172020280) (lf 3326221) (lf 3326221))) (node (node (lf 1826959) (lf 1135039060579942512) (lf 1826959) (lf 1826959)) (node (lf 12175328519692063694914) (lf 9297996781644673400884) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177957) (lf 8559919828922833928200) (lf 16175177957) (lf 16175177957)) (node (lf 3162439) (lf 1062957271447437380) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 1062970465587003480) (lf 1106053)) (node (lf 6778429485) (lf 117657408552976) (lf 6778429485) (lf 6778429485)) (node (lf 1613965) (lf 9298167918430513791028) (lf 1613965) (lf 1613965)) (node (lf 70926084186217) (lf 7231970428395444469768) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033517067) (lf 3473789) (lf 5033517067) (lf 5033517067)) (node (lf 11289920813158069854226) (lf 8264952076524132401176) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9076798001593970114710) (lf 122604674023432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943320) (lf 8707709956493916209164) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1269907) (lf 1008913529384468508) (lf 1269907) (lf 1269907)) (node (lf 138001394393267) (lf 8855419025868775440412) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695256) (lf 1004411580500721714) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105567) (lf 8560172049193664806954) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 981886984287633466) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 119861129461846) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487820872) (lf 1044957722384859206) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490079) (lf 8560280143281303289912) (lf 3490079) (lf 3490079)))) (node (node (node (lf 73733) (lf 3293533) (lf 73733) (lf 73733)) (node (lf 1035927981061849222) (lf 8264952072126085890064) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 9298122893429356281928) (lf 16040714439) (lf 16040714439)) (node (lf 2105585) (lf 8560181037701221892104) (lf 2105585) (lf 2105585))) (node (node (lf 9887652990688889487364) (lf 810737552788455440) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7852236853) (lf 9150548914451132366872) (lf 7852236853) (lf 7852236853)) (node (lf 51133398278219) (lf 1004411577950584844) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 8707854071681992327180) (lf 8389615675) (lf 8389615675))) (node (node (lf 12147957893) (lf 14362632278) (lf 12147957893) (lf 12147957893)) (node (lf 33539064438813) (lf 16107044908) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876163) (lf 909828286174543928) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 8707691962986127622194) (lf 17249050865) (lf 17249050865))) (node (node (lf 12684861595) (lf 963883583041880142) (lf 12684861595) (lf 12684861595)) (node (lf 8486466154191170060422) (lf 900815587817930796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 122609103437898) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 8707755018878469062716) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 3020251149) (lf 7895909108658213191704) (lf 3020251149) (lf 3020251149)) (node (lf 1728595) (lf 9150566962934502342742) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 8707610877302113878028) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956875) (lf 1116999919636250640) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669479) (lf 123155772080156) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 1004400584578973734) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558109) (lf 846767995316830246) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14429659287) (lf 117658683621420) (lf 14429659287) (lf 14429659287)) (node (lf 139100905971869) (lf 131953475846196) (lf 139100905971869) (lf 139100905971869)) (node (lf 860261) (lf 122608163684412) (lf 860261) (lf 860261)) (node (lf 3285391) (lf 909824989048946738) (lf 3285391) (lf 3285391))) (node (node (lf 188431) (lf 1080983768276009050) (lf 188431) (lf 188431)) (node (lf 128106595147973) (lf 1008923970718318636) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 1062972122370768988) (lf 1941613) (lf 1941613)) (node (lf 3473723) (lf 1062952873937961020) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205143286557491204) (lf 3195253) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040452267) (lf 136349643374616) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 14965997631) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 6936804511016068513804) (lf 16577781975) (lf 16577781975))) (node (node (lf 79724190736521) (lf 1008913529116033048) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639129) (lf 9297996768450533867548) (lf 12416639129) (lf 12416639129)) (node (lf 2072797) (lf 882798991828877354) (lf 2072797) (lf 2072797)) (node (lf 1139548160517701820) (lf 7453313361573549899818) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10268893321) (lf 927848737702264884) (lf 10268893321) (lf 10268893321)) (node (lf 1614019) (lf 123157785346106) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 122608700555332) (lf 7986798663) (lf 7986798663)) (node (lf 3490065) (lf 7748515317645549535288) (lf 3490065) (lf 3490065))) (node (node (lf 6509830173) (lf 684626311150501904) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 8265042163909842763828) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 7305676339897124077576) (lf 1957999) (lf 1957999)) (node (lf 3293511) (lf 990899677946413124) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 129750157590616) (lf 1597573)) (node (lf 1315106070263595012) (lf 136349106503696) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 15906611397) (lf 9150566945342316298294) (lf 15906611397) (lf 15906611397)) (node (lf 1657395039200723052) (lf 8117414143935113560072) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624254603) (lf 3408255) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273753084066) (lf 7896026202248525037592) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526426882121) (lf 1062924286098661384) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445145505848) (lf 882782498684698636) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161207443) (lf 1116999920441557020) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 9150666010240467468316) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450662432) (lf 990889780932476978) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023663) (lf 945849388021465130) (lf 2023663) (lf 2023663))) (node (node (lf 12550627467) (lf 1080971125435793466) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768226848834) (lf 138552827412566) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835915977) (lf 122608835002438) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227941) (lf 1062950674914705464) (lf 3227941) (lf 3227941)))) (node (node (node (lf 565253) (lf 3408225) (lf 565253) (lf 565253)) (node (lf 58827026571307) (lf 8265105194513416765456) (lf 58827026571307) (lf 58827026571307)) (node (lf 1843407) (lf 8855446071655795523656) (lf 1843407) (lf 1843407)) (node (lf 7986896979) (lf 1044909887320686600) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537246859) (lf 837759150552727568) (lf 10537246859) (lf 10537246859)) (node (lf 12685090997) (lf 9298140881439586730008) (lf 12685090997) (lf 12685090997)) (node (lf 104576584825608357357895706) (lf 1004418175020449804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 1062926485658894348) (lf 16980599003) (lf 16980599003))) (node (node (lf 1482909) (lf 15033983072) (lf 1482909) (lf 1482909)) (node (lf 68723570810925) (lf 100067235512366) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892547) (lf 122607895248952) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 8117414167024857743410) (lf 17249018081) (lf 17249018081))) (node (node (lf 12684894365) (lf 1080977171206242382) (lf 12684894365) (lf 12684894365)) (node (lf 57729259987013) (lf 927840484519739436) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255266859) (lf 1044957723190165586) (lf 8255266859) (lf 8255266859)) (node (lf 3522863) (lf 8117513251714218213436) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964941) (lf 9297861658262689251352) (lf 59926403964941) (lf 59926403964941)) (node (lf 12470512451469747699730) (lf 9298167937122211463254) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023543) (lf 7305676342096147333132) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 878287699444989976) (lf 13892706443) (lf 13892706443)) (node (lf 1107986675685277862) (lf 810733698323677212) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1810651) (lf 1004411579695415334) (lf 1810651) (lf 1810651)) (node (lf 68726792364093) (lf 891803991590617126) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 123158389325868) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 109963377180726) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 1062952873400983612) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 990889782341763122) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 1080987066810892384) (lf 1319063) (lf 1319063)) (node (lf 128106595147913) (lf 1135026961187029036) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 1062977070374420584) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 8117459212916736180292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384971407) (lf 927825091356885016) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254343) (lf 1004379691844468744) (lf 65426915254343) (lf 65426915254343)) (node (lf 2039929) (lf 7748461250260765179916) (lf 2039929) (lf 2039929))) (node (node (lf 88520417976457) (lf 1135014318682636312) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711622837) (lf 8855337961075482624028) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 1004418177033715754) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 8560118005998136262698) (lf 1056879) (lf 1056879))) (node (node (lf 12416458905) (lf 1008913530995081268) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 113263120072776) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1044957722250641476) (lf 15638257863) (lf 15638257863)) (node (lf 3408153) (lf 8707746009480191049784) (lf 3408153) (lf 3408153))) (node (node (lf 10805813401) (lf 6641530507245635469328) (lf 10805813401) (lf 10805813401)) (node (lf 14698504331) (lf 8043708256622689763380) (lf 14698504331) (lf 14698504331)) (node (lf 7449731119) (lf 6789203534629336137736) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 909835984165224518) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 1324114368627269638) (lf 1008885487811002384) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1695823) (lf 9298167921729048674362) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 7305793433487435923464) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624369291) (lf 3539327) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 8265042148516679974936) (lf 1482805) (lf 1482805)) (node (lf 53332287234073) (lf 765688908842614796) (lf 53332287234073) (lf 53332287234073)) (node (lf 140754200477928) (lf 891789697939456012) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10537345171) (lf 11678277678) (lf 10537345171) (lf 10537345171)) (node (lf 1126003273486450858) (lf 12080021548) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 876647) (lf 97864320016434) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 8707854088174666743850) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 927851487487967304) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 138553095848026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9150666052579048063176) (lf 122609103208522) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162407) (lf 8117450201319434911804) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 102816082649227) (lf 9298140877041540218896) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893181585) (lf 8265105228598277226574) (lf 13893181585) (lf 13893181585)) (node (lf 16577880243) (lf 8707854069482969071624) (lf 16577880243) (lf 16577880243))) (node (node (lf 702640716170477700) (lf 963859940119330832) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 65424633258023) (lf 10469343260) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 1004423672578670604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 6789203551122010554406) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677910035) (lf 16643981379) (lf 1677910035) (lf 1677910035)) (node (lf 12685107381) (lf 136351119769646) (lf 12685107381) (lf 12685107381)) (node (lf 1925283) (lf 1062972119954849848) (lf 1925283) (lf 1925283)) (node (lf 2105569) (lf 7748515314347014651954) (lf 2105569) (lf 2105569))) (node (node (lf 14832345229) (lf 981902379597906006) (lf 14832345229) (lf 14832345229)) (node (lf 57729259986953) (lf 1080962874132037676) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 122609640308818) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 1044938474623008828) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723149) (lf 100065759117336) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 9150593986731289870426) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 8560054939110678544396) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 878301993096364056) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 1134992876326191132) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 1004423674323501094) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792886373586534460) (lf 91267250454566) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31337759301641) (lf 900827139535339566) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515681) (lf 123157516910646) (lf 1515681) (lf 1515681)) (node (lf 15638241477) (lf 891820484734795844) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 7231970454783723536440) (lf 3326217) (lf 3326217))) (node (node (lf 1269903) (lf 1135030262339436640) (lf 1269903) (lf 1269903)) (node (lf 15638012041) (lf 1117024657037197356) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091627) (lf 6272523563778688778248) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227973) (lf 7748542345840383574084) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7379382255801213173892) (lf 3506553) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1974447) (lf 1116976278525018136) (lf 1974447) (lf 1974447)) (node (lf 103367511432038939215052822) (lf 1004406080123928584) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440295513) (lf 8707691942095406694412) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1187981) (lf 810737553593761820) (lf 1187981) (lf 1187981)) (node (lf 1531963) (lf 9150512887853136592924) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 1044957720505810986) (lf 778319) (lf 778319)) (node (lf 1007679) (lf 7305757423382114566186) (lf 1007679) (lf 1007679))) (node (node (lf 1269787) (lf 927841589735833654) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 131954818023496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 122608700784708) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 891813889074315320) (lf 3375389) (lf 3375389))) (node (node (lf 10805780625) (lf 9150287701274697891856) (lf 10805780625) (lf 10805780625)) (node (lf 1810635) (lf 9298086853637220974644) (lf 1810635) (lf 1810635)) (node (lf 16040943823) (lf 801715506368626696) (lf 16040943823) (lf 16040943823)) (node (lf 3293515) (lf 1062958370959065158) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p32890 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c3ee856b008e1d0c3a387e70eb6213c1ce838708221aa6227846c8d4b14bc294805d204919e62b68045043e01b484685908c971aa438586a487230e441fe8f708a4b423c3cb439186ee161c2008562870f164c036806f0cf207c40a1847d02d2205444a877486f31b442ee40ef9f1a14c4297852d0a5203bc00c80210112411429085230c6618d47c28f2d06f23dc42b08f8b20da0e1c7c180a1012e3bcc73c803320ee1e4c3a1879f0f4e08ec84282ff1d920a7415d822100963df41e883af0906120416d438781de0de47b8838720790de67c690450c6a3cb43198f850a4a148c0778089004200442a3852f0a5a34dc1bb839106f21f6c3f187430ea61fdc3cd864b1cf2025c0498091012a3e0c77983ed20de12b4841846521263d840de82b5021e053c84e506f8b0e158a325c3770b0e192c2b15045a0de3e2c2b08f7106ce420c0778089003200447c685470a5e14a469b839121361f6c3f187430ea61fdc421879b0c9639e404b8093012202547c18ef3212616e47b0852707d6107c2b58f7d076203e4822807c8c97151c7c680ef0ac23dc41c8909b0fc61d4c3cd9083004214c4296909f1de6084c10a8259053e0aa47b0864b1e59427e3f187530f3615848348f70a13b05d40f4509b86ce0de2837c5cf01de161c2b1906f07b640f284ac8551106210a837c0ef20da3e0c04b8e79006641bc76490850f4e1d0c3c99076a10b03bc7c180a11de616bc8368089003214c4294823904c608b2837c0ef012e39e401980a11de616bc2c385cf0ac641b400c85470a5e14a42b682130f261d0c421852706d23df41e8906e8e9f0dac2d68526837718cc31a8f85023a3cb2077cf8d03764254298852f210a3dc401e802b02223cb431a85470ac23e2c3a78d37213239e4108825b01de3d8284cc03304ba085a3a7c7990e9e21cc32986d108d63e1a84bc5ad0bb54256298852f05523cb401d81110055421601d803703763e342a385310a5e00ac15387e30ea61e6c10a82a92109424e157824d042d42160888f2c854f0d9c1c040ef81ee06f408680ef017d06ee84280331cf2420c7c582a703763d82841c561006e3dc2153d0831de642140298f7d0ad601447648043003609542d780031f1a151c298852d055e08443c987430f3e1e9c3dc822104760a9c15d82ff053a3cb2841d0851f1a151c01b82af1ee215847c5908304b60842844c0bf035a06d40f45085a10a421c8448f70a1231f7c847c87710ad423613180e12117182c14141bb809e01340078d37211503de0dd80f7017d422e07c80bf037606cc0f45089809e013400d800f1f1a151c298852d1a6e085414f82af05523d84796829b06160c3477981e920d205d40db810f1cf1421e7c685470a6214ac2b08f8b04260854128908184b60aa48408ef2a10b006c02180531efa42147b885611f161e4c3a188430f4e1e7c0288ec90ad60da47c685470a6214b411082bb21063bcc2d782510a4e18d4796829d05fe08ec045808f1cf210147c150858f361d4c3f183690a8e0edc1bf50838a5614c40298f7d0ad6014476487930e861e7c021821f04c6091a839d0730f4d42061248f6106163cb21c8c3b3072141fe3f187530f36084a83ccf71006e41e283ec74f10e6194a83bc547042541c611d87a70e861f6c1c050658ce6056416c464b86160a6a1c8c3911f06028404b8ef31cf2093c1c88f8320ee1f8c3a9879b0a8e41c21c8d06506ce151c2948089004a006483c87db0fbe1f8c3a1874b0ea61fdc42188570f3641f47c4855d1f163e3483685ad0bba085c1f5864b083e149c1d683911ef941f600c8011078a381c83dc1010101419669b8035006239e4703809320c941e61b38547070141de1b38547012e39e401a8380a0eb1fdc839c8830fb541c604b8e79006a084a837c42b075941b6128825d1de6025473c503d8ac23e2c044906d1cf209742b08f8b0b5a0dac7c6854708d611a47c38f850da212bc82b903d07d941b62b08f8b0b5a0dac2a380891a6e024c04a90651de6381c128802f08d611a41098f871f0a1e4c25787430fee0fb2835c7f711061e4a834c035049e419e2ad8212a0cb0064008809101f601fc831c17502de07a2830c6430d860a6a82fc67302b2122a43fc77b107e21fa043c095017d0216043800f010941762bc82cd00b208ba82dd05902ee04ea82cc10d03d205c409d50578b5a177282ac6c1063d414e04a826b048d043e09d8021021a03f405f410d821e04340f45049a0921e7a378c5070c0e10ca377c6ef0e121bc23d2c05b00551d5e3ab87a4a0a31e8c3f7c8330fdd413e38386191126413644a885ea097220c3fb43018e861f9a153c005054e0c02824c8831099411e44187a6a08b053c1ad81e8a087053c0f448118e9e2042820c747109d40fe2c985210c9d0c06180863505211fa63a387e8a07b1fdc44188548f4322143d0503b8c5a168a3ffc7530ffd40e6441879ea06f15b42c9503581da40ce41d876d90ce1db2818c15302ae00aa0a8c15502a200aa817c14b029200aa816c0c501d540ae02e822ea0530acc813c111053140961d784350761408e0eb81dd038940860ec81df03893e4e1578f929c570edc1e283c11c553c9680f90211e49399e73382a91d21408615682a11e75407e155901e9e4b3c9480fc2af054a3cc2792cf2505523da21bdc36706f5) (ReplayFast.packedGroup 6 0x1982439c85d10e520b642e882c9043217441047d590ba1f52415c87710551fee43b87fa8ec721dc3b1481f910a207a3e3c8850f8d1e4644187908e83220c3a0480d91062032383c89b0e0d21e644f87069097225c3834849913a1c1a423c8990e0d211644987068cc321e43304527908e149a421c8450a4d1e4642185268f1f212c293478d9092149a0e9c78f03a51e263c681d28ee71e440e947558f12074a085c773021500363aa800c8ea31d44006474d8e9a00323a4c74900191d163a2800c8e831d04006513188560fea1c3c551070d0c0e1a98302860f0d4c183430986a60c2225ac4fb096911f627e847c88f713f423d447f89fa11fa214c4ff08510fa61b583e887db0dac1f643e786d60f9a22cc36d08b1144e27c85128a1f13e4287451189f214422f2c20b0bc943be10490eea183141486050f9841643e2826c2f5209942f60fa90a8844f16e485e40d981b2089a846c645211942662aa90988f4f07f43d35061841a41823fbc3530fed1d1e1b487468867141c21942438416090a123c20b048d09161058244897f140c25f43fb86e60fea814c20d205108be104822e845708241154231841208c2124c20b04910a5610682948533083414c446586ea1192114c20904510ebe1b883ae891f1414247448d8a0a1232245c50509150a76106829c852f083414b429b841a0a6a125c20b04950ec61b883b0875b0dc41d643a986e20ea21d5c3710755121e28284868913141424445198a021462263c503098d130e28184c28983140c26044c58a061312890c371224144661799118a1b7082c86d505f8a0a417a3a9c20d0ea54176104905ca25f00ec878813aa25b05a4895c8390ef321f43bc5129a04e08bc2bc83e08f171e2c0e947c390fa1f0a892d1250ca1449e328837f224b1f8c43a45e584da026412345df8bbe17942a2512380a201741f042798e3a09e40f4512180ba160c1d8511f841a1ae4359829ca23b036406a802a86ff0d9c1bf511b8a6e007c11651198cd2445e0a682d8a22b053c87d5113830206a2888c199019e07a2887c1ef221b21040d487878fb21e1a885c1a904be069a884c6b9063d145e27c85168bf715e42d245f98bf617e42a25107829a0b52882c83910f721f443d51038af21682880c051007601f287fc26b048943f638587110dcd43ee282866f0746123287cc3730b96151287bc03f010d43d62bc827f0b411eae3eb87aaa1e7005c00f807ca1e3006c03e50ef80a208ba876c5810afa1c72875c6b9064143a63998362a1cf15ac02390e58b2601bc429875d90661d72871c1ff02f94386104857904554136100834b06c51ebe82687aea1bf1ae419150dd831e071286dc5cb0142092286cc7210c9a1b6a86bc54d0b25435630286010a8912a623884a8a1a7022c11d50cf87c210bc1d84fd5a19e3f941df8fd4a0e3095c83850d1a04a0f82867c3c507723ff2866cbd5162202ac51e50cb894630aa864c49b092a126461c50c7878a15341bf50c5885a0fea861c7110e121a9a860c14f091542fe01a8380a17b023c11d43818aa60e02838c5530b5e0d9c045803520e11f8e41987e2a17707540ee817ca17314cc29a86c4a16f14ac29686c4a04f160c81350b58aba15e481542258e261c4411282dd03c609ea113c713044e09ea859c73f040e0d8a858c7330dd942be2fa8357018a099a856c88911162182855c5f50bae185a854c4f90e561452853c5510da61772852c5550b5e022c84c82392147411c3c950a1a0561cb438e509f86e2141c28283b0a13b1a6c34e871ca12b023c11c47b991061ee2849c5590aaa3fd2846c11d08c90b161aa82c4837706ec3ee437d80620df2843c37100ae03741d850858a0a40c4015818b03d1420e44a87aea10313e428a81a720f320dc3c0c88b0f0141de100906f829e05f2836c72b09f217cc21490458c3240f68268802a0571ad43598544845b08241165027841240aa7c2c1cd01d134d635b84e10dd920f641f883c90af00fc086802a909f053410082ef02f91fde3588189060d1f9e36085f90e391e9e28084e70a311e7e28186c30e391d6e2cb869e8ea7191408e82988e9f149c84a85dc8e97153c10a47478ae2012c1ce4743842619e603683918f2a06ee442875a81df03bc0dd4387855e096c10b40ef8f361d4c3f180ef1f12157c83c41bb81de3e242af8f71006e3e342ae8f8b0a8e14c42958213042a0944836908081df151c298852d1f1a03bc703802f07223e0c1b583871d9215b402281bb1ee20f1435287430f3e088415d8679042a0a7c15490271e5919e61e287950e8e1d6c4278678837703bc703802f07223e0c7c685470ac23e2c2d6874f042606ec3cb8f610e961b4c42b85dc8e9f15847c580ef1c0e0e1c76480450ada00bc298852b04a241b47799087048e1e4c13186498e861e7c10f41bb81de381c1c38ec9008a15b42c3864b005e0e447c18f8d0a8e14c429682130f261d0c3cf884304421d3c15d863503763cb414c829d068a2cc43248b32870f0e2c0778e07005e3e342a385310a5a3dc41c387a7042a0a7c15782a91ec23cb4088829b05320c2c0ac8ef320d239e401f81bd027608040be47a781de381c7b883c5005e0e447c1836b0a8e1e6c3a987e306fd1a963ed837e870f03bc7038f71078a161c2b1802f07223e0c1b58f8d0a8e34d4352837d1efa)) (q (ReplayFast.packedGroup 6 0x196434941178236045c0f44abd957a124c558526d88b6121a935c1c521ba0634124526987be169a933c72903e612848d95265831e07a2931c18f064549860c883f5098947be03491eea4bf2af42658ab4a4bb1cac2eb86ad09961b72915c1472455496e14f92351e49496604a92578b82091a92ac7c90611479e0ef85e5064516a642291e68b4f169c29485a89f0b07b43b787851f09494e06381ed24a3471c8f9d03301d11d3639581f523e50a36091813100550a2e146828b0e9a204422c51e9a3d203a2927c039017d45268a481a4a25313e424a81432252145a91ed23d032a0a52926c0450441492e034816aa47b1d4c91e8296a4931724124524783d606a2922c1ef238d490e35686dca4831dec3e2523fa42e06a291ec6430985455e06291571111109e213923b900e20ea91cc2870fed48de1438306a46b044414a523382b21232918c14f091948be89b86daa3171c948c55229a452116c38884c2a45b0dd41b984c0a457197c162522988b6130424583f72061489e41a8514a44b0fdc911c1990989488600d813a8eef1ddc0d2521f8e4607b42eb90c78156431a8ddd1bb100948768aa80eaa4371e1c0d5521989ae45da90bc7850fa148563e587b09123060435788910355465e8cb81a8a2eb175c8ba5213807e02fa421d0411085484622d905ea41f0b848da520da0821f72905c03b222200aa904c1790076481e888807ca40b44dc28952038afe0eba900c6b722f9466612382430b9646628ffc817107147f62f980c7239e109a8fdc6b5049147e64138836a3ef031c07451f5a3620dfa8f9c5f3018e431a8f8c8350a2d02e605c9084a38b06048e247af8f5e185a0c5c18b031a00aa8e2c333238947be0a0816aa3db06440e251eb83d20b4413d51e98eda1e228f3c85f0c2d479684191da82db145c895816ca3af17d406288351076420c3b68865215e475c07451e38ece216a8f0c66b0e39477e2fb8426a3bb18fc38e51db8bee099a8ecc1fb21b9475e12b8616a3ab41043ca5131a26210728e9c45b09861c4424551d1818a17d486351cfa2aa03a28e6c0c501d1472e38890b0a3931c5c13d51c789a21c9428a51c58d5e0c228e1c5c10489410e2829042a383198429347f58fea20ea8dfc129023e00aa8dec2350611211e42391bb902e11fa8dcc06901d546de0c8917ca2c3458430b51b583ea01a424f91b38a2e44ac0b551398e5644e485e51ab815646aa8c2c6b7230946c63ce87e4a35f01a424f80ed235b40cc28b51ab818a08d407490af2353420c3b451a7819a10a28d2c5d7218d468e268916ea3431b0c263516f83de02ac85e916f107607343b680e8a33f12441c7919d8cbe051c23f516b8be645aa8cdc013053146660cd84c4a32f1e043c548918dba1e1e3c38890a32b06243588308a327396c12e8f1aa323053416d518f80a208b28c6c3f10981462e89c8514a31315e41165187832213128c2c45b097d460e2f98426a303160c1d7517f8d5a12da8bec3f1098945ee29285dca2df07bc8b751798be645ce8b98426a2eb1c8c8ba90bca2bf1abc44485f5046a217c84187c922be099a8bbc3f10c37066c36184c48c2b186c37b8614a2eb20dc41d885d10ca1b7437e8616a2e70f8c20e51718bd61b9a8b7d0bd22db41e40d5516b818e109a8b4c76d01d5459e39585f322c218628b2c1810355458e2f9838f08511dde3c08776a2c3456428b515f839a0c228aed1110101456e28a9159907a21a28abd0c501d545564018768a2a7138c28c5151820202128a7c5f704d145362bc90eea297431430c514981da1e0e3b68782a28f20443f051458d5a12d28a1c0c70ea9450685686dca27f205c23e513d83c605f289dc51322731b7489bc85d106d44d685e9133a06603aa3d5c7ab0f1d44a63aa8834a223013402781e88ea31d443c650ff8aba16827c2cf85035540d681a90bca1cf074c42450c781d2185c862c77110d542d601c80bf2157006403e50a58aae449a84ac55d220542261d0848ca103031c075505382b219cc82f845d05ba047414d503f89a2144a812c7d31081227e1198308913b0474322829a8d4b155c352410f807e043a44dc03f211122661b990c4912f152c81f4895841244a2449c3bf21cd222e0f7908091131c8c85543798aa20de2442c5032221220e01890c690fb082487f4877841242d21c0c3670701219e12e90a486fb0d9c1be483f8b72425207bc03901ed1d6e332875a90671cb437548098416414a133c35704cd0fbe1b583ee8a2b13e428a439786d20e5a1cec369073909a61ab826884cb0d5c13243eb86d60faa161c35505850c161a983048fb30dc4812445786da115a1ccc36907310e6e1b4839a873f0da41cf445586da115225bc4fb096d109e27f84268ee71f643b947d38fb21f4a3dbc7d90f6d1df63ec877c8ee31f643b841d3907e074a3c2c83f0f091f5e41f88088edf20fc3b7477b907e1dea006c7d700191e763eb879c8ecf1f5c3b3475f8fae1d7a3a8c8330ea120be419882e904720cc411476590661d92409c833102521964338864900f219c40347f590ce1fd23d9c8670f651ef643e87bc902f21f440b47f390fa1fca085c88b021521764458888904f222c41347cb91161f2a422c89510891d5644a8754904b22544124815912a2052401c89510051f2644a87c88f7f22543df466190ba) (ReplayFast.packedGroup 6 0x124c5544a518a02140c55980ad0e1e1c646e1869f14a12a4620a8dd6946f217436c467d8cfa0d646e58a91146e314c6ec82af1aa928de6e585010a062a4451b4c538a02140c95a4b078a0a140c9a94a938a0a140c28383a9075614cc00c83fa952319f41ac8a84951b00dc544d07f054d2a1638a870f0dd529462498ab48cfb1c543878a510dd60d2c38a870f14a21bac37387190d42376469d8dcb18e214041568a930cfa2a3c39485cf09ee140c2838a8d1512133452683470bd22a1454886b10be64a12528c70f0e321a846ec8dcb0a02140c5288ae124be29c4265864d15192b8655d8a8f0c9a2ae2528cdcb0a02140c51bc137144729445118ab309a22ada511c4cd099e2aea056c505015a4d8469d870f0e32370c3538aaf0d123762056c12d26da10449b6840b1aee4dc4661803506ce13bc26485010a0a141c6eb90bf0fca1f843b3882107fe369c04680ad144628dc62b8c530bae02bc070844d0766129c6e14a378b5a0d9c85f87db209602341f68183264e1f943b380350a0a07bc51b8c5926264a2c41b8781221528de04685f326d5288e58580b10bae2c1a056c5ad06ce42fc3ed904b011a0fb499387df211e1f943b38553006a1414305844b2626176412b8a37144602b40fa80c704fe4a2c57091e51069288e0f780ab251620d413f90831446476e06691da946f14042828b05015628da9b8c41326d94dbe2f4844ca6db372c2828503025a4db456584cd171d4db6280850517214dae9b2872b015a4da60f793630a292c0e2828503099613445815367903e1f729b2c72b217a4d8e8ac861890971ac44259238a6c3141459493611bae0d6412d8d54a6c31054661835904b235529afc3b301c211329aec497093a2e42864c6770a02141425090c8a6b7014401d817926b3040403e52b99976330c665868525714d360898464a5734d342a692b926af214c3f1909a8b1f163c30585eca6ab126c601535386ea42329a8c10122014d3e657912119394d36282850707660f141db8c77195e4d2e02983aaa57315342828507257232bc8908c9d0ada164c1d983c50756014c63b46df8e4a1b7a276c73109da07f29a4c6c303360c8a989c5ad0aa64c4a8c0c05d2301295e8828692868b0d148754a5194a2295c52953478e6a1a9a9a2d20d0b214d0e1e0854d26054d06025821ea67f15e4991533d84d608b2982c08d26094cee2bb83aca67314ec12453378616436a99ac2af04b2085a999c6b7097d4cc61359256a65f1a142c7532d848e14cc116532b811a02ba993c08d264d4ca62b583bf008e0e6a993c5ad07d5434e2d7825721a54c961df8ffea6470b1c11753218d721ba298fc56d24994c762b583bf0b25123e339848ea63700dc10b5319806600bc6f15317a28e0a9a3d0c7a10f294c569858216983b042431d845895df307460f84cd15dd1d5e3ab87e4a6270a9c84885daa62316bc2ee8333044d4c3e9858214a61b1a1c328530ba59a1e6a984c25d04254c1e2d78378a60b12bc1f645258a4a176a981c68d0b254c062b58590a5e316b497852ff8a76092a97ec2ad04294bee018837f037601b23d5c5b90f56089a97cc0310fca1f743af904100de0b9486b52f78ebe01ba97ad07306fd4bce823823aa5e3182c2ed52ef8286046c43fc87f02d14bb6023806ea5d700dc8fad1f504294ba604580aea5cf1f8c1be52e5805e0aa43a548439086164a971d1d50b214b862dc83eaa5bf128462652dd873a115c40887eca5b7125462f4a398ab20aa410a49f3947227cc24a8a4287230e4410948938a961a1444952d989fe03340e947458fd21d1296bc59d0d3d4b56046879b0eca02c2969d1f5042d0e5e2b58396a5a3014c1d752cf811e16e41f652cd8fc60a9a965c7c50ef605a2964c10100fd4b1e83e8798a58b1edc43c52c3811602c23b1c7630f2d4b061e1837ea57f1a145a852bd812a090a95dc3bf0ad6011c1ce52b9876e15ac86b52b7806e0dea95aca8f25672a342658a94a5634ab410a52af842e4ab632892ab90e61e62954c6350ca14a9e8199286a54b0144114522f86a61abc42251df806e41fc84d51dd8c86477236ec6af0db9471e06691de9033132c356872503de471c19c922e884f07d406384270a2d205605d81f903891bde0638819102a201c41a84290dee4a1a951c02f0ab20ab4950c06f0722085294fc045006201bc0dd837a8f4b07a408b87a4a53b050c394929b83e64a660b487791072145a94bc19b0d86130a94ac72d0d454a4e39b86a281a307cc034816c819f033c068802a89cf139c948c73703f94a3e0c0928d8d5e0c1a945c725099614520fec1fd0a314a2639b9152a3ef07d48fb528783ea145a352c7910d49212e3e5884aa50b18444328706a50729c42eb8a6ca50344dc36f48918666224293fc5f30c2d215e04a820b10ad45b60f78183099a45b428950cba1963e54344901ca1971a143468f96953f432455c8a9f092e2ab2864d0c921963152937cbdb178e128c53d4a9da4de2a7256fcadb17ae133456f4adb8996134456d527d8b1a2eaa93dd27b24fa124c61984cb187949f657884d1185d49ee24e8491189e132c62d526f893e49ba93cc49114cd49de2f98844a4eb175c36f448f82b2123a8d9c1f32365295e2658a56a4e71ab48c54a9da4e230b42508a9ca4e3124c24a8aa0a4df12742488aae8237))) (q (q (ReplayFast.packedGroup 6 0x1414281856d008a164c426885120721d04439931f08da0dd48468cff1a1a18c414486508b1f1c64387869f0002000c2a68035054e1f943ce868b0b1e1a143a582a9260e3452620c0e125f5163e01a854d054e1f748208c410b1d2ace282850719ba44846c4468b80061a2c2b6856b15fd1a2e0018dc9078200d42a682a70fb6412c6d78c710fba41043f2875f06020d9c38c870f0d3e163c345867f0d1a35042368cff0a6a31cc1c687911566339c68d90c91a764bb464d4d3b807605e402880829a374d6c1f04ab3871a140428187470736124c24d83e5156630c40bc83e098e731cc81c80030a0a13dc2838aff1b2e1e442dc85b10b6a21e43db83a9213e0f540218c9b0b2201b4857821e98831534290856d0ad62bfc23680350a0a140c2838375211a0a9c3f088730ca2310489082a91a1d31061548cce95ff14142838ce72242365a2c7c0350a9a0d9c28085050a06163c6d78dc907820a9c3ed904b18e21e440658c4f18be30cc24a8ab5088a04b486640cb8a02141428383e518923104266849515fe04b40654cff8a0a140c9a64c718a0a140c2918631260a4d346df458f806a153415387e110e6163c23646a982220a6a2c7c54d0a0a140c1ba908d02261194318853b0a5a193c32886c70da20aa468e8d150782163a000c0030a0a140c6d18dd3011a152c0008c711ae61aa46da8375211a34646e0863507821a14670c2a9224d1aa66d1808d0006374c0008c710d51330e1e28592992b04042264c718006374c2a5870f0e3211a46da869f1b821a1463883c7077632445708d8a98e331641b585010a0a140c2838c7108e2362c8908ae119be32440228593109a214c3a0875d08a64b6c0374c718a0a0e0c616400198b200040028035005a35cc648846915c236d46e08d8b0c6611c41dd92dc98b31414283856d0ad6337c8908d8a983b17042f64abd895e3072548c54f20fd294e2ad931a8e93004c878445788a21e421cdc04b0ae20e6a212c4a11881000e2128da70006294a212c0031aee115c6e58425095e11a46db4457800611ac6bb41058e921fec9934003806e000a064d1050d2d000e6ec8a910c6610942ab82a70fc221cc3f2879d0ece000c2808505019204143298c951b96370c344849b094234ec60184f118b22c12082c0c91522113c1bb846d1bb2193400185010a0a370c24d84a109de315a064cdd9152218cc2128557054e1f8443987e50ece1f6c4068367000631c4387850109ee1c64283864f0ca232546e58ce11bae1b4c6aa81c11b861a7c55e8cc3020a115c0a1849518922c5406481eb0306465a661c29f0aae000c0ae813b007e330c12e91de992b140c28384af099e1b446d38dd7221610242df83fb19fe330c044824f01612a462128dd90aae0a9c3f088730a0a140c6db8375211a346c31a84671b862a4455dc2a90ca12a466e58dd90c6a000c24d84a10552140428286531806133c09b8b04884b000c38785010a0a1c642818dc30d3e109496d8c4e884b1404282850309364b7a056c14303e61254392912d0a25000e55d8da7152216b49428d77015a372c2128db7095e000c6ec863308b2002c00283ed17fb41d41c040038b5a203c40887fb0fc20fb40018380884b14142818375211a346c0568dcb15224a146bb8553084a048c2328dd91b8618c43688abd21361f8443982a90ca502b655d8da7015a02342098cc2815b2aec6d38a910b5a4a146bb92f70fb6412c1f6855306d61094056870f0e3204cc2338db71b861a7c6ec845308a211c45fe8d8f00621e4464a85652627014c84f52f795224a146bb855321362af46e1528588d236dc6ec8a910b9e2aec6d380ad0e2a1c3c28087190a06370c34f846b1b961b9c25786d118ca124c630478fa5ee1e3a570c5050a0e4a12548cae11522330a83ed07d0fc12af655e83b51b1d4c1e583846ca50b014c1e883aa95c3375c5708ce18822372a5fec5070a0a02b42388d8f2242338440686331576369c1b5842508b21d040218045213e32542b281790f2234ec1f28689055a2ff2570cdd7250a13246ec840d15c211b2942cdd9084a1c3c28287190a0610349838db706ea423468d81331b861a7c12c82a91aaa2d443449284a60f132435452b58706125c618528586b234ea570c5050a060dd48468d1b08d235dc01a855705524c5255dc5050a06141c8858cff15c236dc234811308ce35dc2328dcb1bb214ec2ab83fb012e330c01a82a70fbe423c55d925f84ae4c1a8f2c53b08c92b86570840319852b86212840115c2375c12e81331aaa375c38a870f1bb21ba415786d31781442e28185070142172c1fd4ae18802375c529836d217e1f943ce909906b234ec1568dd8957710046eb4a5387fa35da212c4251b852946211842121cd19f600c80be884b19f4235867d09e22aec26480ad18e21c3c27b87191aee3764528869f0aae1ab40658a530e4a124c2488a5511e6426c0c181ef0fc221cc57086510672119c6db847508e606a43bf88250eaa211421284b695c3141428184510c6a36dc8468d1a94a735dc6ec85570e321c3c34f867d09e22aec36380ad0a022b845298ab9092e1a2484d8d3b0fca1e7462cc29f056e355419d931a957b141428383b307860eac0298c94819714042838c58819303240658740957719f438785010a0a1c642778abb1b861a7c55e4c59954e) (ReplayFast.packedGroup 6 0x1c6405682c7205214d4877869f058e0acc91a871503c21dec15982c7246a141c28291210222000400181db03c20c2c11b8d01257232ac65781c5008204ec0ae8261005e224c65d4237858e40a429d8808815b0acc00080030e1e1c64056815d02f21a7c35282370b82496404a826304920c2c2c78261005e0114037821f20721d62130cc8f04c231fa11bc4090006153c583823719b633646668cdd06da18cc2dc84b2846f10240bc815d0006153c58382370d0a33e46cf8db1191e0dac2dc8633005e01143c7423782f22c1c00185050a06164c42690390f5a0aec98f821d16622e545ce893f18f6322c11b84568f5b0acc38a81e1246a1dee1ac83228d4b153c64e8cbb18ee1a1483f458f99a63374130c2af257d02b615982df04c22c1c088858f0006153c000877b015a1eb22c7c00100061c3c38c92b91956432434f8cbb0d0a163a056c111160e1c5438781e1007e102409d81bf037a0c8c375829b0c6210640568d4d06da1a92056c5010a0a0abc1268ab714e62ee45de86d501591a962a78d4b1a8a16e401b86a4956f0abc1268bc08f5b1c543878ca119ee00fc319813b037e06f467e86eb19da0abc36a84090f5a33d23bdc1110002076c0f085c124b209141238d010616004456d42618566044458380010e361c540f3870f0a0609ec119910b04c2327466d8cd9007e04ec0df81bd19be1bac66984af055e1b54606426184c6000c2a782b30e1e1c6413086850d3e164c4269039043a0aec17e42618b9e00040018cbb0566044458382df0e2a1c3c01f813b037e06f437582610c6636c2130c54f04c2353c36a8dc084c3367c28085050a061eb41578d531a9a12bc5eb8c5118c22adc13081430ef51eb61b585030a0e194c6068bff10da0f943c8477b83e605a43bd87aca1cb18a414150cd812a091a864c0011a0232fa83fc02f008a439281ac5050a0e4d2a6ecc0452541375e6eb9355151d375e24984a11515372e2388c4e9b874ae46554db782f236ae07c91009b4f140c283809707f5363e1dd83b71add32ce650910b196535de2d687909aab07d481a4d01a57211ac6554c899bba374c36b8d5c984f0a641924b199b5612bc6dd4a9381fe021a42dc85b1631176e90690d6800300040018c270bb6153c8858c33152600cc109879b0fc60dfc1fe8d7a98c7008409d4a9387662a4c6c983bb1b8d2b6e0e2813a8bb73224000910b184e30cc01980030a9e176c0cf8ada8bb73224000910b184e30cc01980030a9e176c56dd2c30eca1e6c98445db8002309c2ed8c8890b7318c2668c668bb7000c1ff85af221630cc019854f0a02141c42d85db0bba182c56d83fd1ae6084c3cd87650fc64ba49af837e90b700cc2a7885b0f3a4c2256dc5010a06133c56d8bd299130004613910b00060ff468080330a9e33c498580330a9e4c22619c25d049e3402613c40100012a46088813a800300046138c33191211ac54885ad0066000c2a484671aaa4c22616c471185935561b587930f361f8c1538d6b1afe12c43198790991300cc6448a9099870f141be4c89800636bc6618c891a95330e2338d9b0c6615243698387055e4b1a644c4671b36000c2a483591b5e18cc0018d310d0e0ab49574c718ada011410f4a918066000c5488c7098e7153c1094c71800611ac6bd854d054d31be01d93589867309c000825d186609646ac4c33806611ac0018d7b0a9e0a9c3f2879d18660d6469f80030e1e1c646ee86a10d0e0ab45a84c6d878a4be261cc3550cb62112619c29f0e95309e2088000982f17041244abb8b721e42423c3c1224d1a2e1e0837e89671a14421414595f2133461c40cb8a0214142818c5f189e12441c18c3280030004065868b096611a4001870f0e321a7c0a287ff88d21ffc25788470b1f0e0c2c74847878e0eec6458ae11b091ffe28085050a06317c62783830922163a0a2c4f718de37246d88847028912ce00080cb0d1611a400187ff0a961a146d8863300062aec559856d09652aee2b584b38966211e2d6840d1b8d1ffe28085050a0637246df84af0ffe4ad462647ff8a0a140c249849d070630a2367c6cf0d0e1a1469b46cf9b921a346a0468b800636bc364868b0d0a367a364c70f0e321a7a345c0031b3e0e0c2c783c7077632245708d828b1f14042828503186630e46169271099a04b457c45678a0a141c2b6856b19b244846c1450d8a9a330a285c0c703ea46b407544b386d64c143ff878c89631414283856d0ad60a2666a91211ac1051625786330a960dac98287fd0ffe21cc408878d0c9e115422c85670ad215ac36486cf028a211a065c00100061c3c28287190a0e1a7c2c78d651afe35bc34282890962335425984af019635ac1d983bb19fe358429a83a8896733546b781e50a02141438c8503189e317c4e9846d092a423455a8d0d05ba05e460b82bd1a55032e2b686850a960dac2578d6b19fe032c3188842896335fc6b786850a960dac28285030a0e44846b0856b096212bc6b58375211a33fc68680cb0c621e444368aba8963079428085050e32140c6278c5f13a611b424a908d19fe2ad429a817905b243ba144c0031afe35bc342808d06d631b438c870f0d3e140428284f70a06141c641802d078e0a2466a91211ac20f846138c39186630b421184210a1a142c25984b108f211dc87342899ade0f1c6bf86850a96)) (q (ReplayFast.packedGroup 6 0x4db60cd819106a14dae186829aa53307cc94c520f8282483a94cc4a102821ca494c536189ae116c236535f8ef205a25ecc4a117b1439e32d814121cd4d6e39481f30942145a33ec00f0cf94d5653d849314f14d3e1738b1ea68b128424d8bcea68729fc5ed849517a106ce0d980bea5cb00fc972533d8f461fbc3a35323859a08ba98acb27262a2c923fac7f50a2d4c6e3ed830107394c661888248a62b0e3c594530f85ca2c82986c49d14e94c2e0888298a6132c8459882e514b14be6086813aa5ef0efc1e28fdaa5df1a1c80b52e5837a04ec01080be822f045c23252df893a03260648516a5bb2cb452c849516514b6e1eb805326754b661ef8084a58f127c52c52c183760df295fd1050a2d466e8cd83208c23184434b92b990f6218a95ac83b25432194308528fa68a0dfa3abccc30eae31c2942c1ef24b149d600c8246a4e70274123406b805e01aa3d5c36b0f5549c624d92ee82db07cc0b6512983e644a28d7c1f1235d22662e18898a4c3152c986468b806a1a2a92cc4cb24e5034624f80d0a4671c8c93a51ef83e247ba8afc33122bd337e2b98cde91d307bc47447ad899a1eb2900c0f9249d47d60199308a36f15b49a151ad806a0a9a8d1c35725b145c62779170a32f0cec8d1507f84ae41fa639c02f18e5449e01b9318a1e30ccc94750c989be498285fc4dd2401427e26f91b6a11b0d9c85f504d8e664132661c54d19852ade2ad8ab6a0ff022c2d782389b83155c9604da7806e08526a5c673246534062b985750e3933de2bc933c8987136c2614cf58cb60b12676c515247610a2261c45b0322130a670c05b0755337e2dd855d0a89336e2bd83ac99b3015c0f44cd78ada087a666cfdd05523cf2035c39100d532868ee829a993b08241b88583205523a6266851291cf239c47485448237124c08d4c7b9056203a63cc4f909fa315262cc28705612f5e2ff854495b7175c39186169577031c2f984288e7f081c39f8518956f00dc98a4ab3812a092249fc70d0e261b9a449c72d0d3d220e0fd8362908f17cc9b247ad83061eb2409c1ef035120260fa928a8f5b07bc0d5411b8e52046a3c7cdaf221634123acc5010a0630c457984d118691bfe2068dce8d4b12d437f87548acf06f487b451b84d60c2c8c785330489115e0108013017d09862678b04846f09ac19140ad8a9e141428180ad08ae0dd4846846909662bfc559828905521a92056c587000202b428d8261005e153c258836d15fe18cc3ac8cd70f1e1e443c98215055e159c29a82368f1f16ac6d3878f1b051d6657f863306da161c00080ad0a9e146c13084b10a0a141c89087ad0812336440987910b5616e4666809504921d643cd87e310111d6628d8261005e153c10a92e5055e12cc18587589027161c00080ad0a3609843ed88099106106414447ad95fe18cc1b68587000202b428d8261005e153c2588ce310121e443c987ad18e520262d585ad1b4e33623ffc0ff21ed1eb62c38001015a00fc671825104b633343ac80ff037a021a144c5050a0e0a223acc5050a0e1d623c6c1bd2425146e28d85390a6e14cc25885050a0e161c57f854b0f5a1e348908ae100a640d45598cd507661a143ff84b3006e33823ffc367000202b401d81111b4e00dc0158cd906fe02543ed8abb19991eb628285030c6618d422b908d09651e3666b8aff0a96146c29a85330962161c3c68001015a33fc6d384571b060db43c8878f8b722024679478d90da213466b854b0a3614d42b3878d261a08723c6c54b096234ec55983b30d0a164a2b3c2a9055a12cc10e82c72051146e2b384b30a3608743c682ad15fd1e362b384b30a3608742a78b0708ae0db498984b10e1e1c642c3878d19e61e3c6b087ad015a10146c185b915fe1a84343863316a21e4415a87931a92093410847ad8b0e00023c7c54f0ef51e362b384b30a9e4c4c66b80510412161c00080ad0076044404a802b06de35843bdc037261d159e9898cd700a2079438c82850ace0b641174567a626159a2c7c03901f202022b3ccd70b0e00046db80ac8a374c4c28d452187060f82258c56b0ada2bfc2c3856d0ad612c42b282af046d12ce2828507096512c62b5856d09622aca28dccd700a24c8a258c56d0ad61c642c3870f0d3e2bfc3428001015a146c258846b080a31643ff85668a371a1428d85210b1d1d666a4912119a51a9601b83c123e9163e01b88468967343c8908cce88af14142838cdb22423612130c5050a0e32148908c78846f000405682ad043a08dc1ac8d48846f00fc282850722420ea484f8cd3003206f422280be843b14142838d2d22423342056c5050a0e4d3a002c0010006141428380050ada15ac20a934e800b000c2a782b302222c1c00087150e1e02b46658dbf007e10246d7823719ce098409d81bd037e374c37584af000a170492c826308ae40a415d821d0f4640e43f1884d0b22182c2f68561213635fa22bc52d04fe17b2002cd5d160e36fc1b6871503c2341419185b9049a0a6c31887910f1a1e4c4098213000a1162130c4091b5e2c1c6df836d0a9e05740bc8c9b005e011403787592072087c98f8263057640a492c86311576341211bc4091b5e2c1c6df836d007e000c2a782b302221c540f08219058e08dc57f9029246a341419185350c6216e40de90ef0f2204ec64d875902ba00bc97640ad8e1e) (q (ReplayFast.packedGroup 6 0x144a2847df90561f7a975c55b25d5395612682591ca94b4e01b92d2a8075114a235193a326500aa32cb2d14b21284598457d8afa08aa920c14102d24904915515b8e56456c30b53a3a74629bc2498a66a74712849d1546394da12545c9546184b23982a2fc54f077e011c33c4ef99cfe093c77c54039e36093c755512d83e644b2a00d403280151761e283b9200d4b8604792e09c8f09641268e46a8b73a241278f009bbf09346ef5459840a0d2c874545791b224bc24a8934a8ab294c8d892b6a8a7153c2aa855b1fe151462be822ca89f15f4139822ca89b18d43295075a0ea0faaa25c573289315742d1406b808a01aa963d2c716594fbe5c08b7d09262de29aed35d27dd511e5c08b7d0942298aa22d445093a127c537544594d6128c5d14f21849e3c82a21c0450cf1464e1289192a87f0114a1f54418e1a1c5c351543f8aaa19e6017867904293c46788824d1f4550f6817817c80e30df40188070a87709347e054398aae4bea8bdc25d22f550de2aa82148aa7154c84954358062330c8d8874aa86709447754f9584ba3e5243fc2e510fd1f3e3e787b323b550c612e8e8ca85f3a3c1278f06a85b4e542c69362a797163430c481b8e2e15ec9e593fc8fa71f4c40d481383061334409542b8ab6477aa14cfd522b3456430a54278e56458253fca7f093e2f223b1c24f0ec54f7e88493df21d54c3693784a1261950961b8836f07c14e3e3568183099e12d2812d245204a471295fc57b271d295e3948a5682371ca424992bf0235508e1dc8e96a84307740f180a3205d33d667a81cb060d507e2518e2aa3df128c8f7537185ce126c32c814326e1507644e848ea837012c110503f8e42128481f53dd85ce12849ee541986721e1aa0bc20322a55056209873e81cb039428a40c98e52196424980c8a7d30a4c9f48320a8270e9c02f5411877240021c8c39100dd503e089846ca81b3a7c1df8ea8a40b475410847f589a248121e4c7f507910b0e0a082c2a81715ec1d84743805e1d0a76bc047008a3b5a22fc45f091550267ed8e38a80f2fcc5f784cb17d950167f482a91e81500ea0183c1078e383aa01cfa107863862a00cfbf1f3a0f1470a53ff9a962a729fec57b07514fe629493f8953f1c4c38686e8953b2a7454f4699a7921a629fdd3fd27f64ffc24989a0a7fb4ff44ee53ff893a4fea867d0cf0af60f829fec9c7092226a29fdc9c3092e26929fcc52b0c11400e3e483029fd7400c1dc8feaa7ef024c04881e8a7eb04641868294a7e7171412353f1850e48aa9f7cba309222e529f6c09d03d10486090802aa27f131c41c844f227d4fae1569016a42f485c18153e983ba0b629f3c37506de11b295cc3c51bc91e1e35684cf03061e1a349c64d0e521a4a34ad2b90d294d7e2e28244a1ab05049af494b8e2e05644a5848f06e24354104820d05b9252e30086050e2e0dd49e390d504120b724a4c94b129215129f1c38f27c6145a9f2c5730b454f8e91d91a6a7c300741d650d98a6a14ec304478783521e1c86c487f8282196c43f5273863e49cc19053df832e091a9eec72509a24d5a22ec45d09154f5639093d4a7b7196491753d583de4f529ecc03f02754f5e2dd85eca7ab0ce49ea535783d6144c41c88370ef21e049ab8168a7ab134432686938d26144a9e9c5730b414f468788333030248fa5ebc02f0cf231ca301c60317ad44ae8958166a79f20d49ca53cd82662d429e5c48b090e055c1d653c986ea0dc424353c7841a0dd4322854492af25544ab8544a78b053417990e297a34f145ed849117a14f1624e8497179d4f0e1ba845d21a91bd62c68b2e8d3340c424646958d321bd434a53c188ba121a9dfc45d20bd4ef606f81e8a77713742624693907220dc43d885d0d261bec86c53b98132091a9dbc1f3028244b2214c0cd028e10a236dc6ad03061b6c3c381a8a76b48bc3bf53b38f961e2a182c6af0609481690286dca74319349d04429871e197c21453b189ea1bb29d7c4e1230d4eb61858244909713ec42553ab8e52145a896d12d0a214ea60ac82dc8dbf07ac39084d10942481436f52818e5219349405137866a44da940c4d1248a0ce494051378c9a44da425c3551095443e8878514a74f07cc0f88a12a74b1ca45d353a3892a2e529d0c6d90df61a4a9cfc34306960a6a8ddd33d268138061548e00885346ec21452b583e64ad29cec64d1f9918463938610a36705048d9539b83ba0b729ccc14119e945960f7832f22c94e5e32c847ea72b1cac28b4fd58e56143a3bbc1eb0eee05a2715cfd51c554e4e01b82a6a72304340ad52b58e564ad428b538f874218229c6c02f18e60efc0238678a717056416d46498c921e4a9b5c49f250d40167208ff107724012072d03301c94d062b89340a68b4d149a15173907a1f5c2878517099207248b952e982324daa3b1c03325d21d8c109521b8306486c9214fdba7163f6c1de8fe6a7170ee41e18ffea7134db42625387a0d60fb29abc1cb035148ce271873ea26f134492291372465435e9ab90d6a70b016411753838b4e4e0617d80848367024c0d9537f913a0b729bec1f324b14dee1a0924ea5bf1ca496f537989ba1b9a9bbc19b064906ee02e822c80e306ec038532380b24c8a9bad0490b21295e3268a570a2d38ae71b8e2b1c414dce7198e43076e38a29b8c64d0e4207c443fc87f0d25) (ReplayFast.packedGroup 6 0x16847c4461383ea4eaa151d0ad0c25002631a82a300114ea65928a0300d22962398c6732751176e1e285db1985146627287310a31539e0b292ec8b331664a4945cb8142172c12354e58c5a169a085c10b0f15537e31992aea9af0064008907aa9a710ac1d6548f8cd2523a0d5c181066606aaa54c73929a55076a0e9064a7631ccc1a693b0a3f307bc26690a923f212d2a3cc181106a20dc3e4878122ca095c18145a58a6a14b42d251e18a0a4782231d1dd053906560ca846309814fb6138822c876312141d853358ab24cd20e4c55b235903b601d94a881cf039c0e480eca7230d540a08772a43b031c90e8aba896f14548fc84b6a0db031c83653638d7242c298ed44b21fd49d611582290a6649d2978c33722e945668ac90bc8f770cb43dd4d358e72535a270c1912622138469a84090389477e121809927d9475e17886690d4d475624f8516a35717d481ac72b26c65222730c72b23ae52226e9c1ed2355373e9c881e89b4709347304d8b8ab6153c7ba4d738a6614ac2d04d538a7214c42d04d39841651e268ccd4b03764a7267ec66905b1149621592da8853155429291f4851f17dc21442218b5e1772004c56d057a164c42690390f720884004828e9923141428383cf29b11bfe37f8c91081e35ca648ccfd1aa6324267ec55b006e33f468c800304261e6c3f1837f07660edc81a8d8a9a331bfc65fc5010a0e03ec1ef8d38951333fc23646ff951235cc37f83fd1b451bfe5448d73197e155437f4cbf997e34646488a891ae600cc67e82130f361e5c3b2908f011a1404283800107ba02bc070840d089a4bc46e74a89997e00cc67e855b1511346665f803319fa374c2ac91d51b46084c3cd87e307fa35cc68c837ea3ab374c2ac8cbf011a00cc67e85010a0e084c6a9879b1ae61d9400080af01c218b41ec844c9aa733f42ad8d1923bd34e6316844c9a330ecc2828507078a0ee400194d91b1533f668c8cfd04a2093c8ea4d199ba6354ca6f8003263a17042ac8db50d8e105465f840d1ae6346415683591a71538e29a94e1888a168a68ccd1920fa46b298ecd531b9e097498e54df8b0e000498eccbf012a06f407f92129aa7354c12c825b23ab32fc20a8dce9b6b157431385ec9a3318d43198d19160e36d267ac63308b131662ad83c323bd1efe2a78c7323aa4c72324c64904251eee17182870d5e19343df87bb18b11efe3df87c919e9537636c86fd0c2543ae1a190eaa9b7199c24354d98aee0ea2a66c1992999535e1788882a9ab066c3618320a9a70bec1008362a9a315dc96850898cce4222a67c2df06c553360ca802aa99717f49f254c983be131a8d0c19b23411aee35d86bf0a89531e2ab91aca28f155c8a354c58aea19ac2a254c38ffa20b426a54c189fe13ec04785b907dd20a6a568829296552fe4108850a97b0dfc9b384a4a95713fc27d94aaa977119c65a54b9837e484aa5bc2630505451e1bf9147296b18cc27d84fd08a931ee27d84fd0c6652cc63d8454a96713ec27c94b2a96313ec27e863329620e02a59c6d109a552c68a38454a95f20843f654ad89fe13ec2d683e6872f13fc27e8396a95702341f44829a09620a2a54c1130055529e18092ba80e701cc871524d8b5a0fb2636c56d008a1f6c6369039249947fe9ca91ff08fd428e334871c9e170174851434f869e1bba2cac5990b2a15126f6cf0b1e1e0efc6f654a59d2e3a7c1db8ea8a94728140348a5ca147160c1d64e359c6a379c6f98559006620fc8518216a4930c4c92454a197022e0c3268b44a93f14cc29585a4a93b477414b52af8ab24aba91fcdff1bfa0ed46fd51c5830248fc8e24c45986a0e3c6224b01871e2c02320c6410c7a1c72a4dc579045d52660f6833b015606aa863c1ed218d525e09281352239453e066914e9a6f34dc0f454958e021a5a2cfc55d0b3d524e33286630a89524639c82f72915523e1799190a91b199c34f53478b3a4d1a9cbc14309364e5aa45c3491105492e0f8924aa90f165ca4354898e564a1aa43c59b2055521639686e6a9070f54a16468f8e4e4a1c41c883b10f6219434787010c315206241805b075d51fe333848ca8fb15fc38e54119a02167a8dfcfe9282238ea39bc7370a3104a6094811f223a07a40c691bea8f716345a75479841209eaa3bc1c5031a0fea9e5d0db04f51a562c68695258947268e482dca58b1c9c9e5426989fe0d5c2fb92c504d151d68c0827aa8e71f8c95b53e18a724f82a25c5290a6617b2a16c0530101486e0f6833b0156486aa12c5bd0bd94fbe1a482f511054f0627986eea75f1c9ca16537f82b2352c82f81bb26fd4e668ed91c70fae1ed29b4c55d0a6616f484e85a0a0031cac9b44c5da02a0efc8004b1398ba319c2678b12a7172e942678ace8d17153434545538b9e154a22ec66b08b94d761729398a6ab19ac9e051a78bee469a6e0c0311b811d2e017874aa3eb15548fa53118d6e4eba94ec673271506ee2c181baa1931afc86447a586e21e92145c36d0515095612a9310a45b124c94e5229a45a48a2868d42521a1433ea1290cea68b4d749f74cdb885e336a30ec61d28954d0e9a1934526a951c68d89098a25707cc895546f890611b2a17d42f1ca7096c7294f219e423aca729c25d04a2394aa36d2eb1f3951ae5d18b91093629aaa34c3a11a95519e746824f1e0951469558654a88f))))) (q (q (q (ReplayFast.packedGroup 6 0x8ee025837106e60dd49e484892a1a550432b870b0e221c5c09e81dd03ae078c2638433299e020c16287c5047623cc4e989bd1032245c0f5818323461eb44b34819aa1a0dc41ba848906e64f240ee8711098e274caa088f30cae04f404182c50f8a20f440c84eb13b920660f984f3251627aa11dc04b06e20dd4aa093c90e1612240eb94cf0476128440c88d789e2235a40cd54109420dc41ba848903c60dcc9e48717086623940ee8711098e23ac32b813d01060b143e281ef0306468c3d688dc8477012c27193c90cae0dc41ba95410e1612240eb94cf027a020c16287c503c60dcc38b843303ba1c4426388ef139a26d4278890f03d6060c3d691a312c9020e1b883752a82543424788df1312128427189848097020c14f804b2a822572118c6690d45012e0418819003e14dc3d6823b04620d642a0829f00520a641b7837106ea24243448ebf1e4e39947948f2b009615c41da81c908e24c6a484c541053e00a414c8f3111820b8c4c0423b853e005c0e0802902760bbc484823b126125ae77d824f1d01242617787ad2236441a40cc35901060a7c193854100520dcc1ba84f110320a6414d91a10476271c33489bf1212060c35192930e3e53f44e1423b8a820a7c014829b06160bfc1b7837306ea08ec4b8847120123a9478b896b1fc125c61b7837106e63fdc7518fdd1e2a25ae04680330ab6093c2dc896b054d08ee1b7837106e608ec2ac82ad1ef639cc7768f6b011a46b412785b912d74bcc3ed423b88e20ab41b7837306ea3e0473b8ef11ede023412785b904760ed483992b69033020c1b8837510322304156897091830dc41ba8f5108e23d3240cc4ef010613c44e3853d0a6e25ac297854111ce272414f87390f5a1a8c388881911820ab473248c19212009429e835112a2091c05583251182040485d49719e5211c4795496b81060a7c0ae895d8052005ca9e48b189e2242240cc4f109c6135c48489c3103226fa041c4c90a8214bc29e836f0a6e07044588901056a0adc099808311ce25ac4e3864b12ba39b47a28ab704ba13bc6da8f5c92bb070426488b112020adc041853d0a6e04cc297854111ce25ac4e3864b056a0dbc1ba895d1cd23cfc0198633255e09747a1896f8dca36d24aed2eb093e25724b5c4a112bb138c4e1408383821324458890102660adc15a950d0106257448b88d70942138c487495da5d654341b78f271e8a1a2419f834b11e627ac4cc81eb27a1020e099801f06de005c1d98083076a0ef49648dfa81070ecc1b88133003e0dbc00b8f3d0786020c6fe49018052005c09d954112e122c619385410052005c1b983751cd60ad4548890105320a6c8d089731162125c2488b5112ee0bcc3349292916325740c184fd06de0dc41ba896b109e01ec45881ed12de06a43bf86a50eaa11d474e8fd292bb0d5c3d6895c9d3b0dc41ba8f471d391a9641284fd08e211e43524e6b9cd64bacaa14f4781565152735d54306e20dd424b83b51e8e39ac7a6855b0c6644948d6554386de0dc41ba8f3f08e23cf2aa0c37106ea543aa9fc1e10e392af601b855b15794c5e12e8e78957b4c5c55e553d838204ea6d3c55b1b4d4ab69568da685af19a416b553ba0961f6c8d65539831e0c72a9bd3af291154ce7d483b71f7d294e1558a52951b156c546496f818e54cc4b7919f12b93cb679682a91f1954d6278846caa67031406688b1087e25baa98c5591fd154a6a94852f06de14dc1b89531207638aaa98d529125154be15692eaaa5b17d42f989bd233e259a960d2c100dd54ae38887090d4554a61b8836f07c218b4222941b8f5a0a0a8f9c4af259d37e62b8941a932f1eb4123494383ea03a249dc473096923ee0fa91f30a291eb613e93e70f5a13c447d49378be624b60fa915a915738741548df88f5b4f9c3d688aa923b0dc41ba84fd09fe2394a8789ae9157247413f88ab015607b4264919f06e60dd449689b913ce031c074876b0f0252640d58183132e46844e8492d9156467c496951112851eb69f3827f09ca22ac264919f126e2474055893b217a20ec3b691f712591e0e3c187acaa4f1caca92c18329f9548e2eb86dcaa4307541b1551faa3e277439589e2aa3f1c9c39489d8aa3b07d492c551b83f60d34874551987c21132a8bc0ab24a5377e6ef8de0aa2b125446b55138be6509aa88c0c70be6487aa87c14f0911543633393c8a75f20ec3b691f68e6f12749d7420384061cda8cfc6072a191bde1c7919f09221bdaa86c37106e60374219550b83b209ea78fc24d04b63c7aa84c2352219513e1df8fd6a21b47dc8d491da8de30374378415585e219a416c82d703ca0554a27871c91d306040f78729092644344745507969a297424f8b44aa0b29cc24f8bb4aa07540c251849d151d540e5f784a1150d5406177910687931cac2c6849d079153fe5628ad50f762b0aa7ec1ef099a443a8c5c4d103de462aa7dc09f07f54b462bf866725a148a626b92288b7b16ec2de871ca77b4fdc9de53dd86724f72a7cc2ad05563f0aa7bd4f314d9047608e905e88bf199c22f54f58e2e1c3435352efa5de404a8ebc73923ad53ce5d382e7169d2f665ec8a7ca8d72b3c56984a114914e8e9d1946aa6431ccc99054f1837a4f62a77c4a114d94a3e2a6856d251d53b69758e96a9d7053c333848aa9d3060c8fc53ab83de133428a50ad81de) (ReplayFast.packedGroup 6 0xf1478945418e4a144a29ec341110514de01892c08a5f1c44375451d9c4638b41db8e3c896b0e4c229875088eb0cac26688e888e7009403d952888b30d04a9c43ef83ea39821bac359285d0dce314942e86e30094a94436f846a40921b2c5f50e6d08ee2fb93e2835307bc06441a1804a43cca94410b8666444a041cab71c45012e18e831f03aa0126384836280530b7ca8d4025a7ce104c01284430096020c2488495004a138c27e846f00520a149fd88e1223213bc27884d712fa26ac48289a306aa051c392818303de10e422593ab133e012445c4083804a138c025846f00520a1404189a527f61264477911909de13c426b898513c2243c4e68147030606a427e84c90a8214bc29e85370872112c4da88c903da031c3c587812932255a041c443004b138c0258083004a0684085846f134a4fec24c88ef05f6192a085c4e3010600940d08445086a23244da845909c6042c06383ef0a8214bc29e8537243e255a0d4c35703510686271804b00520a14264836f06e2124411d83e1088a01840d081f5217a20ec3b680eb018e03143d6836484771cac248849509fa11bc9fd88e1223213bc27884d712fa26ac48289a306aa197c92281ef0d5a20d4083823b1089020e271804b09fa00a414289d90926125424889e311e2269c27784f109ae44644f3891313a2261c0c18355028e07bc2228435248a23344dc8049a28620d2012c4e30b0e020c3d6847510c22174208847309c6259401482850a8214bc012853d0a6e255c1238373285e0dd44f0804927be0cbc4c943758676457c487953913250dce264837306ea0c9c27789e10bae490c36e89cd2342264a23ac3ef0c3211ce391845989de27821f7c5f30bea26d48cf89648107161c0258029050a132404181a103ea42f441a93650bea211c24883ef06ca467c278890687df124426490010bea08ec1b2919f09ae26c21b2c961086a257a11dc5f50bde1c1437e84fd06e20dcc0c191f908ea1d5406084330f5a25820d0c491092a124c27e88a31172233c88c84ef09e2135c45a88d3114e23141aa865f0d5a041c21a88bc820f1cac2f98106810714bc29b94e0809724c4a8695410096138c04188d70942042e278890e810713c448b404b86e24f2438b837306ea12240f1843303ba1c44263808306aa195caa0950d09de138c025810b0342110ca8f823b13ba274c4f589e32a5a13e43568107820e212211dc1eb06e20dcc2198355094227344da89d913c213ec0c185f30d5a439c06681a98f5a25920d0c9a5094226a2085c8ef11e623ac472891d11ee238439486ad08864eac47892771069012ea86804b093e128c4ee404baa825434477849d11e500a611d8029116200a402584e3021613c4a8a890e821713c448784932952245a024c4f5121d00a627180290092012c249849b11de0dc41ba84ef13c2042c09989770c9a3eec2388fb08217124c2a0852f0a7a14dc19d8956809300a411d85410a5e14f429b84e31386128447384ef09ae27244df8049139207bc0cf81330f0e2402083c83d2755012619d89508053138c11d84c906e60dd40248029138626fc0f791a109b226349e889c880530124025837106ea1e2424880290d4a041c0858471055e3a8a085c2af1d49041e012853d06de0dd408384711d2a515412687ad048e3962083c0250a7a0dbc1b88e9328aa09344cb8e56805312441b7837106e60dd40838029021606847ef84711fa1042e1b98375021611c4157900882170dc41b982af1fed00a6248810b08e20dbc1b880291fba0abc12c803329bd00a6046819f0a8200a400b8371006a0dec3ed87e50fc2412c3ce887307da147429181a9118209649698a53053e3dfc09d82ef053106a685283390c9d042e248836f06e20dd40858ff91fa60abc0d0c25928a9042e0d0849103de13f423b847902161c9419c833b28aa02341b783751ace3f8401986cb266a4abc3c98523209629441f7410b86de0dd40858fe1055e00cc2ac94512669042e04684fd06ca0dd401a837b0fb61f84825887307da0fa428e8523072a108c32787411b7a042a083c49106e20dd440c808d096a00d41bd87db0fc2412c406887307da493428e85230b6216d408384111f71041e0f784fd099211c423984591a8e041c0d4877f108a3ec4392864e896b0dbc1b8837509691e2626b89cc896b3e6c2388f98809308ec0258049096a27744e189b5295223bc24c8435134912d6024823b009612d2352c37106ea3a142388e868c6f20d49d544b5896a1254248863727f610d44de4637a952239421a88e0896b1504297853d0a6e271c4d794a911ce127c21a89a08093060c27d823b009613242a0852f0a7a14dc277878903de1eb435289c71392258ca5486ad0e4a4a2c1ab85f7019a239c41a884119da127c4128755108a4e4425a80490ade18dc33087ed07391a9624a84910d4a201c22193fa900f52a422188e08d4b124424a81ef0306242446f80c7100e52a447b88dd0e4a17dc3528cec900f07bc0c1896713c6547c4f583570bee1ab4403847523f12426484844527f52426a54844511c1237e46794a911451a9635292268f1327744e1878913c1209e3ed81c8900f13ec0e9878b1092209c49d47898d5a060c27d87ad12ca52a41ab80cd11de050c0f5878b0f12209c40384b508e2469a40cc37106e60dd47d384711f65)) (q (ReplayFast.packedGroup 6 0x439a460c721274122a60f7910e81cb07d407247f58e4a1fd236dc4cf0db508ee248823a8a87127c95a453f8be64ad215fc1eb207d0a06173929881770d34011c2810176008c1a7820d04160afc48c82351dca0a1c09b8920857f0a041a782bf087b08d448c42bf9246235410682090e6202ec10588c111b224bc24d8f00817722a4466820d04160afc8848947004610f427a88150322254c358844912aa1cac27c80bb20460d3c2fa83570a8614c429f8539087611144a693e11292033446f85cf0c2e16a443486570fae458c246894e91bf008c9e082be919b2334194834f046a10f407080230412082c05d8e531c8e23a421d8445081a4f8472a82590ab6395c0808ddf0772510a466c34f115217d421e8023041a082c15f910901761124729899108761cac4c5861710be420c12691da915324e4225843d91520afc011951b05be1ebc39781fb09c20a041a78357018a24644998235065213ec0c4892127de228c47b88d9124624f40f8814103a61d543da877523b647bc495843d124d2306011893d1a6a248a1b8c72b06e1009e250935b05ca435441c402391f2009c22488c1041a082c15f91090046005445688b7017e2332460c023002a038414080bf119a2462013c02712311ebea5b834e804f009c1a782350501009e48c80270503083410582bf22122492013c8f90f5e0afc140820521d2009c4608934804f009c00a892311aa0bac09d48c183de082c197820d1dca0d3c1438939124217d447b893d0e6e230449347af84160afc1a78023002a02fc72988cd121a22943d7891111be17a4474c20b28c1237e15f820b0bd250ba3d7c5f50e561ebc85748cd857e0d3c131820b065e50bc2f482829193233426888c8919b242c265890c9193133c4e54373899e491a151c72305450afe48c88e90a6214fc1b982810bda0afc4a085d71192233215fc8df11d214c429f8373050217b44a0820d04160c7c355845903360d3c2fa87230bae23241a78357041a08246ab8ed11e720afc49988f9108a133c443924291bf23c446f892291e323c448c42d7841a082416b48f1928214c429f8373050217b447485d7119a23c447e8331026e240a466c34f0416233478348e986e6239e140893891bf0834104820b063e0c74388939a91bb128489648db83ae0d8a151c2a32485235e0fd91ec86e70d3c131837305050b5e17882d691ab0834104950091834bac46048cd846a24921b9c91911520d3c4668935041a008c105801506e6029405f8459124a08d4886843912550dce4a0820b11920dca467c62d050523361a78263088e0a0a464c20d0416246419d8331124a116447c48b5869e098c845434f91ae0d3c49a48a1840243a21a7c91f04fa0d3c48c891f1192235c13f844d114224ac454893911be17cc0fa94890e56458441d85cf0eda2374473434f923e09fc46480230416005419388cd116a0d3c05f89191ca624ac454893911b623e245ac94112320cc4492434f864e247c39984f5119e0d3c20a88e89143247c4508327119a233c47a88b511ee04cc19388d511fa23cc47fc4ef0ddd23f6199833b128d23de10682f7057122d647a88a1119e247c464827f0a6214fc2e785ed209a22d446a88f7125622a43a6893891ef22a4055891891ab2354250891491eb228409b88ce91e723d425089e8869f13d41a748cf923e0c9c46688f111e604b4399888309ea07ec48f93c1082a40840e28d39119e1c4c41982fc91e723cc47b8947066a240a47bc329065623f2479c94512d20cbc47f48f191e225144b4833112f123c6478832d066e251a478c95b0652266a477c14f28fd228648f827f114224e2475c72b0be6452c8fb48a191521cac48f88c911ae09fc226892b018e17cc48c88df0e6622842e784150822431c47c834d11d340843528d38914324642f980c711421cac0fa84f9041a008c105801511ce029405f840301d21d3422c93b126221da43b6876f0baa174449286ab12661f24401886906a61c1c0c487f7157618642b784770eaa18e433f82c12381239e06381f504160dd4a8d88f9015645bc07484c90ed2200c1c1917891bf24642f980c70a6214fc4a085ed0bae2b6c8ba874d10d213241c188de91cb11dc45f48e18706107246fc0a50fae45e246ec0a523ed236e055874c91af112446b84eb89d61cfa46bc8a9123e111c464891911f224e449585f3018e487c4a084e989d21cfa469ce351c85233e1068209041607740ef91c8919b0834105831d063e077c3898d38919303743038d38918b03fc05f48c187063bf245ecfc905523cda45cc7230bae1b6245ac20d05ee0d2c15c43258e46548a0cdc19b064922c6333923105020bec83b88a7807650b2349c4a10d25228e175948a90331c44385833f2a420c82403c34d21611fb600b8711290e224a3e3c321063a172486647ad98762bd42678c308f1715b42a785928f131c5c386869e8f0f19942c2477f807a02022cac0170d7a1b042ca4325841a082c36183248ea31d4470783bf1f411d461dc83b71c311d062ab837e8e0b3e2c1288ef288e70beca8d437183ea47420d0c72b2535009639a92d6803f10cc2264017804a0ecc00f801720f60dc2012c1a1004a007c00b8473010254a2239c443283506860d0892908e6236a0d0c371020205740d046dd8e72522a365c7c70f291a9638986ea8b6b) (q (ReplayFast.packedGroup 6 0x442c2028cf9116616bc3a748d58a0a140c62883fd114911e61c185010a0a140c23c8c5118ae133446a8b0b025a2ac223cc3830a02140c4888479186a12542668aa3025a2bea488c5010a0e12441c78c4a921b1414486849d092630ba486c5010a0a315c24b8c3a91db15dc1e983a891b7103c66545238a0a140c68893531b35051628285031a3a4d4c6dd40cb8006032c2a7814511f2000c2a780cb028a10541ac8d590a46103c6a245238da20c146a74145882a0c9c26488db081e05146bf8ddd2726096c3f2879d11ed0516157877b1af6096c10887990f2e21cc84786530a46429a065c8ed0706032c0a248f986b235720a2c70f0a02141438c869f268a3722065c00307061c3c28085050e32000434f8cbb153a1a140bc812d019605141e38c7691db23b40008caa91db000c2a793930fca1e746d388ed0002332a476c2af00020d6465348e5940227ec26589fc91c7163456948db8daa322246ac495093e30ba468c0ff0505232e6d3855b23624e4a464c5010a0e0f7c64a48c798da330a30bc5f30e5645ac81e86169187031c2f991a4917f155c95648bb8fee48548a748b790761db44a148b58da21b546ac48b3916622d48858c32916b097458c48b3998e32dc12884af196521e643c8dc8915f0d4c06693b3237922b66a782af1b9122966cf84af1b61225e00c808090f30aa468a481982864a6a404c2fb25291f3e2828503095e372a3e5c2d7181d1ede5d2864d17451ed631986351ad62c1c68647b389de43f23d8c72523691ebe175881927d20b6438488da8f071ce446d8cfc8bcf3adc1278f228bc317842f385448ecf178c2f5891e8e0f0bdca2c466b8072481a2fbc4251552124c5524425892a109229ccc21092a2a6a23cc383187510f606b80db05190dce08894f086af155c368907d07010c26335815309110c1634283c121361f843ee88732082225a16bcae9099e3022133c2670dfa46f2134c0ab24a1099674082a91cc9072e33386a28337060c1b94185a91a1c24261401d8f5e10e400e40bb8e56186200ec8b50396061400e923300460d3c05d895513222434055819b068607b48e689cb13be1dac0c188c9030f1e04a4c40bb803a072c0c280bb11f207d439e834f030e099405591cd0eda20ec92282691336263c145c5e9120109a6011819b06862752132c9470336254a0c3c023064e060c13289470686061c4ad426583ea008c193834f01561e0c8e641cb830a00749198023064e229446388b70336230c0c1834311a2061e39294fc830b061400e923300460c9c1a788a51176231c45681ef030208d49cc91db07c61ed43d8883d0fae468c3e591a7237a1bcc35586b10a2a145c46184c908f212fc22d88be830b0074919834f030a26cc4aa890d046a07b405591db235247320c2c01d125624641a78235221a02ac47c401d80460d344a0802306920d0405d9233069e0c9c10682090e0e00744d98955132225d411a91db0f621f2c182828713061cc446a82d7138223b49b889da803b008c1a48341033e249439281f5069e03140118327003a14e43578185129a25b411a8443075a267413489ad0922145c41c88351076205c84187c90eda099c1328309060a03a40758701039606240c3802d008a0a2c23e42698e4a0834104873112fe1eec90789bb11de238a0c2c34f030a1ed421e91da830b0d3c2fb86af0e4a07d427c80c506ae20f43b787d710124a1c8fb9081238e469c0168047077a0614134847710f21edc46542698e8e0e742b78268830b0dac0468023064e0d3c3f887eb0ece00343fd80b1030a4b3c3e791bc8e0f008c193834f06ae083410488bb118e22b445b88af09fe17dc39286af046a476c3da87b10f6620f43eb87cb0e0e469c18291bd050e071c45985170e622392465d1c7234e476c8a783bd259e20043fc875f0fd24bb424a8746817748cc465896112220d3c4db85f709fe275c011835701762794392834112b22654357823523b61ed43d9883d0fae1c1c9438809234e195c23b89cf071a49b44e24961919648cc4eb89b712c22794011834f068625644ca80ab2a11258692980ab12b1257e2ae85ec92bb016c66c49578b36165c2a247cd899e486a3adc3830d6e1cb4480875b08da45c42f184610a890b0e3e687c3058513860fd8733069a13824a8c0db0055088e11191c8929f014c3bf4949830607bc25b494583ea44d2335c4871a9619ac14c493b8a7215e42bb805f005524e635b86e892674cf46fc457b8af651f22ccd0512681005e00b859881db005c07646bb802e1aea498c017298924be00b94cc9253005ca4b40b9802e02e20c5c0170315248e00b9486923f005ca494129802e04a248ec0172879245e00b94208243005c0904603802e180a48ac01719bd033e00b80ce851b005c1464857802e215a489c0172415177e00b85de8bf3005c2fc4877802e21da487c0172141242e00b90849213005c8154151802e05423e2c017205d1f0600b90308057005c0154545802e15123c2c32d24710c0e3e287c10f0a1f2c0d2824f0605241e29885392075241633b930c8feb07bc3fa432586620c920aac73902a9240e0f991d492031adc9bc48fd8a9e4bf2147c491051d23de01b9066876315fc1d848f58d6e4eea479c033266901ce0a5807291e3198c44948e9812a492246fc01704c60d3c88e48cd86aa) (ReplayFast.packedGroup 6 0x236a2f0c00b03ce07940ed81e11a5a32946998d37080a1f3c69845db81961c64005870f0d42176c0018c7d19360ab43438b510266032c005870f0a02141438c86a7153a323a2edc5fb0bc20e0c1d9802f0bb621c4022878e90e30a24023878fa54635fa2edc0cb000617ec2f083b30962330c2ed929f0fca1a1c3c745fb8bc20e0c1d980cb0006002c6958cc300624a7c3f285fb04391e3e57f85fb8ebe4bb22f0c0cb0006153c2ec80610016079c0f285010a0a076c0f0850302fa1b3c54e8ab5157234dc6e484cb055a51443a545d98196002c38787190d4d0b5e16b84d109962b9a2d2c251044108f62bc803b045a00ac13180890479154e1d992ea8197154c0658383099211b22a9c0cb001633fc29a87190e1e1a8c2f084430b4112ce351910288f31324983435782024b62065c00b0e1e1c6435194e4815b17ec64783b91add002e0058219019602b4001857908f217842d1862701961414283800b224211e46cb8559043202b400185a50cee140c6c986d106ae2164439864f0a4618cc68793531b090d5e1ab80cb0a0a141c005912108f2365c6c986d1043202b400185790bc2168c30585590bb21e3c2d68d8286af032c2828507001644841ab8d9288f3032c28285070016448423c8d9307060d5e6b08037043202b400184c908da2a246cb85530c620d5a23cc3b30a0a141c005912101960e0c6b0855b21361f844398219015a000c264855d08da2a246cb8b070c6214ec25982a90a4622fc363867712b217b20a2c03b0275032e0058479099205141c1846d02262a2429a85050a0e448468d852d0e3221c488180cb05f60bc409d800f045d032e264814507062a2400585050a0e448438c887110f2076c0f081c5069a032a438cd1b004a2562065c32710f221c400585050a0e44840a283830992346c544852d0a7618c41d991030cee032c2f6841d22160dd243cc871001614142839121028a0e0c2648d1b151214b423c87150e1e140443c812d037a1bac6298443082a440c45a8677181e301c24a871a90f3002c2828507224205141c184c91a362a24296846d022611e49ec844305f6440a438c4c9028a0e0c2368b0706b2191e4388d5d054a348a0a2c47900161c3c28085050e3234ec32380030d3e00044b188ed268a000426487150e1e21e44568cbb000a06f4373814491db132438a870f0a0214142818b51280e2fac5f78bed0dd6124c2668cbb037a2b8a323c00b0af2178481d45fb877a0ed464145e1899214b42f045a5801613242fd85a50bc3157c544447988f21784323800b0d8e23b41c585fb000604dc69d8963028923b6005829f0a0a141c89084c90a02140c5448133026e34ec2968a9d144605142fd941f0e35191e1c184c9056e2a2445a8535129a000420a8dc28bc311e436384c90e1e1c6434f85e1070600942cd8a89056e14ec2f688b48bc3002c38787190d3e15e423c84c90bc22a2415b852d116a18942d145e180161c3c38c869f0af211e410487150716168c15b82b308d222d432385e088f30adc4b084c9150a0a7c005871503c204dc159832108f22a2429a852d11da1414283912105ee0bac877822b21ea0f82476c00b028a34ec4ad88ed156e35bc1de8c8288f304dc4b084c9150a0e0c0a2895b034611e42078cba92c70eec1df8c8e92c313245428d4f0566357468485590a4621d43f1939308f235124adc5050a0e2c0458548b5899222d46444959888616924aac4b1265d254e8f283fa929b189c87f49478a66463a4a0c5050a0e5362495cdb1081a103c1fe8dc71976367c2d691f520d64c12492cd8f0a0a141c6b78d61078e4d2c64149118a9a435a486c4cb159923b62808503065e0cec57748b388e21d1a3acc5010a0a4e8a38dc4c9151218c46e488bf1add051628085030f5a1d6426684cb15f5032ea2a8d7f195600cc957400b8016032c38d8145116523569a9846c9167132423686270aba538c67f487185520abc684471b8992002c065855d10e21c6a452c27b05051c6e38d871503ce1c3c1ac82830dd6307413d48718016189c06546538ca62eea3a7c1790109194e5de84cb17810516206800b819614142838145001623b46cb400b828a1c3c38a84c90dce032c2ac86530e9e0e0c6488d9308d21b446c28d890c662434327886d10e2412c406908f0f1e360c257924d001633d23c7d10b080a33cc92f8cae8e9f141428388ed1ac1194e0a280cb0a0a141c32986d111da364a329c55927261f844398377028a032c264852308da154e2828507160e23b468745238ab20aa4a2641458e9e22942a98369099211b4544844f160e18c40a2857119c63354667803706af0aa41ab41458ab205149c98d7b1a1a0aa4329886d0f2216b42d78d65221633c20a2c5590fb61f843c888730ca60aa40a285ad0b5e148c8858ce88aa71d3c1b484c919ce37746bf85710aa64e4c3ed8a890c621e3a452c74f06d213245448631114a154c3688ce71afe15c49c987db0f1f1e442d685af0f1d2296264874f08da113c6ee8d7b028a1564154877a8e9f1c3c38a84c90dce0e0c3a784691b76371c2388479114a0ff458c474f8aaa0e0c387871509921b9c3a78dc908d211e46df8471114a12bc1fe8dae914b140428285031852313424f8b03025a2aaa3a7c38306d2140c28386d108f233742b884691b6218cc46a8c45114a)))) (q (q (ReplayFast.packedGroup 6 0x1400586ff0196059420d92eb03ce11ac6bf41e780de0014975800b0dfe156495181e7008e11ac144437384fa4382037c06f01970dcc647802f000a002c37f80cb0ab6104c208837f197651c46e340cb8016032c37f44a98f2a41049804373991e002c37f80ad00060f14065c40b1add01be03780ca815b191c0564291990600dc1b940cb800a032c32392eb1905032e06582378c8e320a065c377076a032a0f0c63b052101be0f0841b0bb212a4259806f02661d62037c00500161bfc28085050a062d446eb815d08ce04b42358dbf1afe08dca2a84711802300c572806f0e5254922ecc5050a02176400281e1095212cc5a88dd7025a078425484b3000a17645a885050a02002c34185030bc230046018ae5030653f444582591771178600281e1095212cc2ec85010bb72d442498b4c8bb304cc0f084a90a0a140425993a28aa714b42d0450d80161bfc23382b31a2512ce33b841b000a1b2401783d90966156420387b5256112ce0028d7f28aa01bc47c44a988361c3c38c84b30d3e12a2258c4b1150d12ce0f085870836001400586ff095212cc31684f10a1a0bdc5f88ae30a7317cc800450d800a140417b8bee8967001428085050a0e2fa461282f90a7112c600285010a0a2fac24a8bee895300142808505153a04cc5f5847997de124c5a8441b80161bfc1de840b0195101e00292ea83cf00bc6ec41e183ca076c0be800b0dfe001423581e10aa634aa0f0c1e703ca1c3c280850503b6078438c86a30bb50dee00584130dfd02b61d98941015a032c6c44373800a320c8528c9a847b001428085050a0e2fe41c78c02846f35fc64d929f15fd032e1d9821d0006250464283c31ac100160028359019508761d983c11249009612e942a800b00946ae800500de17846e4406f80161bfc12d8259095100166e484791a46032c14f800b0dfe0004665803f037e2a4423581791afe326c1e180052856096c6ee4025855e353c157823d08f2342410e80cb053e002c37f8507004a00ec96d8179152235240df846b194e351401983b506f61f6c18088b319a6014499f4025855e002c37f802508d63512012c2af047a31fc1e18dc10fca1d7c037815d01961404282802505e24e8a012c2af047a31fc1e18dc10fca1d7c037815d0fc221cc3ce87db0602087423c8d090222156431980cb053e1c6491a829905fa14d429d86770c9e1b1c11b822b19a622cc02292fb1a9203844a08025050508de38a81e10646002c37f823f04fa36d4a5c8d5923ea329a037c4791a12032c14f871503c201bc11b8cd280df00bc022806e847b11e4684811101960a7c00586ff000600042588ca7037e4f6423581791a9e351463f86851b8248342864237858e438411b9234843b08746df82af1a99087600584670dfd032e0658d41043a0abc692421d819611e4683811108360a7c00586ff03ca1c6410e82db053214ec11e896f1a7d08f60658d4100161bfc14f871908f2341c0f2821d05b648d417f81db08d634ac281850526a634cc66885d919d6156420d86330a0e09448388ca506e6101c0be8d3125b61eac2b88d2c843b032c10c821d083615e42ec8ceb00161bfc6a084791a0e04442ac820d053e079c0f2870f03b6078438c84b305fe1a8c69b894d0eb234fc235817d0b5e34ac028823d006e0ed497a44b380161bfc0e085790d9e1c3c38c86a90a5a09fc25946cf83ca076c8c7822d02fa146a2ecc0cb08f2341c14f81e50e320c2c91a86a905b614ec43e441b81963504001854b0962140c28284791a0e4d4c699863306da002c37f80010c8e3294695841b080e34fc9c985d91a61191e005846b0dfd17ee01082488bb335dc3ed4479850a11e4323451b801e488223cc0cb06b20aa46a0441b8016106c37f40cb8bf6002c37f8479055a0aac6738aff1aba032c2358d7f0ab600dc1da837f28561f943af94e71936176428d8d048bf70a841568d2288f3032c16f871903ca086416d82a108f20a7c15682ab1a46357491a830b1a0a17642f0c00b0dfe11ac6bf942b07660ed44a08d968bb3002c37f8251049e12a66ee841b199511e616f871903ca086416d82a100161bfc233829f03b6000c000868d055a0aac6658dbf1a4635740888373053205740be846b0a6a35fc98983c1236e365ca5f84a88017176423c815d0992140428285fb0bc2002c2368383153a032e1568dc88017032c2fd85e105420a7c000847902ba002c58381131e4a53c465145e18bf6002c264877b1a8211b415485e08bf7002c06580030d9e13242fd877b1a8234ac5448631117d17ee2ec800b0196000c367854f08f2057425884c90a0214142fd8a890e3618c454e83b30f9e4c0a428d123045d1f3e06580030a9e214c42887e310e6426c9308d7e8bf7176423c815d0a0214141c184690bf51dee1c1847902ba032c00581e703ca1c3c280850503b6078438c86a70bb72a7469b447988f2176c26485050a061dec15682a111aa348a3bdc0cb000611e42ed871900161c3c350854f0a02140c3bd8d7f0d0e2d44099813714aa2ad42668ab888f3176c06580030a9e002c6958d41006e4e4c3f2879d08f228e4683478f856a0dca2f0cb071a0d176e1c185db15c2032c38c800b0e1e1a8400185010a0a11a436785e116a204cc2fdca9d12551786065871900161c3c35084690002000c36785e1055a) (ReplayFast.packedGroup 6 0x25b675492b91d2d25a67b48f650d0a3d82004c6870a9600224b3c0950f8e090a4b2c093017d258e0f285ec92c31cb4374495d845e062c0a880ac92b7182c98049599f5a0f147084955822212f20f2c91f03c905ee0bd81730a092506088802a81fb03f407880ac9263153c2aa8eb2925724243734925aa062d42489c6e108f1243e35d84be91f32cb45908b25164e2ca41478b1c91db1f0424448db8b824eb246ad4af09492336498848691932084252441b88362d4245ac5ad270d026e04f809b096122b64568b791722127c53348ad915a22ce248849514c522b65be838f170d12f6212829887f712f41fd489b8c424f921fdc5c707f521f625d953e90f30c6c124420387ba102c1ab81010c5a080c22648778d761312438c31b049521be35b819c8407111c10185a690db186c23245958b2a032a411c89d0c364d4a20dc8230835215e12d884184b23aaa411c49d092e300a05ac0cf0056119405a83f7925e0fdc051477f82021dfa40fcbd117922f0c2498bc68fcf13442658af28f9f065c0c9802a8f6b157c1ee94cb007a0ff421d843301b60202242c48524051ebe0a680ac87f30fe435f94c908650a4e149833f0f5d1eae22d84d7252d1e96185889c8ef7032c0008cda8ebf156c9c9475991be09ea3a7c26b0b951c7602c805501591c6e2a5903680eb013c03a8719809a08f238ac3df0c5a04049c1470f835a02b237fc03b0c751b3e35c83430dd51b2604e80ac8d4f157443b94248d07199c353466b87aa1232000c00112b9194600092068c8f0004335457b800215ea320c001293918ee00092f88bef00049de45bd800216f22f0c0011b9d176600091de88c70004231450d80023282283c001282104a600081288a0b00049fb450380021902280c00122b913de00093688967000485144b18002418a23cc0011a01109600091dc884700043d2442180024992203c00110ad0e4e000891286f7000490442f9800247aa148c001222109e60008278847b000444d41e9800243b20f3c00121390796000890e83b700043f341178002416a087c00120b10436000810c81cb000408740cb80021c72056c00103d101ee0008641022d01be48f86a2801700040d692f8800700044ae83ac8003000405683b303ce0ddc283850500de4d2c6c48d8f000618b4464400582021d3a000c0cb03ce01ec1da800108e2002c37f846701ca01bc1ef81e7196e00d40f3806f000a1c3c38c8dbf03b619dc35190a502f218d4286842483b700142808505153a04cc23c40e5997e01ba03dc07b0197000c0f383c1015b101c0f3407b83ce01bc00586ff0a0e4b6c1bd8caf0822364c846800528e100060f3806f0a0214141da81e501ca000461583df00161bfc1ff80030e1e140428287190d3e36bc3428c5480031404282807b27460794072807b0002079c1da80050a0a02b40998bea800301bc001800102f2032c34681da819734c42018ca480f7079c1da81e500de00142828719047a04cc5f5807b1456032c60282fb268d08de028918883cb001438785050e32141c5fa82910a0a141c0028bf5026608da072c1e7076a002c37f850509ee140c211842105f203941c984ef09e212c42f087250bee12cc922883510821f2431d8aaf15561ab42ec81e50a0a1c6416c8285052643c454c463b83de079428284f70e32140c2508c4f03064e4460a82d9050a0a4c8788c1a8bef2c242508a4e8bc3316c2508ab08967141427b85030e4a491441a884109662abc55586ad05d6176661c8a96896707bc28284f70a061284627818305d64e4460a44b183ca140428284f70e32140c62a8aad189a315c58286ad0e42060c0f588cd182612c417582d8896307ac282850100160a1414993d118310e4e0f383b5026603960378061000a002c37f85010a0a2d445f58c030e52375c03d8a2b09e2039457280ab17710be60f383b500de00142808505047a04cc5f58c0300f628ac0658443180908f6037870f0e320d5c34f41e78c8e079a11bc5010a0a141c11b8c3e83cf079c6b7421d867e09120f3c06f000a1c3c28287190a0e079c1d9934b1ac2087411e8491093a127c5a88a8b05f61a8a10ec1e700de0ecc1c9821d05f2454210ec1e7043a000c1d994e487271c3c28085050e321a8c0998a9c83cf1c3c28085050e32079c1c98a9d0d460bdc21244ab8a6a14b42d14425800a12c220dcbef09262faa1c9c39303ce141433b850126890e4e002870f0e320e4c35193cc8727001417a828985f62d420f3c28902ba079c6bf87b5000a0e4c255881f10de156432843939afe01bc34283df00050a260f380050e1e140428287190a0e0a245fc8c3f154e126c624829185ee1a8a144c1e71afe1ed4037800500161bfc38785010e32140c1ef83d500061a7c6b0854b0d0a0a2462f83e507fe3592144c3690ca221b443a879110460e4c25241e780de1c3c38c81e707be1a7a0f3c06f07be079a11bc5050a0e17da0f3cd7f0f6a001428285070006152c342865110de41044aa81e7046e109455442379afe000c342806f0a021414065810113e5032e03780610016032a0f3cd7f0d0a076e00293cc8197031c4a240ad87be01be06582370196323c037800b0dfe0ddc64d868908ce032c64d80ad191618cc14840ad8766032c03782df03ca1c3c280850503b61c640be8c8f153a02b435340cb80de)) (q (ReplayFast.packedGroup 6 0x326e102873906c532566f28e1504a637c2633c62d0c9523c69d48e051c0e383415788f097872f0c6334c9184b23aca647cea904ba404a610d4311f95215e29d8c209083210412e885699170cc45704c89807606e40d88650990b1a7c28189569553394c5544c838aba165c4b14c7f855e0a947a24c7d8c0e502a63bcd730aba244c37185ec96832d445a082e514b919be337890898cf29ac5d08ba5159e2e6439181eb0db52fbe5a282e714c52fae592931516621bd47fe4a87945e27c424a8a2a82332fbc543849517d5045608c81150159316e5a8947b168931561708b6298a74204862927e979f2cc49a78a588b8f1ccc5e745c38b86171a628d2c71649230643d885d1181313e24a8b48989312cc4d34c4594ce29849f88a5e9877044c0a24c398e72072a61bc72d12b130d648f9294986751547ba86851ef130c618a92ff053930be299852b0b4530ae38887090d3d154e29a8552985311844874c278e5a2732612d11f0571308629685ec876f40347f183b71ff5306ea2a8fe28feb1fd455f48e391c62b423facb2d16661fd45914c1995a22ea45d087f516e130565698ba3175640945b94bdf83d215125eccbd917bd2ece56b8bc106662eca42dc50910b501d600c807498270ef4a734b19892a20624a4c4cd129104a60fb81288b4b15542d24b018c862c62097c727025d0fe62ff83f88f6b1ed410146cf8e661b3a3c1c2f10f05253e1e8894e88bf190c58043d787ae53420a9c15308bd0ec602d83b0820f13ec0834c09865e51e2214c25d08513016339937e8b770ccc8e244f78b7613da53fca7f1661300e00890aa98034d249a945cd889600742e64bf98132027425848978022225a16cc2d904120b52116c533003208b2263c4c708ce21da5fad42b1ee12fc60108197184d2fb65af8ba5169a2e8c3dd8b6e97d33efc70a945f1f512f0e5a68ba506722b3a2fcc7c1091507e60fc84db038917362fc85cc927324e40ce424b813a092a477c8ef029e4b6c0be499f933e032a3fac3330fe92c66187829694f31c7411649c983222722478d5051779224e58c8a79178629ea2efc8f111261c4433285df13d52f4635c89ea979f1adc0654bc394f212645e74bbb8e261bb24e4d53f031e272253ccb190922127c53c4bb982662c7a58cca75178e12545e14b0f8f5e4ba48834a7f89422cb2482c90514fe49ba398c1e90455123e39881bb091d2c2e299853b0cea076a57dc57b136d165639a86210d3616523f3ced9201a2abc7f147ad8f5a1f9c57d84cd18692c265c18b7d09a22b1a583c24f1bd52c1612c824d1cb92c0e0ee80a302a12c0618c811905392bfe737824f1dd1064e1918193097a0c7a579cf03049e3a2a577c199032e1b12574d45b04b2093472d4ae580f611b2570c72522752b365cb8a71092a2e924ccd06f268919be337899895733bac1278e70956b15b49ba931e9563094412d8eba954b2a946fa4aaf806e4a3a556c25104ba397a555c25104b637aa554d42f04b2368a42bc8571d112a9e01f891c954b093470d4aa3a8763c6a54dcebd049a3b4254cc10d00552a5e2e482449517011c0228ecc951313cc0ce484190823f02542c2591cfd295e12d825d1cdd295612e8f76851f2d245a08b35169a0a3c5a34a5396fa298c24a8b7893f7056433989fb015929465a98a7105ce2eaa527ce392026517c7ff4a399df209741288e5094034c5c7c549fd829e19d24fdc31b2a7d27ce2ba867493d71cbc37449e987860ef4666467185ca281a16cc67105b1279e04e931893cb29ac4598a6693c7285c0348b8093c30adc97249df86160a5c29d8ab293bb436c26345cd8b9a15124edc4790b45276604e82489227244c98e46c18d821af44ab49d78aba272a489c91321fd25765b786af17491c862bc871d12b91a5e3938696825f1ca43908c66824304bc09049d58b82307448f86e30d45274e6f294231d3d167e2ae859f28961b8c370850693a3175c92c485b90b613442658b0e823b047483249a18196076c4d049cf824e00aa4bcc9790bb1273648f869e939716f42f640b9816602e24dfc5c9137d1b0e3619376939316f436249c7936212ca4e2c7390d05270e2f585e30ce1270650382e113d926fe18982448d2707cc34949bd82824b2a4ddcea90d0e3ab24dcc7390965260632d8980936f00041d749b5801e06cc38e49b38e3a08a216ec711061e0b724d8c711061e0b624d7cb7f17062e045a28ac7226e2df24d6c3af1c5526ae71c8fe7078a404a4d4c4110e7d269e0f4822e934b032c0f48671045d268e16780ca86131d4c18449a18d7a15124cfd1e10cde15124cec65b13370b8c52b40099fd23dc47a08fe500123b4a4ccc3a30b09265ea068de4932b15ec84349878a66261a4c9d0cb25dd2646277841c931f39e43428e7c8387070c043498d8af60eb2338c6710cda15124c5c263069e08fc18887c50159131649784c48b8f171c0654989a256240a4c3c53b0ce926163938729186d260e2e08544930317cc425497f884a40a24bec311013a305a4bcc311015925de131834f0dc6178c2f585030a8925d637086e30195121602d848492d325a44b98fcd0d123efa4b9c6870d1a3f0a4b8c9711f420eec7cc4971876a0f047d6496fa00a4bdc71383b71c6116d66f6896f0b6a37ba4b7c3b7077237ca4acc91f0d411d463a889591f31) (q (ReplayFast.packedGroup 6 0x2e845af8b910e460d5427e84c310c61f0c16293f1050a2dbc7928435170e17cc82786ad17324db436190f9098d051e58f8147002e144c1d9942b0a870e0c7b8451398724b72244ce0d055225546fb43f98bc61eca1b2d027270a51fa0b1c3d31a9504662678a3a802f005c2448017163e2cb408c8147996e1ce41184119964a296424f8e0701de4ea4225952b199a192a00bc1190992005ca01816316a22d345a28a5d0e5207cc289883b0eda0d94225814686cb29745a681f3168a2d44a0185a7169e316c71b873700d217d41b28a0482c7005ca0183f917de337c0b1844b19c629bc53589ed05c607d452d8a5e82c7005c1fc8bef2806169c0b1854314dd058e1fc801728060464a7c832702c622b4528951b09ba334a1fcc0172806236c6554147940a09fc034902d1669005e08c864b0b0e005ca838b4d028e18b45a74147899250a42eb84ef16a5005e3258587288254ac44d8853023213244dc94f9064e276c46c8a6b0e72032c25986570cce297c5338147166e112c00b89ed03ea1bdc2888a65107220d441b88170f921e0423f847d071a113c1fc8a692472204c5308c098a7a292259bca5f14da3f54a14892506860d345308a49050e30224edc8530232132444d89b919be192ca7c8587288254ac17080690e7212cc4e0844b196609f45b0834d166e2b0c2fa900116bd26e6a20952b19b2127c17089b916bd226e42987390462333c5a248538c96214c0778cc71c0e54ac44d8a5d00d2281439c844b13b5226e39c889a998f214c5a287390c96226e077889b2a56329e6638f2c90a73374a959441194e29ac248885314cd329e24f84991722214e3338739019512264828bcf19a2381a1f7d05f204e121c24485812709087e6538f8a80db00bc3c580450ada213442990390eba087c1f7806c99d3381c7c483c50c523dc47c5840f262d329e12e825104b639e477988e91ec1130e2eb861486cb09f459a41198232130c1b288dba806381c6688ce91f1618a40778ca71e5a04443c78e79049e3bcc60e88db06161b8c137850c99d3500c7038cd104ba39e4673c0ff25c933469d48b31164a112c37a85a71f110d96261811906ca058ea018bef02c633445a88a0514ba01a471d868706ba18a44898e3699a3058c5f7940319be338c4f68a6f14d607d41718a5f14b629bc2d3854394da1634668416397de173ca01844b0b4e09f40b18b4d14ba316c5a78b350bea150a0b1ccdf19a2112c2e7827d02c629bc2c68a6c99a30ab480a416385ce058ca798ba3167e277e2fa942686cb130c5e783652806277c5a88a05169a2d1452e872919a1277e2618bcf06ca500c66f8ce314c627b45378a6b03ea0b8c52f89df14b71ca413f84391a32296c532823b14cd277e2618bcf06ca0464a018cdf19c6298c19385a713bd338e17389e299bf0ab471d436589860d945f7cbef17010d96261844b0b4e0464a01832713be2d445a68a5d169e09f40f983651669277e4ef8a51127e43f4a8d873301961adc6698a6f14d629b45248a690b1a13348064cd385ce53cc5d18ad31997549c5ce49df915a29bc53685d7132522b6a7985d727d5130e08c94410c96332c45684c31c0e192ca20952b023252147c58cdf08961cd49d484b304a209747798e7913be3cb46694cdf81de33362d1873908f1130e32594410232332c45684c3199a337661c8a52999b54aca428ccd19b329ac2488cd59872299a666c49f14262e940348e0d1c121b4470544c3915a130a65fc55f18a315dc2d144c398a2112ca959485197e294c5be8b8316fe175c7c884cb1612130c5bd4cbf889654aca428cbf14e229ac53685d709223e4453384cb09a229a42618a48997f126424f8cbb98722e42456c64b288204646658cbf115a54aca208cbb290a3334669cb4d140a2d4c5a28a5d0e4a334603491af04ba38e2666d52b290a32fc45693eb2a56510465d87390d4612cc3338ccd199f298c1708b56999b24944e08ccd14d6299c52f86f708722992666c2e100d22d945af8b5b0e4a050c4c44ccb8c4e23c265fd507288254ac39c86a30966199c5298cbf24f229aa65fc49905c22d6a456d52b288232ec3258119089622b44789485196532ee39c84b3163e32de52c82e1164132cea20864b089623c42c38cb304fa2d345a98b4f14ba2cd42eb85f5256932ce22594412a564fac39c84b3124b24941709282924b2d842eb8b64915b0464a20864b089623c4456950691e330bc2ae85ed0b4615d44ba48ad8c96112c25594412a560464a428739040a1a8c25984790cce168c2af846d12aa044c232936d27122bec1f888ad05420ab47a64119996e046465d88f1197e24946598ca6997f32dc08c8cbe996f046465b890529f22c7a65bccb716a2332c316896904b618a44c94ccb96a224942d38c5b1f7e096c12c8993082a3aa265bd40329f104666658b1f2a56510465d88330e720d8c0ec81d50d46198c3258ca3023218b42598c2f0506257c420867d189209ec559919b010d046666587390d46199c65b8118999754aca208f250e72331e25989549977112c64d8cbb194e32fea018caa9977112c2d38205280643a4a7c8b5118b625a480a900d0daa294265bcb4d093e2972659cf6104b618a47c54caf8e7a220a655cf61055e3e32653c5a7124a316c7c44ca5822a0a6a651c73911053286737825d1ecd) (ReplayFast.packedGroup 6 0x2c7c59681f3094203bc85691030aee3b247be8281019224ca074cc7721fe43ec0eb90e881cb11a41e788cc80e303c4072406d828e005c074806d29ee01c45a6820f2a362b043998b411242087c193832f06c62d0c0ea82050d724c8486f828304de270c065421faa362b045a68b5107664bac10f896907b23e7210fc73316a213bc1c18fe91fc61a1c2668fe5169631dc480420f94ba53dc5288b5102c62b040fd85d70766083c193833106c62d0c3849263043e405c60e838525d63fa210fcb510d0e1b54a14420f96a2083c4b4931d1f81083e0f98b5107660d045a186af25d62b842658b4b070643247f48fe712be05a63438fe482c7175c0f9872909a20afc19d86df15c220ec34386fd254101c60a3806d13b603a400b807114de058ca8d89b9041e546c52481ef28d2419482f816914c9083e39994f905420ab41a1821f1ea9058e52883370bae193480b8fc310ae0a847aa86a90f1e0c2c756824f1e3901c60368017028e03a4038951b055a058a0b4c6450be6226c2e7942682c70b9c56983351f860d0c277838308da22741508f5480e3276c0f982e714a222b498e87b310064f3a036c0e9028e005c0b1806d07664bac2a1406d81de381c1d9820f00da29b41c18f7100e24a7ca448ec9106a440c401881280db01b407781690e660b143398d19253a352c1398c9d01950b16a8d873319563cb41a1821f8d52146c5488553084a0e24867416981de32ac796878f1cf2093c12e8ef3183a3e2a036c06d174e0a045b0406d9c0e0ecc0b482b103e6087c7c4806d1f1a19341548b65137a4d72036c06d1d920fbc3a98f2c82d305a4158ccab1e5a0d0c91a416983e605a47c6864d05522d949208b96843f03bc2d0931d043e32ac1ae847882d303bc5d585d71f164c74a2593d70589058e0778b4d174629ac5d0872702c61ccca8d8acf066a3d841a18b6f056205a45c88c0520ca04749df894b0a1905a60c081eb066a050c93881690eee0aa43ba824f20050ac65a692351e59058e5a687b71f1903a60a380172746249407489b913b651a468c8d4b2422244c1c6827d056229bc53289ed0d1a41b2074c147124a4e8c00b816328d234646a59211071a4e8c832828504fa03a4489872b0562299453489ed0be607d40638ced09961334538951b14910ac639581f309422e2c5ce8a170be6031c67684cb099a2eaca8d8ad281d32e8c5358ba1170e17cc3938a13274e2aec06388051016200c3de877110be03a493f861904be1a141584813870611141f089ed086a0e3455d8a648f670e0c22283e1142e10d41c68abb17151b0e5678383088a0f845098435071a02ac5c383039576031c8e7416382c6051c49293a3002e0c0c489872b0d861ccca8d87b30942236452f8a490cb60cd44b4834314c2204c865890114d2133442584ef0c1a3e3a409c1472746005c37286e10bc60e0c22285eb08da0a0c9e1899e8f674e8c56983350e560e0c9b0952517391b0e48987b30d862eac2eb8f9717560cdc7b3881311b60aa429d93551e5e4afc3c7826f14711ece2e78383088a4d84208846d0ea6407c3d984a114e229a4a8e89ec8f6729bc5d5937d17390c0e5d18a6b16be1ecca8d8acf066a07ac4b4834316de0a1c0c0830326b91ece5d187b7174a2fb419b87ab12d20d045e14163828e24949d180170f66058c4dc49db97460b9c53549b9937229bc1718a5e93730b9c62a492596a22d342508a5c8f67005c0a387b291b73e5c154930b1e5d1ece9d187b30e66214ca8d88da922753bc5d348db89de0e0c37386ef08da044ca78813b14720044924489ba0ca047414d939f2641214e48990ff06c6075c87d47b38aa64c743d986c3174e2eac19b85d71ece3e5c1548f2f02220a6c185878f14711b0e2508a6d14e219343614813974e2eac19b85d71ece3e5c1ae82a912aa3cba3d9cba10f6e2e94361c5d71f2d0fe62218016828f051c32542c5983a11141c183e121a210d489080571149051e00b85870b3616740a382c507f22d34a9589210e721a8c48f86c30bc613bca4246c3969e29745a985d70a7e10d45a34655904611b21fcc3f9058a051c00b87390b3a166c2c3952b288253e425986550686190415082ad1ea91956a7c892527d617b42df865514d629b453894290992132c9c48a688cab0b845af8b610a7e10d45ac43f9858a051c00b859d0b36381c01783f9169a29741fc85870e72248433b8f8d0d46156448f82150f261e6482588730d861b1c32a46c3969e2d4c2eb8f8b0a7e30742df8ef325c23e0a1fcc73907f1122613793f287f354aca208ca6858b1ce41628b4d14ba12540e58b48858b1ce400b859b058a1a8c333945707f2247a162c2c5028e005c2ce859b0b0e1ce4a9594410d4612cc3339457159a247c19b848914d629b4261886910c220f442e924524ba29248648a6889130b845af849516b50b160a380170b3a166c2c3952b28821ce435184b30cce515c48f82c514ba29ac536848907f229c2244c4c310c621a43e1883d188a491460442c58e721a8c33382c5189e2d32162c0170b361ce4351866728ae247c1fc94412a561ce4259848902c2005c35186670cae051c2ce8587159a1b0c24a8b9316b6130c43188690f8620f41629245050e2b2c29e8b6a8d871ce43518667159a005c2cd94570cc6195ca9594410966051c2cb859d0b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ef4452829f11b50df66f28ea91d2e0df472648db91b625b412c9400919323247df48dba8da0964a7648d9942a27b45098a0d119b4e9ca8948c984b23aa2456ce071f123b247b880450a9a0f143ab826318820a0a452c41502c5214e222815886fb1534636837c8f4329bc53589ed1492299430980ab275d058e3d080e101ca058c500884123261ef41b78017053e09f4a2c820506ba0d2419f89bf0bb24d7c065844502b212144cb825d149d1e8607281631082005c8c9822d046628043de836f053e0a0c131834906960cfc3d08c150b4309744dd41638f7a047607f811c82b32dfc5318b7d17022e0c0b18ac6823b03941b78017114a08b4409840f06920d6c19f834b06ba0c9c141827304e208b42d088b31c56409c8c0906507de04740ac867310a60be22d0c2b50b4122961b7828304c6005c072829f0f42103c1b780e50506007400b829f114a0c9c1ae834906960cfc1ad867d115a22cc715844d19b6100c209843104f6025447480871566032c2bd80130a5612143ec80ad0902243c0ce48b396fe282c5be8b0922ea2e0a456c36f06b6005c1a4828307c2104c33e90f70f1a0244282846d04f6120c63e48a5914a096ca0047a1a02638e476e874b0f4231c2452c25b28d91ef61b785a707b20dbc6a98553002e1ef42ae8c77263a43fc48a91030aea1ccc874847903ae1ae416d82b90222118a3dec36f0b4e0ecc07280170f7a226e14f92eb1fce097474b47bd802e03941b785a707660a7c3de85a7076635cc14f8ab3067e4bac402c8051fcd19c6303867090a7141406584bb033920669a092e70f450dbe633836e8f1f206453143ab889619f421c83ac86df039400b83ab045a0dbc314919286df18b42218017075608b4072873d04fe1e3c14981bb0c520dba425d2eb1ee10dbe39e948b10260d2c2078e2b16fa2ce45b38b8306de2b1a409caa304b6094478047bda5d63f9c1288f0c8757039400b84430756087614f873d04fe522c10e87bd0c52188c8c98841137e0d6c19f80cb0bb212144cb825d20264c9471c47bd8896182c5058ac701563aa472687bd1bc91f9e225860b14162b1c0558ea91c9a2abc74b421d84fe189ca4f9193043a2102338c0dd04f50eae207844b0e7a005ca45867d0886182c072862d082610e4338833f06961f9c715898d075a0eac9b090b88ce3104c31486ef0e7a0d8c0ea844b002e522c21c84130c520394221862d053e204c33e827f014a007430587e70f66500471583ad075614cc94e90cd1e3e00fc914867116be0b945d146718ce22e742668ad28ce31ca48d7867090332d5c1728b808fcf2c243f348139ee24bac3168ce8900b096c7ce47bd8a9e1d2c2b692e2845b09ac3bb8293048a08b4121478f8896522c13f867d045103963c780e50886500a3d9ca6b13da2924538951714c91e3e63380e48933294c4f2849f09322e423bbc26b24e91dd6065857b0ce91b7e00c819d0e391b7622288a486e70ad439c835b02aa31241b989b482071ce464d83632a160a0a001c43b0206000a36dc4030c351b0e2d38c2f186a257a31bc20b13a9168689183e1112a160c83290d08a87295c5428ca087f30c540ce4389a8964342162c7e10d0a232210fc34b11fd051e559827a81cb005c0a394032746087c489872b01ca0e242a184ef058a0fe22a1c1470712039410f89130e564e8ca018a710bae0fe61c1881307c2200c1d0885f24fe29921c4c0e5043e051c489801709424e8ca01872b07061ecc09b936110062b4c31b8b9c81cb051c10f93a3288a500c00b80e514de0e2434483f9053e0e0c277813726c2292453484cd25d63fba1fcca6f0d12244c9d1940314e20e0c395813726c2292453481ef06761b6a1c4c0e5028e087c9d194452806005c1fc829f070613bc09b936114920e2453443f9828e039410f8913288a500c00b829f263a29c42eb838325d63dda072c147043e244c9d194452806005c25080e502ca0fe414f838309de04dc9b08ad3173a13349758e2287f30a7c98e8bab0bae04dc56984d11c7e4bac2358e2681cb087c250814712264e8ca229403002e039414f838309de04dc9b08ad3173a0e262668385a5d63dca072cd531ae64c745d585d701c9087e10f8ba114d6051ca018017088a04dc9d386c2850349fc81e8aba843f29ac0a38ba327465114a018017043e0a04172834b0e662d7c429905f08ce1bba140c14714d64e8ca229403002e087c2778281058b173c15fc34b0ddd0a0609b8acf03d635cc5d08ba30e4e24d423780e521fe11142bc8577142602ac20a91d11c9246ec739421f9ae62e8449a8ba3263a2e942eb80e50d12059472240e5853e4bac7bb855f01c907962eb87230f99051e325814703ca22cc66a849f19b907960a38b7d14d6126465d41478b0e005c2228435028e079410f8a6d14ca23ac05586dd1491087e24a821f18722e4a10fc495002e051c61c8b85026e23ac0558aca83cb111400e84350b2e166c5d08b870be6031c39c948b159e487c5d294410696248c0f285e30dd1051e50989ed092a30e450740f18272273a036c98f1d01005e1fc806d14b201b459780f1028e01b45e780170766087c7038f8918e62cc4596879306020a0495d8f7d079a2fd2140c7271031087e0a3806d14fd083e265928b128a20d40e68825228903c60a3806d179e005c1d985871662) (ReplayFast.packedGroup 6 0x2e945cc85f50bae0a8a035c55f0a8e18b4001858702ba0f2c1478513092203bc1ce8cdf054201ac760451397262b2ca938b8e87972ddc5bf8539158d0eb622280e986fa18b4001821b21760a0c100826f02fa052c07481590416113421983f305190e764e9825d281103a6001862d040205f405d828304d61ce410580e886fb41dc0014373965a2c845948a03164a1bdc593436f8e22198c2e642f98b5e10a215ec20b007e02543e2823c80c704cc0968063051907065988b2105c62c7a072c49305c62d6a05dc62d01ca4f4c00182010e1a0d8c38980bb02fa052c4278d530aa604cc096828d22e2018a072c0bb0006213c100817d0296526c316821b0dba169a05dc62d0b4e35cc05d857304de0a0c21f86088177000c100821b0c5a154c427907713e604346b990bb017609f412280c906c61c241908133053103261ae89bf019502ee31685a707b2000c100817d0296086c203884f0aa641dc4f980bb021a0ecc2c38283057a03945968b3114062c8459481f501920b8c5dc40e58506226c420835d01964924050841d0382039215ec5a707b2080405d8d530aa604cc096828d0532075c0728f2484832e045ab82e31689086e0ec913c84230e9402f41d78bb62d220acc577136d040e313861d11e103a62cd814b03c601bc1468601048209ea072c23f014226441a840bb9ae615742f68c7721d1018e5f88350802f04cc001c0bb0c96039407480bb0006005c5968a59165e2cc427c872b00c62c942c689031f1238dc41a930f27520a4ca2c827d16462ccc58e8d190bea4f6c594406380062cb452c81f301d22cbc39584f901ca005c031930f05262c8c081945904fa2ccc58e8d190bea2ca432c922f23e1040e0018a5901d2039405d8b2d165e280ca448839102e20d440181030a41051e30386f101ba4f2a031c44500c5040e1c6939715762ca41d08b2680c7000c59680e9165e03945018a591c0e018c05d8f890b1616241d9872b002e0a7c10887930602040c1e68f7d16320e72081c0e507660eb400b40e98176192c225800304fe110c9d48b2d14b2280c9d38b31163a4d6c0629132817703a40a380bb0aba000c48c84450d8503a60eb8017028e03a405d944129220a0c2ae800312321b0c64185bf0b0e0f4c37885e302b2040a0ebc1470176005c0eb8147088a169a0ebd0ff0aea31dc2ae93d31ae6425498e82830e6643a423c81d703b21ae416d827b0492008461241478c4e02ea074c0030176189c2ae89190d86144c074410394f62a0452584d1020503a698e80e9268502ee0728587000602ec316814706ee2c945968a59165e07cc395851702b220e43f983cb08764ea20a3c0bb01ca086c21d80e50176086c07f862d0006161c0ac81468437000c00b829f27522adc7104159965a2cbc59381f322cd051e53d8a7d14ee1cac2f9861922e621a205dc00301ca161c5968a5903e618b459793951076219405d85f3023b10d4593410394f629f453b884713dd039607280030a250396a3280038006192c072855f00060dbca958ccd07b20396001864b023a005c1b7855d02060824361800301ca510464185bf076608b420a952b0b0e173c14f8ae90692178c15a94ed02aa22548138055086611143d9833f11b230640558acf0a7e2b22081c01701ca0dbc001811d082a5104a95855d0b0e173c08188f10c6e0d241d9873906960cfc3518667088a0a7c60c94ed0f1e0a0c13d89951dae051c30a80ab10d22b3c41e9488828f0a7c97595310cf1040ea20855d0046040c36185c1190504760728017028e08b48c9811d002e051c11680e52326039400b8147045a000c409952b28820dca0a3c0e5002e051c0ac889b12da09744d54159823a051e00b80e506de000c0a388412326226c1d98c2f13ce086c71c81591fb5086e14f91270aaa50dc12e879b259a3a5a0acc5772a561ce41ad877b0cce26da0a3c01701ca0a7c0a388cb1c41051e00b836f000603941be815909760ecc617829f005e051c128943705f23c343c98ed3219a2acc81c804504c60c2c10d82bd1e81051e1d98c2f1fb603fc2268283288210c419f814689770a7c25d878fa5d6388225dc29f02c63f9c7698251287e3c34070856686fb201417cc29f1195058e14f92ea82b30a7c7038f7125d603bc1d983b90b4615dc7be4003800610340b140038f7a03940018159088a0be4715843b1e150be600b80e506de2294001822d02b22ba442983ac84a711145314159802e000c11688a50f7a03940ac83b31c56409c8c09065056a25b4a008c9506fa094c1e28f0c82b3000c1b7828304e609c400b822d02c61ef407288db06960d6c1ae8349067e0eb40ac9123112a0e241f7867320ca032c4e582f9097642da1d6c29f10950df67548fbf04a63c62001c8a502c61ef41b780e5002e0df43c783b31c56244ca2c8349067e512c001843b07520eb400c801b26c2067248ad29d075233842bf82da9227516413e944b08760eb400c88ada4ae2ba23c7c78f06fa005c072836f0f7a22b4429d4590692214a3c7c37d002e03941b787bd02c622944568ae90b8209f4122844505261e3a1bec01701ca0dbc3de8163114a22b42e7829f0506236c1a58349067e30641be83b31c561134217843104f608cc60a858d11963f921bec15906fa10d446c87a101564e9c56788e9aa262b2246dc01701ca)) (q (ReplayFast.packedGroup 6 0x4cc1a8827d08760d742068411080216f4236861b0c1201ea039c06b0c96040c090800304021ccc141817d029602d400b86e10dca0074193907700d6086c85d828d029248940ac8afb00e608762068e2a82b30e0c10e414980061ccc100817d0296213c05a80170dc21b9483b806b043626649128159070609bc57241218206000c100817d029641dc05a806b0292040c05a8017064e000c100817d029641dc0358999081a04820a4c38307110486a258389135a22ca081c629016903a65af8ba305c62d3200bc003025a02d400180bb040243a442b83630e1252a40be814b027a086c0869077109e173c85d8017165a2cc455f8b2116522ccc0f7865b092613442a087f510720c8c0748817050611fc21d84452629005e001820102fa052c42780bb016a43a4a2588572952086c086907700d6040c14180e1088a26641d7801705323c945a98ac106762fa2081c003040205f40a5884f017602d4874944b045e215c1b1870d0e1252a4011821b021a41dc03590bb04f603a460e8103053a158492d82b90712106c62d88c8816b000c096806b0c9602d2072c3c71c3d02d607280b50006213c83b8121165a2cc45978abf16422ca40f78149140609f458e85f50e6e111459241498926522441c88370f861e040a48b33209a0d0c58f8b2305c64fc20a4c65b03de13440858b23067e266c58f412182920484001907705460a3c8c942a381fe05260908003040203941ae9077109e0c9c05a82a3209a0af48c98a3903ae24040a48ba315a6332c5d342bd8006086c85d9213012e23d4277893f00f6103c23642a3816a0a0c0908003040205f40a59077109e01ac10d82a302b2464a151c0b50506048400190770436484c04b82a30c0e1bc421a94748547048400180e5043601ac4279077040205f40a580b5050605641ae82a306a2103c2268895076612ea151c0032426025c100817d0296086c83b806b0826103c226861b043b11b4867807a82b34d141c18895219e09ea090c003040205f409e9077109e039419380b5043642ec0908b2d16622afc5908b290e5207bc32d849302b209f42e589bf2a4a145c89f8b2a82b3124c32d8729157e0c9c1418a030c26549441c8b2b102e11f4227815906861adc4ee415984020562090c0030416040c100817d027a41dc42780e5016a01ac10d812104fa08741a1935f048a261c064421d81ca000c10d806b016a213c83b820102fa04f41058103024210ec001820b0206086c100806b016a0394427907702fa04f4090821d17462b4c5d38b8b175607bc2f985d709a2456a10ec0030416040c035821d051f11149a2412184660d741008327050604840ac904d06860a3c5d18ad316c6285c5a88b7303ea02ac0c08287242e0692147c21d086a4d12090c20102422e8c5698ba716c631e450b8b8b03de02ac8cb8355018e2eac8f4834303022dca090c121043b28042d0899282b304cc098898b06a1048619381330262075c4c58351120204845d08b5f170e2dbc5cc872713010486249851281cb039405a806b000642ec100836321d21c241918121133205645988abf164a2ccc59186f506663efa0acc21d0005048621a80e5016a000c85d8201109e41dc1b190e90e3e1c24191812102b108764cc88128243000c090881282b32cb45988b2f164e2afc5908b33164613e42f981ef0cb613449da810a824304cc92d81d681cb000c0118103016a01ac100884f20ee43a40be8777027a03944cc8841165a2cc45978abf16422ca45928b330dea07bc32d84d11c6e404c76d900123fe00bc02385550ae217d432440e5800608040be814b027a43a483b884f0242008c0818233016a01ac21f828301ca2cb45988b2f157e2c845948b33140607d432d849309a216ec8ff8b23071a08fc1f080411239039611980231082150c099828d03ae08fc5f680e51829048609080030046040c05a806b040241dc0be899919c221045f54121846602d400190bb0402213c83b836321d21c7c3848121165a2cc45978b27157e2c845948b3309f217cc0f783550cb6124c26885bb248a509c8008b23107220d419087c3108a0a14366897324550486001820102fa052c83b884f0046040c05a884102660a340eb84450241052607282e316bd0486141823f24b5040e10d82bd012a07fc55340bb84021cf41b140b5887201ac3258003025a02d422580030402213c83b80bb08860dcc4cc91928177000c100827f0c46110c4cc844b20ee213c1b9817d0e7a0d8c4df80cb076242ec4d980b500d608745008103081643f405d8b09132e0a3c12e93ea820738ac3f340bba01e097475340b5887201ac3258003089602940358443081e080483b817d133233847158b7d1702282c5bb93af0c2501ae035862d0176000c05a8121088a040a090cc9b016b157410d801d0506080442794a902fa2754090407396fa2dfc563952716f501ae0ac8003054601cc871814f029201ac316837d0956241c098891707fa0ffc09880b508d90df62228158854703fc0acc06b0c5a02ec001821b05060804427817d0243052ca4d944104f503a6105823f0642048414c406b800642ec07481ff06fa0eb40ac862d01765104617821b00e6101c9e2877701c2082c2c394a90e7209f419389bf0196172c9d68245123e10cc1a1853d067e157c20e84d7099201ac5968ba11676) (ReplayFast.packedGroup 6 0x212c0f880ab11d10e16208822302720ac421a820f026e021c175829f13520ecc2e78385004e126c30488b707120e740fa86dd0a2a031c41d876d10ca250c93f80ab15a10e164a2802685630a0c208940f044604e446f8137041e0bac1af82b10a5e1a9436785c704f61b7c88088948563105421a820f0822088c09b82eb13520ac41c289150c134e8c24d87bd26c204bc51184a1274e2b3c5c38ba1174a02ac4614385826e009a158cae9004d088e208940f08da083c1af836105060bf4111826f0a0617042008415044a25b44cd886d182d08968ec81c5031a305a111c20f05fa1044a0783610506007411185eb12e21bac1128908844710444d4820f086a1054a07801d05060d7c23682fd044605141c2851b0766173ca25931d21a24d841588609075b2ccc55f863716610e162e78ae911990ac648a83731446128437b87ca853b2f745e984cf15b9088e09a8929204647640c5889d0445083e1c1800310f200ec03e805300ea013c88082b9053e1d24601806113520a0c20883b30b9e00742368137089e0a7460b843505261b3c98e8c1d0802186c4d0820f075a0e1415886e506e612841c443ad893624d41d6898f0dba2ea43e68b9a841f4c245ec8c33041d2686077894526110a7646f827b0e2e0b6c34c8c01053921e600187491806104400e846d114a254401d951b110601d402988570e16235c43c499b8bca12244fd8c16841f2f6c5f08a2117aa07d410749378c361adc9128c168c13286c49b86089333093c784437386e62c5458d84cb1621265e9fc898c926f2f644b78bb7126e2ef24cad30b1e49263e05591970e9a2e32013cb2109362cb455f8b3114b207b40134945853e251446c87a103e2263c47480ab25d63a0a474cacf11d22b424c7c39d0712544c0138c1905262d82466cb2f14b22cb44668b26875b0eb452446cb83ba078c365498d8d4a4f5a14ec29d0eb21a9442b498b9fae46ec76a498786720cd4599498186562c8a4b9cb53140a2d3c5a69197158125c635286cf0e6614320c5c18b038925be5e08ad709a22ef24b6c01118c5240e4818951826a0494015494b88ae4f6231bc64d0c6d0dce1b984d1099a319230ac5e30d4a1ccc30a494594de2e2c5d388cd174519e6088930b0cf20a5249fc25915fd24d65d18b5f05ca29aa182c54b060924ce2e093df2385118e23180ca924b048c3ac4921a686173248fd1090b824f7a48ccac1163e0cbc5a149178b82470c9dc806b27bd09de13b93b8922b2c14579460994e62efc5de8609176d244e1568fc8922301e403b802a921b3e4c7b143b187620b52483c1150529240e0c680a291e33ef415790108afb409c378857c91b7317471d48c9822623b245ec9712a663e720dbc1b7035e0a4203fc03b02f201fa45bc8cb1f3d22ce2b68910914b30ec236489b88da503c23248798d321192437ce29055237ea429cecb23763e62425ce4d23763a7a1bec1b506f9201617d85a68feb50ac7f447f3852a190c19143218d820c823f3d4ff15a51f0e4fa8a17250228121b9c37318d11ef65d58ba309a22b4a3d9cb8317022d145be9281158d143e45b850e8c2b18544cf44d98b8e1364297424b838a437412547b1832e0a323c7c2c905960c64a9f80ac8ef72eac19c8ad28e3f30f419c8af88afb06ec114857d00aa10ca37bc7b717851b965388a69099629aa36ec12f0e4a1cac63540d781ae2542352c70d0d49085e8938559042e4aac291452f8e1614ba366c55d18a106e60dc81b1015918de19c86368d97028c3e046c988f243fa361cf3305523e9233cc64324c50c660568319194919be2ad85590a9e3fca31bd42b1f491856389866e8b7b49f45d4448b829e122c38585bc8c1307cca8946018322130200fc401003d17ee2fd88bc852f08ac4d9845f03d1064e0c9829721b219020c9c3230326077c86c806a8bf70abc1528f568b9b17342edc2af054a3d522e6cfc305523cd22dec7110e2e267a2ddc671204e1bc22dac22b03d21ae41158229136607a400c801b10dd16869b9945d1fba0efc7f94599813a21e2231c5c9062e17ec231458b942e281c1718a048b131a243468eb484d307d4134415982b22c922bac9090dd115ce04c86c88a8f141490945418222143229fc96d0a7e379c1e08de28a7f0f0c1e38e988a73064485c452196be2d341708a6a8a2725bc12885b489cb05043d84149862e05221b7c66506dd12ee5558aa4880f055c203449b940e285c4f68a1308fb07cc013443f855e3de2203c0db28250e6e2cc839a8797172c20e43b183c62c0a1d6cad305ca2b0a1cecac906762e32199cb1f06662d4a1c4cacf06762e921bec125035a00040154373899e317a199c33b15810ba6a198f76857b134448642b1a5d63d7a151cb8114c6126c5bc428f9e4e0aa47bc422f93722d0210ec44b003a268438885cd084a0c7a10dc01b0dbd085617486cb0429056650580ab158d05262e486c482432dfc2eb8b82800748cc001410383d229e205acf951cf901ce785891480d7045414c401789ca1bba001c06b0006213c83b8017165a2ca43258b3109262c84099812d163e2afc17193d505622cca00bc003025a01ac039864b020602d400b8003209a1b84399820120ee213c03590bb088a266457d821d17022d5c5a282e30561040e00b800320ee02d410d884f0896215ca2586750402))) (q (q (ReplayFast.packedGroup 6 0xadc17582f7110a236c23ecb7d14c62e0423e8b5691b7500412c853e910b4ea437a89051c6d21f66ef8259160d21c686d841c90df2c845988a5908fa2cb23abced10eae3e8a436cff120260f0c7204071813e01c234ac5f50d29207e2e48246900b408c86e85d88f671c0496f477b9d96510c70747758dc61b842f1899e82b7016c0ad467585920c54056463d91ea512c43b4149884a0524065457f890215fc31e86748df71bec34847318aaa45ec8fa41a983522d1236fc57b075d1b0e2e6819393d2064a304c60915a51a5e88286968cdf0274a9f85c910e118fe046924c8bb7238c56344d98ab6424a25cc91910da260455f445f84fa1b3c8e1445d8046242441943fb8f5a24521d6c61512710c7e13989a2862b027418a93391949027e096809e85130bbc88391910e1618fc587836283ff0a941578e0283532c9419a8ac6832748fc43786df05520ed48df409f81fe040404f8002824712fc370936c813f0404224809e821f1dd4199409f8896027c2228804813f111404f841105de05c4087845d2052027c144813306b20d8417d85cf04fa112c070846d26c2113c091819303520cca0c9c6cf126619bc48c886d09722c92091d4010f661bac3558b7d158e2dfca748b7a821f027c208809f026204cc0ff812305120d6401180cf021e0d8413e82fb05de112c21d846d132e01ec28184d911d621f204fc445051204cc098812306b2027c0b882ef05f609f4011836103fe033c087845d2052064c23390c10d7e0fbc0ae844b08be0ccc361877b130e1dd4596849d158d06a6361877b0eea2cb424e83ac83271114099828903fe0574225843b083a1cc42e583fb15521bb418f845f0f762eca04fc131026607fc09183590046033c08782fb02e2027c17d82df0896111421d8193268a176c0d4409f8512112ca008445013e135c27789af103d027e144843b083a027c236481f95b22f245e38bc5130a549225cc53f103e12e41e083c31281207e5469404842f0aa410b47638fda258235fc70b0e221ba225cc76310de0f1c787448ba30209ec33893fc88bf500459281211f46386c94f8ed08353316c5a88b4d158206a45a4409f813e12e44a942d9a20e251c16c42d791ce2df2144c10105110a7616b829c8513000c096828887f3152c48142d7922625041de8934853b236c22f82a91bfe0efc7a4419383fe112c177827d06c2064a144c383089211ac098840d06b21bbc07f80f5026611a40bc812303fe112c08788f10512122c47482d71552201414e83f920360abc7e243f985f61bd216bc09d07f10a261448aa905ae027435f4289977a2ed424e828885af2aa404e8489033a0c6c442881f05ae2d4a40fc81f1f8a096c80c488583ce169a40fc2fb18b5122e0998131024611ac23480ff06b223c407a81ff081a1bbc011817902e217ec4a288850d7e2aa41c583fd091624ec487448b87160ff448784bf0a6630ac245881e8d7f4a5c86d82490d7e12fa4a2c0ff08960a7624b82fb100a1dd414e48f1881a1bbc42089450b9a23c424b88e9a0c223a24a2c6ef178225bc80790110da63ef24a0ce011c8524d680382a91e95244e1dd83c70dbf37f41548e3288bf0aa47a9429d8f5a0dcc24e829d18420f1c34289131c89064e36f845f03251fce3f9902892271a1412e8e908deb2cc437a8b24921b2ab479049038d0a193a36fc0ad022a1b7a2dec7ad0b7a233447148eba89619d224bcadf053909863d6837324f6125c62b8261189923a61fe84be91cf2dec2668ac691b32ccc2688b2c919b133c2688b9891873bfc1288fae916f0ca419b8b74915f261c55f489584a2398a3cfc79f0596535243cc7250a2d1f9e5958b2d09962cca3e1c2511df91cc639883fb13650c266a583088a9b153484d46c3a0521732232cc7f0d850516232801d028a1a6c34e87e712461a743e147e78b3a275a0a2c46505f611940a2872d18561f0e20883590dd5051631484110802512c42b87c308ca30ac0a2873929190516a07889b230e051428d90d08f870bdc23247b18122037a3bac987066e2b52359c6af19151a96281877488cb1194314836106b2007401384110bd61a9429786eb0b8e1acc4849115113511963148359004e04b4314931d06b2009c1af82ef05ea05e41f08857205211042088401082a0a0c2e783b3003a1f0c30d940f08da04c446f8465021e0e943d847c38f8621e44b987e710da02ac7334879875a2c7a3ddcb2316662c843dd8b3090db0cd41948ac490a7301c24a8c0e909713e427e84ff187d1f0e50c87c314251b2e365947e8d77408448145858196161435d47a197f20a323adc90d0556244a390c54f240a164a21fc2ab087d1bde39188c28d270b9c34946df813a30c20fcc19103f11b761a091d88c6f142436e461586864c8213bc5c504ed0fee04f83fa8bbf08344a044c78416260a25ac8e700390db61b684b48937082439043a38d76131a1cec4ff115d0e1624f89888017075400542b189ba1d6a116c0230bbd088e16f8992841f266474840278706007420882230272503c14182b104de10d4107836108da140c09b8087045a1704175829f1352098c1d985cf070a17ac29786cf0b8e151423283a308de18542c3839d004e126ca35863725d6214a31bc32f03462da45b78b7111d62822304cb9d099a2e8a24dd2eb13150e7646688d90f42) (ReplayFast.packedGroup 6 0x10442008063000600245a888a500ee01e4100813b06c61d6c38484c506e504ee5a8832706a2186c1b9813b03722afc4ff8b1716364bc458a41b98372290c5239285147906e60f680ab17aa2f6c92c8be0827739ec1568eb0801315842ae864b00060ecc298829f0266009c3a48c03067e0d6c88082b5072606749b0800881df07b405591488013192c0044063800603bc314807d0aba192c29685310ac201ec2088063004e1d24601835b007604ec1c9846d08b60cfc0ce4063829e000c1ea80770cd6352c385871104020d8c3d0806281df03bc2008411025210542b085310a5a000c03c8077281e1e8444d88df07ed03be314841107661574325807b00fa1584013800301de086445282b5053e00269d1800882d3093c77b40ef8aba15841d981690c9604a420a93a301de06e43438ead1dbe093c1358f1c83734054a978fe482d3192c9a180ef0fea50ac0b4412980fa4392004d2eb0011005604f80150c7501f605c8101000501ee03e80ff082201f42b08101000601ec236407d8c52158403e814508221054298852b03f6439439f844d08021bc4094805d06b249ac35d412986b207ec39f926b0ce2113203ec6290506105420880030dba14c40fd807d003201340288291182e06bc13d870d110501f601d807d02de04a2035c78f00d506863a992972479062e07c86468167013c0f181dd03f61784059837a82a7018400141278e4a0342089c83b039e45a2079c2072511033e394872517c101ee059836106b2008c00a82050896044c067846908ce07e444d818b00f614b400c898d11321072059c359040a03cc059818d01fb13c40e240f5826e0bf2079c01506b2008c09280cf04fa08143e0842101e604dc04f8c0505f903ce102801506b2008c09280cf0f8202b40c881ad0372242c1b0844b0cce51fc1d285f908d252343668c2f226102e61ac80418342049c0208015040a0b7c04f844b004611145318b7f0e562c645bc80f501fa03cc0ab80b90c7503d613e8041088a027c53181a108962dfc39582df16322de4093801501ea04ec548811302a6123c17e40f58082111421d8b770896068459c809f14c607cc0938b4516fe03d440a88d70dba05fc0c68b7b16ce040412186b1164a21f4729832913be05841ce41a1808211242228b7c824f0bdc07a873f024e027c2229402824f03d439f82eb00820b7c222896e81eb03d409b84e301ea0bdc2258127032f065c39593a4832f2e843938ba2824f03d415b8127034209f415981eb042e2b3c1078b6f032e2cb41c48733123e0eb210bc0f505ee068426482eb04960b7c04f821714922b0c0a088dc842f03d417b81a109920bac0f5817f013e21bc12c888a83d703d415b82f7002a049c0d082b300820b7c10b81eb04972b4c598833b09de2eaa10bcacf041e2dbc1a283891659083e1978b2c83d7081401180cf015a04f4264809f11ba094a0d0c0f505ee0adc14f804101c20684235846707de040414f92eb1f4a15643bd41a1813e4e8c235946c81eb13c400a8205013e03d207ec09f01e6002c07e41938bb20c6c33785c524e501061d9804108d211ac39f81a101fe064a0d0c09f0896500c24c8739291a32fca6d41938082103413e819306b221020c9c04108d61cfc16f809f089629645978b1d165a064c0f985f505e21cdc598404187660054102809f089601042d382f7034203d607a863a834303fc16f844b076601042d382f109ce064c25582f706b2008c13e8015040a027c0d0849903d62aa436684010d9507ae1d98c2f09e2092a0d0cae91082245c4a3404186c20d6413e83b3002a081416f809f08960404a0080ff01ea010417882eb0c761e9ca0188db165e2c7c5988b1d055e1a52020c015020203fc29f80f506b2500413e820505be027c02082f70c76139c12c8193813e112c52c8b2f16422cb40a0849f0341010616f809f05fa0acc09b940101fe236c1d9809f089629645978b21157e2cc437a8b1d03d6128c393865b10fe3d4c2fa86110da6085a00ac449002200fc01d827d06b225cc4568015088a0d84020800f013e500c24c82f10cce08a40c98b45026a06a434f844b01c230bc255824720522aa443e820f08ca1b3454594388327027c008803f04fa0d644b988ad088a500c1788499002a0104225819314d62974536872b026a292419a952526c229a20c9c011007e22b401d8041093e2d3409a8acf066a500461784ab048e40a455486cd032525ce222827d05be027c2258a59165e2c7459285f508922cb424f81f303421cdc0a08b3105e22c824b7c09f0896298c5bf8b5716fa05040d04963903e032a078c4f712c5005600a8011001e03c2456c8ad108125861e9933a92a729547384923924625824a3c4f712bd1b2638587670d9125161ac951a92771cb43b386a287ef0fdc0ca802a92732a347b849358e1a2eea466c935159e2e945c8845b119924d649a84d1099a2e5c22d8b9e926b2b2c56a845b057924cea4f84431ae524660428002922b15dc1e994d2922700cc109407f828a01fa1c8c02f0721238e27786ce8103238c040890f87b20512040c8e30c4a0bdc2d340138026006c040490385ea0212471c2f511c610340a2808481bf013406f48f580a601fa475c3c311d523c60f686f691d70ed471748e9859e08aa471c4150c520bd447188e7881a0512471c9a9081a)) (q (ReplayFast.packedGroup 6 0x39b48fa8f5d20d20dea05fc0411cda47d47ae80bf11ee0dea05fc01d000e3d6c0208e6d23ea3d742ae862d049e09647738f3b183a1b8c3708479098e02fc2a986c90d4502fe2ae862d121e168a020c0ff081e3d1447b8153046e3cea003c04101123d146d380071cda04ac7018153017e3cea0a9c25b036104ae07f812b05223d7412d831e825700e414f8f2503664b943c680f1812212c2003c04101123d1400383c11ea9001e02080891e8a09747ae82591e7600dc0038ec50a9e0dfc3ee9041017e380c1488f31236e3d5205fc0071d8a231c1ac8f308113103c736825d081a3d72020c54f11ee244c7a28015881e39b2003c0071eb6022400a87151c050056020820904e6001c7ad8579011202fc7ae905d04e2005473680ff0276024c11e40bf8c4e1574078894c8113000c05f8e6d000e3d6c020826b1dce0144044803906263d7483d825107660f74a2a8f44817f001c7ad804104d63b9c13181531c0601448a6906507ae1ed47a280891eba00ec83f907b0f520ecca394089800e3d6c8a685790c4e25343538154802b001c7ad804104d63b9c1318867053e0052003c0070256380c020826b1dce0864044822704a231cc3c99047071202fc7364227808209ac7738f5d044e093c12ac4151cd9089e0958e03008209ac773826318e61e4c823883f1e9e089c3ca90411eba001c798854f1a42347c2048e6d073a08e428f85b70b66164c176859081133cec15c8f25049a2c7a003c04104d63b9c003824d063d001e12a812b1c0601041358ee704c631cc3c99047060220fc0038f4d015e4e34044932903e247f2003c12b1c0601041358ee704c631cc3c99047107e3d3c11382551cda025c1388583264610047ae85af0472001c5eb80e1047909560958e030a9e01041358ee7049e244c3c9879b208e1f8c1c482551eb9089e1e283fd1e8904ae020826b1dce098c188812b1b6e39b4031907e82570c44028804104d63b9c1388263007641ec0958e6d0626089c16c82b88627010413882d91e490c46028854f008209ac773827104c63d741488f31007641ec1d983111e4a0b64736839d049e244c3c98795208e410411c851f0b261a347aa431180a201041358ee71eba0a44798803b20f60ecc2a7827104c6348468f822705720b64736839d049e244c3c98795208e410411c851f0b6e16cc2c8872105db1c9c34085a885b336ac07c81b30961089e79885871eaa192c113412b80660ecc2a7907f0f521f8c1bf83db1e8902be2a78c73077e12a2044c54f077e011c1c8404185b2380c0578f5b03763d340208c73271a1e540708088808301047368259049e04ac79d8ee706220c4c1ad835d02050b66028918f00764a942c0935902f2445a044d04101110956661837a825709741278f5d23863b9a044c0af1eb6153c0dd8f4d05060efc4ad40418112095409582b9007e01044b282eb06be26ca095c12b04aa01c6038894a84ab022410482551e4a06d40d689b30e3a0b34282895084ab022479d81b5035a259c773824d04aa0ae458f4255963e0bac4d9412b813e022479d80af1eb600fc0958965242643dc04b80911dce3d3c1268f55157e09542588e0284ab09342a78c730f261e5c823908f04aa3d7462c84191e8904ae08f803f1eb608240fb81ad02561c743e3802b012214143d781711eaa192c92d8f31044f1a345a8411f813e047c22b4089844e022404f8237837a43dc7738251036310547ae4089815e3d6c0d88e0319ce0a7c3a594350f263d14825840508d611a407f8f4f1eae3d443c68419095e02249268f5c8363463c6d592a506b206c2113c0af1eb6086405f8e031b6e463c6d592a5036314a40a682d8817f00fc0de832718e61e4c823904b01fe02fc87b80971dce3d3c96792e1107e22ec11340af815e39b431688d0815f08dc7018015231201642bc822b015e3d744a682ed19f902be0dd8f4d046e380c2bc822b05d60a7c84c879b0eba00bc0d88f30802b00bc1d38f5d015e06ec00a8f4d1e6247d43cd875d0363304c7aa40af874e3d741c48063a08e1e4c8fa4015919e0e9c7ae802f01c2417412e8555014a0e740578761208e0e248c4835900aa081403180ad036200521c4c26304d60e221cec08d01160e747a743a78af2189c2ae85a3074e0ecca1583d91e890e9e12c824f1e763b9c4be8c1d04d643ac8e1439d8e9e3b9a1c4d07f1dcd018e7368f3b04be3d5c36b81a300c62afc77381fb10090dee2068f4482f705ec60143738202240a1a2c94f0f690a460bc8290863f0d6479d4291a2a20404473400f8a360134007800b036a0a4207bc0390366225c07b8500863727840de825382ee05c42a3424b933e1b7a10bcbb1176a2f045de8a1b09ca29ca107d29d03765072103c023124507e6138849a83d701141c841b989161bc206cc7df054d01fe06c895080f700cc96a891280c74b0c8f18220801314a4295852d0a6215742b0862900f601f420a8009028a04a420885eb080226a422686f108da520403f835900c501fe37880dd06c20d7c05689d90ce2122c2dd93610d8a0c7a031c14508da520406e8607135245dc44d8481074e01fc1b0835f01961a7c0568aef06360a34031888482770d7c056406391b60fea004c00900fa18a400184011352113414188a70de100264d485eb0aba192c03d807d082a18a42b085310b9e) (q (ReplayFast.packedGroup 6 0x1fc43ce825d18e50bce1bb821389fe13ec27c8441086a084c62141d185e6173c38184ff09f6074437c84f90802110c2088445088210d46218c47109628d45e690c705ba2bf21f3c6c707f10f2e46a8396873f040463a42f3873e103420a80fb001210441e58557077232e465e83e719821894179875e87cf13f427c8685078212949b3854c8797002427d84fd09f232a46b68d71295620043fe879d104220b426a84d303461b1c6a1803307ce12941fd8d75078e0eec47e8c81079634a408088f487f7189461785ec87cf19dc3428d750c4a167a1e5cd5f079632b21cfc40d0802105407d8cb11ac6531c3ed830107ce36040e18c87000a0e7a1f3c035001236741628da50c4a3142162c4fd09f20b12179c7db0fc2412c41694c105e6327c3638c1c8797155c1dcd53b29550e7e27e84f90aae00d415387db0fc2412c41094ab1a5e36746c08689076a1292162c3c1058a1d02179c4fb09f2134a16ec45b0c0103ee07d8ddb081a35f416e8dad082a3324a55904b104d0b7607d84011bb5084e9b0884a81f70bcc6be80fb068a332207dc0fb0f26412ca5682dc838713fc27e804707720e6207dc0fb005e155410980ff007e070a179c39f081e332207dcc9901f633241798d7d073f102c1fe8dd1046e36b2179c0fb199212a407d91f5199103ee07d840f1af903ee07d82dd880636b207dc03901f613fc27d84fd0b5a0f9c3fc904b0fd21f6c95b83b32906163c6ca804300a20e7c2b88ce4838713fc27d84f904a2096c2018d031ab636b404381c30b5a067c6e894c307cd0b2e1859106848b091424585d90a6614ec0a689fc81cb38ac07283c111d5039607283bd07763892072c0e51fb105ae03481f1107220ec3bc876d02d6073c0f442c980024cea159c71d134d0a8e2eb915a83570fc4378412196fa2e0c5bf81ab14160a8c0908b6705662c94978813716890ace1a084c909960acc36d8b7a82430a8c5be81ab141607d45c18121014a0b2443c812d28050b263578b8116fe2df441b885d0dea0cc419288b9056619341a48b448567132426588d716f50a8e0d58a0b16fe2e0c5be85db232e2c920d5cb7d013e298c0f9940316fe2e0c31b86f50a2e20ec432827d083104865c18b7f02422ce48af8b24824309f45be8b830356176c0fd8a0b089a03745be81f5170606ac2ed86af16fe249c37a81210662496489c8b7b09920fc40c88601026a1bc4000845b08461f6409682a3016e512c75541ab89a207bc9229079035509de95e83ca840b2acc43841e983e246e2081d4a902660bcc33481e9040a040c94a8350840b1ce40a6911905e61c4c102410384021ce4a4784b304e606bc08141e984021ce40a6948f22320bcc18689b1015a07a41fd4205938e15020aad1530899052608882b302aa09dc34e82050abe118c0f3854102920b2416e420584ee171413793ad0409052634e82b303ce150435c82b3022205544bf85410f3e052213bc2b3022205541af8277022f0d8408b4277859219d42b985e504da09dc3158d72840b1a74159820b05960bc41af8205120e16541414117a05225fc310855281ab092412289d90022008406a81168b671cdc2c687b28b3b15cc54c43d1807a0f422c8c68518591606088803f0566045a2afccf704d600640d88962879f157c2bb83cf0b4515d620684c48ac30d5ca5492688a7f09ac4df835b06ba036c081453180fa0a0a28fc51f04b209747e7451f9d6e096c748450795a202ac597440988121b62272cf9d004a3f0213bc27712c504161b5808d020912a6254879a84530bc4114448f891e3c42267c6370a29131e7d686851f6113162228144895300d425443d180a60f4483d44a98fc60e0224dc2cd1365123e12d87c289174d7c064445f95b6175c3919140840b02e4102441991122ce2204c6f30df50dee2b583bb0b2508de2aa837a81b7077c11b40d381a6036a0dcc0dd03710a26100828887af14d41eb400b83be002a202c81f2331055638b815487f701549f643f786864d8a1cac1b50e1d0db61ca836c87df1674641422583f608921bec03f06f90f7626e89368643008c19043d78a5a30a218cc64306310efe011857481af04d406b43ad86524652039c0731a950e9e2b982468227044c933439d8bd624ec283413b8bd624244cf409d8bca4cc43bb809d059a04ea1c8c59b0c950e26953894286ff0ee440c437b811a47d445a85ad04ba01ec2678730868b097454640af808e00bc1c882130e861efc05781f10f261c9c93894a6863f079c001431382020d12188c3ff0de10a86150800685db011c3a292ba80bf017c3e742d990b62c4a08cc4d10231036e00e81d903c6024406d89510a8d07f639d81fc8597026413b881f03cd0a4604f801d0726247212ac18f0cf20c7211bc1dd12f108c61ac8002840b08141b1406b884a01aa113c22704ba096c72542279da2096472742198c6a0aa434288be839352445a741b18e221c2c0f488e882ab1c2c16584bc82a71ce41788230825702ec14140bfa18653d4624408985be000a020c559005e4bf200ac6d71665001e003879b0fc600543af8f44802b00540208f5d011215540038797211e1e4c82583fd08163d3c7ab808d20ae01ec267924c8083103412a8f45000e1e6c3f181c8800f001c7ad862d008239b48fa8f5d0aba02fc0958ee7183a104422f412b8082) (ReplayFast.packedGroup 6 0x1c7c5a84059829e0164246445d89a222a2212c3c70e35086e10490b3086a011a104c8a10aba082427780270b2e1172104d0e903b242cc30e86cd003d011e2f5804700fa178c4508733003a2564013404780fa4dba00dc07d04121ccc14182730036011c02885e30bd613a44d286e1081a11340a28c371142009a00dc21b0bc6006a10dc5830af21034274951880370a0c139826b04121ccc2f58545121210944d280190036086c1ac835f0dd6442426a871c84371ccc14182730a06546c27786cf0dd60d6c10d84012665135626e8a8889a709ac298409b81360a32254c07700f21f3a1d3c17102ee0e9a1cbc4a909a60e5a254c93909a612a450044d3881a085c20a8ef31cf2093c49c44a99f1603fc382825b0ace3d82162c2c510150e5e20583fd081e0e5a0d5c1ab0899129e1898002894b0d5c001422b845622c224dc14f23a5122e5d68bbd143646ac5df4463a17211e222cc0cb061e1432218c6370a2d106615a930a88130f5400142a1855a0a82043c457010e1d621eec3db22a101ee2aa825d00f50dbe07f8964863309cca234311804e1852159cb0127ea0aca133c181046a099a13bc72304ee21ec2048691111e1c0495042778e46218c44694dc845708040a782fb211223bc4e241b38076339c07c878d036603c2114cad1159227d4567821d83ea544a0f2cac1163e28145a78b5303ca2d2a10bc62900fa0a0c13785c1081a082c00485ed080210441ee8733042e01f431485c1001217b4001820b0ac2228461380271231085e3ba83fa83630c4422640fb97562d941718b5280b3027c00e906f2182014c44b80ec80af021407b80ba80ab110c225801d00aa00e404288970b1e1f1438c40558006015c20784130806111c221862d0c4618a439a844b003a0b7c02a878705ee0bec8eb83590dde158c02c836f043a161432080fb0a2616843a882af042d03ee3778b4516f62df45c184cb0bf50166314827f0e6a025413b90cd080a076c29d86671135015620984390c5a188c39a8629089609fc114835900aa06c417b91d706be19f402c86ef01961ddc11580fb0632116429c43fb88da140c44d405580aa1ec21c4c72907110fa61758c0480af10e422183e90032112c02b43e98e6a0fa499d87350d3d0fe61fc83c3078239021fccff1078e389a1f4c7110cce1b7a1e6cde904b637821d1c04d086504664728119147e1334522437b87464d3208ac37b0a1a008412181148797025492743b9828e0a0a1dac94527810ea62258530873f42442d2439995622a6a13cc2d304f10e5e7c38f8b1cf208dc7c1424384da090a1cad03329110e1e0968a9c86f709bc9af437782e205bc001402d805a16a218dc02d23d1074e01681d285e700b43aa42c5805a1dca153c02d1091084e016884483a3430c41941c3886202b207dc49b0e3a17da02dc1bd00460df202bc05b00ae08f2023c3df008d036603e844c808f15e43129448806300ec83d402d805a074406c8cc5006203ec0238cb508d631ec65e40d9881e00c2023c46900630b14179804701f60ddc2ab80310426070c15380d90fca1e7402041c3808e0ddc1628031042607440e18dcc81b303ec2ab82a70fc220b40e884fb09f203642698d3d0daa0c6c6ab437781f600b465481d11af2011c1bb42c5808e00b40e880fb058a32a46bc83779ae220a42018d628603013c0268394858b0c0402381d1058a373401b81c38386100c6d042c5858a074407d803701b23712162c1d101f60ddc64b8037058a37541ef80051a7a0ab4465437781f600dc06c4301808e00dc10942f385e603fc016839e85e7011c01682f3060103662ab80d885e700c4179430181fe32a2179c0ff042703ec2ab802d03a2331465e80d981b252ca0e1cbfd2959011e01681d101f6104c1ff8cc5196252b43fe8811296a52ea016c0fb005a1544023803529620a9c1dc87e1105a52cc0e18d9907fe36ca0e1c04701f600b423380350aa20a9c3f0882d29661f943ce87db208e4264479829f0552354468b889d0f4a0bfc8698cfa808f070c23481c3008e00b407d82131b3252d4407882b2966102c6d0421387fa070e0238d63005a03ec0e18d6918f60ffc6b841c387fe35c436894b3106220b4417879d10b221d484c88f324be148c14f8d4319de1e94685404781f600b427f93270ffa20b4a5981c31ae20f8c05281d109f613e44c884f109ae138c6308b0d188610e421d804717a5070e20584ff264e1ff441694b3102252d42348db2808f175c0558a40805b07440168d7907fa36a404681d1005a35e407d84ff09f60fa43fe8811296a11a46dc402d805a074407d8557006a371416283b91baa36a40e18d910a4a011c64b8db90786451a0e1c1d101f613f427c83b50e821f6c3f083011042070c2538c9702ba4542023c4ff09f614942bb842b192e0ea41e1845b184500b617983b303a203ec0168dc51af20f341ec8d911baa0e5c2a58685060221341bd402d85e60ecc07d84ff09fa084c1bb802d07b20f6c6c68c93008e0e643f587fb264e0ff46d2402d86ee0ecc27f84fd1abe35d41ef8c81008e0e643f8879d000600b41c383591a850dde1e683d31ae9084e1bb83cd04250dde07d82f306ee1a141d984ff09fa13e41e58d5f094a2074825932707fa36021e5c3770d0a0ecc27e84f907950dde1d98d6d079a0f6c6c38c8d072e))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc403f8509011e1ef45d58ad3024e2e9c2258a1702d709a492281cd030e20da093c08f175601fc569833b1661023e59881270a12023c5d3807f15a607bc0b584c90c12186c3d5917707c62e2c0c68a17013e4e8ca8985cf07ed0636055916b02ef45548fb416b824e023c5d3807f15a601f450b916f01560c9c19a8d5516a24134537831113c5049e39984ef00fe2b4c5b98b31011e2e9c28481270c121adc8b8807d142e374c59f816b171642fc1f8860701ba10cc0ea953f097e15ec2bf8435166201fc5698a17015614240478197127a2e048d7817705de29ba0bbc73306c625dc495416b811e2e9c03f8ad3166202ac399850909de049c30486b70e9a173c373412780fe2b4c598832f011e2e9c8b7832d142d032e25490ba811f112c50b807f15a62cc405581ef0a1210e45c591f70ed61e040478b9d0c12060c0d3408f8896285c03f8ad3166202ac21c8b8b23ee1da406385e90e5e1adc26e86ed064e0fdc5b9808f02d501fe03f8ba7024e32bc193873d0a7a522c0d7407f83e22eaca8d80b903e22eac1a684f50a5e546c399872b0c1607ec598893d050605dc0c6818f035a032c55485eb0dd601fc48440cb84de092435a80ca82ef24f40e280bd016e24a416f893d015a05dc3e08a6f16322e520f8c12d03e22cfc13e8a1703ea1cac5988a6f04be029437b91af171610d45c0425f83e22cfc13e8a1703ea2cc42eb860b0a120a2c15191590be62e2c21a825f17010a2e0fd84c909962e740c888d7026a0a420f8cb310bae457c4448b7310d2063c1a0883d03e2285c04f881514de13240f990a883e317d41b8892d014a132436e4127888604b4093416b84fe2cfa093c2df14de05ac5c0849f024d05ae2238ba2824f0e142258b81142e07c439e8447174605ac093851117560a2c304438588962e0450b84471746049c5d582358bd20ed20d7c135088e04b427881fb035e1cf45b981fb16620d8c17e827f180a2cfc9d182351e024af4402425fa806065c5d1928710761db41c2806904bd0e165368a6f0b1a298a1b6ca6d142a01a45bf4367a9462d1219dc33b03de13442eb82a30dfa462a184c45106d90c1601393c086031ccc30a91fb0dd106be0d7844b0523194411841f7879a097412c8e1a823f02dc0fb81ad023e0a4215ac0390796159c180802a84cf441c33686a8849b17142e481e684331ce40808085282e18b42558101010a11349c08101003a510435181cb087a4b4410c843282ef05c40bb80ac84330ff41ff83f1113508363968767019505a639687671201023e84187c904cd011e859804680bb00d410b8542806b023c49f896b1472103455c808f049a093c77a855b006a531c3ed904b00ba05a410685ab0a7616fc777808d260a0fb477884ad269a0e5c23783c10d0a52f42658304841b531c3ee90410fc221cc1278629072e002410c83c10d0a0e142f68ee30f161b84371820d17be3ae202ec4011dde0234a6387e110e61f6c406904b0c520e5c02e8ef1260a12bc55e86330b5611547718db508e2083437086e3073a0f4c776405d88023bbc82583090b5614ec1f683eb056a12b420f8635269a017477143098aba36d436386e10dc6148c23c93c71dc50ad62008eef2096156c1b3862907da0fac3c884ad083e159415a867721fd0ad62ad88bf0c9e0aa43638ee310ae4d4c02ec2b508320c2494e805d12c10e1631883e710ad09362088a38811f28e42088a391ca2103473d84011cea023c2dc83850fb61f84439904b07da0fac1c391f3095a107c73b864526a6093473782b508320c2494e84091e150e1e7388e810aae0d9c73286350f2215941328e711d02155c9548677129a01b21c2c75f1ce1083e39e827f0a7a083a196c27d0a610b3e1678307860e0ea4501430784fa280a167c725058f01a4130d36b10761db412fc1e9039e0e12101c6af050e0cb418341bb830248da0c9d467049a096472f414f83760d641b0835f059a0b3c163814f0a62110c22382ef05e24ffc409414f84d6064c4b3412b813e04aa01ec03d02f20f7201ec14f0406192c1ed840d08d61bbc0a7820312d211a401e80230efe006402988ed17162eac5ca8b81071e3ec47d786d11f55053e1ed803d04be0ff40a7425f881a008c1c58603153e10b420583d7086e10ec2ff85fd085e1c3438b846929962734243825f1f8a3efc1c3826084bf11a412f85bd025a021212fcfc91f563ef412f85911f6d02567e58e8d1f6a08dc7e2402b804643dc04a81ad036a177c015896704da043212fcfbd07763eaa0d8c10100b202120a5cc2104b6324202cc0bb2166027c226820106c61c340a5817d007601640a7c25f20f501660968201017642cc04f844d295210ac1b1870b24624d1402c414ba16602ec04f844d004604c43e283f30296053c0f180bb2166027c226820106c61c3421983af0a6a52a40d8814f029a04cc4ca841a84bf014c1d141b1825a0166a5480bb0006169c02c820106c61c3485988a1013e0a0c44b924f089a037424681b1035610cc00f83fd117a52941db84970b7a097c809448d813e229c001405980b2123404f8003112e05649278e8880b308041b1870b216652a402c9344891b04cca5488a1091a08041b1870b017642cca5488a109f2027c02c84d489f32fcc571833b176913565c1864d06722bd44fc8af10bb62bdc249868e891b) (ReplayFast.packedGroup 6 0x7d4568850709a21f34929889117362e2490c8b70805301f425a8029014e05145a784ef0d9e2dc4597832901a211cc1a6812506da02144b888aa814f029c1c184c51275034601484ef0d9e2dc45688181028a2d3c597832924662e8403e8a15096a03442668b9b056205a4404836d01dd034603e8a150a0e2b44597832903ea45947c287810fa220dc0a9851516c21bcc0dd4029805229b4826807d005229b40cb812d15a228545a784ef01a20e0c0838b7103020414597835900060184077410580fa0412083c343020e22820cbc02914da04b40148a6d00fa48cc03f8ba116fe12748268b4f142a065c94388370f0207d456880d10a0e0e240e681a481a30cd4597402980fa13bc014838301a253cc1a58105820a1bba068c029070613bc0688211098a0afa108d233174201fc250839681a301f40ae802901a228542838b2f15a248cc5d0807f09422d3c19a839724662e8403e815d00520344568807f0942065c50a81f5020e2dc40c081a520f24a1a068c34d060900a69198ba1032e2dfc03e8a1501a246bc0148506840f17cc395842683fb17242cc41f990822acc40941f180ee027c00e80ec8043000c03c81f1000601dc03c8103003a4534a20802083e3000c081873900ee07c400e94f500431d64010828c83e3453405f41d18422192a0e1c1b5030506fe131834f0b3a09ea0dbc03b26b206dc28d41b584ba22520c1c1b50626059c0c18004836b06d407c8183037b163c44b804f0e3106d675b8ff5202e06d480e83c10d1650ac3ee851f049e4104791853f1dc246dc1ac8f96836b060c3168290835b24bc24d4183835a3e5c0bc8182835b0b7c1ef816683070f6c7fa810107664bac14f912f00020ecc1ed8ff506b2147ca15416784460556325807e82a3192c5a841458e0e0d2c17b84ef11fe08240e8414380021b72083c4ef11ce0fda082c145043503fe8a8800281eb0b9c03f40e186b2033600088d6813705f403b809a81531b0418f40a789de1fb4a4240698e720bec0f8400d89ae13bc0064065818a03fa006cb2b157e2cb459987250d5a252455f8b33001a0c1c596806524a60472032c4c9165a07bc3928515106a20949c7883b10ca200c0068307019a2ca405480a7088610d45978b27157649fc1f285d30611003618380cd16521ab45968725030607bc2648b250922145425b8839106a0f8c40b8825271e114c0348a5901ea143c05480a7164a2cb428a883b0eda12441f18839102e03d407580650a1e0384006841f0476113407fc27f1639003648d800d10022c9c08283eb087216c44968b2e81eb073c06280c7163a2c9c378838d08fe467432c8b21020601fa034c1ef0e4a145441c87790922050c0348166819b2cb439281ef09920ffc28a883b0eda033407f843b086a280c07a80ea81ff07bc3928515106a20949c7844f107621943b6880303061ab425b891b164e0f9418380e101d603d41d9905f08862c8459783551576041c93f88470ade197432d85d3108503d641a8825271e113c39281ef01ea4ea403f813328322c7a066c0ff164e031c0668a0304fa2c7207fc1ef0e4a145441a8825271e113c21d8439086a280c5978b25018a2c74378838d01ea01fc37a849d0792456434780e30da645b207acb25140653ac48c8a5905be0342072c72d09ea1a7c3b390fc81a7027c12940af951e29342688a948057131c34280af1c39000607f80b7037a008c1be80d30886103c0df81fd005600040da81ad025a062c072812d05be04dc17e8d4b00fe2df4531922d16f1034e0158001016e06d40d6812d031606f401181bf007e1cfc09b837d05fa016c0a880d3015900ae0da81ad025a062c00081bf25220154015815500b7113420783e0805702dc02d4001816e06f401181ad036a00fc015869b00021a643e083d303860b22000c0f50056000420780b7037a008c0df81ad026e11b41be81f90b9a100c41141f980aa4a442078587004607e41d9890f0b36165c103840310ee194c60d41f9889a100c378848a82ab100c378853081eb06f401180b7005606fc01f869b00024a4407a83d30d3204b496e40f5837a008c096803f11260df434c402b816e06f401181ad036a00fc316802b02a202b4092803f11be14c2015c12d01e9000631680b7007e105420781b5035a04b40c581bd004606fc0fc80011266179418a80ac80030934559869d007e100c05b81bd035a06d40158149091217940008321086605520fcc0230976204c24785310786098c0fc873f0ce211341e9832d05ee34d426c820704aa0bb41cc84bb06fe22dc461432d865a24a4056432d825a0c560a880f48623248458f42eda5d6123a16dc02111910b4e06081cd113e09ea148c2110b4d099e13382da851713947444223a196088c1cb426988860eaa10cc25b286106ee19581ba84230f7c10c419b8672066a0abc157042102762e0809c84cb008c3b1425f81f242d2121c34717a1026604c824284930404a4140db83aa036a0bdc0f902f506be0ef81ae801700fc005420b80fa4e0209dc5e3027505ce1b482ec8247048c26040b382e602ca0f8c39100dd03de07c80f6835f075418a41a784161e820c3c4bd05a61162093c3751471023e1ac82a104c901fe03f8ba3011e13ac569408f80fe2e8c0478447174d023e03f8ba309d22eac5988449086e285ca888b8a80ff)) (q (ReplayFast.packedGroup 6 0x72617d84a70c9506ee343807e83732cb42eb8ba4833b12b49c582bd099a2b520cbc58d00fd064e2f4844500d6086a084c10903c105ee07c82b482930e0c3d6410590a62a5206ac46b0ddd02e60bd9200815f0d6401140a9856e020204fd16b247642f2041c03b02ea027ca16812d0a32020c1a1806f03560a0a04ec72d0139020e0ba817921d101be0098501112e0672011c02329521292011c06f082601bc271806f08ce0614a9a94a905ee25b4316806f0a6201f41ab806b030a008c0068aa903ee2104126814901aa09bc18094d5015204140f28e6708ca0f0c0ac406f8c5a064ca54806f05ee0614a07811900d61bbc34d8739083a170c04181fb00d203340e2846329f610d42d140838e7201bc34d818529520bdca07811900d610742e182f108da1d4c1ab80230a3625b448a8083190a255c23088988107046405c873f00d61bbc22680af0105064ea54806f05ee0614a07811905e211b43a9873f00d61bbc1ab80230a5214b42cd807d089a02bc44d8365080e107421583f312a2020e04185fb0d861eb208cc00127b102be03580cd07e24f6420e406f830a1ce48598c9b06c6072c0ea862d00de166c226952b288245f41fd406f8e720d8c0ea81850046072ca9594410d4601bc23683fb08f2198c1fa837a81070d9c0fb8083015e1f2c3d6811905b21cac130418588161cfc1ec807d07fa18b42268531079e1bc2008c01900224d620b8c813219a210209dc813257a2102098c5f3208a460a083c28705861e1204ed4410d4654ac10690fc81030004069807080d748cc2ba81710c5204c403e801d050602741b0835f06b2098c138827301021054226806b081a100400f81b90afa160c33982cd05de0bc409d80ad010a215c4e4818510fa064c1b385db08ca0cd41e28159020d061604293a90dea2504469417180fa18a41ac841508220a0c20684c5089a19c411285c10102002460e86cf01a903165d78bc714ea28745e580c503e644cc43c41318c4e13dc03e801d026205c41f786cd128e079c35c86a7077211320b8c5750b4d04c62ae861d098a105c1ac898c821f043ca24861d0cca25d4104410f803a1cb43b386a080bf546c1da823506be0bc4141834d09da13d422684150802178c93585ba805718a409682f50402027c0b8854706b2043c5548abf02f2110c13f873d05de0bec16f81970392153c02f9027052e061458f829d0b9a2f245e583390055017e17a8131025a080404f81710a8e0d640878aa9032e072417d82ef0e7a110c0bc81bb003a2c7c0e99029246a04444bf87530d7a479c3f985fd1036017a0e9c5cd00fe2c9434283c703fe38720e4c2f5025a080404f81710a8e0d640878aa902f2110c17782fb163e072430a86ef246a11ac2e6894108ca0f0c59241c9963e01fc082939d166506ee299852b0a760efc8148b1f20aa1eea087c12d0402027c0b8854702f20bd4221827f06b21cf417782fb074e176429d949f03b640a435f81c9021e06ec61041c9963e173403f8b252466127459641bb908207dc28f83c72941069621c88f8832f110c17d94e4830b09fc39e82ef040204b42da416b8c06007a0b4c2e7072d051607c83ca824b0f7c1484107811e399a082c333021e22ba060c0c100520d64221844b12310306273802903f61cd469a8caf04fe0154060880509e6110c0538105108218b4a468498820b1cd4313861f23861704615897f24e5030601484e70c52015422193c11552029e5968a5916660b3c592406983f6000486e4029a4662e8403e8a1500522ea403480d1165d01a6034813715a101a6568806900fe2d3c05382e7025a29b2053cb2f00522ea45a7833700d201fc3269233174201f450a81f5014e29b4250869309962e6c4ce811b16c248445c940a7825a2b42034cb2f00522ea49198ba100fa285405380d115a2041406081cd020e2e24226806900c2000c00084f111c21b7486d8374818301f450a9233174200a45d48b2f01a22b4406081071712113409b8b4f09e207d40348061025a000c53682f116c20d540a0831b03a602943e886dd04062dc2034d233174200a45d4872500fa28540fa84b52102142c3b6883b25162e6c864819100d204d49149462820f01f450a9233174200a45d48b2f01a22b4421a84f100522ea403e8a1524662e840fa8b7f020e03ac3b6883b251621e45cd849117260fc416e410780fa04b41b640c180522cbc03e8a1524662e845d480d115a2041427881cf018a031c59e8b890c0e03042658b9b22ee0fc484f843503562dc430086ab16fe0e34227845b17264604248847b0fa60b4a060c07d142a031c5c480c5167a181c0608029165e48cc5d08ba901a22b4408284f10e4a07d428a88350f9207ec0838b9b032245dc1f8909f015a10d40d58b710c021aac241918105a5041e9198ba100522ea4392807d142a07d428a8835104a1f240638b89018a2cf40688ad109e212d492c917f07c61bc408386dd16e209448ca4107816e0df2068c4d102d5029e5978029175201f450a9233174207d42e780a701a22e6c92c810597520cdc0e440d18b9e029c014807d142a48cc5d081f5219217b44af838b030a2e4c0688b89020a1db4840812d06da13141c8410580522ea403e8a1524662e840fa883b10f2125432582fb14d90346615909e814f2cbc9198ba100522ea4392807d142a) (q (ReplayFast.packedGroup 6 0x1092094c0010b01034e09680d280db01b49e04123808e0992077c12d04a5037e0368806819701b49d840bb8306391204ac06d02a101ce01580ba80df26a4004406d89da0022029c2d104f1011e2208008803707bc0f6820e8013006c0298383008e18a420881cb0012503c09993d7027201b43ac853080db4d4404a404b872a250a023c047086a014a023c01b0c5201ac1a58209008d00d61ae8273030d009e10b8034803f2d1c10c821d1699006e00f801b00d60f7c001401f803618a42d389a90036007c035952b28820c7a00dc1290196025403582170802105431484350076009c0db806f2896181400d8924804f18a4035864b00e63c94013804b0326037c5a8812d17660964036406f80d6103401d83d500e601bc8328851036e0a743ac8717246101be314835b001210440378123050606640ef819103e21bfa037c62908820d74193841508221034035864b00e6226c1fd8857063209d401d81e7036e238c13d84b102fe03bc0a9803500de2afa0a9c64b0542075a077c441086a0184035864b0c52173c1cb81c104c203bc11440cb9352014a039c07302220a6414a862911c6215a039c0730c52032c035800302a606dc01340cb8c5201ac427814d040201e40888531086a237c05682890196006c42b829a80e7014c035840d0802104421b80730ca9014e0358003003f0afc096862901b206c4029801f0c52215c208835106ba45dc14b840d001211b444d89cb090205aa029c133057d007e31480d9025206c437086e30bc617ac00f860700a6092a15fc06b01fd06c603581b080db01b42c489ba8107020c8a842bd899645d2042c08517050aee16392b2803f181c06e801e8083172c02042b98f6e2d3215ac6290c163ddc77582f91ce1049601c935880fb18b4092401d803a244200fc07d003d074e03e81d283cb00740f242b180fa4dea065c01d019505ae03e801d02d5027600e809c821f01f4087405f80fa017a02dc07d00b50a7600e82da8137007404d41ad803a06b2072c01d01c90a5e00e843c85230074254408780fa021a104c07d041106ae03e81aa845301f411440d7803a035a11ec07d0479092e00e824a802701f4009428d803a0a32141c01d0c7909f600e895084f700741d8402780fa009a138c07d08ad056603e815884c301f42c5425580fa151a129c07d1911094603e867c849f01f4543424d80fa1d22123c07d138103b600e80ec848b01f49d4424380fa4e9a11dc01d084508de00e8392846b01f4513422d80fa28ca112c07d1449088e03e8a2a843701f44f8421980fa2812108c07d13e9083e03e8a1e841b01f4504420380fa28320ffc07d1415070e03e8a28837f01f451841bd80fa284a0ddc07d13d906d603e89f6833b01f450c417d80fa284200ec07d003905ce0ce8b9f057a2e620b6c1731c1e05b42068e1a82db05cc70783fd1c2605b46f0817d046e385a0bec1730816383a0b9c16d151a07dc0e5887c82db05b414f8081000505b6465840f1c1d005e3168016817f06d42f3406f964601fc5958b2d163e11d45944017802e00aca8d82010c521854397844b000600ec221890100dd005e3118629043e09fc3148615029e1cbc2a080bf046227ac1168a97002e09fc314800304620bf455483e90621053e277814e82ab097c001414f8c52110c37780f7000618a41ac86ee818b00ac17e4069888e2c94062806905be08040a6805702f9031603e806905be2462042c07d14162b1c5be80d1164901a60aa812d018a055403e891902da02141ac827f07d213c403440859232021439e88a30c522a740b9836706b2053c19b83291706090c5b3414f857618a43058fc104fe18b47df85490376053c42041bb9f7e2ad4767417381920d6470a416d82da2f1a064c62904b638e2062c1550e7a228c03e823505e2040c064820f04fe4ea444980c482ab0554081817281930bc402a80350cd21cf413f86230966032454b83170f0505ce0aa82f101fd05565be8155158d044e089935a82ab01f45058155280605540b680ab03de05cc550861310761db48e6827f150505ce03f935b10761db48e6827f167105b603e890514ea2f249d4872902d9055603e802b040202ec13f8155164a08040a6802b0a8e00d20aac14d0a7e0b2c2ec4151868e1bba00fc629086e007a080c25b04b23a6a07cc08d02e5025603580028083186c2028a97244500de04a8fa1006e02940208f6500d63f2c10c8a8c812b00dc05280411eca01ac20583fd012900de7468037081e3e8201bc41300823d94035803680830b7c02040df857225a40a84075807603e40de807526b204b40b781750a8d01064b48154806f3f2c7e2807d1f9a1b443af87e5006e1e7406f8f0521ee05ec0008e1900823d9206fc39f0701036e09680bf888602fa02bc0bf0c5a037c2258013112e040402b801d0c5209fc100890d01b60e4a06fc0bf0202037c225803b02ea06fa06fcc6701be06ec02b8629038506fe280827f01b504561858114820302ec05f403180a200c206fc057006a07443148543017e112c44b84390c5e09fc100824501be036c12390430f5e2c2a05fc44b0109015e2258056804300ec83d807f26b20404a7a8739017e05d40b7802104da06fa0f3c12d036d07960c881352451078605288fa83b714747f583c5289d074e5198a2f099628b20e5c06b042d) (ReplayFast.packedGroup 6 0x175c5a6802b066201545a8801f969a2974250801e80ab07d402a82a30be62d1a02acca30992132c066814317c5013602b84f1009a175c02b8b4d0e5601540968063016e09648ba40b7969a0aeca034063969a00247579407235e4aca02ac04d00ca107c5a68009014a103c201805509962d2a02ac5d70e5607d41519159201623ec6aa8fed0be2030c83a8cc2809b019402b800907e2015405b81fb0099015626f819100a9015e5608b4d232e2d4a015cb4d064e00ac0cf80290676015c116835122de13242668c0d22ee186c5ff83e30319015e014802b064e2d3402b821922de13345a5405784322d340158327005245bc00486b706ba1324373402b8056018c1ac805383ce000a026d09f0e26137c0c8918d07e204d40ca8056805700ac1ac8ac12a362d4a015c04d00560c9c5a686c70bae496410c91750992014c573917706a1014e096805280af035c11d843280a700ac21a835901fd01365a681f5043100ae1ae8359064e2d340158053038606d439585f32a360d04116823515b60d4c357886910be218422f8213107a1f2442e84c903a6195c45c8191009a4e540e381f3251a086c0758285222e197c112404d8cae19ec3518b50805700ac5608b470052013405280c7169a1cac0c883592a360d7400484df025a01541f182070c2e04c42c385d7169a2a5408284a10d062d4202ac4c108d21072026c02906b2546c5a681f50dee2d4a015cb4d03ea0d6419380ed1582546c067805700aa00ac02686af0312031c392928b0996496441a88fb04ae4952067cb4d019e2ffc15e8bf6819f17cc0818869019e2b6c6064103969a1cac0fa8009107a1dbc3eb85170a2a47dc8408abb22d6132405283bd07c62384a0340cf818e17cc5a6872b03ea1f444348adb24fe18644bd8be70baa17441a981890d6246543fb82a704ae18e42b480cf023e0c6c293867f08ee0b0433040ed864e0d041a1806315ce274457640eb8436126c111400f801e000a06fc00f22a1036e3c4897e804f02bca72400f8766036c0078061004e0d14a1592eb04b60a7c03a81b71cdd003e1d98061004e011c95b87e50f3a036c7cb816300764d640db8f67001e23cc73f40db80c2009c0ba816f00ee011c1d9828d01b6141451c942a81b701dc0d340d983f60d3427083ff01be1ad4201843528ed033e026822d181e54dc5ff40c99706175c01440c587e20192060c1970051020e5b38ac706562d1200ac015010500a600a802880b7005402d40bd802a2cba058c0150861028600a81aa81270054114408d802a0482045c015099d01ee00a863680e700540974069802a134a032c01501b1018e00a8aea80af00545f24055802a2fea029c015037d013600a8c10805700546054017802a14c2003c2a5000d00562218017002a015200bc003002b005c1b9802b00a6013422380150c520d64316886f0296013c23e405385d6005e00b805300ab018402b804d088e01fc5928307165a1274394850b08722c9a029c003002f0d640298069002e0054314862d029601cc8a8804e802f111c00b8073014d014e00b8073009a031422380150c5208bc2a180a6809b01341ac8053041600ac00b8447002a18a430580c1010a029c027814a80a702bc026c003088e454402b827f0456040c0d24015809a18b400a4041856e046200ac00306b2014c2218015048a111c02a940304fe104c223840f0886000c0a78629102605c409d80410a66050c0b9808504d2076a00ac44700aa103c2218053029e18a4118816d00f601944828063002a38e2032c62900c901ee22380550886014c034847c80cb096c1fc80c880c7053c0528b2d060e019406788fa80a700ac001404f83ee0f1c420404d81b6110c02940438006010c092804d009e004411e4043817a010a029d4d72401010e00192010006024c0784027804e00ce03e8002804f054c00180eb0086054c001806f1eee009c6c580a50066018c03d8eeb0116098c02988668117022c03dc05104d614fc996812b0021018e031800302a601bc7bb8f6d0b5a009c6c58ec7122601ec18384290f2607b43059039209614c4993826326824872031c1530006100c0468eeb00c6022e15a853080c701bc7bb85af080639c4045802704c6018c11c40538b5e022c1318239208e21543d48765053e02c4110819f0d8e0ce47af835106ba0d6c187830d00a60aca046c153080639c402193371ebe0ffc7b981a302d5010e0a98003011a00ec2018e711e4e01bc7bb80271b163dd40c187930f2e423c14781770f72100c738804304c6172c77585af1ef20de40bd40438066219c775874f21b6028476382ff0c92042402180ed1edd060e03791f51eed02360a98003011a03ae03a8e70811b054c001806f1eee3db42d6836b1e4e009c6c58f751a4e00cc04691f50f261e6c3cb904b0eca423c993863f01624cac84b85dd018e1ab40f680eb0c1e183490e8769042615ac31c879082f70ffc7b941778ad609247b5416b82a6000c0378f770dae009c6c589130f321f5421f833c804f05ac20a802682d7254c0bd82e882a7000c1ed846b07a24544234950f0e7e0f6c1cb83130c964d1204fc09f07c607844704151a06a4e5438086968247163439384a3024621ac44094952589048e3b8877d03d2073c925411f82ee2aea087c12311fe01ac314810e817b02f408f41398d0a)))) (q (q (ReplayFast.packedGroup 6 0x6ec01c8045009200e40048a590062005409b951b069a13d4065809505fa1ad482993a303f1005600a8137003d00560148a5914e2175c0248015007229ac02e81bb25e21b940f284352746544c5324049807229ac0dd80290092524400f8a590066039453892f100221b92024c1bb00720116524802114b100e652c8441004d008600580390042006401383b3015600c400481ed002e000c13182df06b2210411381f7008a0124498814b005201442b68cd701a21e8c81c8b8d0fde213418181390b26046c3a34049806200241ac8227008a21040c2803309b2016c1d9802900a201fc25085368043008401cc435004d00860308027076602ac018800903da00a401c83d50042455c2eb86f70092393a010c02100322e9201cc0290042018400c80ab03da067c020803924020dbc0488055183e312c1a98181018e0c6c09e80ad0402097a02ac0ab01ce1dbc4348031033e2b6c00b85ef010d01460288ba48043018400c8027015607b407380d10eda20ec010807b0162022c9d5819f099201fc5cf8493094223345cb8a712a1e0e9403c81ac8043009c33b803300aa005c03b82fb0041015601380610156039c3b6883b01a200640cf83d500523554a448173159a116ca6d4019815600240cf87330c2a015403286e900162aa4180809903fa00642588c6e80cb002430a834b003e0d64005803b011e48d40328a9080e300cc021405584620152034c38d07c10196018814d04cd017e02f8fc080c713a400480d480bf0d241ac8169003d00ce057803280bb07d40f981ba80b31d4c0d0846d0292072400d402f84ce48d200ec027164a006e9198012802b009c52c401380fe0174009801d0766009c05e8abf00362f3c2d98015024629ea00ec3b329ca01fc017801322a2007402e8009004e087c55f800d11b238f200ec0130766009c122401380ba01fc1d98027002600a455f8b2d003616ca00ac0bd157e006c2d9820e8027022416f820100ba01fc1d994d70026005411b801d00e605fc0ef8059064e04cc00f828905c603a407d845d1585017609683b322a201fc01794e5004e24141228e3680af134402b404b83ea012c07c815080a710d45c64051837a02ac37b8435170d009e013801680930e6c750403f80de00c43ab4027804e00fc0178051000a19dca728359006e01bc024825b10d9012601f80270cee5394017805106b2103c0244051a46600c403180ff04da017c00180f7004e00fc017806f0cee5394647849d00a601440b34053807e009c037867729ca00bc02f800301ee323c24e80b500620d2c14480e880a306e4014403f807e0324037821f007e03242748b7d03fe019430380310ce21ccc01480270cee0144a8d81a9158e45bc26482d70d6e171c85f80c501424ccc24281af230a0b543524051807e03241ac806f11fd00fe013867700a6017401f806906c201441ac806f025a06a40ac800b1d1d01a603780ff0006016407b8e7f025a056202ec05300ba009c33b836105ea0146a0187a709d20142029c053003e00a4037803103fe01a4274873300ca2df43389489046620d43e4890111c62dec1d68b6680d3014c01f801f004e00a4393867717060cdc3268277011a10dc5bb927f10c62304430403f804e19dc018824117de0a2406e806509d213ac01f405380a60b7c02ec05d209a03fa02ec05d00bf016407f405d869201440424053809e2e0c037839706b23f04420833100822d9a027c06f043d0126037814a805f19dc060402780fe009c1ac864b00fa08c4013c02700fe082ca5480fe804f01240378027005e002c0fb884107860402017c40f00fe0124037804f0046052a013c04900de05b4029802f081e013c4208037004e147c02e8559055a059410a405380fe012401194008093012403f807100be2e0c00b949104c6007c19b806900a6328a034c02704160d64034407180fe02140878359002a000a034c06f0062043c01b816d01923b443c5904918e1018e338806480a310dc01f404981e601fa01fc159009100c6018803f000500c60288030807f002c16f806b002e09ac01f4051888201a4004800b007e01448c98689017d0146031835d06b201c4028831900fe54ac62440718462018e034800900162aa202dc1011d050076028803b18de007483d404381ea007a01fcaa9064e049a005c03f0102010c005807103f6062c0014043825a08041bb8254807f00fc05481370266055201fc13700de010c17b82eb01a600fc462809106de02e404b94151526094414f801706be16ec12a85e1081e016c01383b305da21ba02dc40f082651bc02d4049958e00a45bb8b8311e207fa020c041031e07540ee825480830104001804903f604b40c5404980c601040018155028a0804024832280c70104001834104be03c4158404180c601040ec81e304a90106031827101a61ffc02081290639027e136801680c7104c0a1401183f6064426d80e1000609340088236803f48cc00f4057a17a20dc3c081f5021500ae25082e5276d007e58f8029003e00ac02ac00911fd0136063872b013d007e5a9801f0d8e013410c401f8bae2d3419d86c7086a007c0e181b500aa17cc0ae81f30546509c0e981e5049d007e3638057025a007a02acb4d067606d4096821a803f013402b84350bae00ac5a6805522ea132400f8b511946050c06680ce80ab) (ReplayFast.packedGroup 5 0x8c0108abf0706175c21a8093159251ac6298281006601840344021826e00840138013005600443f3402b803e000401084cb0992009c00480190766005401480310bae0cdc015807f0e7200cc8eb80110f122d7401c838316da19041438f591e8622cc761402b8942017a011c0010042132c0068211002205f2010c001001a00540138243001200641d980290042084418381fb0062175c00b8263004600ac00f949100fe1284a8986b31dba080c1cd820d01ba3ffc1498421021a0e840ad402b8052175c1218009066e3f1c26d925902f9008e010800d0422000400a832706920d6400f80030d26037c038807f23ae091a010c001001a00540138009003200a40108abf09e2013408e4021805242f441d8865106e217497891750bae0c94261801f064e161c0b382f705d601fc250802b108201045aa4001801a00540138243001200640098029174a2b5439581fb004600845998031002e00045ba818f00820714077800305be2c645548b97047e027c0ab827c8003010c0ce8029217a20ec3b68835000247dc029400186a60674000908100a50006599819d00c2038c00182f302c20002021c17f039a07ec014819d0e5623ec05280fc8043008c006801315aa07ec264803916ea0d4c010817f0016071201cc0410db9008e009800d15aa006400a8349003e0d6400183df01be010c17091d716c90086009800d15aa009c5d280150486002400c8021004600e403f4023802600a40138ba50e56003456a8015048600640118d3519462d9416f8141008a018405991b3159a0f54a3f40458706067401483e1086a0e345c680c7058a2aea01cc01f033a12841738113166601840008002804300a40ce872b292201fc250935b106a20ec401876d086a2e340639081157645ac89482f300ce057c09f804a801b004c0068027033a0084599400d804e00e40cf802700120064009801500520084596800d11b2015c01490bd106e1e04591804500fe012400f819b1656013490c8b2680930cfc17b80230c9501169ee802b003e0a4c5904039805206f419d8306804f110400cc019004e004c053401981e60072000c0011081004e0278013069a01b2009c4e9002606f456780191659004e27480090c2a13a40048015005200e41a684f50196043c35a801300fe1284022838301b2081421a841d10262c9c0529537060d01160138b24807300a439584e9001200542778039002601fc02184a1008a24d48e585c70092020c16b9357158d0126277803909d2004c03f8015008612840228049070613a400484a1097202041454049802a01fc2508043072d01161ac83968073043c1ac809c802b)) (q (ReplayFast.packedGroup 4 0xc1b0800105ea0bbc4aa826f01022aa2007c00f06c2002400f806b28a6005c008800105de52a400d812d246a25fc55f861504e6261c0094015a3ae036a009c00502da0004a15815d03d63b2a008c359001f0014001400d85523ce2002c00502f20002002c0050012007c00782ab055a003403a803d008e0ecc0308e91017600947d2400d8012007c002800f0002005c150835d02ea05bc03b81b30076044401a802f0bbe045404d88df0522028a002c01d000a0742004c1330003009c0108b2d002e098c0068acf03f600a400981b900021c8c0048023002a52440088033003e2e648eb833724862d7c44387c90f0a2dbc0c783410082071401b80ef08d600fc0fb401580460084013800d159e2cb40048013002a2dbc1a08041026e0ae428f401580fe009c0108b2d002e00640188029002606e40068acf00021c8c004801505fe0cc4192805f111e4e8c432927f170e0e840a34023804e008459680190052004c0dc800d159e00043918009002a132401c8b6f12ba0d4c198802300fe017c21a8b870be649fc01688610cf628da011c0270042003456784c900722dbc00c83830052004c0dc800100120ecc00a867729221ce40088033003e2e648eb878916be14843208287020e3d644598f42804300a40008723001a005401382430032) (q (ReplayFast.packedGroup 2 0x6c00f800f000e1194733800d2855003e1c1801c801b001c004851f04ba0032003c009055e001a004c00500060044004801f001e0614031846b0e7e000400982ef025a00dc02c82af2035004e235873f00c60d840c2801500360e0c046400f800a003c0008003015e0bbc08b400f802e0044002800f00de) (ReplayFast.packedGroup 0 0xde0014001800b06b2002400082fb05ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32890 : (runProg 6 (evenMask 217) (s32890,get4 s32890 0) p32890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h74 h82 h84 h86 h88 h96 h102 h104 h106 h108 h122
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32890 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R (R Z7790 u108 108) u122 122),(R u1 Z3 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4767,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5572,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2847 127),Z6815,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z190 u84 84),Z3864,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4951 u86 86),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2229,Z5991,Z2229,Z2229⟩,⟨Z3080,(R Z6981 u122 122),Z3080,Z3080⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4136,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1452,Z5171,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6344,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3241 63),(R Z7439 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4448,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5275 u20 20) u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2635 113),Z6571,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,Z7661,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4797 u86 86),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1989,Z5762,Z1989,Z1989⟩,⟨(R u88 Z2892 88),(R Z6843 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3907 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1290 18),Z5019,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2261,Z6044,Z2261,Z2261⟩,⟨(R Z3119 u122 122),Z7007,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4198 u20 20) u84 84),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1496 u95 95),(R (R (R Z5195 u20 20) u84 84) u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2515 49),(R Z6447 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),Z7486,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z679,Z4568,Z679,Z679⟩,⟨Z1796,(R (R Z5307 u20 20) u84 84),Z1796,Z1796⟩,⟨(R Z2695 u84 84),Z6615,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3500,Z7694,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3764,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1065,Z4898,Z1065,Z1065⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5826,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u113 Z2955 113),Z6881,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,Z4028,Z300,Z300⟩,⟨Z1357,(R (R Z5059 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2343,Z6091,Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z7327 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4250 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1529 96),(R (R Z5222 u20 20) u84 84),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2537 113),(R Z6492 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z7592 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u74 Z716 74),Z4678,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1832,(R Z5339 u86 86),Z1832,Z1832⟩,⟨(R u113 Z2733 113),(R Z6676 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3574,(R Z7725 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨(R Z1100 u24 24),(R (R Z4925 u20 20) u84 84),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u106 Z2115 106),Z5865,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3042,Z6944,Z3042,Z3042⟩⟩,⟨⟨Z353,Z4084,Z353,Z353⟩,⟨Z1397,Z5096,Z1397,Z1397⟩,⟨Z2384,Z6284,Z2384,Z2384⟩,⟨Z3212,(R Z7397 u122 122),Z3212,Z3212⟩⟩,⟨⟨Z574,Z4340,Z574,Z574⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5244 u20 20) u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2573 113),Z6536,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3372,(R Z7638 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z750 79),Z4720,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1868 u108 108),(R Z5417 u86 86),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u102 Z2782 102),Z6720,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3637,(R Z7758 u122 122),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,(R Z7807 u122 122),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4772 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1960 102),Z5577,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2855,Z6825,Z2855,Z2855⟩⟩,⟨⟨Z194,Z3874,Z194,Z194⟩,⟨Z1238,Z4971,Z1238,Z1238⟩,⟨(R Z2237 u108 108),Z6000,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3087,(R Z6987 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z426 1),Z4168,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1471,Z5181,Z1471,Z1471⟩,⟨Z2454,Z6408,Z2454,Z2454⟩,⟨(R u127 Z3248 127),(R Z7443 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4464,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z1753 106),(R (R Z5289 u20 20) u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2652,(R Z6584 u108 108),Z2652,Z2652⟩,⟨Z3460,(R Z7679 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3742,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),Z4818,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2002 u40 40),Z5774,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6847 u122 122),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z258,(R (R Z3982 u20 20) u84 84),Z258,Z258⟩,⟨(R u18 Z1297 18),Z5034,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2266 u42 42),Z6063,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7028 u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u74 Z496 74),(R (R Z4216 u20 20) u84 84),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1505,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1505,Z1505⟩,⟨(R u113 Z2525 113),Z6455,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),Z7569,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z694 u10 10),Z4584,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1812,(R (R Z5311 u20 20) u84 84),Z1812,Z1812⟩,⟨(R Z2699 u84 84),Z6623,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3524,(R Z7700 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3773,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1074 u86 86),(R (R Z4904 u20 20) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5833,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2966,Z6920,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z315 15),Z4036,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1370,(R (R Z5065 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2348,(R Z6099 u122 122),Z2348,Z2348⟩,⟨Z3183,(R Z7338 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z539 79),(R Z4274 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 Z1538 96),(R (R Z5229 u20 20) u84 84),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u49 Z2542 49),Z6500,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3321,(R Z7600 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z728 15),Z4692,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1843 u40 40),(R Z5380 u86 86),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2744 113),(R (R Z6688 u108 108) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,(R Z7729 u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3831,Z159,Z159⟩,⟨(R Z1154 u24 24),(R (R Z4932 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5871,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u127 Z3051 127),Z6961,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4100,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1420 u20 20) u32 32),Z5111,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u102 Z2388 102),Z6300,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3225 u122 122),Z7423,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R Z588 u10 10),Z4374,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5250 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2596 49),Z6547,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,(R Z7642 u122 122),Z3392,Z3392⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4730,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1893 u38 38),Z5543,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2793 102),Z6729,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3644,(R (R Z7762 u108 108) u122 122),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R (R Z7845 u108 108) u122 122),(R u65 Z20 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R Z4779 u20 20) u84 84),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5585,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2880 u40 40),Z6830,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1260 u17 17),Z4976,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2247,Z6016,Z2247,Z2247⟩,⟨Z3093,(R Z6991 u122 122),Z3093,Z3093⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4178,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1481,Z5185,Z1481,Z1481⟩,⟨(R Z2476 u40 40),Z6420,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3253 127),Z7451,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4498,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1771,(R (R Z5299 u20 20) u84 84),Z1771,Z1771⟩,⟨(R Z2670 u20 20),Z6595,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3467,Z7683,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3749,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,Z4823,Z969,Z969⟩,⟨(R u104 Z2010 104),Z5779,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2912,Z6854,Z2912,Z2912⟩⟩,⟨⟨(R Z272 u38 38),Z3996,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1311 u10 10),Z5046,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2303,Z6071,Z2303,Z2303⟩,⟨(R u63 Z3140 63),(R Z7033 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),(R (R Z4232 u20 20) u84 84),(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨Z1509,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1509,Z1509⟩,⟨(R u113 Z2529 113),Z6464,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3293 127),(R Z7577 u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u74 Z704 74),Z4632,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1817,(R Z5327 u86 86),Z1817,Z1817⟩,⟨(R u49 Z2712 49),(R Z6656 u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3538,(R Z7704 u122 122),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1083 18),Z4916,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2095,Z5856,Z2095,Z2095⟩,⟨(R Z2989 u42 42),Z6934,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z331 79),Z4046,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1381,(R (R Z5070 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2364,Z6248,Z2364,Z2364⟩,⟨Z3194,Z7351,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z550 79),(R Z4292 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1551 u86 86),(R (R Z5233 u20 20) u84 84),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2546 49),Z6519,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R Z7622 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z739 15),Z4700,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1848,(R Z5406 u86 86),Z1848,Z1848⟩,⟨Z2757,(R Z6699 u122 122),Z2757,Z2757⟩,⟨Z3595,Z7733,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3845,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 Z1161 88),(R (R Z4936 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2191,Z5942,Z2191,Z2191⟩,⟨(R u127 Z3062 127),Z6972,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4112,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u96 Z1427 96),Z5151,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6312,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R Z3229 u122 122),Z7428,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u74 Z594 74),Z4400,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5255 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6555,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,(R Z7647 u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z763 15),Z4737,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1899 102),Z5548,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2808 63),(R Z6788 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3651,Z7766,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,Z7849,(R u65 Z24 65)⟩,⟨Z917,(R (R Z4783 u20 20) u84 84),Z917,Z917⟩,⟨(R u102 Z1969 102),Z5694,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6836,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1285,Z4996,Z1285,Z1285⟩,⟨Z2251,(R Z6027 u122 122),Z2251,Z2251⟩,⟨Z3097,Z6998,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4190 u20 20) u84 84) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1492,Z5191,Z1492,Z1492⟩,⟨(R Z2503 u108 108),Z6436,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3258 127),(R Z7480 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4508,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1787,(R (R Z5303 u20 20) u84 84),Z1787,Z1787⟩,⟨Z2684,Z6607,Z2684,Z2684⟩,⟨Z3493,Z7688,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u17 17),Z4892,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5784,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2927 49),(R Z6876 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z284,Z4012,Z284,Z284⟩,⟨(R (R Z1336 u82 82) u122 122),Z5052,(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨Z2339,(R Z6083 u108 108),Z2339,Z2339⟩,⟨(R u127 Z3154 127),Z7295,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R (R Z4242 u20 20) u84 84),(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1519,(R (R Z5212 u20 20) u84 84),Z1519,Z1519⟩,⟨(R u113 Z2533 113),Z6480,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7586,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u74 Z710 74),Z4640,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1822,(R Z5334 u86 86),Z1822,Z1822⟩,⟨(R u49 Z2719 49),Z6667,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,Z7721,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3814,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u18 Z1093 18),(R (R (R Z4921 u20 20) u84 84) u86 86),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R Z2108 u42 42),Z5861,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3024 63),Z6940,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4054 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1390 u95 95),(R Z5078 u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u106 Z2380 106),Z6264,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3199,(R Z7388 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z557 79),(R Z4302 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z5239 u20 20) u84 84),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6528,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3351,Z7630,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),Z4712,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1856 104),(R Z5412 u86 86),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2774 u38 38),(R Z6708 u122 122),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3620,Z7738,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z182,Z3855,Z182,Z182⟩,⟨Z1174,(R Z4946 u86 86),Z1174,Z1174⟩,⟨Z2198,Z5968,Z2198,Z2198⟩,⟨Z3073,(R Z6977 u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4122 u20 20) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1436,Z5155,Z1436,Z1436⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6332 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),Z7432,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u74 Z605 74),Z4418,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5271 u20 20) u84 84),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2624 113),Z6563,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3434,(R Z7651 u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z786 79),Z4758,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,Z5562,Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z6807,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3663,(R Z7786 u122 122),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,Z7791,(R u1 Z4 1)⟩,⟨(R u79 Z791 79),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5573,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2849 127),(R Z6817 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z191 u84 84),Z3866,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4956,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2230,Z5992,Z2230,Z2230⟩,⟨Z3083,Z6982,Z3083,Z3083⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4142,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1468,Z5178,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6347 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),Z7440,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4454,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5276 u20 20) u84 84),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2636 113),Z6572,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3455,(R Z7662 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3730,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z960,Z4807,Z960,Z960⟩,⟨Z1990,Z5763,Z1990,Z1990⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6844,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z244,Z3976,Z244,Z244⟩,⟨Z1292,Z5020,Z1292,Z1292⟩,⟨Z2262,Z6052,Z2262,Z2262⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7008 u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),(R (R Z4202 u20 20) u84 84),(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨(R Z1497 u95 95),(R (R (R Z5196 u20 20) u84 84) u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2518 49),(R Z6448 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R Z7488 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z691,Z4572,Z691,Z691⟩,⟨Z1799,(R (R Z5308 u20 20) u84 84),Z1799,Z1799⟩,⟨(R Z2696 u84 84),Z6616,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3505,Z7695,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z88,Z88⟩,⟨(R Z1070 u86 86),Z4899,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5828,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6882 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4030,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1362,(R (R Z5060 u20 20) u84 84),Z1362,Z1362⟩,⟨Z2344,Z6092,Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z7330,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4252 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 Z1530 96),(R (R Z5223 u20 20) u84 84),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2538 113),Z6495,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,Z7595,Z3318,Z3318⟩⟩,⟨⟨Z717,Z4680,Z717,Z717⟩,⟨Z1833,(R Z5376 u86 86),Z1833,Z1833⟩,⟨(R u113 Z2738 113),(R Z6680 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R (R Z7726 u108 108) u122 122),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z146,Z3828,Z146,Z146⟩,⟨Z1129,(R (R Z4927 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u106 Z2116 106),Z5867,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3045 127),(R Z6945 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z354,Z4090,Z354,Z354⟩,⟨Z1398,Z5105,Z1398,Z1398⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6288,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3218,Z7411,Z3218,Z3218⟩⟩,⟨⟨Z582,Z4348,Z582,Z582⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5245 u20 20) u84 84),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6539,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3375,Z7639,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),Z4724,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,Z5527,Z1871,Z1871⟩,⟨(R u102 Z2787 102),Z6721,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3639,(R Z7759 u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3688,Z7813,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4774 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5578,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2859,Z6827,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1241,Z4973,Z1241,Z1241⟩,⟨(R Z2238 u108 108),Z6008,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3088,Z6988,Z3088,Z3088⟩⟩,⟨⟨(R Z429 u10 10),Z4170,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1478,Z5182,Z1478,Z1478⟩,⟨Z2466,Z6411,Z2466,Z2466⟩,⟨(R u127 Z3249 127),Z7444,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4482,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5290 u20 20) u84 84),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2658,Z6588,Z2658,Z2658⟩,⟨Z3462,(R Z7680 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3745,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z965 u84 84),Z4820,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2004 104),Z5775,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2903 88),(R Z6851 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z261,(R (R Z3984 u20 20) u84 84),Z261,Z261⟩,⟨(R u18 Z1299 18),Z5042,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z2268 u42 42),Z6064,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3124,(R Z7029 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4222 u20 20) u84 84),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1506,(R (R (R Z5203 u20 20) u84 84) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2526 113),Z6456,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),Z7572,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z695,Z4588,Z695,Z695⟩,⟨Z1813,(R (R Z5312 u20 20) u84 84),Z1813,Z1813⟩,⟨Z2700,Z6624,Z2700,Z2700⟩,⟨Z3525,Z7701,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1075,(R Z4905 u86 86),Z1075,Z1075⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5834,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2972,Z6921,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z318 15),Z4038,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1371,(R (R Z5067 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2351,(R Z6100 u122 122),Z2351,Z2351⟩,⟨Z3184,Z7343,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z543 79),(R Z4276 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u96 Z1539 96),(R (R Z5230 u20 20) u84 84),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u49 Z2543 49),Z6504,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3322,Z7602,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z731 15),Z4694,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1844 u40 40),(R Z5381 u86 86),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2745 113),Z6692,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,Z7730,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3832,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1156 88),(R (R Z4933 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z5872,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u127 Z3056 127),Z6962,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4104,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u96 Z1421 96),Z5112,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u102 Z2389 102),Z6304,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3226 u122 122),Z7424,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z590,Z4384,Z590,Z590⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5252 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z6548,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3393,Z7643,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z759 15),Z4732,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1894 u38 38),Z5545,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2796 102),Z6782,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3645,Z7763,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3704,(R Z7846 u108 108),(R u65 Z21 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R Z4780 u20 20) u84 84),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5639,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2881 u24 24),Z6831,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),Z3880,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1262,Z4977,Z1262,Z1262⟩,⟨Z2248,Z6019,Z2248,Z2248⟩,⟨Z3094,Z6992,Z3094,Z3094⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4180,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1482,Z5187,Z1482,Z1482⟩,⟨Z2477,Z6428,Z2477,Z2477⟩,⟨(R u127 Z3254 127),Z7458,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4500,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1782,(R (R Z5300 u20 20) u84 84),Z1782,Z1782⟩,⟨(R Z2671 u20 20),Z6596,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3488,(R Z7684 u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3756,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1023,Z4825,Z1023,Z1023⟩,⟨Z2029,Z5781,Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R Z6855 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z275,Z3998,Z275,Z275⟩,⟨(R u74 Z1317 74),Z5047,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2304,Z6072,Z2304,Z2304⟩,⟨(R u127 Z3151 127),Z7034,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),(R (R Z4234 u20 20) u84 84),(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨Z1510,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2530 113),Z6472,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7578,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z705,Z4634,Z705,Z705⟩,⟨Z1818,(R Z5328 u86 86),Z1818,Z1818⟩,⟨(R u49 Z2713 49),Z6659,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3540,Z7706,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1084,Z4917,Z1084,Z1084⟩,⟨Z2096,Z5857,Z2096,Z2096⟩,⟨(R Z2990 u42 42),Z6935,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z335 79),Z4048,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1382,(R (R Z5071 u20 20) u84 84),Z1382,Z1382⟩,⟨(R (R Z2369 u38 38) u42 42),Z6252,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3195,(R Z7357 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z551 79),(R Z4294 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5234 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6520,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R Z7624 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),Z4704,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1850 104),(R Z5408 u86 86),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2764,(R Z6700 u122 122),Z2764,Z2764⟩,⟨Z3596,Z7735,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z172,Z3847,Z172,Z172⟩,⟨(R u88 Z1162 88),(R Z4938 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2192,(R Z5950 u122 122),Z2192,Z2192⟩,⟨(R u127 Z3063 127),Z6973,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4116,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1430,Z5152,Z1430,Z1430⟩,⟨(R u106 Z2393 106),Z6316,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3232 63),(R Z7429 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z599,Z4404,Z599,Z599⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5256 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),Z6556,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3403,Z7648,Z3403,Z3403⟩⟩,⟨⟨(R u15 Z765 15),Z4749,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1901 102),Z5550,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2814 63),Z6790,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3654,(R Z7767 u122 122),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R Z7850 u122 122),(R u65 Z25 65)⟩,⟨(R (R Z938 u17 17) u20 20),(R Z4785 u86 86),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u102 Z1970 102),Z5696,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6837,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3884,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1286,Z5013,Z1286,Z1286⟩,⟨Z2252,(R Z6028 u122 122),Z2252,Z2252⟩,⟨Z3106,Z6999,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4191 u20 20) u84 84) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1493,Z5192,Z1493,Z1493⟩,⟨(R u49 Z2509 49),Z6440,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R Z7481 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4510,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1788,(R (R Z5304 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2687,Z6608,Z2687,Z2687⟩,⟨Z3495,Z7691,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3761,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1048 u17 17),Z4894,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5785,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2932 49),(R (R Z6877 u108 108) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4018,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1341,Z5053,Z1341,Z1341⟩,⟨Z2340,(R Z6084 u108 108),Z2340,Z2340⟩,⟨(R u127 Z3162 127),Z7296,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4244 u20 20) u84 84),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1520,(R (R Z5218 u20 20) u84 84),Z1520,Z1520⟩,⟨(R u113 Z2534 113),Z6484,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),(R Z7587 u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z711,Z4642,Z711,Z711⟩,⟨Z1826,(R Z5335 u86 86),Z1826,Z1826⟩,⟨(R u113 Z2727 113),Z6668,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3563,(R Z7722 u122 122),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 Z1094 18),(R (R Z4922 u20 20) u84 84),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u106 Z2110 106),Z5862,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3025 63),(R Z6941 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4056 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1392 u95 95),(R Z5083 u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u106 Z2381 106),Z6272,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3200,(R Z7389 u108 108),Z3200,Z3200⟩⟩,⟨⟨Z562,(R Z4310 u86 86),Z562,Z562⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z5241 u20 20) u84 84),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6531 u122 122),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3352,(R Z7631 u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z746 79),Z4714,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1857 104),(R Z5413 u86 86),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2776 u38 38),(R Z6711 u122 122),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3632,Z7739,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z185,Z3860,Z185,Z185⟩,⟨(R Z1181 u95 95),(R Z4948 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2211,Z5972,Z2211,Z2211⟩,⟨Z3074,Z6978,Z3074,Z3074⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4124 u20 20) u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u96 Z1439 96),Z5156,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6335,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7433 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z608,Z4419,Z608,Z608⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5272 u20 20) u84 84),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2632 113),Z6564,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,Z7652,Z3437,Z3437⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4763,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1923,Z5563,Z1923,Z1923⟩,⟨(R u127 Z2837 127),Z6808,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3665,(R Z7787 u108 108),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,Z7794,(R u1 Z5 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z4770 u20 20) u84 84),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u102 Z1957 102),Z5574,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2850 127),Z6818,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z192 u84 84),Z3868,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1235,Z4967,Z1235,Z1235⟩,⟨Z2235,Z5996,Z2235,Z2235⟩,⟨Z3085,Z6983,Z3085,Z3085⟩⟩,⟨⟨Z406,Z4152,Z406,Z406⟩,⟨Z1469,Z5179,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6348 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3245 63),Z7441,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4456,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u102 Z1750 102),(R (R Z5286 u20 20) u84 84),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2645,Z6580,Z2645,Z2645⟩,⟨Z3456,(R Z7673 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,Z4813,Z961,Z961⟩,⟨Z1993,Z5764,Z1993,Z1993⟩,⟨(R u104 Z2897 104),Z6845,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z247,Z3978,Z247,Z247⟩,⟨(R u18 Z1293 18),Z5030,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2263 u42 42),Z6056,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7026 u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R (R Z4206 u20 20) u84 84),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨(R Z1499 u95 95),(R (R (R Z5198 u20 20) u84 84) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2521 49),Z6452,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3267 63),Z7567,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z692 u10 10),Z4576,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1800,(R (R Z5309 u20 20) u84 84),Z1800,Z1800⟩,⟨(R Z2697 u84 84),Z6619,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3506,(R Z7696 u122 122),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1071 u86 86),Z4900,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5831,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u113 Z2958 113),(R Z6883 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4032,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,(R (R Z5061 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2345,Z6095,Z2345,Z2345⟩,⟨Z3175,(R Z7331 u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z525 15),(R Z4258 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1533,(R (R Z5225 u20 20) u84 84),Z1533,Z1533⟩,⟨(R u113 Z2540 113),Z6496,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3319,(R Z7596 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z721,Z4682,Z721,Z721⟩,⟨Z1834,(R Z5377 u86 86),Z1834,Z1834⟩,⟨(R u113 Z2739 113),(R Z6683 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3578,Z7727,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z148,Z3829,Z148,Z148⟩,⟨(R Z1150 u24 24),(R (R Z4929 u20 20) u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2135,Z5868,Z2135,Z2135⟩,⟨(R u127 Z3049 127),Z6959,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4092,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1404,Z5109,Z1404,Z1404⟩,⟨(R u106 Z2386 106),(R Z6291 u122 122),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3223,Z7412,Z3223,Z3223⟩⟩,⟨⟨Z585,Z4356,Z585,Z585⟩,⟨Z1659,(R (R Z5246 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2594,Z6540,Z2594,Z2594⟩,⟨Z3378,Z7640,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z753 79),Z4726,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,Z5529,Z1885,Z1885⟩,⟨Z2790,(R Z6726 u108 108),Z2790,Z2790⟩,⟨Z3641,(R Z7760 u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3697,(R Z7843 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4776 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5580,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2860,(R Z6828 u122 122),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z201 1),Z3876,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1242,Z4974,Z1242,Z1242⟩,⟨(R Z2240 u108 108),(R Z6011 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3091,Z6989,Z3091,Z3091⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4174,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1479,Z5183,Z1479,Z1479⟩,⟨Z2467,Z6412,Z2467,Z2467⟩,⟨(R u127 Z3250 127),(R Z7448 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4492,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R (R Z5291 u20 20) u84 84),Z1765,Z1765⟩,⟨Z2664,Z6591,Z2664,Z2664⟩,⟨Z3464,(R (R Z7681 u108 108) u122 122),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3746,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),Z4821,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2006 104),Z5777,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6852,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3986 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u18 Z1303 18),Z5043,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2295,Z6067,Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R (R Z7030 u108 108) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),(R (R Z4224 u20 20) u84 84),(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨Z1507,(R (R (R Z5204 u20 20) u84 84) u86 86),Z1507,Z1507⟩,⟨(R u113 Z2527 113),Z6460,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),(R Z7573 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u74 Z702 74),Z4626,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1814,(R Z5313 u86 86),Z1814,Z1814⟩,⟨(R u49 Z2706 49),(R Z6627 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3533,Z7702,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z1081 18),Z4907,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u104 Z2081 104),Z5853,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2978,(R Z6927 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z320 15),Z4040,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,(R (R Z5068 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2352,Z6236,Z2352,Z2352⟩,⟨Z3186,Z7344,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z544 79),(R Z4282 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1542 96),(R (R Z5231 u20 20) u84 84),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2544 49),Z6512,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R Z7604 u122 122),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z732 15),Z4696,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1845 104),(R Z5393 u86 86),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2750,Z6695,Z2750,Z2750⟩,⟨Z3593,(R Z7731 u122 122),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3842,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1158 88),(R (R Z4934 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z5914,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u127 Z3057 127),(R Z6970 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4106,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1424,Z5114,Z1424,Z1424⟩,⟨Z2390,Z6308,Z2390,Z2390⟩,⟨Z3227,Z7425,Z3227,Z3227⟩⟩,⟨⟨(R Z591 u10 10),Z4390,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5253 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6551 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,Z7644,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4734 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1896 u38 38),Z5546,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2801 u86 86),Z6783,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3647,Z7764,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R (R Z7847 u108 108) u122 122),(R u65 Z22 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R Z4781 u20 20) u84 84),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5641,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6834 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1282,Z4978,Z1282,Z1282⟩,⟨Z2249,Z6020,Z2249,Z2249⟩,⟨Z3095,Z6995,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z446 65),Z4182,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,Z5188,Z1490,Z1490⟩,⟨(R Z2478 u40 40),(R Z6432 u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3255 127),(R Z7460 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4502,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1783,(R (R Z5301 u20 20) u84 84),Z1783,Z1783⟩,⟨Z2678,(R Z6599 u122 122),Z2678,Z2678⟩,⟨Z3489,Z7685,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,Z4879,Z1025,Z1025⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5782,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u49 Z2921 49),Z6860,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4000,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u74 Z1320 74),Z5049,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2318,Z6079,Z2318,Z2318⟩,⟨(R u127 Z3152 127),(R Z7035 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),(R (R Z4238 u20 20) u84 84),(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1517,(R (R Z5208 u20 20) u84 84),Z1517,Z1517⟩,⟨(R u113 Z2531 113),(R Z6475 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),(R Z7583 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u74 Z708 74),Z4636,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1820,(R Z5330 u86 86),Z1820,Z1820⟩,⟨(R u49 Z2717 49),Z6660,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3542,Z7709,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1085,Z4919,Z1085,Z1085⟩,⟨(R Z2104 u42 42),Z5858,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2991 u42 42),Z6936,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),Z4050,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1388 u95 95),(R (R Z5072 u20 20) u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6256,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3196,Z7358,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),(R Z4298 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5235 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6524,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3327,(R (R Z7626 u108 108) u122 122),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),Z4706,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1851 104),(R Z5410 u86 86),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2766,Z6703,Z2766,Z2766⟩,⟨Z3602,(R Z7736 u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z174,Z3848,Z174,Z174⟩,⟨(R u88 Z1165 88),(R Z4942 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2193,Z5955,Z2193,Z2193⟩,⟨Z3068,Z6974,Z3068,Z3068⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4118,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u96 Z1432 96),Z5153,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u102 Z2394 102),Z6320,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3233 63),Z7430,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u74 Z602 74),Z4406,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5257 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),Z6559,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3432,Z7649,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4751 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1905 102),Z5560,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2815 63),Z6791,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3656,(R Z7768 u122 122),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3725,(R Z7852 u122 122),(R u65 Z26 65)⟩,⟨(R (R Z939 u17 17) u20 20),(R Z4789 u86 86),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u102 Z1975 102),Z5701,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2886,(R Z6838 u122 122),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1287,Z5015,Z1287,Z1287⟩,⟨Z2259,Z6040,Z2259,Z2259⟩,⟨Z3115,Z7003,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4192 u20 20) u84 84) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1494 u95 95),(R (R (R Z5193 u20 20) u84 84) u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2510 49),Z6444,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7482 u108 108) u122 122),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z669,Z4558,Z669,Z669⟩,⟨Z1789,(R (R Z5305 u20 20) u84 84),Z1789,Z1789⟩,⟨Z2690,(R Z6611 u108 108),Z2690,Z2690⟩,⟨Z3496,(R Z7692 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1049 u17 17),Z4896,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u104 Z2062 104),Z5788,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2952 113),Z6878,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4020,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1343,Z5056,Z1343,Z1343⟩,⟨Z2341,Z6087,Z2341,Z2341⟩,⟨(R u127 Z3163 127),Z7305,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,(R (R Z4246 u20 20) u84 84),Z512,Z512⟩,⟨(R Z1526 u32 32),(R (R Z5219 u20 20) u84 84),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2535 113),Z6487,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7588,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u74 Z714 74),Z4644,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1827,(R Z5336 u86 86),Z1827,Z1827⟩,⟨(R u113 Z2731 113),(R Z6669 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3566,(R Z7723 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u18 Z1095 18),(R (R Z4923 u20 20) u84 84),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u106 Z2112 106),Z5863,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3031 63),Z6942,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4064,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1393 u95 95),(R Z5084 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u102 Z2382 102),(R Z6276 u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3201,(R Z7390 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z565,Z4316,Z565,Z565⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z5242 u20 20) u84 84),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2568 113),(R Z6532 u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3357,(R Z7632 u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z747 79),Z4716,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1860,(R Z5414 u86 86),Z1860,Z1860⟩,⟨(R Z2778 u38 38),(R Z6712 u122 122),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3633,(R Z7740 u122 122),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3861,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4949 u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2212,Z5984,Z2212,Z2212⟩,⟨Z3075,Z6979,Z3075,Z3075⟩⟩,⟨⟨(R u88 Z393 88),(R Z4126 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1444 u84 84),Z5168,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6336,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),Z7434,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4432,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1735 u38 38),(R (R Z5273 u20 20) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2633 113),(R Z6567 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3439,(R Z7655 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z788 79),Z4764,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5564,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2840 127),Z6809,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3666,(R Z7788 u108 108),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R Z7795 u122 122),(R u1 Z8 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4771 u20 20) u84 84),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u102 Z1959 102),Z5576,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2852 127),(R Z6824 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z193 u84 84),Z3873,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1236,Z4969,Z1236,Z1236⟩,⟨(R Z2236 u108 108),Z5999,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,Z6986,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z424 1),Z4160,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1470,Z5180,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6404,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),Z7442,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4460,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u106 Z1752 106),(R (R Z5288 u20 20) u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2647,(R Z6583 u108 108),Z2647,Z2647⟩,⟨Z3458,(R Z7678 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,Z4814,Z962,Z962⟩,⟨(R Z2001 u40 40),Z5766,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2898 88),Z6846,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z249,Z3980,Z249,Z249⟩,⟨Z1295,Z5032,Z1295,Z1295⟩,⟨(R Z2264 u42 42),Z6060,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3122 u108 108),(R Z7027 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R (R Z4214 u20 20) u84 84),(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1500,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1500,Z1500⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6453,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3269 63),Z7568,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z693 u10 10),Z4580,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1809,(R (R Z5310 u20 20) u84 84),Z1809,Z1809⟩,⟨(R Z2698 u84 84),Z6620,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3517,Z7697,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1072 u86 86),Z4903,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5832,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z2961 u122 122),Z6917,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4034,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1369,(R (R Z5063 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2347,Z6096,Z2347,Z2347⟩,⟨Z3177,Z7333,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),(R Z4266 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1536,(R (R Z5227 u20 20) u84 84),Z1536,Z1536⟩,⟨Z2541,Z6497,Z2541,Z2541⟩,⟨Z3320,Z7599,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z726 15),Z4688,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1838,(R Z5378 u86 86),Z1838,Z1838⟩,⟨(R u113 Z2743 113),(R Z6684 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3582,Z7728,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z152,Z3830,Z152,Z152⟩,⟨(R Z1153 u24 24),(R (R Z4931 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z5870,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u127 Z3050 127),Z6960,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4098,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1410,Z5110,Z1410,Z1410⟩,⟨(R u106 Z2387 106),(R Z6292 u122 122),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3224 u122 122),(R Z7422 u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R Z587 u10 10),Z4364,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5248 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2595 49),Z6545,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,Z7641,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z755 79),Z4728,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1892 u38 38),Z5531,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2791 102),Z6728,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3642,(R Z7761 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,(R Z7844 u108 108),(R u65 Z19 65)⟩,⟨(R u18 Z882 18),(R (R Z4778 u20 20) u84 84),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5583,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2870,Z6829,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z213 1),Z3877,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1259 u17 17),Z4975,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2241,(R Z6012 u108 108),Z2241,Z2241⟩,⟨Z3092,Z6990,Z3092,Z3092⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4176,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1480,Z5184,Z1480,Z1480⟩,⟨(R Z2475 u40 40),Z6416,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3251 127),Z7450,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4494,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,(R (R Z5298 u20 20) u84 84),Z1770,Z1770⟩,⟨Z2668,Z6592,Z2668,Z2668⟩,⟨Z3465,Z7682,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3747,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z967 u84 84),Z4822,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2009 104),Z5778,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6853,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z270 u38 38),Z3994,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u18 Z1306 18),Z5045,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2300,Z6068,Z2300,Z2300⟩,⟨(R u63 Z3128 63),Z7032,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4230 u20 20) u84 84),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1508,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1508,Z1508⟩,⟨(R u113 Z2528 113),Z6463,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),Z7576,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u74 Z703 74),Z4628,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1815,(R Z5317 u86 86),Z1815,Z1815⟩,⟨(R u49 Z2707 49),(R Z6628 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,Z7703,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z1082 18),Z4915,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2083,Z5855,Z2083,Z2083⟩,⟨(R Z2986 u42 42),Z6930,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z328 79),Z4044,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1376,(R (R Z5069 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2358,Z6244,Z2358,Z2358⟩,⟨Z3189,(R Z7348 u108 108),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z545 79),(R Z4290 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1545,(R (R Z5232 u20 20) u84 84),Z1545,Z1545⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6516 u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3324,(R Z7611 u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z735 15),Z4698,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1847,(R Z5404 u86 86),Z1847,Z1847⟩,⟨Z2753,Z6696,Z2753,Z2753⟩,⟨Z3594,(R Z7732 u122 122),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3843,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1159 88),(R (R Z4935 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2189,(R Z5934 u108 108),Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6971,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z380,Z4108,Z380,Z380⟩,⟨(R u96 Z1426 96),Z5137,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6311,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R Z3228 u122 122),Z7426,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u74 Z593 74),Z4392,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5254 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2608 49),(R Z6552 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3397,Z7646,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z762 15),(R Z4735 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,Z5547,Z1897,Z1897⟩,⟨Z2806,Z6784,Z2806,Z2806⟩,⟨Z3649,(R Z7765 u122 122),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R (R Z7848 u108 108) u122 122),(R u65 Z23 65)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z4782 u20 20) u84 84),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u102 Z1967 102),Z5645,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6835,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3882,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1283,Z4985,Z1283,Z1283⟩,⟨Z2250,Z6023,Z2250,Z2250⟩,⟨Z3096,(R Z6996 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z447 65),Z4184,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,Z5190,Z1491,Z1491⟩,⟨(R Z2479 u40 40),Z6435,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3257 127),(R Z7478 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4504,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1786,(R (R Z5302 u20 20) u84 84),Z1786,Z1786⟩,⟨Z2681,(R Z6600 u122 122),Z2681,Z2681⟩,⟨Z3491,(R Z7687 u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3759,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1027,Z4890,Z1027,Z1027⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5783,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2926 49),(R Z6875 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4002,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u74 Z1326 74),Z5050,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2319,Z6080,Z2319,Z2319⟩,⟨(R u127 Z3153 127),(R Z7036 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),(R (R Z4240 u20 20) u84 84),(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1518,(R (R Z5209 u20 20) u84 84),Z1518,Z1518⟩,⟨(R u113 Z2532 113),(R Z6476 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),Z7584,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u74 Z709 74),Z4638,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1821,(R Z5332 u86 86),Z1821,Z1821⟩,⟨(R u49 Z2718 49),Z6664,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3543,Z7719,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1086,Z4920,Z1086,Z1086⟩,⟨(R Z2107 u42 42),Z5859,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3018,Z6937,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),Z4052,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1389 u95 95),(R Z5074 u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6260,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3197,(R Z7365 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),(R Z4300 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5237 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6527,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,(R Z7629 u122 122),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z743 79),Z4710,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1854,(R Z5411 u86 86),Z1854,Z1854⟩,⟨Z2768,Z6704,Z2768,Z2768⟩,⟨Z3613,Z7737,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z176,Z3854,Z176,Z176⟩,⟨Z1171,(R Z4944 u86 86),Z1171,Z1171⟩,⟨Z2197,Z5956,Z2197,Z2197⟩,⟨Z3071,Z6976,Z3071,Z3071⟩⟩,⟨⟨Z390,Z4120,Z390,Z390⟩,⟨(R u96 Z1433 96),Z5154,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2401,Z6328,Z2401,Z2401⟩,⟨(R u63 Z3234 63),Z7431,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u74 Z603 74),Z4408,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1712,(R (R Z5269 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2623 113),Z6560,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3433,Z7650,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z785 79),Z4754,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1906 102),Z5561,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2826 63),Z6806,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,(R Z7775 u122 122),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4795 u86 86),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1977,Z5704,Z1977,Z1977⟩,⟨(R u88 Z2889 88),Z6839,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z238 65),Z3886,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1288,Z5017,Z1288,Z1288⟩,⟨Z2260,Z6043,Z2260,Z2260⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7004 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4194 u20 20) u84 84),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1495 u95 95),(R (R (R Z5194 u20 20) u84 84) u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2514 49),(R Z6445 u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,Z7484,Z3264,Z3264⟩⟩,⟨⟨Z671,Z4560,Z671,Z671⟩,⟨Z1791,(R (R Z5306 u20 20) u84 84),Z1791,Z1791⟩,⟨Z2694,(R Z6612 u108 108),Z2694,Z2694⟩,⟨Z3498,Z7693,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3763,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1063,Z4897,Z1063,Z1063⟩,⟨(R u104 Z2063 104),Z5824,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2953 113),Z6879,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4026,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1356,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1356,Z1356⟩,⟨Z2342,Z6088,Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z7320,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4247 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u96 Z1527 96),(R (R Z5220 u20 20) u84 84),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2536 113),Z6488,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7591,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u74 Z715 74),Z4676,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1828,(R Z5337 u86 86),Z1828,Z1828⟩,⟨(R u113 Z2732 113),(R Z6672 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3572,(R Z7724 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3826,Z139,Z139⟩,⟨Z1096,(R (R Z4924 u20 20) u84 84),Z1096,Z1096⟩,⟨(R u106 Z2113 106),Z5864,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3037 63),Z6943,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,Z4072,Z349,Z349⟩,⟨Z1394,(R Z5087 u86 86),Z1394,Z1394⟩,⟨(R u102 Z2383 102),Z6280,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3203,(R (R Z7391 u108 108) u122 122),Z3203,Z3203⟩⟩,⟨⟨Z573,Z4332,Z573,Z573⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5243 u20 20) u84 84),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2570 113),Z6535,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,Z7633,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z748 79),Z4718,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1863 104),(R Z5415 u86 86),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2781,Z6716,Z2781,Z2781⟩,⟨Z3635,Z7742,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z189,Z3863,Z189,Z189⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z4950 u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2214,Z5988,Z2214,Z2214⟩,⟨Z3079,Z6980,Z3079,Z3079⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4134,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1447,Z5170,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6340,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3240 63),Z7435,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z618,Z4438,Z618,Z618⟩,⟨(R Z1736 u42 42),(R (R Z5274 u20 20) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2634 113),(R Z6568 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,(R Z7659 u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z789 79),Z4766,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5565,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2846 127),(R Z6813 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3668,(R Z7789 u108 108),Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32890 ok32890)

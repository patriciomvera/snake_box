import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s28704 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 8855392002071987912728) (lf 1351717) (lf 1351717)) (node (lf 120410416439435) (lf 8265105231896812109908) (lf 120410416439435) (lf 120410416439435)) (node (lf 1876137) (lf 1062926485121794060) (lf 1876137) (lf 1876137))) (node (node (lf 11342520453) (lf 3441023) (lf 11342520453) (lf 11342520453)) (node (lf 33538124898317) (lf 981877083783659560) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605092909203) (lf 1098959680724262932) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 6567806592340562624548) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981046450943836164) (lf 981880387217866798) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16443220133) (lf 1135009369000722476) (lf 16443220133) (lf 16443220133)) (node (lf 1549304248956272724) (lf 1004418179181199434) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846119099) (lf 8707691958588081111082) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 1080987066810892384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 1080963973643763766) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 9002893888271801679880) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 909830484191166524) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335443) (lf 3195219) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 85766202294300) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315480589) (lf 8855446081551400173658) (lf 7315480589) (lf 7315480589)) (node (lf 16846250187) (lf 9002758786880050085908) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476885643) (lf 1080971123154092056) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 837761893963087912) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 882796792805621798) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 8707664933691781955620) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822122132367603810436) (lf 954870335869190202) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957927) (lf 1117009263874179116) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 1062964968028889170) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719085) (lf 7305793456577180106802) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117288054694580748428) (lf 6420223625954293252120) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091067) (lf 1135009369000771642) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 6936714439023520940044) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 909834882237677636) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 8855274910680699322396) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028197556295) (lf 945830694914506760) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554371817700) (lf 8707691946493453205524) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11745222795) (lf 1116999920441557020) (lf 11745222795) (lf 11745222795)) (node (lf 7583834157) (lf 9298086847040151207976) (lf 7583834157) (lf 7583834157)) (node (lf 134704470319253) (lf 1004413779524010034) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 7453367401470543560740) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677893641) (lf 131952334995520) (lf 1677893641) (lf 1677893641)) (node (lf 31339772715033) (lf 9150422825756193669166) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555767837) (lf 8707529810309797806088) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007727) (lf 7453331383668640809016) (lf 1007727) (lf 1007727))) (node (node (lf 1564833) (lf 1008889885857513496) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 1117009263874179136) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 6789203536828359393292) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 8707809069770579001418) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 11208351879) (lf 11208351879)) (node (lf 32438747504683) (lf 8043744272225569259548) (lf 32438747504683) (lf 32438747504683)) (node (lf 7584096337) (lf 1062926485121916940) (lf 7584096337) (lf 7584096337)) (node (lf 8855513644349823500462) (lf 7748542319452104507412) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 4496818220) (lf 5570453523) (lf 5570453523)) (node (lf 12416606373) (lf 954858784151683116) (lf 12416606373) (lf 12416606373)) (node (lf 118211661586583) (lf 945863680263340100) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130745) (lf 9002956954059747770404) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537361555) (lf 1008922875703066708) (lf 10537361555) (lf 10537361555)) (node (lf 16711622809) (lf 9150539919346505515054) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218653) (lf 801715505831755784) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958079) (lf 990893079265935416) (lf 1958079) (lf 1958079))) (node (node (lf 4362346521) (lf 9297996766251510611992) (lf 4362346521) (lf 4362346521)) (node (lf 98531217821735768159698950) (lf 8265096221399022469198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 7748479264659274694668) (lf 1892455) (lf 1892455)) (lf 3277117)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 8855401009271242670104) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053955576127045770) (lf 8265123246295321624660) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2039977) (lf 6567779561946705330196) (lf 2039977) (lf 2039977))) (node (node (lf 1253513) (lf 107212584615960) (lf 1253513) (lf 1253513)) (node (lf 4094009357) (lf 1134999473395957800) (lf 4094009357) (lf 4094009357)) (node (lf 8929206032956583854226) (lf 1004410480049553444) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 7305676355290286866468) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312403) (lf 1116988376039227438) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675520901284) (lf 119852807749676) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 104576584825608357357961290) (lf 1062972121162809418) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366077) (lf 846770193803214890) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572230805) (lf 1135030264486920288) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026797) (lf 8043708257722201391158) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345474209) (lf 990866690986868744) (lf 141302345474209) (lf 141302345474209)) (node (lf 3162371) (lf 990895278289190972) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 1116978477548273692) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315628113) (lf 9298276037806919712880) (lf 7315628113) (lf 7315628113)) (node (lf 1941613) (lf 9002776801278559600660) (lf 1941613) (lf 1941613))) (node (node (lf 3020136461) (lf 89620667007004) (lf 3020136461) (lf 3020136461)) (node (lf 855780147877691534) (lf 963862685005905960) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852433477) (lf 909832139229970470) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028053) (lf 828752496758816804) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5838921751) (lf 1008913531397734458) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669463) (lf 1008926169741606956) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 1062972122370768988) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 7453376416366379712562) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117414157133615890572) (lf 7895963151853741735960) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564735) (lf 9298167921729048674362) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 738667310071709708) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 990899676335702084) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 3825541129) (lf 954848888547180572) (lf 3825541129) (lf 3825541129)) (node (lf 100949364644900102929432590) (lf 1004384090159480844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 846758099175309332) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 783718705078321192) (lf 13892968591) (lf 13892968591)) (node (lf 11289920813158002606098) (lf 8043744278822639026216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470204565) (lf 1062950674377728056) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 8707745998485074772004) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094462601) (lf 138549404860480) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023593) (lf 981880382318706734) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369941) (lf 6789140484234552836104) (lf 8389369941) (lf 8389369941)) (node (lf 2105591) (lf 7453367412465659838520) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 783709902341521432) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 1080981565829988416) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 9002812825677532119052) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 1098999263142838352) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 837765199679471754) (lf 8855419025868775440412) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438020456222141603906) (lf 828743701672427540) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194349) (lf 1098959680724140052) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161191059) (lf 117660831105068) (lf 14161191059) (lf 14161191059)) (node (lf 12685041813) (lf 1116988373152940076) (lf 12685041813) (lf 12685041813)) (node (lf 1108007568553853078) (lf 1062957271447494724) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284664) (lf 6936804525309719674918) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627475) (lf 1135023667417153620) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487979) (lf 8265123225404600696878) (lf 33539064487979) (lf 33539064487979)) (node (lf 9298167940976811344028) (lf 8707691939896383438856) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067569) (lf 8707854095871248138296) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319069) (lf 981868287690801176) (lf 1319069) (lf 1319069)) (node (lf 15503909063) (lf 8855401038958056620110) (lf 15503909063) (lf 15503909063)) (node (lf 1892551) (lf 7453367388276404027404) (lf 1892551) (lf 1892551)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3539277) (lf 1335429) (lf 1335429)) (node (lf 1026913085091496068) (lf 9150593950447406153752) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6241787979) (lf 8265123247394833252438) (lf 6241787979) (lf 6241787979)) (node (lf 7315742763) (lf 7305649324896429572116) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033271307) (lf 107212584779800) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723173) (lf 7895990182247599030312) (lf 59927477723173) (lf 59927477723173)) (node (lf 5704933445) (lf 1062972118612672548) (lf 5704933445) (lf 5704933445)) (node (lf 66528306045013) (lf 8707628904894762926116) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 117108525703317) (lf 954870335600754742) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098981675520786580) (lf 138546787123244) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 104576584825607806998102042) (lf 122609640030288) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672658419772) (lf 1062942977796210730) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506840682645) (lf 1135043458626453624) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860077) (lf 8265123229802647207990) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564941984) (lf 8707854069482969071624) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293443) (lf 8707809062073997606972) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 7600842270470639566876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241689613) (lf 107764958093380) (lf 6241689613) (lf 6241689613)) (node (lf 8389500973) (lf 7748434233061047418900) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 878304192388087836) (lf 1171471) (lf 1171471)) (node (lf 3154485289) (lf 1116985074618204200) (lf 3154485289) (lf 3154485289)) (node (lf 51132995510293) (lf 945860936248999974) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664461525) (lf 7231970443788607258660) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429659287) (lf 113262784528448) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361651925158) (lf 1135030259721961516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555816989) (lf 6789032397843495747592) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104127525053) (lf 7748542335944778924082) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 221207) (lf 783709901133545496) (lf 221207) (lf 221207)) (node (lf 516143) (lf 981897974504865856) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 6936723446222775697420) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 9002956971651933814852) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 12416524455) (lf 1134992876326354972) (lf 12416524455) (lf 12416524455)) (node (lf 1071978770998051014) (lf 909804096918732812) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 9002857866071852417044) (lf 16175194343) (lf 16175194343))) (node (node (lf 87970460827784) (lf 963877533915988008) (lf 87970460827784) (lf 87970460827784)) (node (lf 16308953267) (lf 8265123222106065813544) (lf 16308953267) (lf 16308953267)) (node (lf 1098995421161226388) (lf 990895278490615868) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 8707755005684329529380) (lf 16577781943) (lf 16577781943))) (node (node (lf 828750302635278484) (lf 963883583041880142) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11511308769138242289688) (lf 1135002771931004974) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 123709890978005) (lf 9002749773083725561864) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056439) (lf 8707746009480191049784) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 8855220865286147522584) (lf 1826967) (lf 1826967)) (node (lf 15369674949) (lf 1080987063388209216) (lf 15369674949) (lf 15369674949)) (node (lf 2007269) (lf 7453313345080875483148) (lf 2007269) (lf 2007269)) (lf 3309875))) (node (node (node (lf 1188972292462395396) (lf 3375485) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8633913991695749628042) (lf 9298275991627431346204) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953392339) (lf 909808494965243924) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679251) (lf 8707854076080038838292) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 131952334995500) (lf 14161240211) (lf 14161240211)) (node (lf 16443138197) (lf 1080963973643681836) (lf 16443138197) (lf 16443138197)) (node (lf 5839167513) (lf 108858027147334) (lf 5839167513) (lf 5839167513)) (node (lf 16980599027) (lf 846767994779959334) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 1080981571400237142) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 9150593962542034059310) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 846751502105542664) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 882808886426894396) (lf 8658034785) (lf 8658034785))) (node (node (lf 1843361) (lf 1134990677303099416) (lf 1843361) (lf 1843361)) (node (lf 1630405) (lf 8855419053356566134862) (lf 1630405) (lf 1630405)) (node (lf 16577781927) (lf 8707745985290935238668) (lf 16577781927) (lf 16577781927)) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3490127) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 756690503600504860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315480645) (lf 9150593984532266614870) (lf 7315480645) (lf 7315480645)) (node (lf 15906726091) (lf 8707601874500905631764) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 963877532842246168) (lf 10403029131) (lf 10403029131)) (node (lf 3154468903) (lf 9297942731852075089960) (lf 3154468903) (lf 3154468903)) (node (lf 64327672045651) (lf 860288695038050342) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250566740) (lf 7305712384087305895972) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537312389) (lf 102265520652346) (lf 10537312389) (lf 10537312389)) (node (lf 30239992635415) (lf 1135020364117164076) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733373595) (lf 129757338239056) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245805) (lf 7748461271151486107698) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572181645) (lf 7895909108658213191704) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311901) (lf 954865381221597242) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 6125057699778824273932) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 7453376426261984362564) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174565) (lf 9150368772665060474908) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124504285802479628) (lf 860277697908342792) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1135039063399416036) (lf 7453313349478921994260) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171595) (lf 963877533110681628) (lf 1171595) (lf 1171595)) (node (lf 7583686697) (lf 8043708250025619996712) (lf 7583686697) (lf 7583686697)) (node (lf 134705007206611) (lf 1004410480452206634) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040563618513108) (lf 7748479277853414228004) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642887) (lf 119857706909760) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 819750793988456494) (lf 1515577) (lf 1515577)) (node (lf 6241869853) (lf 6789068426640514777096) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513899808129212) (lf 1098976173398556722) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614215221262) (lf 927825091356885016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4362575929) (lf 1135020364117164096) (lf 4362575929) (lf 4362575929)) (node (lf 1990851) (lf 765688907835981836) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 8707773038774536716358) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (node (lf 11342749833) (lf 7896161312436369653788) (lf 11342749833) (lf 11342749833)) (node (lf 8781650092016033906830) (lf 945832893937762316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 8117450179329202356244) (lf 16040943791) (lf 16040943791))) (node (node (lf 10738565256) (lf 95668450738220) (lf 10738565256) (lf 10738565256)) (node (lf 102816619585683) (lf 9150666016837537234984) (lf 102816619585683) (lf 102816619585683)) (node (lf 5839151127) (lf 1004413780731969604) (lf 5839151127) (lf 5839151127)) (node (lf 70926621122617) (lf 8707773020082839044132) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1269787) (lf 1117005970372755534) (lf 1269787) (lf 1269787)) (node (lf 101717107875993) (lf 9150512897748741242926) (lf 101717107875993) (lf 101717107875993)) (node (lf 121510733455517) (lf 6789167505832317108232) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023663) (lf 8707755016679445807160) (lf 2023663) (lf 2023663))) (node (node (lf 1318945) (lf 8855256894083166552088) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854511682) (lf 1135039055815114816) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906676933) (lf 7231970430594467725324) (lf 15906676933) (lf 15906676933)) (lf 3277113))) (node (node (node (lf 10268778631) (lf 3539325) (lf 10268778631) (lf 10268778631)) (node (lf 7315234859) (lf 92363272060968) (lf 7315234859) (lf 7315234859)) (node (lf 120410819158163) (lf 945837291984273428) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 6789149506826970382372) (lf 7718199347) (lf 7718199347))) (node (node (lf 46731190542357) (lf 837765199141748782) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416491669) (lf 954865381221548076) (lf 12416491669) (lf 12416491669)) (node (lf 8120967253) (lf 1098987168514957382) (lf 8120967253) (lf 8120967253)) (node (lf 16846315739) (lf 9002956955159259398182) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 1008926174237950042) (lf 51129237020685) (lf 51129237020685)) (node (lf 102816351084699) (lf 927841584031465526) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 7453367386077380771848) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 9002893916859104002108) (lf 8657838145) (lf 8657838145))) (node (node (lf 1351843) (lf 8855364980474223640600) (lf 1351843) (lf 1351843)) (node (lf 13289160840) (lf 9150593980134220103758) (lf 13289160840) (lf 13289160840)) (node (lf 1892521) (lf 7748542315054057996300) (lf 1892521) (lf 1892521)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 10773096719422698307588) (lf 9150539907251877609496) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129207314768011) (lf 8855401042256591503444) (lf 129207314768011) (lf 129207314768011)) (node (lf 2040049) (lf 8707809035685718540300) (lf 2040049) (lf 2040049))) (node (node (lf 1122437) (lf 3506559) (lf 1122437) (lf 1122437)) (node (lf 4094009381) (lf 1008898681950535720) (lf 4094009381) (lf 4094009381)) (node (lf 8929206034056162730178) (lf 1099000914557960212) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 6789167521225479897124) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046451145187332) (lf 1008901984982138926) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16443220117) (lf 113254932676652) (lf 16443220117) (lf 16443220117)) (node (lf 1549291054145634328) (lf 990902975072010314) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2072701) (lf 7231970447087142141994) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 1080987068958376032) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150619963546) (lf 1116992771199598646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 909801896888844296) (lf 1843297) (lf 1843297)) (node (lf 17249018081) (lf 7748542341442337062972) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3227987) (lf 1597587) (lf 1597587)) (node (lf 100616656707719) (lf 954848888547016732) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241787973) (lf 9150666044325327929434) (lf 6241787973) (lf 6241787973)) (node (lf 16846250155) (lf 6789167512429386874900) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 1116982327987077144) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 8855274917277769089064) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820741) (lf 1004410480183771174) (lf 6241820741) (lf 6241820741)) (node (lf 16980549875) (lf 6936804524210208047140) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237015) (lf 963877535123947578) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 1008923970718318636) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 1098993765584724050) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 882803388868755506) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615939732) (lf 6715371531134182948888) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021021) (lf 8265069188806141919290) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 7231862344203410636812) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 7748542345840383574084) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 3825541157) (lf 9150422815860589019164) (lf 3825541157) (lf 3825541157)) (node (lf 43435743043599) (lf 1062924286098661384) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554573168868) (lf 9002839851673342902292) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13892706443) (lf 1135014318951071772) (lf 13892706443) (lf 13892706443)) (node (lf 7583834153) (lf 8265096200508301541416) (lf 7583834153) (lf 7583834153)) (node (lf 134705007206597) (lf 122607492530226) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130803) (lf 882795692287361060) (lf 16712130803) (lf 16712130803))) (node (node (lf 3825410069) (lf 131954482479168) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136297) (lf 927837185984954414) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389402717) (lf 9002677715489687502856) (lf 8389402717) (lf 8389402717)) (node (lf 1007711) (lf 846777890384609336) (lf 1007711) (lf 1007711))) (node (node (lf 1826977) (lf 1080947480969183256) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 1135023662652096576) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 7231925394598193938444) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 9002956974950468698186) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 8265105201110486532124) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513271053890756686) (lf 1062972117002059788) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1974385) (lf 8707773011286746021908) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 13086752812) (lf 10134659219) (lf 10134659219)) (node (lf 12416606357) (lf 981880382318559276) (lf 12416606357) (lf 12416606357)) (node (lf 1108007568553951430) (lf 1004418178778546244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249018101) (lf 8707854084876131860516) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537361547) (lf 1008922877850550356) (lf 10537361547) (lf 10537361547)) (node (lf 136901614182553) (lf 8043744282121173909550) (lf 136901614182553) (lf 136901614182553)) (node (lf 139103053717661) (lf 7748434226463977652232) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445859000902036996286) (lf 1062950674377605176) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6509830169) (lf 927825091357048856) (lf 6509830169) (lf 6509830169)) (node (lf 14430101703) (lf 8855392031758801862734) (lf 14430101703) (lf 14430101703)) (node (lf 6912794663) (lf 8707709956493916209164) (lf 6912794663) (lf 6912794663)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 9150548914451132366872) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173196812426) (lf 8855446078252865290324) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1117024664420122792) (lf 6789140490831622602772) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1384585) (lf 878297595049787416) (lf 1384585) (lf 1384585)) (node (lf 7315365933) (lf 783718698434543656) (lf 7315365933) (lf 7315365933)) (node (lf 8929206034056095482002) (lf 1004413778584485924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 7453250307880231714852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670547) (lf 1116999921649516590) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098981675520901268) (lf 123151745286188) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 104575551798932480008470554) (lf 1098989367538212938) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329235005) (lf 8707709972986590625834) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386186381) (lf 1117024659922944112) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 8265069186607118663734) (lf 35738222026781) (lf 35738222026781)) (node (lf 140752589668572) (lf 1062924286098538504) (lf 140752589668572) (lf 140752589668572)) (node (lf 3187075) (lf 1062952873400860732) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3178841) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 1134992876326191132) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241787917) (lf 105014501302310) (lf 6241787917) (lf 6241787917)) (node (lf 8389533805) (lf 6789203541226405904404) (lf 8389533805) (lf 8389533805))) (node (node (lf 10537246859) (lf 783715955829489692) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260774) (lf 981877083783823400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704818709) (lf 1004413778718703654) (lf 5704818709) (lf 5704818709)) (node (lf 16980582645) (lf 8117396144929766834212) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893331) (lf 1080966176089964602) (lf 10268893331) (lf 10268893331)) (node (lf 100617327796375) (lf 1080983764853276716) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817045) (lf 1098999263142862940) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664527069) (lf 891810588123512882) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270363) (lf 8264898033328603856920) (lf 270363) (lf 270363)) (node (lf 532543) (lf 9298276008120105762874) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 7748371178268217606156) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 1062957271447371844) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 1008892084880932892) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532717255) (lf 860278797688422412) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927727) (lf 7748479269057321205780) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722761) (lf 92369916002344) (lf 9597722761) (lf 9597722761)) (node (lf 11289920815357025861650) (lf 8265105207707556298792) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098999269653364932) (lf 882808887433527356) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880279) (lf 9002893903664964468772) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094446217) (lf 138546787147840) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524816023577) (lf 1008901980485582894) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241820701) (lf 6936714436824497684488) (lf 6241820701) (lf 6241820701)) (node (lf 2105583) (lf 882806687403638840) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 7822203197156533583896) (lf 1826971) (lf 1826971)) (node (lf 1728707) (lf 1117010363385823296) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 6936804511016068513804) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 1099008059235991632) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944579064422562) (lf 8855446047466539712540) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102157552558725185994768402) (lf 846758100181942292) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952557) (lf 8117513229723985657876) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013723795) (lf 119857706909740) (lf 12013723795) (lf 12013723795)) (node (lf 16443220147) (lf 1135002771930857516) (lf 16443220147) (lf 16443220147)) (node (lf 9076798001593970114710) (lf 1062972120760156228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 8707691956389057855526) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 981902379597906006) (lf 14698111123) (lf 14698111123)) (node (lf 32439015923739) (lf 8855419035764380090414) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232520860) (lf 7231970428395444469768) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 9003002001051137835064) (lf 8658067553) (lf 8658067553))) (node (node (lf 15100813469) (lf 1008889885857677336) (lf 15100813469) (lf 15100813469)) (node (lf 14430036103) (lf 9150548944137946316878) (lf 14430036103) (lf 14430036103)) (node (lf 1892519) (lf 882782498147827724) (lf 1892519) (lf 1892519)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 9150666008041444212760) (lf 1368103) (lf 1368103)) (node (lf 7315529803) (lf 8855419057754612645974) (lf 7315529803) (lf 7315529803)) (node (lf 7181262891) (lf 738671708118220820) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885804043) (lf 927848735823216664) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 8264925063722461151272) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852433491) (lf 1098968476817285156) (lf 7852433491) (lf 7852433491)) (node (lf 112434676557187077582389332) (lf 9002776810074652622884) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10268876933) (lf 1008906383028650038) (lf 10268876933) (lf 10268876933)) (node (lf 1499191) (lf 1008919572671741996) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 120952655151184) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 9003001993354556440618) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914654638221) (lf 702645107706527768) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860061) (lf 8855446061760190873654) (lf 68723570860061) (lf 68723570860061)) (node (lf 140752589668512) (lf 6272559594774731063308) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326211) (lf 9002956967253887303740) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 8043564128240474112028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315431437) (lf 120959097626716) (lf 7315431437) (lf 7315431437)) (node (lf 110016824881924623630630956) (lf 6936804515414115024916) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3154239499) (lf 89620667170844) (lf 3154239499) (lf 3154239499)) (node (lf 4362461229) (lf 1134999473396121640) (lf 4362461229) (lf 4362461229)) (node (lf 64327672045589) (lf 990896932522786854) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549861) (lf 7305757420083579682852) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159251) (lf 116553870237760) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 1117024657037197356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869909) (lf 6936606350433440595976) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131228) (lf 9002920932959310135346) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221199) (lf 819738698689380376) (lf 221199) (lf 221199)) (node (lf 1564859) (lf 1008919572671742016) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 8707610877302113878028) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 8707854102468317904964) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3441009) (lf 4764803079) (lf 4764803079)) (node (lf 11342766217) (lf 7896134290838605381660) (lf 11342766217) (lf 11342766217)) (node (lf 999912930287337614) (lf 1004413776973873164) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194319) (lf 7305793440084505690132) (lf 16175194319) (lf 16175194319))) (node (node (lf 9530605704) (lf 1008898686447255592) (lf 9530605704) (lf 9530605704)) (node (lf 12550824083) (lf 8855419032465845207080) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653250196) (lf 1062952873400983612) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577650871) (lf 909817290051633188) (lf 16577650871) (lf 16577650871))) (node (node (lf 828746454143238280) (lf 1008919577168183374) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639145) (lf 7822347324439237607470) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218715) (lf 6789149491433807593480) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056431) (lf 9002893914660080746552) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 9150368770466037219352) (lf 1564815) (lf 1564815)) (node (lf 14295801989) (lf 1117015860944044096) (lf 14295801989) (lf 14295801989)) (node (lf 1876165) (lf 828739302619283468) (lf 1876165) (lf 1876165)) (lf 3359031))) (node (node (node (lf 9740061028098481635332) (lf 3391869) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3020251173) (lf 783718697226567720) (lf 3020251173) (lf 3020251173)) (node (lf 133605092925651) (lf 1004413777510744084) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679219) (lf 9003001981259928535060) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 131954482479148) (lf 14161436819) (lf 14161436819)) (node (lf 12685090981) (lf 1116992771199516716) (lf 12685090981) (lf 12685090981)) (node (lf 8120967255) (lf 122608834707526) (lf 8120967255) (lf 8120967255)) (node (lf 16980599019) (lf 8707709970787567370278) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 1117010366271782998) (lf 1286173) (lf 1286173)) (node (lf 103916399648939) (lf 9298167915131978907694) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 7748479262460251439112) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 7748515319844572790844) (lf 8658034753) (lf 8658034753))) (node (node (lf 303139) (lf 7896134288639582126104) (lf 303139) (lf 303139)) (node (lf 13356277897) (lf 9150566958536455831630) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 7453376395475658784780) (lf 15503777959) (lf 15503777959)) (lf 3195205)))) (node (node (node (node (lf 1204363) (lf 3539279) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 8855193845887406506012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5033730061) (lf 9298167937122211463254) (lf 5033730061) (lf 5033730061)) (node (lf 15906726059) (lf 9002749779680795328532) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 981891931351760920) (lf 11476770955) (lf 11476770955)) (node (lf 3154436111) (lf 819747495453573160) (lf 3154436111) (lf 3154436111)) (node (lf 51132995624981) (lf 828753597277077542) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028083) (lf 7453286336677250744356) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117108525670533) (lf 107214866481210) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 963886874261880876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 134148203995216) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180253) (lf 7305757427780161077298) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730837) (lf 8264843990133075312664) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570745373) (lf 1008908577555349562) (lf 68723570745373) (lf 68723570745373)) (node (lf 942183) (lf 6272631652368769122316) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 7748524331441874059332) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 837755296893321244) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285802430476) (lf 860278797419986952) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1135039063399416036) (lf 828743700665794580) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171591) (lf 981891931620196380) (lf 1171591) (lf 1171591)) (node (lf 7583834159) (lf 8265069178910537269288) (lf 7583834159) (lf 7583834159)) (node (lf 121510330785941) (lf 93464864358442) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 8707709969688055742500) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 119859854393408) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558569) (lf 837765192497971246) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605853) (lf 7231790284410349322248) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 9002956961756329164850) (lf 1056891) (lf 1056891))) (node (node (lf 1319067) (lf 954846689523761176) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 963886874261880896) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 7748398199865981878284) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 8117513257211776352326) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3178869) (lf 10134560903) (lf 10134560903)) (node (lf 12416524425) (lf 8043735265026314502172) (lf 12416524425) (lf 12416524425)) (node (lf 6510223439) (lf 1004418175020449804) (lf 6510223439) (lf 6510223439)) (node (lf 16040911055) (lf 8707745989688981749780) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 100066497314860) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 9298239969427482083368) (lf 133603213631667) (lf 133603213631667)) (node (lf 7986667591) (lf 107758515519556) (lf 7986667591) (lf 7986667591)) (node (lf 8121131065) (lf 1062939679261327396) (lf 8121131065) (lf 8121131065))) (node (node (lf 3959660571) (lf 1135020368882270286) (lf 3959660571) (lf 3959660571)) (node (lf 136901614297241) (lf 9298086850338686091310) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103053766813) (lf 6936741458422261956616) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 909828285167910968) (lf 2023647) (lf 2023647))) (node (node (lf 2214830105) (lf 9150404799263056248856) (lf 2214830105) (lf 2214830105)) (node (lf 12027664488512300269574) (lf 1135043453861691456) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906676901) (lf 7305757406889440149516) (lf 15906676901) (lf 15906676901)) (lf 3359035))) (node (node (node (lf 11342520455) (lf 3359103) (lf 11342520455) (lf 11342520455)) (node (lf 33538124898341) (lf 927833887449907240) (lf 33538124898341) (lf 33538124898341)) (node (lf 133604958691475) (lf 990873288258060308) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577896691) (lf 6936723459416915230756) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182728842672787832836) (lf 95668450885678) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16443187365) (lf 1008908577555300396) (lf 16443187365) (lf 16443187365)) (node (lf 6510256153) (lf 111057050402890) (lf 6510256153) (lf 6510256153)) (node (lf 16846315707) (lf 8707854085975643488294) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 1008926176385433690) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260109995) (lf 954863182198341686) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 882780299124572168) (lf 1843423) (lf 1843423)) (node (lf 17249050873) (lf 7453376421863937851452) (lf 17249050873) (lf 17249050873))) (node (node (lf 1368227) (lf 9150512885654113337368) (lf 1368227) (lf 1368227)) (node (lf 6107553867) (lf 9298167932724164952142) (lf 6107553867) (lf 6107553867)) (node (lf 1974501) (lf 8117477196528920117260) (lf 1974501) (lf 1974501)) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (node (lf 10773348923201055662114) (lf 8043744270026546003992) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1053962173398212802) (lf 9150548947436481200212) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712081577) (lf 8707854071681992327180) (lf 16712081577) (lf 16712081577))) (node (node (lf 10268778629) (lf 878287699444989976) (lf 10268778629) (lf 10268778629)) (node (lf 3020201997) (lf 1080956277062205480) (lf 3020201997) (lf 3020201997)) (node (lf 8043744303020015894674) (lf 860278799299035172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 6936741473815424745508) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268876947) (lf 1008913530592428078) (lf 10268876947) (lf 10268876947)) (node (lf 16443023509) (lf 116553870213164) (lf 16443023509) (lf 16443023509)) (node (lf 1549304248285167640) (lf 1004423676739420234) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 68727732084797) (lf 7305757423382114566186) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85837127663781805736230924) (lf 1117015863829921888) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227823600260169882) (lf 1135007169977516086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321745) (lf 8707773004689676255240) (lf 6510321745) (lf 6510321745)) (node (lf 17248952545) (lf 8117477222917199183932) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 1008892084880769052) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315529797) (lf 9150666047623862812768) (lf 7315529797) (lf 7315529797)) (node (lf 15772246187) (lf 8117333085738890510356) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 1116999920173121560) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 927833887450071080) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852499029) (lf 891817740720455718) (lf 7852499029) (lf 7852499029)) (node (lf 16443662549) (lf 7231952429390097743908) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691192343) (lf 981886984287633466) (lf 3691192343) (lf 3691192343)) (node (lf 101717107859607) (lf 1080981565829988396) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 1099000918718709842) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 7748515314347014651954) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414157133615939724) (lf 756688304577249304) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091037) (lf 9298113878533520130106) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 7305649320498383061004) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 8117477227315245695044) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 2751766537) (lf 9297996768450533867548) (lf 2751766537) (lf 2751766537)) (node (lf 100949364644900102929465414) (lf 1098953083654496264) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 7231970434992514236436) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 92369915838504) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 8855392010868080934952) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1004410481391730744) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 7748515306650433257508) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410057) (lf 136350381572160) (lf 3825410057) (lf 3825410057)) (node (lf 66524279136281) (lf 954858784151830574) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321693) (lf 6125057697579801018376) (lf 6510321693) (lf 6510321693)) (node (lf 115457138689183988937637950) (lf 8117414170323392626744) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 1116976278525018136) (lf 1269911) (lf 1269911)) (node (lf 1614019) (lf 981902372551442496) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 7305712370893166362636) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 8707854105766852788298) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 11208417415) (lf 11208417415)) (node (lf 129205167055019) (lf 9150548916650155622428) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 1098955282677751820) (lf 1728595) (lf 1728595)) (node (lf 7584194641) (lf 9002920916466635718676) (lf 7584194641) (lf 7584194641))) (node (node (lf 10403094675) (lf 113260637044780) (lf 10403094675) (lf 10403094675)) (node (lf 16443187379) (lf 1008901980485435436) (lf 16443187379) (lf 16443187379)) (node (lf 999917328870719638) (lf 990899676537126980) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712114361) (lf 9003074047650059616292) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550643867) (lf 1080980471888609364) (lf 12550643867) (lf 12550643867)) (node (lf 1116994424628641944) (lf 8265105211006091182126) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1135030266232520916) (lf 6936804508817045258248) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105473) (lf 8117513249515194957880) (lf 2105473) (lf 2105473))) (node (node (lf 6510092321) (lf 954846689523925016) (lf 6510092321) (lf 6510092321)) (node (lf 15503843527) (lf 8043744299713359953998) (lf 15503843527) (lf 15503843527)) (node (lf 1958119) (lf 9002857861673805905932) (lf 1958119) (lf 1958119)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 11342749829) (lf 9298122867041077215256) (lf 11342749829) (lf 11342749829)) (node (lf 8634058124478159274122) (lf 9150593983432754987092) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 6936714443421567451156) (lf 1925227) (lf 1925227))) (node (node (lf 11342651529) (lf 878301993096364056) (lf 11342651529) (lf 11342651529)) (node (lf 7315234829) (lf 7600842277067709333544) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 90166329475108) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 765702101975515172) (lf 2007157) (lf 2007157))) (node (node (lf 14295408787) (lf 1135002774548742190) (lf 14295408787) (lf 14295408787)) (node (lf 1098979476094877844) (lf 131948912050220) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 104576584825608357357961242) (lf 1099000918181838922) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 9002893906963499352106) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230797) (lf 1117024662070427760) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 7896161326730020814902) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709958095008) (lf 1098953083654373384) (lf 123709958095008) (lf 123709958095008)) (node (lf 3219847) (lf 1098981670956695612) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 6862972507520915324956) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315529741) (lf 105015709261880) (lf 7315529741) (lf 7315529741)) (node (lf 68727060930605) (lf 7231925398996240449556) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537246853) (lf 878297595318222876) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664260750) (lf 1008898681950699560) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852433429) (lf 105014501179430) (lf 7852433429) (lf 7852433429)) (node (lf 16712114405) (lf 8707691955289546227748) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893319) (lf 1116999922454822970) (lf 10268893319) (lf 10268893319)) (node (lf 135801968418983) (lf 1080987063388209196) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321755) (lf 1099008059235991647) (lf 6510321755) (lf 6510321755)) (node (lf 139104664527037) (lf 9002902918560800620594) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270351) (lf 8855193843688383250456) (lf 270351) (lf 270351)) (node (lf 516155) (lf 954876376337989696) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 8117306059743079727116) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 8117513256112264724548) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11342766245) (lf 1080949679992602652) (lf 11342766245) (lf 11342766245)) (node (lf 113813078204559) (lf 882782499154460684) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 8117414150532183326740) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805682313) (lf 107213658521640) (lf 10805682313) (lf 10805682313)) (node (lf 12550856883) (lf 8855401018067335692328) (lf 12550856883) (lf 12550856883)) (node (lf 990909030104334484) (lf 1004410481660166204) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880247) (lf 7453376408669798318116) (lf 16577880247) (lf 16577880247))) (node (node (lf 6789122479188201341064) (lf 138551552344128) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279021593) (lf 1080959575597252654) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718556701) (lf 738665111048454152) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 7748515317645549535288) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 7895990173451506008088) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 1008926169741606976) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 7231952416195958210572) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 9003002015344788996178) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 1053937981793255562) (lf 9298167905236374257692) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438002440724053245970) (lf 882786897200971796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541484) (lf 8707809040083765051412) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161207443) (lf 123156241842220) (lf 14161207443) (lf 14161207443)) (node (lf 12013838485) (lf 100059853537324) (lf 12013838485) (lf 12013838485)) (node (lf 6510272597) (lf 1098986069003329604) (lf 6510272597) (lf 6510272597)) (node (lf 8389615675) (lf 7231970444888118886438) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 1008923975214694486) (lf 12550627467) (lf 12550627467)) (node (lf 67623924949035) (lf 9150566940944269787182) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135028616763703452) (lf 7305757404690416893960) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067521) (lf 7305793462074738245692) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319065) (lf 1080947480969347096) (lf 1319065) (lf 1319065)) (node (lf 127008023109831) (lf 9298122896727891165262) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 7748515293456293724172) (lf 16040911015) (lf 16040911015)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 756690502258327580) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436432397) (lf 9150566962934502342742) (lf 5436432397) (lf 5436432397)) (node (lf 16040960235) (lf 7748371182666264117268) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 954870333587488792) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723149) (lf 8855220874082240544808) (lf 59927477723149) (lf 59927477723149)) (node (lf 5704933397) (lf 860280998456541222) (lf 5704933397) (lf 5704933397)) (node (lf 13724918087124272316500) (lf 6789203550022498926628) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 117108257235077) (lf 1008913531129298998) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772796967) (lf 1080977167783411756) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 122610311200848) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 7231952437086679138354) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682637) (lf 6862891440528599253016) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221912093) (lf 9150666024534118629430) (lf 35738221912093) (lf 35738221912093)) (node (lf 843877) (lf 6789068428839538032652) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 8707854098070271393852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 8264925057125391384604) (lf 1384489) (lf 1384489)) (node (lf 7315628045) (lf 129755190755423) (lf 7315628045) (lf 7315628045)) (node (lf 139104396091627) (lf 7231952420594004721684) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154239495) (lf 107212853215260) (lf 3154239495) (lf 3154239495)) (node (lf 7583686701) (lf 7822347321140702724136) (lf 7583686701) (lf 7583686701)) (node (lf 64327135043605) (lf 1062954526560845862) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 7453331372673524531236) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642899) (lf 116561319460928) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 1135039055815114796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 630578719991365640) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131196) (lf 945853783786258482) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778267) (lf 837753097467297816) (lf 778267) (lf 778267)) (node (lf 1564855) (lf 1080977167783411776) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 6936741460621285212172) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 9003002007648207601732) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 8043708243428550230044) (lf 101716168319113) (lf 101716168319113)) (node (lf 1071978770998050958) (lf 76972189941772) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194287) (lf 882786896194338836) (lf 16175194287) (lf 16175194287))) (node (node (lf 10738581644) (lf 1008913530189774888) (lf 10738581644) (lf 10738581644)) (node (lf 16308986035) (lf 8855446054063609479208) (lf 16308986035) (lf 16308986035)) (node (lf 1761367) (lf 1004411581708681284) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 7748542328248197529636) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 828750302635278472) (lf 1008919579315667022) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416639129) (lf 8043708253324154880046) (lf 12416639129) (lf 12416639129)) (node (lf 123709890977949) (lf 6936723444023752441864) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056415) (lf 891813886658396216) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 819738699360550936) (lf 1826959) (lf 1826959)) (node (lf 1026937276495052932) (lf 1135030259721961536) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876133) (lf 8117396131735627300876) (lf 1876133) (lf 1876133)) (lf 3424567))) (node (node (node (lf 1188972293469052934) (lf 3416479) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 4094009387) (lf 819747494782402600) (lf 4094009387) (lf 4094009387)) (node (lf 118211795902611) (lf 81370236452884) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896947) (lf 9003074038853966594068) (lf 7986896947) (lf 7986896947))) (node (node (lf 7748434236364146507923) (lf 136350381572140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685090965) (lf 1135007169977434156) (lf 12685090965) (lf 12685090965)) (node (lf 6510272537) (lf 945864779774967878) (lf 6510272537) (lf 6510272537)) (node (lf 16980599003) (lf 7748515307749944885286) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537051025421) (lf 1117010368419266646) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399583387) (lf 9150666020136072118318) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 8707709954294892953608) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 8117450201319434911804) (lf 8657969249) (lf 8657969249))) (node (node (lf 319523) (lf 8043708241229526974488) (lf 319523) (lf 319523)) (node (lf 1630345) (lf 9298140911126400680014) (lf 1630345) (lf 1630345)) (node (lf 1974503) (lf 8707754992490189996044) (lf 1974503) (lf 1974503)) (lf 3260741)))) (node (node (node (node (lf 1335435) (lf 3211601) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 9297915703657241051164) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315628107) (lf 9150666042126304673878) (lf 7315628107) (lf 7315628107)) (node (lf 16040943819) (lf 7231871355800711905300) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 1008895936929988632) (lf 13624254603) (lf 13624254603)) (node (lf 7449468967) (lf 8855256902879259574312) (lf 7449468967) (lf 7449468967)) (node (lf 64327135158341) (lf 860290894061338662) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320661) (lf 801730898994544676) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14295474325) (lf 927843788759089210) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730989123407757334) (lf 1008922871206674476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 134155384815696) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180221) (lf 846774591849726002) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719730829) (lf 9297861658262689251352) (lf 121508719730829) (lf 121508719730829)) (node (lf 11658900736126696652828) (lf 1080966172667019322) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 942187) (lf 6567779557548658819084) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 8707755023276515573828) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 3825541159) (lf 7822257242551085383708) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 860288693024784392) (lf 1695823) (lf 1695823)) (node (lf 131957302051044) (lf 7748461254658811691028) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1433743) (lf 1008895937198424092) (lf 1433743) (lf 1433743)) (node (lf 4362444841) (lf 8855364989270316662824) (lf 4362444841) (lf 4362444841)) (node (lf 134704470319301) (lf 1004410480989077554) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147479) (lf 9002857874867945439268) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 123156241842240) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 7822257252446690033710) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321749) (lf 666607517010395144) (lf 6510321749) (lf 6510321749)) (node (lf 1056879) (lf 7231970454783723536440) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 963853888912719896) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 1008922871206674496) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 8117333081340843999244) (lf 1597603) (lf 1597603)) (node (lf 3178789) (lf 990902974870585418) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3195253) (lf 11208302727) (lf 11208302727)) (node (lf 828755251310133384) (lf 8265096193911231774748) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7583965263) (lf 990868890211549196) (lf 7583965263) (lf 7583965263)) (node (lf 16040911023) (lf 9002893894868871446548) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 102265520603180) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 837765192095219756) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5839052823) (lf 122608700489796) (lf 5839052823) (lf 5839052823)) (node (lf 13872528070710259515448) (lf 1098968476817162276) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6107144219) (lf 963886881576763476) (lf 6107144219) (lf 6107144219)) (node (lf 12416524441) (lf 8265096203806836424750) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 8707628889501600137224) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023615) (lf 8117477220718175928376) (lf 2023615) (lf 2023615))) (node (node (lf 4362346525) (lf 837753097870065688) (lf 4362346525) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 7896161339924160348238) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443547845) (lf 7453331359479384997900) (lf 16443547845) (lf 16443547845)) (lf 3506491))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 954855485616783400) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361377491) (lf 1062930883168428052) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 8707610890496253411364) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981046451145187346) (lf 107214061174830) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16443187349) (lf 1080966172666970156) (lf 16443187349) (lf 16443187349)) (node (lf 8120868889) (lf 122609103142986) (lf 8120868889) (lf 8120868889)) (node (lf 16846250203) (lf 6936777505910978658346) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127537679366701088780) (lf 1117012567442522202) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7010609527555859234970) (lf 981884780365217846) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 7748515291257270468616) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 7748524327043827548220) (lf 17249050865) (lf 17249050865))) (node (node (lf 1400995) (lf 7896161310237346398232) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 9150666037728258162766) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040037) (lf 8707773006888699510796) (lf 2040037) (lf 2040037)) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3244363) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 8265105198911463276568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 9298122900026426048596) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974441) (lf 6272631656766815633428) (lf 1974441) (lf 1974441))) (node (node (lf 11342651529) (lf 89620398571544) (lf 11342651529) (lf 11342651529)) (node (lf 7315234853) (lf 1116985074618040360) (lf 7315234853) (lf 7315234853)) (node (lf 8929188018558074372242) (lf 860288694903832612) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 7231889378995314442276) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108257235091) (lf 1080959579020197934) (lf 117108257235091) (lf 117108257235091)) (node (lf 846777896962130068) (lf 117653516058668) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1794139) (lf 1062960569982378058) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 7453331375972059414570) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86322065875085) (lf 1117015865977405536) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 7896134305132256542774) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 945830694042075144) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1157563659344281824) (lf 8707773033276978577468) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1089541) (lf 3293523) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 1080949679992438812) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436383245) (lf 9298240000213807661152) (lf 5436383245) (lf 5436383245)) (node (lf 9224444023324234301610) (lf 8707628896098669903892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 1135014318682636312) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 954855485616947240) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241820693) (lf 1004411579695415334) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028069) (lf 7453313358275015016484) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838675991) (lf 1008908582051905594) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669479) (lf 1117010363385823276) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 1062970465587028060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653501) (lf 9002893911361545863218) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414155484147122316) (lf 7822176175558769311768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138551150198940) (lf 8265105217603160948794) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876163) (lf 7453223273088327909388) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 8707773037675025088580) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 927827290380304412) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465358) (lf 666609717040283660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 7453331363877431509012) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 107213658357800) (lf 13892706439) (lf 13892706439)) (node (lf 11289668611578869858322) (lf 9150539916047970631720) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 134705007206549) (lf 101161445752888) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130775) (lf 8117450188125295378468) (lf 16712130775) (lf 16712130775))) (node (node (lf 84626873552489231146975240) (lf 136352529055808) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953443865) (lf 963865983540789294) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057693) (lf 6272631650169745866760) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 8707709980683172020280) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 1134990677302935576) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 1008923970718318656) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 7748434228663000907788) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 1062970465587003472) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (node (lf 129204361715851) (lf 8265123215508996046876) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618231379) (lf 860278798225293332) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242064) (lf 1062930883168305172) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12013707411) (lf 116561319460908) (lf 12013707411) (lf 12013707411)) (node (lf 12685041829) (lf 1080959575597105196) (lf 12685041829) (lf 12685041829)) (node (lf 1108007568553951382) (lf 1004423676336767044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018041) (lf 6936741474914936373286) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698127515) (lf 1117009268907638868) (lf 14698127515) (lf 14698127515)) (node (lf 1531963) (lf 9150548926545760272430) (lf 1531963) (lf 1531963)) (node (lf 1008927827197329564) (lf 828737103596027912) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067577) (lf 9002956965054864048184) (lf 8658067577) (lf 8658067577))) (node (node (lf 10805813401) (lf 963853888912883736) (lf 10805813401) (lf 10805813401)) (node (lf 13893165191) (lf 8265105228598277226574) (lf 13893165191) (lf 13893165191)) (node (lf 2023655) (lf 7305793435686459179020) (lf 2023655) (lf 2023655)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 15369314469) (lf 8855446045267516456984) (lf 15369314469) (lf 15369314469)) (node (lf 5436432453) (lf 9150666041026793046100) (lf 5436432453) (lf 5436432453)) (node (lf 7315742795) (lf 7231862348601457147924) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885787659) (lf 878304192119652376) (lf 2885787659) (lf 2885787659)) (node (lf 33538124849165) (lf 7822203205952626606120) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241820755) (lf 1062939679261450276) (lf 6241820755) (lf 6241820755)) (node (lf 68727597867093) (lf 8117333094534983532580) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537345173) (lf 107214598045750) (lf 10537345173) (lf 10537345173)) (node (lf 1098981675118133396) (lf 136347495432236) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 104576584825608357357895706) (lf 115455096930384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419804) (lf 8707773023381373927466) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521223348365) (lf 1135039060579942512) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064438813) (lf 8265105215404137693238) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214564941984) (lf 9002956938666584981512) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3285391) (lf 8117513251714218213436) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 1409392645) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 783712101364776988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315628101) (lf 105015977697340) (lf 7315628101) (lf 7315628101)) (node (lf 7584194605) (lf 801722102901522452) (lf 7584194605) (lf 7584194605))) (node (node (lf 85771370446980) (lf 837759151358033948) (lf 85771370446980) (lf 85771370446980)) (node (lf 1071961176664227982) (lf 1080956277062369320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 91265841102886) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114389) (lf 9002839860469435924516) (lf 16712114389) (lf 16712114389))) (node (node (lf 12282175639) (lf 113260637044800) (lf 12282175639) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 1117015860944044076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057755) (lf 1099008066416705644) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 909824986633027634) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 778273) (lf 9150341748868272947224) (lf 778273) (lf 778273)) (node (lf 516151) (lf 963883575726948416) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 8707601870102859120652) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 8707809066472044118084) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 1116978477548437532) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717199) (lf 1004410478438940684) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194347) (lf 8707709960891962720276) (lf 16175194347) (lf 16175194347))) (node (node (lf 87970460827784) (lf 954870334661230632) (lf 87970460827784) (lf 87970460827784)) (node (lf 12282388627) (lf 9150548923247225389096) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 103360469008444) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 7748524313849688014884) (lf 16577781975) (lf 16577781975))) (node (node (lf 720660063086346376) (lf 954876383787122766) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11511056563710617518104) (lf 1116988373153087534) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8389369885) (lf 8707601867903835865096) (lf 8389369885) (lf 8389369885)) (node (lf 2105535) (lf 8117450199120411656248) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 8264925054926368129048) (lf 1564823) (lf 1564823)) (node (lf 11953940565910645915652) (lf 1080983764853276736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941733) (lf 7305739392490930634764) (lf 1941733) (lf 1941733)) (node (lf 3162419) (lf 9003074072938827055186) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1188963496369373188) (lf 3219847) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1053944578863022218) (lf 9150666010240467468316) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020455122562727954) (lf 1004410478975811604) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 9002956945263654748180) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 123158389325868) (lf 12013756563) (lf 12013756563)) (node (lf 16443138213) (lf 1008906378532012076) (lf 16443138213) (lf 16443138213)) (node (lf 8120885333) (lf 1099000917779185732) (lf 8120885333) (lf 8120885333)) (node (lf 8255135803) (lf 7453331373773036159014) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 1008923977362178134) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 8855446057362144362542) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232471708) (lf 7453331357280361742344) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658034801) (lf 7453367414664683094076) (lf 8658034801) (lf 8658034801))) (node (node (lf 15100813465) (lf 1116976278525181976) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 8265123242996786741326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 8117450174931155845132) (lf 16577781959) (lf 16577781959)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 6420223628153316507676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6241738821) (lf 8855446079352376918102) (lf 6241738821) (lf 6241738821)) (node (lf 16846266603) (lf 8117306064141126238228) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 963859940656201752) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 9150368779262130241576) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 860285396503117862) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936101522781798484) (lf 7231925407792333471780) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295441557) (lf 1116999922186387510) (lf 14295441557) (lf 14295441557)) (node (lf 65424767508531) (lf 1117005965339246636) (lf 65424767508531) (lf 65424767508531)) (node (lf 138003542139083) (lf 129749620613200) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792886373586534460) (lf 7305739413381651562546) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386137229) (lf 702645109048705048) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311917) (lf 927843783054721082) (lf 68723839311917) (lf 68723839311917)) (node (lf 876645) (lf 6936642381429482881036) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 9003074060844199149628) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 4630814725) (lf 4630814725)) (node (lf 2751782949) (lf 8855220867485170778140) (lf 2751782949) (lf 2751782949)) (node (lf 12249052440094292082700) (lf 630578720997998600) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 139104396091621) (lf 7305739396888977145876) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301985295) (lf 954870333855924252) (lf 5301985295) (lf 5301985295)) (node (lf 4362461225) (lf 7896134297435675148328) (lf 4362461225) (lf 4362461225)) (node (lf 121510330785989) (lf 1098983323579875366) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443547861) (lf 846766895268331556) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282159239) (lf 117660831105088) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 1135043453861691436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369947) (lf 6051198663690790535176) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345000124) (lf 990889780731052082) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 778263) (lf 83567179038744) (lf 778263) (lf 778263)) (node (lf 1564847) (lf 1117005965339246656) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 7305676342096147333132) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 9003074065242245660740) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 12416524453) (lf 8265069172313467502620) (lf 12416524453) (lf 12416524453)) (node (lf 1071978770998018190) (lf 122604942393356) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943823) (lf 7748515297854340235284) (lf 16040943823) (lf 16040943823))) (node (node (lf 10738581640) (lf 1080971124227833896) (lf 10738581640) (lf 10738581640)) (node (lf 16308920467) (lf 9150593959243499175976) (lf 16308920467) (lf 16308920467)) (node (lf 5839151175) (lf 909834883244310596) (lf 5839151175) (lf 5839151175)) (node (lf 2039929) (lf 8117477209723059650596) (lf 2039929) (lf 2039929))) (node (node (lf 828750302635262088) (lf 1080977173353726030) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622839) (lf 8265069182209072152622) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766869) (lf 8707610875103090622472) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056383) (lf 8117459206319666413624) (lf 2056383) (lf 2056383))) (node (node (lf 8191210140627507527822) (lf 8043600154838469885976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 1117024657037197376) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 8707691942095406694412) (lf 16443613413) (lf 16443613413)) (lf 3506487))) (node (node (node (lf 1188972293469052932) (lf 3506557) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3020251149) (lf 837761893560320040) (lf 3020251149) (lf 3020251149)) (node (lf 133605361361107) (lf 122605479264276) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332403) (lf 6272640672762163413028) (lf 8255332403) (lf 8255332403))) (node (node (lf 1220629) (lf 136352529055788) (lf 1220629) (lf 1220629)) (node (lf 16443220153) (lf 102258876825644) (lf 16443220153) (lf 16443220153)) (node (lf 8120885273) (lf 1004418178912763974) (lf 8120885273) (lf 8120885273)) (node (lf 16980598971) (lf 9002893904764476096550) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 1135024766928781398) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393259) (lf 9298239972726016966702) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 9002857859474782650376) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 8707746011679214305340) (lf 8657969217) (lf 8657969217))) (node (node (lf 417827) (lf 8265069170114444247064) (lf 417827) (lf 417827)) (node (lf 1613961) (lf 8855446074954330406990) (lf 1613961) (lf 1613961)) (node (lf 2040039) (lf 909804095912099852) (lf 2040039) (lf 2040039)) (lf 3293509)))) (node (node (node (node (lf 1597579) (lf 3162451) (lf 1597579) (lf 1597579)) (node (lf 96218610196615) (lf 783712100156801052) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241738765) (lf 9298276023513268551766) (lf 6241738765) (lf 6241738765)) (node (lf 16040943787) (lf 7748380189865518874644) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 1008913529116033048) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 9150404808059149271080) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 46734814781461) (lf 882810541465698342) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114419) (lf 7748434241857140441124) (lf 16712114419) (lf 16712114419))) (node (node (lf 14295408773) (lf 954865386523361338) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730988573316399126) (lf 1080980466318344236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675210) (lf 990907373118521426) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067049149) (lf 8707709977384637136946) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6936696433977169445004) (lf 756688303235072024) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 1116994970222854202) (lf 12685107357) (lf 12685107357)) (node (lf 106994141370981130044981282) (lf 6789140486433576091660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 9002902928456405270596) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (node (lf 2751782921) (lf 8264979100320919928860) (lf 2751782921) (lf 2751782921)) (node (lf 44535523139655) (lf 74773166686216) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554573168874) (lf 8117396136133673811988) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1695887) (lf 1008913529384468508) (lf 1695887) (lf 1695887)) (node (lf 7583670313) (lf 9150512894450206359592) (lf 7583670313) (lf 7583670313)) (node (lf 117112149942421) (lf 1004411580500721714) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 7305793448880598712356) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 123158389325888) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023607) (lf 8264979110216524578862) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057749) (lf 7748299118475156291592) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056863) (lf 7305757431078695960632) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 981868287690637336) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 1080980466318344256) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 8707628891700623392780) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 1062960569982255178) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3277173) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 9298113862040845713436) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 1004423672578670604) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 9002902902068126203924) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570207763) (lf 10939269164) (lf 5570207763) (lf 5570207763)) (node (lf 12685090995) (lf 95661806960684) (lf 12685090995) (lf 12685090995)) (node (lf 135804116164807) (lf 945863679390810175) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130805) (lf 8117513238520078680100) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107389979) (lf 981901280086278228) (lf 6107389979) (lf 6107389979)) (node (lf 16711622825) (lf 8855392014166615818286) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 7305712368694143107080) (lf 123709890928797) (lf 123709890928797)) (node (lf 1958111) (lf 8707773031077955321912) (lf 1958111) (lf 1958111))) (node (node (lf 6509830173) (lf 7896044216647034552344) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 8043735292514105196622) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369543845) (lf 846753701128798220) (lf 15369543845) (lf 15369543845)) (lf 3522875))) (node (node (node (lf 10268778629) (lf 3408255) (lf 10268778629) (lf 10268778629)) (node (lf 59926403964965) (lf 963862685005742120) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410953375891) (lf 1098983322371915796) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662547) (lf 9002758795676143108132) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981044251920580612) (lf 927837191689322542) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12684927125) (lf 1116994970222805036) (lf 12684927125) (lf 12684927125)) (node (lf 8120967193) (lf 945866978798223434) (lf 8120967193) (lf 8120967193)) (node (lf 16846250171) (lf 6936804527508742930474) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 1135026965952036954) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 1008906378532094006) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 8707745983091911983112) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 8707755018878469062716) (lf 17249050849) (lf 17249050849))) (node (node (lf 1466531) (lf 8265096191712208519192) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 9298239990318203011150) (lf 129207314800843) (lf 129207314800843)) (node (lf 16711983273) (lf 990868890010124300) (lf 16711983273) (lf 16711983273)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p28704 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc219ac3b506690cde1da833689070f2c241438587660e121bfc3b306fd0df61d9837c846307ec118422d83f608b2119c1fb046509be0fe826e89170f2c245448587961212115c1fb045513ae2bf84ea89d315fc27444e78afe139a197c3b5065d0cce1da833285bb07fc16e427183fa09c21f7c3c707dd10261e4840888170f24205448987961222271c57f09c513962bf84e48a4f15f429345238afa148a290c57d0a4114962be85248b1b15ec2c6458b8af6162a2c8c57b0b2142361e3909286b70d6c846506b8bb640fa702c3cb20d516f60fe8e04803316f400c50098afe4022807c3b5201d3fde0fd8ff68993012426450a781ae4296030822ea14717ac11847b58f6a06e2850c035079d414e0808869a0a60f3a3eac8690fa9427e03081d6a13b07b406b509b8d2a0f3c3fb88609def037454f4e1d9c3a3bda84cc7a310c1425e2ec83d4a12b18d431b85be9ff705bc7fd42a78ec60a9c0eb509380d217cc1f75091818a030401243cf877a0f3a847c0130b4e0842846c3b50d9204bc199458f8aba163a77ac493095a12a472b4e1f8dea156c39b44878796121a70ece1d1c3e12d477a4e1d8942127470e508b876e02f47fe508982623be2843c1f9007a41b42d08210a10b07e42f59043001608c2841c1dd0716056c0bf508183be212c0bf87b18fde1ec283fc0891c2f07b40a64e0f8dee0dfa24dce171d8a383c24d8ec6953713f427c84ef140d1946328864f0b7d27561da812f065d268e4ea8a9b134a0cfc4d14a9b86960d1454d49d5869a0d0c1a489d4a0fb17ac30550278b7e182c3789026a0a3177c828507b9cba12547d84a9f877a00d407f9053079d121e344848693b72a7c4ed507987960f142684aff95fe293c521838914513be62bf86cf07d213a277bce211df2127c77b448781e6121a83bc947071624b2833c3c90c4a16fa57fd067161e0e2c57f40198b5e006411850758af607bc3bf858e87030ecc1c04b8383de163a54fcb83068e0cf454f4b8395620d045c1404b80960f524edc9db135e0cec4f7507381d21222838c5ed20d941be16e802504c605b41c1506d80ba08c2835c57d0afe120a2f6c5f10bda1d8a164c1f7059141a60f3814ca0cf0e3c1ca8b9ea0cb0f2c07484869dbf1bdc1c04e179dbe385424b8e169dbf12c424f8edea04f1df481350638796121a830c5db04211e6e41e879aa0bf07ec2f5822c87070ecc1c14e2387661bdc1c14e058c4a028c13742af876e0aba6fdc65d0cb216fa2c9c7850b2537be6fd8e231bde10647024e239bf6388c20b8df09c4710746fdcdfd1bf610bc6f44d599ab20504711505d8262139a7d9c41f08363eca82dc1bb038a053a3fbc83d0fed05560dd81c502a9416606f80330942402c82bd00501fd1e8e41e87a2a0ab0d3434a50538ff21e963f187a4a0a3012c1084df78be637da827c5cf0bd61bc222ac57b017e1152826c76d07753b0e3328ec2a09703643cf50498de21dec3b147cf83e23f92373c6e10dce1d8a06cc86d0f9d034e06c81bf01a5411e0f68ecb817e03420abc1570b96171c7db41579d92170c765415382a606f40ab504581e6122a18dc3af06351e5e3cb87f2a087175410850418baa40fe0218210a07b0274203503b82ce058c20350398afe190c012816103ad1f3643e87cc8f572104379c8750f551bc637986f10b7d3f9605e80d6842307e4108422f83f608ba7d0c09d081137de0fd8fe49bd737dc7d58deb1f4137de6fb841b083238026fbcfbf086637da6c1cd7b1b1610646c150378ba21b94305503582ba143a6f5c421083237aa7f9c58101923fca819c09d081540c637c84770a4534d66bd8d8b086634d27d4cfa91f5610c47004fa9885e10d46f54dff9bfe3f1c2198fa8a05f173c30c863ca05b1fac423c849108d40ae02080e3004940a6377815f06dd409e3278762a04b15ec2af858e835315f41d987010ec5069e0d381bb0351408e25a80dd020140862f1805707bd407e0f68154a03b081c80dc0710f7f1efc3cbc86f0f2d406632a866ca02f1bdc3b15015833a02ba104c1f3041140463c587f08f4307cc01890108f1f1fd43c787a10201213e431884ea0271c2434b50118526082a807c6d302760cca806c66b0cd21d8a805c5cb04154026369813b09cd401e08090058f86400e42887a0a0031b7c37187629fff06fc0de82af0eb20cd27fec655055d3fee37a85229ff315ec2c94ff587923fd27fbc5eb04a20c9403282309feb189405184089fe33fc472882fb1c653fc618082f31c85039637f837e800b00140018ff081c7039407181d69fe7197c22a42ad876e0ab27f8c67305913fbe2c08454900b1f2c400c83d10011fee43688048f171e2c3fd47ad8f5a203e42b880e89930f1426448258262075a3fec78f10491e363c687fc8993177426483d485530edc15447c990da1f227f6c1e9015a0682321c1350272009231fc6430b4618fa7f5c13702660092095c12d025600927f4c6f502ce148a7f3c5cf0cd93f9603482309fc71f6c43e8870810301ec04080249b7f0a1c14282731b7d3f8627d84f909da282a7efc42f1b113f760de81c503493f6e7ed8f4f08363d727edc41f08623d227eccfd91ebe10cc7a44fd98842106c7a8420783e6081a16dc1fb0b5a0b6c1194fd780c201940eb4fd5808a0f527e9c491094639aa7e8c1e50775) (q (ReplayFast.packedGroup 6 0x1dac29783d88d8314b41fd845b1f7904a636081290639465e1cd826121ed46562a38180a3273aec1228d748b3f1f1c2cf51918b9a0f3a869c39321a5463e7f58025059e0cca8c6c2d30701462e32184e8a057026c0fe902aa313026c05746dd8d7e0d1436e51879ad205047205185868a049435f831ca3070a341438d9ea303375c1428eaca2ff13dc27e8c00a2671bac899517d827613aa7d2c6eb201503c66f7886d1f4a10cc7e240ed81e203b40eb517b8c5e18ac59b517988e2138a8bbc10d004945d608e819ea2e7436409782e902a145c60058015015d45be0f5855f0b1945b61d9816503ad45ae2aa8590a22f031c3299116a2d305941c151678e8e1bec37f8fe70b7d4596088814ea2c7197c0648456a28f04a48a35161813645728afc0bf0116035a8aec61b04d9456e136809f01360352883c3a3220d03160628227055d041e08381150049456623884e6a293197c8a451578c4609ba8aac6eb0e29454e89c817ea2a30aa41318feaa29f0b64848514d827613a2805c76b2015452e1e583c90a41452606482aea28f1b0418d51459fe616f4826481b8f6e206a8a1c16b03ad45063a3874b227f149489ec1c71fdd44ee8688180a2731ebc3ee50d382b61bb48698180a26f43443895135826237fa899c15d0a1944c60e38524a25f11c4804504d81924132896c07d004943ce0f590f2a25707ac2c95129808a421a87fc3b321fd449e01d912580b20092891c1c701ad44860f88592a23f35d4779823b1d75447613d8da8a23707c488cc77f1ff1445e1f38456a22b3a341488f10a22720cc42051118f5e1faa873d0e7079d443e0df8ff8a15f1dfc8575039815a40e287ac15b21e9058e0b08163004944360b481d6a21704c427450f5872643d2884c8331029441e0b28e22a20b058408581a2a2070fec880c64d088d43fe37d83810d071a0c3b150fd8dfe0e0a87dc15b0716060287cc5470ed60f6287bc15b21eb1bb41b850f38f0a1642878c61b04d543ae05e90eb01ad20962bf8824a1df1c54876c85f0fcd43ae1298ffca1d30aa4157865904dd439e3e387f8a1cb021c0f690db21c707340a650e18dde0fec28750df8116034a86ec7010a4d436e04381ed019d43660978332a1af02ec06b50d58c561da42a7815d0dd60fec38a90b90a1d434e38a90d18f6221e2867c0bf01ad43360f380891fda433243fc87f03014336095814ea197022484e50c987ca16fa863c05d045d431605f845707ea035a861c76b0a8618c4805d00b07b143062f5822ea17f07ac7fc50bd82ce149285dc1b30c8e111a068c1c701a142e63f18876a08f022482350b782e21c0429250b581f205fa859c75909d142c605e82aca15f158483850ad8d621cca827c0bd209d42ae81683d8a153056c0c0506f8ef241ba851c09d015d1eae3d583d8a13707bc7fc507b83e23fe2838c1eb0b2141be1a387eea0b3057437584670a19413e32a82aca09b197c15650358ffa1fd2811c6eb0a19402e38a885f1081016602c805b03ad3ffe2e7860a9fa306e44264fb38ca6115a7d4c5c9213537fe1f184e893b71bac41c48838fbe212a440c85f0e2d21fe05380d290fb07fc83742a7876e0a9a43dc1fb214521d60fd907090e73bd483d486f9f5237fa2c7c57b0b1d21b62108fb290c7268c4ed485783f6413a424c3ab209920f60f99058907315d481a458783823ffa1fec03320150b1e01a902283ef07dc163420383e6080a1e0c3c107f90f662b98586877f0efc1ec43df877e0f7a18ec3af0639086e0fa821a843307d410c421783ea085a18fc3af063d0a7e1d8829e840b07cc102420b83e6082a165c1f705951fbe1d58fd087770eac1dd446d878611b21edc3bf07b50f761df83dc87c30efc1f04469878611a2235c3c308d5142e2ba850a8a1f15d428744478af2111a284c5750a111ede3f787b68fdb1fbc3f647df8fde1f7a0dcc84903711ebe42487ae9033212440c47e3909220e23d3c8490f4d00263f180088f8f1f8c3e3479d8fc61e723c8c83d0f21209e41e882690ab215c42a481790ae205a42fc87510e520ce43a8832901b21d440647b990fa1ee23c9c87d0f2520c643e8830902721f440947db90fa1f6a3e9c87d0fa52146428885e905f214441747e190a21f823ecc8510fb1201e4318806905b21bc416481d90de20723c4c86d0f11207e436881e8e8b21fc3a2484d91061d123ddc8810e891ee643d87448b3f21342cf41b98f7206e23dbc7bb03711ece3db81b88f271ecc0dc40098f2600223c8c79100111e263c48008a12f012426283d486df0eb41b74371875a0dc2288c5750a2114362ba850c888b15e422244498af21122237c3c308dd3f4e2558fd2a10f0f1484b4ffb8afa3fea125c24b210d421612690849c1f0ecc70745938af6164a5c1c57b170541b60fd906c9fab0f147ea404b878a012a82ec57f20b9419e0fe90669dbf0ecc76f5073879641ca81dc3c9207540f61e4903ca08b1a248225033879240ca3d0c5c70f4140960f59024a0530eb48144fa187923e82810c3bf204140c62be90309ffb0edc7fe40e5876603927f4c55b1fd10aae1db82aa88b3160422c426983fa09a2136c1fd04d909ae0fe826aa1270f247ea451f8afa147a1eac3c507a910361e4840c880f0f24203440587921012229c58108a511462c0845088af160422b4331876a) (ReplayFast.packedGroup 6 0x43c48dd40b3840a192c12a8c85006603dc05985990b9a172c64f8cb706d60e74080879f2006207c3e191ab0fc2238452486b508dd238612a8c85038207240d182f723723262237ccb30e9e07045248a51097a16446588a4b0a5e11ba3f0c4c316090e7612a8c850166172c65b85cd193e08143a78173073a1e4465984c320f615ba3c8c173076618460bd83a719390e7612a8c850b8e32d42e58611196d0dae12a8c850166171c65a85cb196e08141b5839d0c231cac3968cb302f632721cec173091a1d3c0e0854b19663fe42b7436b84aa321405985cb196e081407b85c10b9a327c1b5839d05ee073c30889b707ee41a21cec1c10392067c84c81a286d7095464285cd193e081407b81cf038218444cb83f7029d02d62538cb28167095464282050066082c3e287c30fc20dac65b85d111c202cc8e580b5073a32741d28a20816b123405a8c9d02ee312c7ea84ab193d02d6397854b196502ce3d1864b04aa321401981f318560ecc1d483b5076e03fc08081db016a2f0c5cc8b4516f624cc355815b024a2f040599184816b1e8c12a8c850066192c08080ff03b607cc61583b307520ed41db86af0d6a2f6c4a58ba1170a2d448c2815b024a02ce3eb81b9016a02cc3c848e18e0623848e5c36b196e174412a8c85040a00cc10587c30fb21f143d1864b091a12ac64f861101f63f548e551cd8cfe1ae2308c141095618428e5cc4b091a17441028255190a03e40bb8c9d05ee326424a84ab1962327c33f86b90dae0d448dcc24707ee30ea470c36b196e174412a8c85040a00cc10587c50f46192c07f810111c246e462581772393327417b8143193146e612a8c8504161f143fb9099079e327a84cc4c31fa923862a78cb2852b19cc14a8c968c97037c06e8cb10c1e325a1b5c255190a0814019820b0f8621443e287a306d6192c64b80dd0ce612b412a8c8500660ed434a80ff0dae04f41b2825b0db3050461d464b84aa3214102803304161f0c42887bd103e0a543078cb1094220f406f86950b3f13dc236436b8d1a0954642820501ee3264186860f196220f409f8c3b0b3e0dac625460f87660ed4306c0f30d120b722cfc3f7193e109c656436d8c3218e21b5c255190a0814019836b041632643e188510d1a03dc186829523710dae24684b5193e0c5e2e98fd4852b0ecc1da866f0ce20b740798cb0840b319c3078cb50c1a319c3078cb504e20a541748c97060632dc3398255190a0bd464c838718561d5c1d9874f07520ed43ae83b7014e065c82a83a7192a1ccc13f852915be238457b8aed14420db41b5831703061ea484c85cb03e61b641a187b9040a192c2cf460f84aa321430790f1238309cc64a460f8c1e0a5418182f50e9e1d7484cc6e9161d183e14a8303196e0bd436d8c98852b095464283b3076a32741488295192e0b8c17880e7193232dc16e85cb0cde183c84c820b0f8621448dcc6db0d29426612a8c85005600dc308d0991875183e1d983b501ce0b743448cb105e2124c65b42718c2209c464a4295993a0a4414a860f196a18363068c4a8c1f183c64e509987ee327a307c29107662bdc87891b885230954642829104f64722306c435086632cc64f85d30c190da65eb834517010a561d98af720aa46e212ac3b3052a010c82a8c952086096412a909918ce0bb417f8c97193a0da413a8af684ab0a54021904304b230ec12a8c990772327417382ff0602470464b8c67196e00a48e6860ea13303dc14a9055192a095464c81cf076607041db8c3b029a04fc4ee89c904c226da82ac3b3076e471214ad09918960a5417f8c67005e0c0465b82e7192e095464c81cf038247048e590512086327c01e85c91876053482a813f1349472e0e981c12395426684c8c4b052a0bfc633802f060232dc1738c9704aa32648e0860f0b8632d48788277192947061808cb705fe12b46335099852a47048e78c4b05fe319c0178301196e0b9c64b82551932473484c51cf85fe095464c81cf03820ed45878aed068a0d0c4db8a7904b205328e0d1c1052947361808cb703a607042e48c9f20a2096406b51c1860209548e042959896327414a8255193207040e491cd18ce067c0bb83b91441473602381d30382410c8e5c259019d0a5614a828123910b86587833d15e509560e981c105e60bec17082f9193a32dc64b8c67238e312c8e58c9f20a2095406751cb82ee19cc06e82c70f3e0364165843306d2472665a90f11929471e12b9040a1e30ecc1db90f0a13312b4307c67301ba183c16487d101b21e8c42d80ff06961a52307c33f067a183a82ac67301ba426416487d101b21e8c42d905501fd42661a083430c1f03fc84c86948c1b10cc84b8c9e84e30ecc1db860d0c1e09c40518ca8a38b026c1345005806603fc8028208a38719e4070846ca3831d3c3ae86e8a37f082c34a91bd90a21f0a8ddccb50526312a8dcc369192946de2ee91b5807e0f528d9c361022e05428d8c3b5076e017411543ad875a1bb43dc51af8fa61f92343c1fd03f60aaa341c6870d0546b63768714a35700cc10151a98f0a162a8d3c6a10d6237ea8d2c74b1ff1468e0e28526a20302dc88050c99fde115c1ff90c8a34304c40a7519f908e1f8c1ec81ab0a1d467603987bf0411466e0b887010a4541c605c80bb004901fe3c1907080f301fc03c8024a333056c376836e9f7b))) (q (q (ReplayFast.packedGroup 6 0x2ac0955203813609ba900c74b0ea61cca8a1c57d228547fe0f880d4a1cb079c8728087015a02ac095814c9c0b125425684ab19de381467151fd82ba47e28fdc1df02fd47e60ef8180a1f7077487d51f78ce60b228eed1dd00dd34a68db8d29085a34528fac4d717d147ce40f846ca387135c8e150078066401c10451f180020f3a8f7c45d157547b60cf8568a3d717747ea494b81be252a8f4c4a10d29479e8de8208a3cb00cc07f51e38332159a8f0c2190f921e528efc09b04d947763ce8802a33b01448ce51db892630128ecc4b91c09475e5418a7f09ea267a025c5df009546e621f82caa2ff10fc26b89f28887066c2bd857d098e110a87bc61b04dd143618a8ca2890b12ec24243bd8af615f426183bd0a19206e40d8446a10f012484348358afa160481e47df8af615f4395856a8f4b1e942bd857f180a13d460647a58af615fc33bc4ff22fd1436237857b0386072c2be84c923710ef639785648597015c2f183dc858f13fc5f540098ce61e942e483bd058e037434b869503b6057433b82cb059214ec2868393024a20d441d87d50fbe1edc8c2800921ed16162bd857f0afa13dc2c24b7b8b422dea8eac5d9212d474e0878568a3a315f42c08fd18146189420644438e5e15a2220c44308823f428e7c3a50e6927e623089f88e7b1cf41ec51cb90a21a4a388d0ed0e2147262bf857d20891fce281882d0fe547068768712852b0a5403b51bb8532086262dc48d0922316c242c57f0afa1212702c67f1c0946e60cf8566890b03a42425045879641128dbc57d0b02412e30c840493bb1c040b8838290c30e641c989dc800b172442d886101b21fdc00283ce8cef19dc37682caa02f0e8476f48278efa405a1acc35906691e8e06e867301fe412c16540d1837603422cfc7a3104e167a8dac057043146ae2f58cac87fb0a4c1fe4ef7851e3bda8bec28f0415439e37a851ea133186c3205069874209ba82bc61b0c79404e39886409def05dc803820a996f18642044cb58c4a102a659c56502ce15ba658c1670a4d32b619082309953415c3d046b38d661cd2652c6d322f9327e00d80ae993b08dc1034c99806e464264bc14f04b60542580c5cd016b00dc05a41f58c321902049c599079d01561cc8b00801307d40498055001118ce16486330fa1167e2cf80fe929712544a54c95846e02ca642c4a10ce2404a059c0b303820ed41db905f03a6094c06b4c67832e02ba625c6d70d2930ee80d8208985700dc87382068f2f00b41e7879700e1192e01b864a970b0d141a58aec96f716ac3204b3d8faa1eca499c5ab0c712386331863c909f175c35c85b30c711f062d085ab0c791efe30c8fa08f23175c39586b88ebb12d477b4757806604fc123919c8db319fc07484c120c519d624683ce8c97439c10446338fee0f3a308c00b07a9161627f8c108753045c0a7436b83a6070406b42958f7e081a148c579016e06e2039c14100e509f61da83b704e317cc034823284ab0fdc06b417b8c3240ca059c757039202cc633817b1966095464f8049195a10a42158411196a312c65485d9013a18641ea840b097e148a12ac17b1966108c656417b82f6327c65680b318ce109c2078c4b1952081602081f78332428a0bdc0b318ce04062e99096816b439c10540b3816602d447040fb8a2640ca05ac0b3016a192c0808255190a00cc13e87c50f4603ec3cd80b30956327c2378c4b02ee327417b8c9907ee30ec1238076820302cc24684ab0282327c8db8c3a8167192c12a8c85006605ec659827d0f7a1f143e180d90f46214408080ff05220a5465b91c90b0a192c0bd8cb304fa1ef406c87c310a2095464280330f8a1e8c08080ff05220a5465b836b196a09c43e0884f040a02cc61583b307520edc1c583990c661ddc3088c9905ca325c0fb86790cee19d40928cb1063a12e43ea8b3d0c921eea308c64b02f632cc13e8255190a00cc3e287a312951616325817b196609f43de80d90f86214412a8c8500661f143d1810101fe0a4414a8cb706d632d42c28c9d02ee312c2378c9f084a32b22c2c0b305ee0bac64c8c97067a0b2214ac0b303ba0a5434b869507321db41a58c9d077632643f482df0faa325c8c282c886d7095464280330c9605ec659827d0f8a1e8c07f81010f7a036405983b30e56050c64c82f705ca327464b838b07320b2c5d28679097232c2148c255190a00cc325817b196609f43e287a301fe173464f83f70db109f61028255190a00cc10585cd193e0fdc1b5420584aa32141d98291040a327464a827f04fa32d46258731033a0e9a0bdc255190a00cc05981f302f632dc2e585850eba0ff22c2c17b196e0a5412a8c850b96192c01987c50f861e8c428893282f7192c12a8c850066161461d836b0f8a1e8c08080ff02f604fc308436b98760954642836b048a46aa308cc9d05ee32622c2c255190a00cc0598585193e173430887c504161d7615e82088c230954642864b00661e8c080817b085e327465a872d0f21161629481cf07661d3c0e0875d0bba46d435a84bd0b2232c4273858502e618422c2c64b04aa321401981010f3e207c1f98ca5195a135c2c2846b0a6e306a4a5c14301fd24ce08086970e061e42470c4ad196d1f860b98703074d11be2ee9098873b0e4c57b436b84aa0dac64240b384aa3214059836ba382081612a8c8520aa) (ReplayFast.packedGroup 6 0x1d2c0968231001648fa92fc7cb1002408292ec325046149568568a7ca47f02640c580aea35f26c427f8ae4804f18040135185810e45ce4db82bb136105560aa8b0e9dbb46148d783ba9daf0cfc4d94ea1810e27120aac2bb15d1009e01385d500b2169c53987a31d4248d40f680891aa207b43b087530ebe1d2c3ac901f02a605548b98113247d3a862ff902d1d5a199475447a38e961d643cbc6ad0dd1198619e834114f1009e30080268c6713f43cb436783e2168c2d087cf0cc1009e02c85d505ee0bd416f85fd0ba6169c2d185c10ec21d4c3af874b14e618cc91a835503da02246a8905b029e04b45408ed72406009c1b383a10f4618ac92747a39d923b9470c8ea1096a1e8a319c13d06ca0c4c92586651d86384c01a8ec31dba18cc74e524b9d923b9470c8ea1006a18ce25a867301ba18ca922c375014243a2921c4ff165948fe0968ed6a46b267c8b4c2c3136d40b61a5834d14f13f1657682c314e93b5e0e6812b1d8f026c1544a739d8e0aec1618a729d8f29e415c8ade9d8313dc5924eaf86922c326a8cd511d4f0734067466181ae02fc3304e7fa05a1fba57ac55d0e6517fe58782c3150d0de6179805886b30fec7e240598b4e168c1bc805906b20a2c13c85d524823a8c74285d1013609b415185ff24860a2c13c8e850b46490404d826d054639ec11e924a8bff0a2c91f43598e960de402c87530baa0d6458685ff0772174439a92351d5d17fe3a58b0d0ea63a8c2e887351d7a2cd457a8a850bfe2ccc1a5868f13862c7c08b831095eb3a8c3a58b0d0eb20d243748b3286b31d2c02c85a30ea60d642e885d30e6a18ac58882bb07722bac752865f086610646cf8fa11d4d0d663a580590ea61d6475185d10e6a18ac9278b110bfe0aec59b8aeb067e0d2c57a89c7043a0d6202cc5d100b135462d185a10ec203440678985017a198202cc7530e961cd42ea92450c020162191c3231d8e10747604323883210bc76b40598516495459a92370e122c3454285a70b4a1d843a9875f07320adc5138ae722d205940f480bd2452075c1c08e7f064603ac171823f033e3544056805910f949561458665249e1c2476e52458baa4912927ca8905862c42922c5d3249d48fe3328eb6a24b05941c043798b4e168c92e85d106f2175475683b9224a17fc91f827524823a4404d826d0546490e90d83110612039c040523f9d5a3b9436d8b0ea24b49742e883790baa3ab41dc8ee50e961d4c39a85a70b46449413a92411d22026c901922904da39f432f82a5047a48fc55751259d5a3b941dc874b0ea61cd43af8759161a2c4453c870b06220c2412482b9047a3b8c6a78adf1cfa21d4166832b15ee0e4c510819103120a9a1bcc60106f12a0605e82a886f31d4c3a5873524ba169c2d18a8104ea17549208ee51d22026c901922904da39f432f82a5247e49141bc82d324860af43b0875f155e08fc6a78039019a449291fc2751d22490404d87610ea61d7c16082bf247e05947fa8ab3154a0e0476c80ad03d21c2c1fd81d71dc62aac32185270ab2121a540c7530e961cd492e85a70ec21d7c2ea8ee515022cd45429237161a0adc1cc8ae7144e02f48b481e902ca48a413181d7070239f407582e3047e067c6a780ad2249491e27f8b329503174c764925d0ea6497c16182bb248e495491c8a8914e60e0c1c0870b0cbe3b8c53d82e31c3212d453e8ff50ab23b641fd8a80a4c3211442a8666a4bf1d2c53c82b915be197c5818edb20f6117c585525d8baa3aea92dd25724b32f5c1598b74a4af0b0415a8b4e95b32b641608ab0a4ab29e4544838d14ed494e05e925183d2035a925c7530e96492c542873505161774927ceb1084a3ada926c1e9033d492e54292498c622b6a923ca89248e29dc0b29238a48f0e3453c52458ea60e040b29243057a2f641cd8a4ca4872b6c1cb8aaea483490414582891b5d49066d0828d1d7548a62d185a1245148fe160923d95660e6c50c523b83d2033a91cca89142a0e6453c5237966a2bf41c68b0ca46b1c2459a5229854608bc00a826ca447488c14582751e21488e7c582791e1132a60188ca8a2cf1d4c8b351b18d96488a77bc0311ded3e962978fa4a32b077c8ca517386aa45ca43ad1b110e948362549228a3fb17949064a1195362842413c53123f90826019820887670ecc41343fd83e60ff2148c3b10521440e05b9102a1c3057c87050598a6a4162905c137241538162468e0486b304bc1ac5199872646628b5c1eb22d543e60ef90f88b1f1dfc2c747ef8ef21fba7f6c03d1fd948ce05f8fb29fd315f47f452318376071c06a522f850609cc78448cb91960acc916c2b71189232e46582b111bd48ae02290a2a45317241e752278a26102a912d0e904d1488e2dd85b90c8600941f584e8a443030c229514d8da6453290fc5e50bce1d8a90bc559242d487635f831aa437175412e52198136025c156521788e248560b38522a42707ac2c6516583ce4592908c7590ea61a2c328520f838a06f40d0520d8c2a173c2df406380c6075a905c2230669427e0f480bb03ad3fb612c9042825b17b4118812d213d26162c080bf03ad22660e28fec912f225c44c85be92e725cc27a8984a413482421784191f0948267ba841d1edd3f862b98577183128467f08a111fc213c460c52078cae16fa902c7531fdd3fb60f481a11fda)) (q (ReplayFast.packedGroup 6 0xe8e2d387530ebe1d2c43a927506ae0d545eb84ff13d90a9e6ae92291aad082600281ab0f46016c113812d0cbe0a1c14180a70b4617043a98aaf157a2b5450d81e50ef23e842a2845b07b22104379880d104e43ec0c1818108762b4c55180330412056429287c507421fdc33a856e825b197c143864505820afc0968aad14321dd40ef85451d49089e3d1865f04e60a1c14185c11e1648a404d8ef3046e089c55e8ad5015e00e4020845b1aea393c54a80510ead089e7c5812d858249aa02dc1ab0f4602f432f800504e60a1c14185a70b4616843b087530ebe07a405580ad02c23e8402d82a70746062c0ce819703ae149444c9243025a089c12182371dd5089e55e8ad508b62b6a096c2c1057e2ab455289a515662aac22f923e80b702b40f480bd052e169c2d285a30ea61d7c785922924063bcc8b68165046e0e04075887d009e019c02d8f7f1aea178c015812c835b491c4e141aba34a00140d58243035a2c3459682b703ca1de4573865f162a089c927838707461502113cb0d046e090c22441ad846e090c05382c314e62c2c32f87751606117c1138387035a47e41d1c0bd0b4e16843b0875f03d202ac056818b0746075c0b091e0835b29cc32f8b0308be1dd42d386450359089e1618a730cbe2c0c22f8775046e090c2d38645246e06b658881ad044e28822a0c3bb144e1fac42388530ea61d2c29485410e661ac458f524f8ea61d2c39a86b10d4e48e658f84f9166547e651081df0a8a0f6442086f323f2056c1d08af6a46f1d4c3a587350d621a9c58284f90bfd0a9e2d082a688930adc573865f162a1de40f28b350b4e112451383990a8e0eec3f5884710a7116c1ec4449856e2b9c32f8b15017a1de40f28b350ebe07a405580ad02c22bc422d854307b2210c42587d50fda04a43f78b25246e190c8b64227a1f2211442a8226835b29cc32f8b0308be1dd405e86450eb207a405580ad02c23f1431585430cce214c42c87d5108e206409483d9160e06b4321844883572a148d28a730cbe29ec53c8777014e2a0c0f281ab24aa2854927923910821bcc87d8a7707421aca92aca73017a169c2d087610ebe07a405580ad02c21acc0c583a303ae478692190e883572a0c5448a730cbe29ec22f8a7903ca1ddc32291e08307060c0d58184a49f1d4c3a585290a82495291cc45f07b248e42a086b114f948e622f83d921f214a49008a88854f02f40f480ab03160e7c15390e8a34b07c48d242278c56199a0b0c7610ebe3fac8b681d721d2058411380248d671d4c3a586b29cff285453c924f247239fc87c525d89fe17fa8f0c62b0a863a9693083d8889311241eb84e89b332a0c4cf84ff150d0a9e3a9875f0e961d6492e82a6953b3094509858789ea30721a6c37306190016300800480b309e4741402782d20202002c005004e01643a587a30cbe17546d7922924e2366411e87a3017a0de406a927703da161c54e4059a4de001401380590b4e168c3b0875f00721e8c06580cd0ba61754752834d15020aa4901809b03ae453c0959272869b17543d1865f0b461d2c8f0927701120d342fe8ad8a4ef0b0415f8aa508be41ec55652758ea61d7c3a5875910ea01748c752738bfa218a938d1831d5949be3008005004e0d9c2e985d50bfa2b643d180bd0cbe168c06b81ed1d4a218c1a6858705820afc8f0926b954a117c5564ea59d5a3a942128ea8a4972af4924c45b15a90d3692482bd069a27b2924c9ad06962aba921c06504612a764d68aaf067a2a726a2c249047a3512740c39f015d2b6656c82bd057e2f5a6d7d2431b5d0016002825b0ba6174402c82f3004e17043ac87a3017a492404485fd06ca035417a82df062606f49258e81066d4926013800504b61e8c2e985d100b20bcc2d385a30b82033401c80890bfa0d9417a82df0626492c74082a91502453c9014e818b4648a48f084251d023b2256dc9ad15b6492456a8ad3247f078c7d24d999cfa0a346cc4e93807248fa1bccedb051a36a2002c02700b20de430080049d0309e474340058ba617442fe80050f471e8c16082b5057e2a2a002c5c10ea61d6405e80d7037606f40f681e906ca0c4c17a82df24960cdc13c92291d0e3a4c74083851c0e12d43398005074e1c0c34b50ad9816284c60784fb18492f065e8845b17692b164f78bd309f62f0254ac7530e962abc56a87ef0ef207943f5884707b214a429e8543158a42b456d432386463b6476484171dc51e8e3d18aaf05662a52934c069045d4976032925ca48b01140574daf9d2209dc6d74ec781823b1a921c28d04f2366a8f0cedb22a20a3415191df1b513b763b981e11db9454676d82791d192bd63a9874b15e9302e6058a0f09f22802605c4ff09fa302a154c1c7248a0aa28a7d14f039a45428a7c7610ebe1d640eb914f066d3abe5e882b316dd1e8e15e82b1169904b68f08070804f01642ea802724d604b43a587a316660224921412d8c022a142d087a316663abc6a4823f1cf249a44e181ed1aa204b4936c12f203d49ae935825b24d6009c2fe8b3307ea02244e1836509ee45345925243938641ec921526b8c02009c5868027150a0adc57380bd00b21d843a582f50bfa2ccc93489c303da426c596905b09e62094592526989fe0d9c5965267938213cc4de526589fe498e27b8b22964f271459784f5164d04b63b087530ebe) (ReplayFast.packedGroup 6 0x18ea940c3a5239d49fe0b2839f059a0e0257ac6b515e949f60fd81ff066149de30f91dea39f1d4c3a59276a0b31d4c3a591ce8e8b15dc82c86eb10661d1293dc5e50c15454e8cc839302b6454a50fc2bb143d49e657082bb160949de39a92758c2a18f2939c3e3229d481e32d9206a4e30b541c0526f89fa2cca91cca2707322cd25c2d239165917fe5c2925d0bfd39b673684911cb549ae009801f015d038e3b0875f01c60482932c4772429497604587cea47f0d4c91f524985f61cd291fc21d247d48a63a9875908e61a943454b858bfe18245c285ff011602f4914909d138148d623b868aa45348a409e805aa4532e145978759000a197432c85ff118e022c05e84fd24522c72750c04102412e162ff8609170a17fc91a80bd24922714750909ca4ab045c0a9524f822a02ba924c0bd09e626f4043909ca47f0b441985235970a17fc32c865d000a1d6405e91b5246a1d64045923f138a48a4583523f811607b424090daa46b29fc2df813107960f1c2754b85970a18242ff51e187960f1c2714b85827a478402d42e1970a0b828f0c5ff236a02f432c865d000a1d64045866123c216fc914c473245146c609d8337201243660ff83cb0d1216fa859c1bd21652c1e8a88661137529fe44388890b7d23ce47a88f70b7d231e47688ef0b7d1a7616883328bff1d2c91a909b0caa48d40f691b5017a00143a587590bfe23cc5968dfb0112033c2408b2509e62ccc276869d163d17fe91a81ed236a02f4002874b0eb2022406790d9118e0b0c4718b0b1bf61204583869d0bfd231e91a90d9000a1d2c3ac8a83118e29fc34ec69d23430d843744a7f817a48d40f68089019e0014463848114fe17fe27985fea1b3001405e81ed0112033c8da90d90586238c5858b051bf612042768b06a1b302f4044800503da033c54188c714fa12042768a7e904b0b4486c44818ec21d6482e88252342120404c8041236148d68d28655236a02f40028759247e48d447989c3165a37ec92384f5164948d691f91b5017a00143ac923524920b0c4718b0b1bf613d49238b06a49302f43ac88c723ae491e8a7847307ea48a691484e6a47f195491f89c3163e13ec596523fa3f248d41618b0b09f62c1291bc74b0eb21a7c1ab86e8a45306f406b51f9950629f427d899ea3c30f2c1e388ef09c613d447451b583fa07ec540519f858a1a2a8a8c4fd09f22702463c8c5118e37ea8a7c47309c544ee32a8659000a18f2884c5bf21d311cc8044a8f951e0ac41598aa6a1a30adc5704d5d9aba2a0a788cf1122a142f60f78592a15702a487d4ab3a2422dc254cc08901a52266274889909c5027e04f826c95132a2454c82b305622aca54ccb51057a2a62544caeb15120adc58850a9a1c2442488150a78a4e07142754f11850e3c42840c6eb02ba40b63898fd9a1a205fa224c767072e07842248eea951f2d1415e8a8e9e233c441398eda9f8b002c00a8ab183d202ba549ca9305622ac2549cb4b057a2a4a775c397069621224e4c3fb0dd645548cf88769343268415e82b1139126864d082b313492ac61598aac952f2a5c15e82b1169d2a5e54b82b3156139fe8ef826d013e033a6d9ca87161e0adc5744d5d95ca0adc5854d57873228926a8c99f056e26c25cac4ff16152b7e86390a68ceb1d9c3478674830702a41cd80f903052b6e6df8dae95a70d4c56947178ab642f20c1c6310a9e060c868871695a70b348074acf82760cda002c5fb0009150604485408f5715143d54aaf9d8e43a23d5c7ab10dd2a8e84083d8952b13d45674a77a4be0a92539d2471659286e1a5833d172926160f4898493a315742c54899826a1222440c2cd202d21f6092921c90df077c1c790a890ab149428f816b20c5214e3bc90ab0fdd212e27f8bd0901b21248769154835706ac3d18a73161a0adc57340058b9e00123cbc9b713620aec4e147578eae0ad416089c88eaf27b415989d0800b16a400246758a921c5a330c4fb09fe2c822a0c0bf21390a56015829481df03bc0eb444991021f9a1e8cfd91bae373420c8dd087472c2c1b3c2bb15c90aa656f834b13610a9e09d8334800b180400242a58bc646d2104c1bd1ff1016e9328b26800b016c0028209050e36fc14287a324520a9432f8db3046e0a9c55e80d51c0207c492442a7850a0a1c3d1865f046e0b04552845d1c01082602d8209161a2a1415b8ae70cbe02f458a80d301aa02240ec81e903e2270c5138b2d0a8a1de422d83d910961fb483783870732493c59a422783ba0e64424420980b61914539865f017a08241618227011226dc581845d0b4603540ec81e903e2288458585450eea0f6427d8845160a21541e886671bd621bc31584050aae2c42113ca73017a033c1b381ed161626dc2fe925c841329cc05e805b041247fc54142098412089c19c874b0eb2267c81687970bfd08261049235044f07b40448d50841329cc05e80d514f20794539865f14f611743bb81bd03d228542a283d9107e212c3ed87ed0fde0e1c50a82090d6639fa104c759067219847e283330d660b141668a89233229da0d5c7a314e62a120a4c45f1505016e8d2805a825b057489d915480b706ac3d1865f000a09cc143805b044e04b41048243046e0af41228bd1054e052404d8bc11e2105260668039017a169c3b0875f07460aa4874914f1dd6075c0a485fd06c9)))) (q (q (ReplayFast.packedGroup 6 0x18c4054854f21a6112459f868d05aa2602146c547232e2dbc3ee828d0f5e21ba5b7c39b232e3f8c8d64b638aa6162a555c0a901f2152c6c98dbd05fe1cc456d4a6f94de381a553c4090a3d29be13c8e1893031944908922908ca11dc27b913316c5233627f8b6e8f7702e405745ff82c2056492b91a50bfd1eb630f826a8bff05840ac82b5058210e627f8b4a82c3056432a85ff02c210e44f68a0f057a49744d6443982c217fc0ac82bf0582269492e89ea82c3469421c81610bfe19540ac800517a21954612834b0ee607848da8655130637ec3d691a7239e0e1c1dd87eb0f5e49d4945920114d614a42ab80a90302057461047ad8caa302a3d5c4fd177d10e68d281610bfe19540ac8005184a260c4c08c2717a21d9c6fd8397069607841dd87e90faa302c27b8c1721d22e4c35f812522e60c6a0b0c0050f5646d40b08159058217fc32a865f000a24fc5d98dfb22761eec8d3928b239e480452583870a52155c0ed8bcd02ba0fec317845d015206043d684388f77056416085ff11991dbe002927482c3056416082bf0bfe00143dd81610ede235e3a590248edf0564160876f14de2f6a3b7c74b0f7600140ac85ff057e0b040b086552506196432f862d03d202f492e80d522d62a947d08aab0c8b11741fd8fbe82c307a48da80bd0cbe1d4c5e9893f155a2ecc5ea876f1bf618b4466845d11de2f34375853707f6058404580ce82c3197c5d98579127e07a48da80bd0c8a029c05680ab02c22dfc1d786bf0f72202c21c48cd97a61fbe27e8bbc8f77056416082bf0bfe00143a591b50fde41ec32f87530eb22f4c525893f155a2ecc5ea876f073637ec2bc862d0d4a48fc5bf8345024a1eec37686eb1736235c5e647bb8d7e0ebc3a986450eb21ee43dd88710faa1c5490e853b058a48d45e647ef8caa056416085ff0fde233492e8ad8919b056416088cd14df13f45e148cd82b217fc15f82c10fde49743b78a1903062a9a3f7cbd314962f545de876f03051eae32a925d24f5060e34781828bff19540ac87590bfe02f43d587ef142627b415e89ad0116233406b47ef8f5602f42ff86550cb2197c0ac87530eb213fc5eb8ad9011648fc50d80d701a606ec0f480a714de0e5427d87ef181e1fac3d78827184611dc7d085269aa3354414582751e01354677f82791e8d2e1613c8e8491ef460c8c047ab82b20b0447b89ef170a056416088f7000a17fc32a865f176e117c0f187750d464a0452791cf07422e7c05487aa970b056416088f70c8a17fc32f8bb708be078c3ba875317b618b45c28a4f24c243e25c2c8f5173e0e4437690c2931b0a1c1398e2691eb0e7c47a48f782b213fc16080bd0bfe1d6427c84f313ca491c4f348f585aa4492477c55924c9235e23b82d50d1523360de858309e6302c8168a08909b22441a2890e8bff213400291b51bf619542ff8158909b00148da8dfb0caa056442684ff1141213616084ff112117fe4a382c113190e8e1d18943057a235a1d1c2bf058223320acc3a30c0605621d1c1590c1217fc0d541598746056441dc1ed1532022484e81cd01724594927814e8f671cac32043a3874605643a5909a874717fc1d187b30c0e36ca3d9c3a30bfe1ecc27c86071ab92096082814c86ab0d5441247b38bfe181c3d943a387462e123e6c561074a1ce20acd1a502b11ede0de859288e70e8423947b3a1a229f2239c64f0ea60b5494a4159874617fc002875902b2270c4438889138a27044db86511aa219848a881bd252105661d185ff000a1d640ac8b3311ea23dc6d986510cc2016c94384730d3b06f42734159874617fc002815909fe2cb434e8d5c8a230fec0af86ef2052498c288469d96162b943d98a250ca62c4c05b857911da23bc32881e10ee60eac3a9874b0c8a1d641d28b070d46387c39b8afb165214a40af90e10dde20ec3f1884d0f6e1afc0918aef06a61a723d9c653162602dc47688ef0ca207841a5877307561d4c3a586a30cc21f3457781250f661cdc1c383a107762bec3f5815b05211ece3298b130af223bc47685290aae2ca40ae83fb0f6a1ecc41987d50a164874931c465058a48423e6c8ed11de1944168922924c50a7e23e8fe8842340fc108803d01a505661d185ff000a19143ac84ff165a2c2c47688ef1aba2cc432786530ee60d2c0f08651162615e40ac8b0715f60e341dd87e5075a1afc35e8aef16460d4c09d869c82b315e458581e106961dcc5988ae50ea61914512839907761fa43f587e50faa1f3414f8aef024a1afc90e8291075a0b140ac815d15f62ca41c2826d0146149c23b8660853f02dc3a986450eb20d4c168869d0662048c0e2821305220a7c0ad825f070a2bea94bc333066204dc1174b0782ca0e7c58350d1a1a22c1294acb0706fe4a4e0b6826ca5234a448a8528780b611cc943529181164952943c08b09ce49560e680d6a30b073406a5173858a48a28a8c4f3137a40b623984e6960f193c3a98381070607fc16a826d003e1942331c54d2059198633189c50cc22cba331d151160e2c721d1c5ff0e960e8c943909b22e50e8e2ff83a3250e45cc33181ab230a0d7492a43a38bfe0e8c33181ab0c1217fc93c84f902a94a3e1af928d8d561ba2943c5ff0cc606ac3049286a5171d4c3a585630d421cca944c3e309c54a1e2ff81550bfe13fc8d283a2a50b15442c852838c2a) (q (ReplayFast.packedGroup 6 0x2d9e1e383c507f12d1e51a81e103ba266a536ca6d071a0e6451f4a6d97520e2c53647159fb21c525a0c08b04b9220e87c888321e92cfe8ac856a955705ac5554945928a2292521cb3f071a0e645214b3f94e20e2c5d5486d88ee15ba078cdef01e221b421a84311f4d086e02b821a960f153485a4af58c5646b20b6c16d00492b660798488953b1d649399206945b03a426549ef8ea61d64853498b909a0cfc4464945928e0cf448b47618bae18e20b6c7610ebe03ac077402782da009a3bbc777077524264c58945057624224e6c7730775212e5258b9b07262f522c3c0e90241120654e84810b0e283a240c4ff09ee305a1d1c84b09020e8c516858789e62822240c84b0902161c4f7484b90960e8c51684f313ce0aec4e643a389fe13dc1d1484b890227bc27a884a95a718ac7d24aab9556149a559c0bf08a52aae29284790add2a9e05d806a943700ac80e49d993b20cfc4f6436994360da2101c02b2036080a534c0650f5528e62a2852d14d128d60f281df03c6265a519d20b231d28c60de8ea693df284c4f782bb13a528b650789eb0576273a4c0d1e12315235e0de9254919b27ac0ed8a4a90972d9c15d8bca87470e8c5b247ef9782118422e8bb28fbb1d4c3ac85b90d1611ec01247ab8ec21d4c3af874b0f55193e30e8408890330945e982bb16e10e8e60b82bb178d060e04c809703ad05860b0808902b21f7416082bd02c207b40c180050e96193c32a80bd236a2b641d180cf1bf6426c24088cd15a9193e0ac87dd05660af40b081ed03061d843a9875f0eb2235c0d58a930ca6193c5468e7f109640343f747dd82c21d2c84d87dc91af060c89081aa8fbb060c00287dd24f523362798acc8c3f187c13647dd830605840028a99207e05640f686550112193c73f87530ec21d7c3ac8541201a3c4454987dd0562116c5a1484b800a209681f80d28f5b0ac45a347ab8bda08ca3d4c12b104a00922ffc113021e02ba1b8c2871e15060e0c18160853f061c0574183810e0d740bed09d039a407a0b0c15902c205f43ab816102fa181c0c141a189e627f20c1c9a102b105f60b081a1035605f40d08159053e0acc2ff8bd70306235c42541838f562f5a0bec1a102b20a7c15985ff17ae05840be8182830b06ec891418382b20acc425417d82b20acc3a58a4d03b600140f8817d24ea2bd40548bd90ece0e6c2a78631025a4a145e7417d82b20acc3a58a4d03b6250c4a083b1000a1d4c5df80f903062f6493a80a90a96061439c87350aa61a8c5e792070aea05745da817d016e1ea437987b51062049c09290e117922e045698b9c830b05641598a4d177e152c05480f903b60e1c1d081850f5a2e743d4826102b61f6c55583710cea1bbc7128553179d19461e583c5099506860d0815902c226020d0c1a102b205843288b930c0e1f32456c93f08b624c23e6c4ff152519d602080af08e7006c0904359a45e3adc13a8e8c834319d40b0800502b20a7c15882b306b219443e68b070f5a0474239864f0ca606843208607207e2a4c55287ef88b63c420d0c1e92462068233ac64f000a19440ac829f05620acc1ac87cd0c82058458387ad08e6194c33a92230c0e2a4c3eec45b15491f363a5907b09fe292a328d1210ca119d60ce8dbf01a63fb46d7465182b20a7c159851189fe1fba1acd12103b605cc327865302b20a7c15980050ea6190428884ff17aa24f449f87670a9e1944054863121a62e6c1ac847702e2149c7fa8fa107060e141738ada86b32ecc2b58bcd080a0d62288c159053e0acc27f8bd503062ef214fc5ff02c2056400287530e960a7c5ba8511146e49d433a84ff0f9a3aba33ac161053e17fc2888a3716ea05643a58b770c622d340f083971dd61f9c42f867516be13fc8128eae8a2317fc0b0829f16ea05642888b770fba1d2c27f89d11d5d1f7614f85ff02c22dd427e8b5e8a2317fc0b0829f16ea05643a5851103e218c42a7818316be2d341cd876703b63bac3f3885f22aa16442a88b6a83071d9c0c145118bfe058414f88cd16e911ce2af91a8853f05840ac80050fba14445a78ab312162424328865316b2193c2398a3909ea13ec5b38b61053e158c5b684050d8111ce3298b5908b61de40f0890b121219442a280a907b2210437990fb08e62d02288c7dd02c205640028aa716de13fc2888389115a15845838b3e915b28b44564511869607843b9800507761fac3f287e30fb628c42b08903120a19442dd85b90ca62d5c3a58473167e0e943518e1f0a222da2518c653000a28c451a88ad235214a42a98a3321c228b62398a2c96df2a9c51784ff169615862b091a8954f056400281db16de1dcc1a5839507761fac3d784ff16e62e4c4818905154e19425c9c55d23512a9e32786530ea602a455390fb08e62cfa553c5290a722da423b8ffb154d2dce89084fd16b92dbe27f9121169522b645588ad0ca11f760b081590fba26063038a9690df06f48c247dd82c21f743038a888fbb193c00286410fba194c0b081590e961d9c27f886f03c20e5c77587e710be26048908753146a240c48286310ca223bc5b4853722a926060ac839702c244845ae86310ce921be5a18b4b145e07c48d4863122d6456c2028b4907f63c3c13a82771f0e06746fe47dd82c213fc89081db02b200145a5890316e624143b98eeb0ca21fac3f184fd16ba) (ReplayFast.packedGroup 6 0x31ea685c6190b7d184e2158c60812b15e42ba80950c260f0267cc5790aea15dc2b98c1107c62fba649d11b0c7d31163bf858a903b005c09044638ba6118a2e0c5552425118e2d1810b0af215cc2e08c930b9e33a42168413189a335c07d8ce1188a208440e866508c533b61f19232992717042e78ce9085233922e0c5c10215323e25d907298cb127464945c1895217042138423084a103c6328c8f19270f3c81a8c80991f168c2e78d2718c2341c07d8d20990315d42bb867108d1319601b85cf0baa323a622c6710aea15dc24984688217042c64085750aee31146768035084e108c212840f18ca34ac6968d0b0c323e8404e80fb1a46037c24f846b0ffa1fd41e785cd1926010c7f68e27015d31160858c810ba60fdc6228cf918ca3c3c7b74cf987ee31142e985790aee15cc02283d507e212340a08cf91eeb140c029882b0f160f6a7b7cd231dc315dc2b98141092a140c770881f10553c3e2168415085634b46858d2b0c3212dc913800d07a93bd604b809d1fdd3bae41785029dc315d42bb80df08d519e62e983d483ef014c1ed410b83ee042c6854205823a02ba0fbc20519da104c2088eea82173bd4632820519da01241e285770ae6027433c81f71a5610a46969087196e0f8c1f380af021645bc77041f79dea31941028ced009207da77ac20519da10b42158eeb9a5a47546954679840a33b402483c50aee15cc04e86790332061c69584291a5a1764843817b0c3232dc08584bf1fd2148c8b786390ea2445c2718ee192da009233cc20519da01240574205884e108c2078c651a56081468542c98cf20b2264ec5cd19392e0e3c18b828eeb1dd41ec485383ca214a70fc3b50d921d8a593c785209e387c80c8fe70f9e48645939098996b028c65a4ed783de1632753cfd7046539c636784e886ef0ddc8ab4e638b9646fa72dce711cb6105c73146858d0a1a043b140c181820ab2752c67d0cf61d8a362cc1b071a2e9a361c6c50d8616fa6ffc3e31bfe39fe0e684569cd70f8c8b14e27817e4942712c65303d2431203bc4bd07a901d636384e8800301dc00080749c3f02f48ff4e078f06162a6f8c5ef0ec524ce3c185908d0f1a1c012909100ba0aba0a6c12f029916862d08932972f185c31d4abf8ea61d1c336485983de040e3c18ff881fb040c00180fc9033173c2d586170dce182a333cacd08ba375c55f41b387f6191c3b4862b0a6e1bac33388590fc6206428781b3088d29b606f80dd1e49291e5238b9707262ee2425ca6d109537be25a8b00990b170c6424c238332308a2e2c6290b89262e37b898a90fb0d1443e4deb8d96453a6f4c02d2419375e3c1907a86ab1b341aa48ef8df223ba47ac6fb11e91c5e37a8716854f1b4c1534dd38be649a240dc5791035167e06f859e964f00e45934d7d8e621cac1884b27a15e02ba02dcb2700b6499a64fc6b50cc130366f58bab9be2109421684131bd12d1e5a38bab084a10b46e64bab9ba610cc7a54b479ec63d442138dd69637104c7a445e58bca2eaa501c1990ce925ce5018c0c91472c6c4b988a296372c6c44e84f712d92c6e27f84f3112d17966be8b470bca197c0d54a4b93762c7427a8b1a8edf13b427d89bc8bcb1d4c3a5876f168e179481b87350742327c5258e0702b206ac6f783789c0f1d2c5a3907b02b238063f782bd159937f630e84049be337c420a84271f4d37c66f8840f1bf937be05e8aae9b7f2b5c56584f71355255e3f78957159936ce27b8bf890e721cc77a84ab092239ba6d7d0730ab6161a64fcb470ea6327c3a5875f10ea0d5c0b040e38076038a34cd1bd0d31364e3a9875909d607142914a858a721514604414982922a125e4cda9081e369a4abc2c312ae116c4c14acda49611848f74a9589ea2f224d4ca95135e13cc4d44a9589fe2a524d6c9ad09ea2b3253dc7751d49292e3a9874b05e649220a4c14914f528fe51f8a4a9b1f28c40a74af9892a129c7e64a23960a288c1c58af89b033ac420d8eb4993f034c64f8d7d8c06058264fcc9f17572eac0b04c9f993e1aac0b04c9f8ede2d1c3a9874b20b21cd41d0816103560d5c32e80bd193e2aba6aec8731dea12447704d3b9a760d921a4c34906862bb269fc0df093e2a7a69dc321061d327e8b882309877360c20784251b09309e3388fa8984b309469d8d3f093a350a612cc25096a127c6c74c259b0212846be4bbd84762ef2611c0410976161a607c00f193d1a5e3388696951b0acc5464c0b813202ba5eac36505be2b3a5e0c65720662aca5dec0511735187e151861e97571d2c3ac928c973700ac61d4ad995b23edc2498fae95b312442548fce82db07fc0b64ac5806a12d47d446898d122b622e2c5c502ad292e5628a4a86f30de41438e01050a0de25a3c74b0eb24a3c0b048cd968e2332359c7530e961cd43598b9a97530b844db4b9b8d46481a562cb9b071e2c2a54dc1f9041a009251ac2e11dae27124c5c3a10705144656285111315233651a88cc94832a6c513838914812516008801d015d21364268944972739ac24e8e589703173c31e4b73841e18f24c5cb7313d521364c5834b10992dce27c89e4947f27fc51f838914492bee0a08e329407301427a8a0295370e541c58afc93ff0e541c58afa8cef161c34541a18cee2a6c0d089fe96df383c9498ede96db2db421184111edd2db67c2840f1ee9))) (q (q (ReplayFast.packedGroup 6 0x196c7d3416b8aee15cc4b683f1078a3f3c7eb86d707a615dc2b9896d07e20f141ff84010b7e05ac063816108ad05ae2bb857312da0f14012816b2062131416b87dd1cfe03d2399c10b08c6120c052840307e22aca201c48d07aa01242528d230a2612b42498c78814b15e42b98463090615dc5f3895312aa02943998be1021612b425284031a4601241ea44038af215cc4aa895308c615dc5f38483014a100c3998fd5212e311c20a8c70880702942bc857312aa254c2bb8be70906118c2018be10e670f4c1f88bde8c2305ac012440388c6029424685790ae625544a9857717ce120c085873308fe1844201447f8aee15cc2bc8be7211217dc23f4733814a0fc42bc85730aee2f9c27284e302621b1c23fccf913ed100e23f847d0a2616fc20180250092129469140a5814a15dc2b9857917ce120c231810b07f217a41f5873317c227fc5fbc4a9094a124c672851319c127fe2bc85730216118c24180a507f217a42bb8be707d61ccc5f089ff17f61a3c55dcbf91557180c3048bf718a22aea4ffc10b13fe15e42b98463090602941fc85e90aee2f9c1f5873317c212946918aab09c211fc6508c2f83da053a4ffc5790ae6255405283f90bd2254c231857717ce120c555847d09be138408583eb0e663f3c2b88c37001a05bc2928cff17f636bc38b8a5717663b2c80f835d05c60bd4813901713fe30ba765c77b234133fe2bc857317c21a3c5fc86030c122fdc55d85790ae631461618bb2986f15e42b98955014a0fe42f4895308c615dc5f38483155611fc08583eb0e662f840128113023231425f8cabb0c122fe2555c5790ae6042c2318483014a0fe42f4857717ce0fac3998be112a625547e78ffb0a3e149c0e2816f02d6139c01286c717f21a3c5fd811319411cce2b9857912a625547e7857717ce11c426584d1242e155c3998527155605bc08f80248e6715e42b9855717f614a4399811f0af215cc4aa895322ed1cce2b9857912a625547e7857717ce485c52b80f708e206bc20185bf1ede1a2c16282d522a62e8a052c5790ae625544a9857717ce120c2318c37014a11c4268803b07ea2f7a052c10b08c6120c61b85790ae625544a9857717ce15c45f083f517e2029427284e31ff607140de81cf026a3dbc2938403224d0296041810b08c6120c2bc857317c22fc42bb8be708fa25544a98733038a04c432189f7014a149420185bf0bee33e627e8bf897e315e42b9895512a61bd47e78bfb0bee2fc2052c5770ae615e45f3895512a62f843998643026207340e2810b08c6120c61b847d08fe144c6508bfb0d1e2fe42fb85bf19f202ac606861b014933e62bc857317c231440854ca18906042c2ad8c508e67042c2318483186e15dc2b9857917ce11fc4aa895309d201d477c87490ea23dbc5fc868f17f61ccc289855b01123142399c5790ae6120c0858463186e2fe43478bfb0aee2f9c23e847f12aa254c39b8733074a186484a8fff011a314261bc5790ae625544a9857717ce0fcc01f8bdf07a92fc63478bf897bf11c46f5917909ca1d4436781c50c8616fc2018526978b481c228845707fe073473885be972307140e692050a4d2e268d184e696ab050461b4a9d838e113429344838af215d42bb857309062a746088bef19f22b4627284e3039a1d6422b4ac983d23b2a54eca9d13a315dc2ba89d08d3b040c363869c953b446c241810b0e8615e42ba81af0e7e2b24273905d09c606f42c681031ff214a43c28a9d0abe2b445d88a5513ea2fcc5fa8bf106960e6431590ef07752b46564848325112a761f18a9c95931d2483d4a69a12a19b2241c577090615d453489d1a0f62f144e88ab983e216324e8c5770aea1e14609857917ca1624161915f1591163e3bf89d08907042c2318a690906163c0f8857907c615d45d8859317e20aec1618b5524ba2ae22c7c58f03e216342c98103096e0fe4045860a8b1f15e42ba858f037a06fc0f784e900ea1d6422b8bdf17e613f44fa458f82063fe43a4874b0efe13a473f8a9c890716b45688ff90e92163c24183e91131163e5688ff90e96040c2c985ab0af215d42c7863917223be41f49089039a04ec22b8b890bf22ec45fa89f517e20cf41b2862b19912e462d685ab0af215d42bb8be509160f9400d840b08a12b462bc85750aee06f40df8ef917ca0f9432d8456953b15e42ba8cff17bd29a62b9857512f215e45f7857718220f2c2318cf914d2302454e8fa694d315cc2ba857917de33e48b18b690aee30448a68b9108c6042c2468ab3017e115c3ac861d178213a42058a3114d2003404583d515a208542548ca09ff73fec67084b518f13fee24e8ffaa04b11442298759203b0734275501b8dea149a7fdc4a118d93f8e22884530ea644c2290c51f0a421d4c89e4fd982e24372628c5730af2295c24689f718a203e466b8c6d082a04840208c4c9faf149c0e384529a07335c2118d029c4f103c2088ce499ff15e42ba8e2698a3108c24e8427081e12d46818c5118e2308c67f49ef93de11427e7c6f90dfa16fa7dfc6531fdd3ede3158d269f4f02fc22b4c658b9231927d2c759089613aa7c2c7f1103e12d464086411a4100860088021024111ce00684729edf179c36585be9e1f1df43364e2797e61a3c5fa4c5d885210b41ea804518b934b606380249a5715e42bb857317d6381c5f34d23895a) (ReplayFast.packedGroup 6 0xdbc331410b83521b5c085848d014a15d42bb857318221acc231866714c61b6435c85dd0bae1cca36cc67d0cfe4852333c5770ae6306c24685710a9a30cc36c86530ccd1b662bb85731836305c4278fb688c71acc0d486d7091a029423187910b66175c3204463814a1744052848d0d6606a436b86b90cfe19f42ba85730aee042c608856f1962118c84983d5007e2b22231c5750ae615dc0858c11014a19fc33e8cb10d66306c0d486d7091a118c37c8653182e18ac0b546b38216123405288550db2212416b85770ae60294395848d10aa25b44b786b2909302942e8810b014a123442a86d90e562c1c39c84c90aea15cc2bb8c1107fe1bd44b6896f014a1a8c42485be960f15d42b98577021630441ff80a5091a215436c855b14c61cac37a896d12de03e450386a30b7e21248499046909315c4231921e8e73029463e842d084a311c2378c6c8db315d42b9857718221bd44b6896f091a15c442483ff0db2298c2a58cd1160e466c39c4b0799a215d42b9857718221bd424684870a3a0e0439ccba707162f1a36cc6f50e72175c0b38fe90cfe1b642df9207034606fc0e08df108ad21562ba85730aee304437a80a50e5e1cb442487330bba424c309cc5d0c26349a424c8550cfe14821adc1710e020e020d4d07b0aee042c2b9884914c63f8405286ab18362b04085907b1fc215cc2bb81a9140e212453180a50d56306c2a6835b091a15bc668435b8aee15cc05286ab18361a343a181b5035e1cfc1c382eb0e260d6c43b8879171e1ebc3f68181178e029c0d7873f0aee15cc1dd833b159602fc86d4849a0f615cc08585770352281c7f080a50d56043c5e38b0710920e7c591914505662d92424c1e70aea15cc2bb8c1102ce068c0cf8c6b08de12ac665436f9a42127c67441a9821641ec7f080a50aee15cc4b6896f0aea304434687430ae206d40d7873f0d5a1aac34f8c1b240e2f1c5838b5303522e9c2a4887110f21f6c3f6836f10920b1419c8347067a2b2c5c78e1f066208947e745498a921c4a5a9c6c9171e0cf42a491c107752c1e2bb857318360e5c5914ac187362c8a505cc1514162f2c5328553183e2ad61cc87dc93ff109c630410b817e042a489c3c9014a22745e248d38ea2137c54e451b83a607342b8876307c613ac28d8450913b11f42ee87338e6633942128d2688c730c42128c3487cf3fbc23184770ca64a0c1f347dd8a9a44dc5834733884610a467446f9814a15c4333cea50907174435c43ed8cb60fb422b410b814a042c23c84830cfe195e1f18ad089071d6424683e3113111f61e485d71a15042e085847987c6115a0b5cce90922128c69085131a4d042e05285d1014a05ac33f875923c2195c32d810b0b7d11de05285d70bba115623183e79a0e103c674416b8eb22b44273844b1721042e32b865b0eb2123400881fb23620f5483d81fb0cbe194c32d8759014a15cc481891307c644d41fc889d011640dc4698341042a326a052c0a520f6120c052816b0e92100c1f387850af2042c5d68be305862ad492e82bb16a5042e2bc810b014a1e0c3bf83e70f0a11e422a8bb9058611dc56044558af2042c05287830efe0f9c3c284790d1e11545db925d0586199a23ccbff0d1e2ff223bc3e7014a1dfc3c1810b0af2497422a8bb905762d6a231c413084a335a22ac5790d1e2edc15d8b58880715448ac81bd0b190f9e0b5836d8e961d246ff42058b5a16c41f68bc482d702942418463021615e42bb816b040a1d2c3c187850efe2fac60f8c1d0c5607c422a858d0a260db42a891db1a41081683d80a482d702942418463021615e42bb816b040a1a3c201858b1ff2154c0df8bed07ce3fba201c10b040a1a3c0b580a50906118c2bc85770efe2fb422a83e788062fda102c0a5090615e42bb820507ce2f72102c0a5090608141f3c5511571081624180a502d6118c0858743036a06bc39f8577177641ec3c2877f1806301c31580bf03e2115422b858d07fe144c1b685290aaa29641f883f5073233a462187151f0a37a20b5d1a5014b120c08585770ae602940b5820517ee0f9c1f184771fde11e460c868f0bca306a23cc3e30aee15cc3298c1717ee3fcc5b2860905722b2a23bc0bf01490f9e052810b090605ac1028bf7156508160b580a50906118c2bb8573040a11dc1e383e307ce0f944b68c011f9e132c2688a9d0a52155c2ac80f71836298c23c8401023e45da23cc5770ae625b40d78fd91fde2e9c3ac9207233e454a23bc205014a120c2bb857315a2300423b8401244111de2418463014a05ac1fc85730aee2b444b7896d09a211dc37c803b017e115c3ac868b01ce44b223bd2071f4d08160b580a50906118c2b885770ae60f2c23e83f9040a25b4600847908ee481c22884570802147428981bf03a6449c269447d8796029424184630aee15cc1f183e512da300423b92070b7e0ffc16bc0bf1fdd05ae052848308c615dc2b983c50e6605ac16b83e307ce25b4600847908ee0f4c01292070802030c7f742d7878a15dc2b9820512da300423c847707a612dc9038fe308ae1004696420588fa11c44b08bc482d715dc2b980a509061ccc08583f707e22b4460083d30af205ac4108c81188233d402983db0ffe20bc281814118f213142908d1f080210ac1028c5882d715dc2b980a508c6120c39983f115a23004416850102d6)) (q (ReplayFast.packedGroup 6 0xdbc4aa89530aee2f9c2ba8bef014a0fe420080e30262442c042808d00ea1d243ac8bdf0c1629a435c40e386de042c2bc85750ae62fbc4aa895303a610047e783f900da15dc5f3914d171602943468743035e06dc39f89f708ee038c3638bf90dba21ac43384fd0f4e217c5f0814708e22f7c07b8039099a14a42ab8bfb08c61c3a071c5790ae627dc52b857717ce15d45f7857109d245e40de81cd039e2f8407c84fd17f21b9480080e318d111de1a2834117e110062bc85730aee2f9c2ba8bef0d9e42242fb917913ee0f965fc84fd17c1074e0e985ad08ed074e23c84010af215cc085857517de074c2ad855917c20dbc4aa8953014a3f3c2df867f19623e84231864107c911e62d984778af215cc08580a50aea2fbc0e9855b06de156455586b888c710b42128c4c88030dbc08585790aea15cc5f781d30ab20f5401f800d014a1324237855b12aa254c2bb8be70802113c7e789f7089a32dc658867f0d72180c31f444d889a1ce2227c13103ce053a226c44d085a2d52226c141188510062bc857308fe2f820e9c1d306de15e42b9810b12aa254c2bb8be70aea2fbc200804507aa485c5ef83e91f9d100605281d3099215e42b9810b0aea2fbc1b7895512a615dc5f3920f08023be47e792170c25100636c816712aa254c0d485ab0801074e052810b0af215d42b98bef0db2059c1b7895512a615dc5f381d30e6606a42d5840106063f7477c4401834e1cb432041d3814a042c2bc85750ae62fbc36c816706de15e42b9810b12aa254c2ba8bef014a1ccc71381a90b563e8468141a99f9e11f4292410b82160db42268577080215cc4b6896f03a606a4085874b017e4322226c0a50d6e10042bb8573021602942eb85dd03a61ccc3918c1b08ee30040b586311645112e3328711139910060e9810b0efe1e143a380a5080215448a0858d07fe06ec3b08523097a1cca200c10b0efe1e0c0d4848301490fb61cc820483a7042c2ba85770ae6074c1b68c1083a727441b6810a839307241a5833f13ad07264f4834516f906a60e481a903a62742102c71321da27320e4c573035215d408587490e96029433f8577039230420d4c0a50cfe042c3a387490aee15cc0d48523242a071410283ed09ce3004531854b1a3e12542488c7b099233921f6c10b0e8e029433f81a907cf148c0dd858c840b1a9405241a9814a1a9408580a50e461d1c3a181af0e7e15dc2b981d3035215bc1028c1b18021a343c08c19178e23d4362854910f21fb44e6834b067e281c1aa8b8e840b15dc2b98c171836300433f85a50b6632cc31c862b07ca149a0d4c10b0e963e9c08580a50e461e143c1858903a619fc2dd85b90b5a1d3c3a587470ae22a747f785190802075c0d4812b022602140a9835d206d06a62d985a50c721554052868d0e8615d40da81af0e7e15dc1028a0b0b66169431c80a50cfe1a341f884fd0aee28340d4899887cb05ac69084c9092a31f2102c577180e30146018bbb14b227f431583990696334c17b8cc883a7042c052867f0e961d240e4c3e3203a115a085c0a507ca042c33f81c907c64092085c0a50ba2042a0e4c3e70392118c1f2410b87ca0f9c102907b021615c42b981d312c211c432b420587960f241e389ee83a7481c1028bc51f9e16fc1ff8fef03a6234c3b143e783920f9483d810b014a15d42b98663181107261f283e307ca02940e4867f15a107262ba907b0ae607244bd897907ca042c604836f240e115c0e683e7014a2b4473884bd08fa1cca1f3d07b0ae615d40e4897912f60f94052847707ce4094228867f240d0f9e1f183e483930f940e483e31fc507261f2907b021602942b885730392071c0e9844f089a3a9428d87510d9e148c2388961122507261f281c90ea611e20e4c3e507da0f2483d810b014a15c42b981c907c6115c6c984710a3a258444e86f8839319fc29181c503923e9475243e5a0f6042c05285750aee15cc608896f12da300433383e518361a8437a86b1240e44fc1ff85bf0f2215cc2bb907b12de25b40858c01014a0f9460d86b10d4215d460886670dea481c89f83ff0b7e15c40e9921e87cb41ec2bb85730e06199c0858c010aea304405280bf07ca148425e83e687cb41ec08585730aee300433386b30cb6305c31583e50e0625b44b78575182202942b883ff08961d843998c350bba3a942df465b8ae615dc60b80bf0c561c0c2ba8c11014a2acc22b83ff0ea61d843998d27097a153c90a8a6287cb196c1f28fa68d67199c085907b0ae615dc600896d12de15d460880a50ba21acc53188ef02ce17d437c479187ca115a37ccfcf0b7e0ffc29246b38cce41ec2b9857715821acc3f0854f19a11ace2b98577014a41ec2ba8c110216300438186a50ba2199c4b6896f233642dc25e83ff0b7e2dec3994667821641ec2b98577180215d460885570ab2306c5318ac1014a41ec08585730aee30042ba8c110aae156433386a514c6306c261852912da1a343a181b5035e1cfc38988770f5e0604213842d082a48cc6748cd70bd211f2333d07b0aee15cc0858c010aea30442ac8a630aae306c05285290d1a1d0c39f8c170c561c3c43b87af0cce2b2c2bb857305862f1a333c1b5035e15dc2b9808b178e0e6443f46638972195a231c5130cad042e83d810a86df174405241a98e8606d40d7873f0aee279c50483990c56) (ReplayFast.packedGroup 6 0x3aa41438f62835b06b459646d98db239142548e508db312ac2568f788d9f45247fa46c5936e2e5458746b7935236fa359cf4d09263d4a358c56f0ad6144c26846a18b921d721f4c3c707d2442234ec2cf201d19e690c80ae8b3f12542cf4667a4321a1a331c2430c971734325465b817a0aba32bc0bf1f7d18860ef853107b106ce22e81b28c27186c9014611825e490a07ec86901f9166e1c38283248116363698ace8b17144c344406f80de10cc2168f228a2f188428b840a8b1332d482684068ae33bac3ff455b89ae3c821efc4931e4d01be037842d086a3cdc0808e2e80df10b403783f11e550a4e3388e6280df0a4c246842d0b1a12dc79a855b028200bc02984d700de166c8ee83de80df050406f802f00a6135c236806f10510a4e149800f0cf10a4e2c48571009610b41498e9d1e6a050406f8ca880df1e7403742938b1a0a4c21684210b15163621684351e6d1626149842d084210d424a85891e6e162e2a48f2e8b1310b479a4293885a108421a85b30b4a0f540068293092a3cdc79792271e690a4e2d283d5001a16cc2b8806d009603dc2168421086a050474e85c705263cdc79783f1244e10247958f3515a2037c41e84d713fa3bdc79c815305ee3c722b8c42d0ab70fdc6b045498a26122208ac21d055d02160e681bf010a04540a74523824a2cf443e452182b60e4c0c0412d8a7604b228ec68305b9146e2d286388a33130c2ee83d48907172c8be447f83d2068a23cc369142511de2308ad288c7118c507845d13ed118e22d89f888ab02cc11f8c38889b14b41fd844a85a31b34168833688970f64889850e88071bec93842c98ed22bd2070c0e1059110062db85a90c810fb651a8ba887cf45ec599863118510f962d585a30c150dbe2d785a70c150d562d885a90c150cfe2da85a70c7108168a68dd3054d03be1da813301de074e3648332839f0b3c19741c9811a054a0e0ce6d095612547d741b78d563b2a0dac461162505be0b78ce7035f07540e1825482df16040b7857d035e40f468241af881e34520b7cc5f1a52341420a8d1482d7172c8f38696828f0104633410b88c21dd2081c16703d615540d140e386060bdc0a840a585d6403a024c049014a051c08180e3020f05c42ee858d0b1606ec3c181070cfe12f435c40e38092040c2e08171014a051c2ee810b0e8615e40da81af0e7e15dc2a8816b175e294c0db81c103de038a0b5c0a5028e177402481030aa20f54006810b02d63fe407187490e8e16cc33f84091711040e05281470bba012408585790aea073c261846f07aa132401f81030efe1cac7fc844d03de27d2081c147014a17740e784c30aea15e408580490aee2f941ea803f099211bc2b681f1089e040c2c989f5109e11320a3c049021602943a185790aea06bc39f857702de2f940e781d317ea07c47fc81030b261d245f981c9014a213c0a38454839314a45d8868d22de12e48048a5520ba07241f641478216101481e8619028d074e08580a50e56115481e8146839f2ae4024416f814a17440b741b7809205c408580a50d1a1d0c2bc81b5035e1cfc2bb8baf17da27cc1cc8ab517ba15442c58d2b0f0a0d2c2258be882df01242e08171021602943a18579036a06bc39f857702de19f433f81b7175e294c0e0855107cd06de052867b0092100c0db41c197da2f74346854d156a0e644f9885917d60d54102833f170d06de052867b0cfe19f42d9804902e2042c34e84e7038a06f42c985271f42213c0a341718efe2d8a0b7c0a50092038c0b5c1f10091041e29187470b15038e7fc858d02061c8c2a886b88093042c05285790aea15dc2b98bef17ce254c4aa836f03a6295c02483eb07d20fd41f8810702de27dc0b580e30226416a0b5c5790ae6042c052836f03a615dc5f3804907d20fc452b83eb07ea041c0b789f7026205c4273867b0d8e1ae45d9895312aa2f842ba8bef1f9e149c291847d20ce05ac4c5872f084a2e8c1c58cca82e315dc2b9857902162f9c052836f03a601241f483f114ae0fac1fa810702de27dc098895512a615c433f84df02e21ae480f82fd06ba053c0e0902682e315dc2b9857902162f9c052836f03a601241f483f114ae0fac1fa810702de27dc09886e5203d05be2bc857317c2295c3468743036a06bc39f81b7039e1aac5fd41078af215d42b98bef12aa254c7e7857717ce1d0c0d7873f020e27dc3528170820f11c44aa89530d1a41743638bf9020e148c29484c70aae054c5fd833907da2eca083c16f020e416a0b8c5730af2254c4aa85bf0aee2f9c2ba8bef08e240245c58fcf0d1a1d0c39f847707ca2fe436e886510ce1f4c42f887d058a10040b880e317461ad408f8bfb099a0e4c2948712880325544a98fcf0a4e148c83385290aae0e145fd8ba307261c4a1f2c4710ae21b1c3729159185a0714800861d0a4d073e3ee839b162506de2bc857307c9051e23189ff19d1038e0b78610809315cc08585790aee2f9c05280490cfe19ec27140498ae6042c2bc81d306de25544a9857717ce15d45f780a501c606dc0a383d50aee15cc2bc8be70262012401f8c2e828f15e42b9857517de15dc5f3895312aa06dc5f089f7028e33e20dbc3d317bd051e2b985790aee2f9c8a68b8b13ee11dc52b857517de1b1c03a9179026a2f8407c81470dca31a20a3c0490241038e2b9810b0af2))))) (q (q (q (ReplayFast.packedGroup 6 0xe841378890825f0b7c2dc802307920f2c1cf812f20fd224616f8d7d15b6239a441c3df070e14a40938963110642bc1d0855311ce0b2445b892112be40a489c90aa910716e401183c707920f2c441896709ee2574652839f85ba3f641cf856c9107049c6eb896285d70f7c18182f705d60f141e588831122135c44c8e971b8638b478a803114da252c0a1879f103e11b42cc82432009226644188991c56198c70448998792037c44c8d9d08363a6a44cc5cd16022a7c0a182851b8122461e283c707923ca4790841b1b89220e1e283cb1e4a212674f86631e310f7e1e583df092212ac424830305d638c2424c3df095212441e283cb10e60ba479d43df878a0f2c424887305d20f141e583df1e4921261e283cb06060bac71684951e4920e63648330906f045c268481782ca0df239dc3cb078a197a35ec3c90796257c422914b10d6147c4b481bb0e8e164429f465f822e1332329c38b0591191600c826c8a9f40441e7452d8ea21d1c37445098ef64a3210dc5e30435111e29690a885930eb42a7893b0592253422381c5108a155c49a8509127e0f1c1e584ed1131153e28488ad126224fc164894d003223f400f85b50a5a0fec88190a9102a204c48d8833107e148445a826d220d148641c873b0c411426164911b1299111e1e483cb203510de299910307f620544098447106620fc21b83d909221cec28442c9859224fc2a789430a4222722aac10f033d153e00c88fd056a238a164c2c9116a155449d87030a9e250c31583ad067e250c1e486451261153e164912b1169148627984ff126e04c444842c985920eb449f81df0ed6153c00c88fd07920f2c49888ad07b220fc42088130de6217c881910112763f6448d85210842197a1d6c3c707922aca164c3c707920f2c164839312363f641d6893b0a9e006447e83fb13b620dc40b910308ba194a164c2c90ca744844a1462d878e0f2432942c9878e0f2416483ad956624c2164c01911fa19243b4854f07920f2c2bc90d512763f6448d82c910e21af41d64019819200643168931116a25342bc88831286191c3b488c311a6246c376854f0c560b2422e887110920eb449f86bd8d7a375c4a348d3918618b400c894d1106250c0648931116a0f241e58fd921aa24ea461c0190c5a253446188b4910718b400c894d116a220c461c39b11c5220e00c862d116a22ec49f81df209e097c4a683c90796230c441891b1fb224ec47186eb2185230e45d80c9115922ee32a8b268a8f151c46988c28c5b007c2da83c9079618b449d8fd911c2250c137904e8c5b18b445d8731223603244988013079222b41fd88e11286181c8308f8111c60a0c76948e18c5a169c2da88e09177446c49f80c912620f2436045538aa62112316c019003e0f1400983c9015e303200cc0c9126202f42d3801f0b6a0f241e588e3003222ec4a6862d0caa413c08a8b2704de1904847893f115a3f6431889a70a861dac49d8387139122ee2d385b512da18f405e88bb0032007c2da897892db02f445d8019003e16d44b68979a09e49fc137496d819224c4471896d12850066316908b003207a4875462d91c6032449885a70b6a250c316863d12db18bc1e4871712fd18b64a1896d0b4e16d44a6863b019224c4471862d07920f2c4bc839112363f644bfc645127525e60648931003e16d41e483cb1f0e25fc13790b10ea632c44bc497f819224c41e483cb12fd269e471801f0b6a0f241e589a91d763e1c13989a71e1526a61e483cb05060e4476c897f1235269e137897f9fb225e61fd893a92db007c2da896d073e09ba4b6c3c9079642c43a98cb11276413c4a180c9126217940d9894c92c30c9c118495389fe13d44ac887712a1244e1e283cb121f047426648d391a62622477c3c507961abc26548d38a6225fa45dc01f0b6a1d4c37b826f055921161e483cb21cd203e2d385b50c811cf64bd8929072642022a3c73d0a76151c4bd473d917e14bc45d453f8a7e15342a389628a7f22dc29f88be8d7b0f1c1e586bf0d7a243c6528936888f202c4078813108a1cf4223489d8c06251a44cc4e5126d15562aa886a8cbf0e4c8d646518d521942064c65f078e0f24064845890f307140de81a290ef1b1c8f04131878e0f2c09884e48ca7194c228486b82ce452a29bc8b70a6e071c435896302ce257c1e383c908a61b044a7486ba352259447382c1126914de49a914b12be21ac4b4853710ed21ae43c90af12c5049e27f84f51132259c363895c824b0f1c1e58125024e21aa44cc4f510ff47844ae487990f222548a585b9078e21fc4b384f512ba1b1c44c487f90f213fc44a487983ce043c0d1487792d2169c2da88e70c820e5c3188f9490d72444652895c90d30d3418848678e4a1c6c3b14865967e15ba42ac2cd066d213e0ef8531154514f629685450a7a296a424c54703be402a41ec6150c2e1d8a3d3c7a703551fb654b84ff13411f868908d988fbb173461547a782c2196a3c8c2a1221a43da3c1cdfb0b7e186c156473f89f21cfa3b0c2cd074d1d760b181e903ae03540558fea8d6f120415f86b68e9f185430d90b08e8726ac56b84fd15851cfe4d384ff158d1c4615e82c115a9193e8a4864f0e211ce64f68a9517a11cce133865921611c8e20c8f5a8e233fd4155470f8f0642fa37cc4ab0c951a9e33f84888d371a6c35385be8dbb) (q (ReplayFast.packedGroup 6 0xf141e4870308834484037c33f181900c6148803100de04be6eb897481630e64164406f806205cc09280b108820b241cc839500de0b241cc81730046004c09781210622120c26c86ab12d104be0f78859025d091e1e283c907963f0c20d8fb0825f0b241cc9119132101be011801300de048417e82e306c204bc12384a912cd01be1e283cb09ba26444b3855310e625f439582e508ce07040378dc689bb0d8447384d9878a0f2c27888730d56229a241c8a509e2259a220c0b10062157416483991bae2642058c12504f500c61488125006202c418dc17504f70c6c285850e82eb05cc1e483cb04f60b241c58175124109ee0b983c9079613b4164838b02ea24a2058c1730a520f241e5895d12ea25bc16480b10716248c0bacfd90acd02c61648779075a2544058817512d60574427845f0c0625c20bac1df07920f2c7ec892302b6116c55140b1878a0f2c24a84ab1ee500c6148852907920f2c058803112de25ac0ef8fd90aae248c4bb86ed23321dac1c991530fb603dc43890790d1a1c4a018c0b1091a049426c80310a1e007c2da83c5079605d426b8dab1bda2c041ca827b003209b46dd4175803e16d41e283c71bce3694580827b072a19146db4031891a0f141e383c90796148401881750a460a4e7d184d71f3105d61e383c907963b3426b8ed4806305dc24683c5078e05d426b8031098e38442918e528063135c24683c5078e106c75f8f9f051e00c41494175891a0f141e383cb0c42131c0ba8ecf0a463e6a0bac17503be15dc26d84dd0c5a1dac1cd841b01220f141e58ec519be3ec401887050906398c3de859d0ff611041e0462d878a0f2c20d8ec51f6200c42e58699090518860bb83c50796395c70a8523851e2c02290c31b0a17106c1ecc3c5078e0f2c1ec44d9878a0f1c1e483cb12f63f642ab892913120e4c18d850f08360f667b984d71ed902c61ec80b1088b25540648905059218b415d898281630f6414880b1075a2542058c12507b20b2428584f5078a0f2c05884450d5213441d68453822e224a058c4f5078a0f1c1e484d90162114c22588928a1f0f1c1e58ddb09ae378226cc4d906361de41d581df02ba15d43da87930de620fc41384150c4113661e383cb09b213747be450b875a2562225c08907f111161cc8991114e1abc08b836106210f66283817305220494294856b05d625bc1a1c2c907f60c6c2dc85a70b6a16bc1a1431b878e0f241e58f7b09ae3e0a175c15d03be0bac18d82c908b60fec0ef815d0ef20f6441f8831088a204c1e84445878a0f2c4ba86a9106d0f46287850b0e82135c222431b8b72169c2da85af112e0fec22d831b111600643bc83d9089620fc3a088131062111426b850a86370fec1d891030c9a02dc40a881b1066136428542eb878a0f2c27a89750d52134407b82c908b6077c0ae877915460e5447442918a520f1c1e483cb194a4784272887702621aec3a88759024607140e6852708b221341ef831b0fae1f4c3f28521114a25f44ac85231182076c0ae829112160064113899105d6261c1fd845b07a1148e43b83c7079613940e683c923c21d6422c8959038a1d44293897d0262229435d812307be0c6c3eb8847037a1d242918ff9130d148e27d81e3024e158c4c8845b1f79148609283c7079604c427281bd038a148429184ff09f222542ad91751109156e2948173063d148e0928521078e0f2c09884e5037a0714294889f09fa258c8ba831e85d715741754521a3c21d241e383cb041213921efc3c7079647843a4813110ee3294446891709fe41ec48a43d1908e1f8c290431f863e0f1c1e584e5039a0f248f0875908b207143a88527194a16e42d385b50b5e13fc45f891512f625540ed815d075e21f41a285750a461f4c05b87e5120a00644e68343872a231a18fc3c7079613940e683c923c21d6422c81c50ea2149c09186bb026221dc65284d5113622344528893110a227c22d81df02ba1dc41fd83d9089a210c41f87410faa204c90e831f220611141a18a7685d70f1c1e584e523c206f43a4813110ee0bac1cf88a509f23fe444f439fa3c21d2443b84fd09f641ec4c342eba3c21d240988895024e41ec4b1417f87920f2c841817f12463f644b5417f83ba05740bf41e1913613d44bd412f878e0f2c79d84d71e5904961e283c905d60494174812f1e66372420d8f26825f0bac092819b07be0e7c17a855b070e03dc09785b50b5e045c2d385b9112e22e41e882e9078a0f2c0f08e971b863c940188671050a398a0f0c5c903c219c434a8fa910b6000c8f943d183b614a41e283c909fe25bc2a8855d12d625dc0ae86eb0ece1c5484086290db60f422adc12507be066c097811705ea0ba443b83c7079632942ad884d1b823a541428b008ab721dc1e383cb194a0f144268f14873f0ba417a8247078e078426b8e991e2e3cb401b86db184d07861e58848825f008c009812105d20bd4097813112ba02240f08247878a0f1c1e5855b1e4907861e383cb048e135c74c81e11abd091e74f8d6303c3091c325412f878e0f2c78b8f1909ae04c44ae412585d641e4097830d06720f7c1c388e7073e2254093812512c6220c488887f0fa61f9416481e10eee44844b24883878e0f2c652835712ba13dc4b3487f8636451c35d887e873f0d7416482bd119d04be83c83df003e16d44418895025e) (ReplayFast.packedGroup 6 0x25720bac29302ea05fc0e0855512dd0a4e0ba817f038225bc01883c507960a4c39584d1022e227c27b898705d7182484741c182ea05fc0188529078a0f1c1e483cb23c2139443b813107be1d443ac81c5039a261c44f83450a4e11644bd895503820fec4c48563117e0c7c16286b5202e134449482ff05f2194c7a041c18e0605d40bf83c723c20f241e584e50ea207142938131113e21dc4c38529038215aa104c5b90b4e16d42d788971172154c4ba4175841205d213dc5a70b6a404c149420984121364220420989b2375c1e383cb04f608244ae427b84f625d41cf88a484f716e42d385b50b5e0f1c1e584fd112e08268f084e50e9208220bac96302ea25bc43b8131130e13f444f417592c613bc4c386030c12260c46a82c3059100c61e283cb0062143c14982eb068611144b184ef130e0cfc395873110e609ec0ba810f117d0d0e17580310a1e0f141e583ab09a20d0c4c384f7022e227a1a1c2eb00620a4c28783d10e62158c2ab897b117e0eb41a1895487a300c4149833f8c060cfa1d5c03105261cac2aa42eb806213cc27682930a1e14a42d385b507960eac31c82eb0a42158c1e842eb80620a4c2d385b5075618e4398827b0e5613d4279850f09aa14a41e283cb02ea155c26883ad08a60bac08b889a87a33fa41e84555901e0a4a1d5c03109ea13cc3018a99114900661d583b100322412064c6470c92255406489048a1f00c422090bd0c9a0cfc149c3c5078e0f2c2878555052610843108dec8a1f0f1c1e5850f0906106c70184d71be91936018844103de4462310c4d71bcd0a4e1e283c707920f2c1494555886610642aa450f878a0f1c1e58faf09ae3e72220c4411bae143a2aac3c707920f2c6f984d71bf111061e283c909de13dc44a855d0881143e45284f112ce05fe2ae817e89bb117c3238a7a8893049c4b141b3878e47843ac83c9079613940e68459038a1d44293895f129e25940d98968806300c41e383cb10de1392148c4f9114907062dc85a70b6a16bc08e9079118e0b243468631089104be1e383cb0f6e1392092d0af12ee16e42d385b5078a16bc1e58971067e18ac0e0810f0c42225a018c12512de00c44ae85b90b4e16d42d784d9112e13f4097412580622574037c5b90b4e16d42d784fb09b900c62dc85a70b6a16bc018806f024a25d4287817f878a0f242204125824a375c4b7412580620e1c29485b90b4e16d41e285af07960b24357862d09a222e407b811702fe225c37987e720de1824468406f870e14a41e283c907961cbc39885630aba155c26888b912de25ac07b81df02ba2eac5518779059100c6164806f117204944ba829112ee154c1cc81dd091a00c429483c9079615544b58fd90aa2248c4b786ed075a254422d90c311d115561cc81dd0ee60b142aa822706721b6c84080f7060d15560ae839903ba0f141e487eb0fce1ebc42f817f0302455406e8ca91b01154e1cc81dd0ee614a427f834b12de089c2a887eb0fce25ac3d787e310be05740c089db08424552148c12512ea16e42d385b50b5e1574287412580de22e40188529078e0f2436b82c9024a25dc2ae855712de25ac1758951017e179422c4125858a0e641e283cb0d5e134418480f7067205fc888822680df157c316896f0b72169c2da85af0c9900c62dc85a70b6a16bc0928291006201bc45c85530abe25bc2aa864d92ea13fc44b81e70222067c044905a8aab18b42a9c55312ee1554164839711d119164b8833f0c562b622aac95d0aa625dc2dc85a7078a0f2c2aa89750d721a3c7c984911ef115564ae85b90b4e16d42d786210aaa225a310c4fb0e1e25ba2aacdd703ce154c65985548aa7158c4ae85b50b5e169c2dc90af12de13ec44b810f215e25bc27c8975078a0f2c35588728a4713bc4c34445888a258c27a8894888b13b4278889e848f2624276896880df0494018806f07920f2c13d8247088a1234276856513123f642914445848e049413d84450aa625a2222c125006201bc13d8521048e188432284f50c9a22944c8811103ce067c0b2844512591936092803100de18b42904645930e258c316c11d0d5e41e2310c4f709e6227c4b189890222079c0cf81650a4724a4222c38d0591091e092803100de14842b1824709de13cc4b1424787920494018806f0a421c5c2b1852907a213b44bd8467048e0fec2224247878a0f241e58f311f4637e425584a91cc20bc412343d192ce258c4af860302170b240f289650216118441f88131062148c1d6894f21760f42291c3fb075a253a290c8bf09da13cc27a88b71182112c442406f8a42148c037877f215e426c442406f8a42148c0378969114e13bc42c899080df14841e283c90c4213bc45b81eb0b2601ba310c5210a4616e42d383c50796188446089670d72229408788728c4309ec29083c907961c3c2b68fd905920e34458455385920e5c4734483878e0f241e584828a4713c427b88b70e1e259a290c55f0aba148c44284f71bae2302241cfc109ae3ee2225c3c507961abc41b40318906049413d85210062120c27b84ef0896157429180b1114d148e1e283c9217a01ba225c3c5078e112c44a45218062120c27984f709b2227a241c031052216e42d385b50b5e120c287c96f0a1713fc26ec89709b302245b344838b72169c2da85af090625dc3bf855d12ba13f484d88968907))) (q (q (ReplayFast.packedGroup 6 0x16a42db815f0c7904c646c88fb07120e5c47c81311219057e47d81ff003a16dc0bf88ab08022dbc2b08e2511f2240c47f84090ef2079422d87171202057c377844c82ff05cc4a24175810e0d7412e413183fe07f41d08e0e825f04bc24884951c6904be71e84ab1e99049e3678a80824b004c06880ad02c504862e68bbc822f17ac129906c822b0e041be862323bd044625484931f59042e25284a3091e3ec2064c5cf0c7102d6355856481633f6c6ea407f8ea21cda037d2091f0e3ddc20b8f948063116c2234023903e216c34b401f817a045200cc7850cd9004e1e283c707920f2c00f8013194a4784272887702621d243a881bd0b22147c00c8023024e132c26680310d6a0c0c18282fd0a8e01bc4268f451e9e3aac2e682c9072e02d2037c019002604c443b88a709fe2642018c3cb003e0f1400c80130262008c487812680470064009813110ee0a4200cc3c70796004c27281bd003e47843a48591026221dc1e2889f130e13f422484cb00321ad44c44019803e0f2c1e2801302620f1c27281bd23c21d242c8889f10ee261c27e84490996133417880f70d1a0f243a8851f038a1c0c3b389130a8e22fc18181db07021cf2009c01300fe112c00f801300fe2e0c037802312c600c44c4853f0216260c06480b10ed206ec00c914b12f5042e301807e806301bc00f801300fe2e0c4b18023117e00c41e283cb108a25ec23385351f5a12a43558fcc8163007c009807f170601bc0648963004622fc01883c9079614fc058876906c200644bd914b0a3e071429680e307b212447c7401980de007c009807f1706006401188bf00620f1c1e584670e8a136c7dd407f8026007c76b801300fe01bc018852312c501fe00f873a80df00c4009801f078a0f2c27684f300de197c4b3406f806213b4011801300de112c45b406f806213b42c1801f00de0e1c05882c90716042c3bd807f12421aac37b8736821700c4009844b048d01be037801f07960f1408884cb0d1a133407b81170a6205748fd86f31082042c0ef81210c06263a090c77508be0eb44ad41178a62077c3b59080822301bc298810b03be00c42768583048e180c23b8964821700c42768013003e0f1c1e5807f0c12233c1b085090d920b24488833b1eca135c7ab407f803e1942037c06f006213b4009801f078a0f241e584cb12be147c1b0852c80df00c427685830026007c1e383c90796112c4af86bd2296147c30481bb038a071c3a980e30c0611644ab8f888063004c00f83c5079600c432f895c8063008c45c8013003e16e42d383c907961234037896f03de164416489330eca1d1c3bf81dd12ea147c4bb86b912d60e642a6868f15f24202011c013003e0f141e5886b0062008c03f810b12d625744b7852b02223f4c72c84951f59044608780128217043c00f807f10d60f141e5810b09da3f4c4bd84671cae129c7d6410b803e00c40b98537074a180c018801f10d6257c03f8963048e14bc0854023802600c400f80230526043c0888ed712c50446149801f0b72169c1e283cb09de21cc4c390750d7100c600f83c50796044426640238026007c2dc85a7078a0f2c13d895d12de41d485e89770d721912009c01f0b72169c2da85af0062045c44b896f002601fc489897509fa2572009c01f0062045c16485b50b5e169c2dc8897078a0f241e588b90026132c26688ef12ea1ad417e8303069625dc1cc8f3d1e82105c7a240138062045c45c85b50b5e169c2dc8897003e008c1e280130796257409080f91fa639642478e56822f007c08b88ef1c0e111208bc1c1224204ba018c01f039200c447781b28063007c0e485b90b4e16d42d7889709fe23bc4ba401f89b208240ba8117024a00c427a88a1075a05fc00f8888806305d410489830b72169c2da85af075a05fc463801f82ea045c09284450062169c00f85b5002618bc057863d090615641fd81e0841305d408b812509b2180c0d981c1913e13dc4c341b389e613d4452417f92aa254c4494175a242375c097c3c5078e0fe4045836e822f00c42dc85a7078a0f2c43b817f0332045c2af90af025e1ae443981b2822f0f141e383f9079604c465291e10e9221dc0bf884d0eb2169c2da808b02ea190439583650ac6045c224889482eb022c336836e824b0b2426c817502fe18b44ae81c912de4484092417fa4d600c20bac5b50b5e169c2dc84d9112e25d427e84ff12ba25bc2ae855f041225da08bc6b3095212447b340318b72169c2da85af02ea05fc01884f30a1500c60ba82c502fe25d427a88a50382045c018907905f602240a942c585d600c20bfd1e10ea20f241e583c709ca0714293887702ea0b1427f897d0eb2073422c8953026205fc65281bd109a07042c18031078a45d446083fb0ad61ad426882f905da3d041c09076858b0f1c8f0875907920f2c27281cd08b221dc098817f037a1d440e28527038205d42c188a51136224c3b89175110a077c2ad815d08b60b1422683810dde223a0e0c17503820a4c13d8131024e0a4627d8290824f049c44a429389da13cc4b3427b92ba13e44ba41c182ea21dc0e081c98b0616e42d385b50b5e11144ae84fb112d07060bf82c902ea160c0e0810f0c12180c0e484ed063622da0e4c87711a20b0c4b841c186c200c40e4908e82ff05d401883c507960c0417f907910e6049c44a813104f6) (ReplayFast.packedGroup 6 0x338a2adc02b047646722acc40f18e51556201829a8aa741f419b4547997a328c29fc25123550ef612a83bd02dd143666281d10eb60ccc65e81170a1a038229bc7030d2514d62bf85810a6317a41f7452fa4320092295c4d72041148e66c91d1197114862bf857d19824114680451f83a2070c37281508a1f16cc2d2863c8a1707540e180d6883b173c82b44058bb218f212ac2550b0215f420e84050a15095620b841103aa070c12a441d83aa070c20e8411082e095612a8cdc883b107430c850b99fa108c0d78cd8885719c43398ce3239232f220ec42b0a1610a420e8cfc8a1734242088d18885715f42c0903d0a16318c2158d188a1710a421a8c5689e321844ca838d132d029617b80a489db2b7c7e2822e89b71ab434f829a89b313644e584ff16c1136627c84fb13a513363a1873f158e13ec4d7448f891e180c251c2c713f613cc4f942c789ea0b1a247cbe713ee180c6d9448384ae414223bc0df093e11b2233c4bf210d115623884e48343292c3b789c109e22c8a033c1a1142225ca031c06700c509b62fe85f70535028e051862504d9031e063802488a70e140eb82a12149079e0f381c5033e02ac056812a88971db431883971019059e0b3844a889b3e842d19093207a1bf4915903b0897156423f84bf2429112691585d90c32389431e429f8dea1cd204cc099053d111e7d08fd88437497c10d44458cfe12f48314073805201ca1f0c5e300ae0a641f088050549004e00987828883004c3ae443780261a6a0d4c013035110260098fce8803004c5ef43df80263dba1ecc0130d0d0f46009903882c7004c0b143cb80261b0a0b6c01302d90f260098a9a804f004c01343c7802628ca1e2c0130f510ec60099206875b004c87243ab802647f203cc01300f10e7e009907086fb004c8c74371802640aa1b7c0131bf50d0e0099166867f004c866431f8026425218dc01310ad0c66009904885d7004c37842c980263faa095c01302550b1600986428103004c04040258026009214dc0130b7d03067fa85891bfa0302149c0130106199c06a4111894a0442148c0371939073e64a8454826704cc0e7428f81360dda024c04918e90a360248cda8503012461f427b8092344a123c049195d08260248cc683cb012465d41e1809232320efc04918a907060248d16837b012467d41bb8092343a0dcc0491a3505d60248cf0801315d400441658d96491a0afc3cd187504c65e08fa682471dac14640fd8a962a1205bc33d1db900c625580fc803b02a40af80b702ea048c098801d0b6e0acc0b2893d1c4a10244978717006224e205bc1750246389409881230b6e00742048717016e02a40fd81fd11ca23ac1fd8f0705323bba0bac175037623c20bac0b703fa02a40af826103f23a142d485b70c7a0dc20afc1ff03fa04c47078280816f048c0ff81fd0262383c05b90af02be05d41c481b91c4a06f20bac123026202dc8578175127a389422d892e837b249c22d891c82bf048c09880b7215e23b4230845b11e2389447240b782be02dc0ddc0a90576237a0afc1df016f048c0ff81fd0262383c00e85b7215e06ec0af8e25016e102438b81bd12320794493415f815207e42d485b703fa24ac31e8261222902de0dd8123026242bc0af80a703fe07f470780a9003a16dc71284090e2e06f4493891d124a02dc36084370ac6247a0dec0a9071224f44978447127106ee09181ff03fa04c470780a9003a16dc46e88f10ac2389447688e508121c5c0e0415f83c2048c0f481ff03fa04c470790af037606f446286052462057c8ba8660837b07e40fe81bd223a36e20f0c0a9046a232a0e0c44711d506ee05481fd11e224ac13081bd1b7106e64958461124d05d64a084611279059609890af0245057e09181ff03f2043c10441238262446c091815f04ea09cc123415f815207e40fd88ed11be232c15d88f102ea16ec2d485b70b62221c27f860511e5048e091815b919602a2091c16511da05940dd857303fe07f40988e0f01520ec40fd88df1152057c0f2877902b63b9c77e829b024606e43f583bb06720c540e088da837705940ff81fd0262383c46e416583fe07f40988e0f04f607f40fc8165071e3a144a2817e82cb02a415988b2826302a40f0816504c204c40fe840103763c2a0b2c1650503078413dc0a9056624620ddc1fd03f2078409880a904c20a1c7424165837607fc0fe837d02ca25120ddc13103760782098c27b03c207fc0fe8397073604c440b88b284f7078405482b31291078646f81e10152181c15d88f0848f02a40fc81fb03fa3a1414c8e7a84130d7418341ef8092333a0f0c8df245a02a20efc2b50151072644384ff11d907060ff81fb0b1a16ec2d485b70b62275441c88a2824707fc0fd81230632236c1a9832e837b07e40fe8281051e3a32054d1b50151057e0af88a9071623720afc389072a22ba098c8df12920e4448c40a991f6236405482c1120d02a60af813111b207e40fe8adb08021cc48d48903037a22ac05485451b7a09cc6d641bd91b207e40fe815f15b604c41d2840082bf057c09888d903f207f44a283a508023c420afc13102be25140ce90f31206116c71288fe82bf236447d82bd21be2322098c13111b207f40dd815f037a09cc1b841bd83f207f45c28eba837707e40fe817f0367368413b8e8482ff09cc1428db482bf)) (q (ReplayFast.packedGroup 6 0xf3e0df90e286a307b405e804e869f05743b4839b0a76455485c902285df15448ac87490b2103860328061009d00a682882351fda095c6ba8f4700521f2c3cd83ce8053414411a8fed1aea0934779805104ae3d1c0a285df01c20c4c18a8f1f05de0bb47cb8e4f0db612b401480730f32400c3ec882f12960d442828f91056613543068219090e41144ee85e1096e42dc31290d881c3014410b82b300030004070834e879f051400040e18fb21e6206cc035079e1fc406c811706260c840708f1e8893177403b4443896a192a0dac45d036911062e490a0885710ac2208e6f095e395a220c49709323972215cb931ce50f1e2f581170cd60d0c14d86cd00bd0f0e38e8640877b0d4c1e343b3876605140a08e0a876735240a18d368013002422940638012018a1b8c0090f210c66004883c85e3002443342cb80121102163c0090a3903be00480ee830700240c1425580121a120f9c0091d49078e0048ea683af002440c41d58012387a0e8c009213d072e004921e838700241d941b780121a0a0d7c00922d905de004837081db0024076416f801243fa0a5c0090bd903fe004887481c7002437340df80120c6206ec009200102d6004900c80bf00243b1404f8012075a017c09d089232da004c009005e109c0274009801200bc02f80b518b6312205ac009009e00bc41a855904aa05bc2be857b091a478a02fc05f0a160fd412a816f106a02d406e8485005e00dc01c875f0c9646443f880d901be33dc11b8ca703f6017408b808f062603840718cbe81bf02d4017803723221fc406c878b04aa05bc41a80dd090a037c68080ff0a5632aa07fc25502de121441a8d010a1600e43af81fb00ba045c047831301c23304071c0e70a5d037e017840f009d037601780090ab2013a05ac50b1fda038a02fc04f005e15f42c0805f18c6412c2078c5280bf00bc212804e8013052c0178009009e017c2078d0c80bf02d406f802f093e00d4027850b04aa05bc2128427081e3424629805f0fbe038c0b9878f232102d6004804f005e09540b78425081e052c07f91d91a010026027802f016a103c0a58521005e172401a84b5079e1fd442887f101b21fe433986a101ba47dc56283af001102d601785c9006a12d41e787f1103e19c469f80b508ed052e017804f084e10948db883518c503fe2be85811a5e412c68640e3809e00bc20784250afa1604648904b1915017e12c906a809f017c02784d71a22013c017825502de476424291c91a3a330c63b86730d4202d627b8ac480bf142c1fa8cf2809f00bc027805f19fa46dc41a8d190866315a047c05d04a64302027c74d0af615fc3ad858117ce013c04789f309f62f7435786e90c060d7c5f48ab705862eba027c50b0112013a047c25502de07442bd81c30eb615f405a405f805e09540b781d10af615fc0e1875b0afa10641fd805f182a023c50280b5a36606dc2b2408f8afe15f42bd8c1104aa078c30184dd1825017e2bf857d0af6304428584ff01122812027c57b0afe16040278be6805f06bc2858089005e15ec2bf858100be2f9c4fb84f71575017e66e850b011e335402f8534811f10fc66c91b7106a33ac2168c4e805f023c3048cdd08b6142c3a6802f0eb60fd466a86e90dae1584677842b03aa070c1ab811719460b2c3ff88510d2a172c2e18c8919d641ac06a408f8a160fd466a808919ba1d7c3a6857b0afe013c22f843f090233648db866c809f15fc2c084a2805f09540b781d10af6070c2be83bd005e313c027808f02a2131c8f1408f877a142c027814b18de381417d8c89027a09540b791d919c6037c8f2879f103e0fd466a91c305ca32f2027c3bd005e313c41a8cd904aa05bc8ec8ce30a1615ec2bf8581009e0fd40478cd519ba135c21f82c717cd013e37283bd198a09540b7857b0afe013c03384c718de050c047c3bd005e313c41a8cd904aa05bc8ec8ce30a1615fc2c083f519aa45fc66e404f84aa05bc2bd857d0d5e02d2017c0e30d5e00bc071825502de131c8ec83bd19c6142c1fa8cd509ae013c17b8c6f014e15ec2bf81c30396067c66681771332299427f8a62809f038c12a816f23b20ef467185810a160fd466a84d70afe15ec0178cdd098e31bc6628143140e116c4f9402f84aa05bc8ec83bd19c6038c2638c6f01be00bc246808f078607440e1813d02a203fc17d879f1912207c0f98789009e123412a816f23b20ef4671850b07ea33548e180570a8d038e12a816f23b20ef4671850b03a215ec2bf875b01c631bc1fa8cd50886019c178814b0a1a0ccc3e88117100214ac6514443877a09540b791d919c6142c1fa8cd509ae110c66686e5198a147c12a816f0af615f435591d28a3f09540b784430dca1d542bf81cb0a3e148c4f382f10d560e04506838d13bd148e2bd857f09f62f1c1a386091595147e0e8857f0eb62eec4fe82f1067a0ccc5c640e3877a09540b791d919c6142c2bf80f71c0a0fd466a84d701c61b9428f8cc5028627f2071c3bd0afe09540b780f7014e07442bd81c3039615f4033852301c616146754523877a381412a816f23b2338c06f80f703a215ec2bf81c300ce1e940a88ca905f63222047c091011e148a2c2c72b23d9002600485848b4f0fe42f4860a8b1b1694305456184aa05bc702856119de320c24884851a491586702825502de12a42498c6f090a) (ReplayFast.packedGroup 6 0x74050861b00f6195409086130b9e19ac0a88ffd038e01920a8c66b0b9e184c32a861b076e00742f583c7053606140b741238bae1eca087cb6d021d0486000807b2116000403d86550142186c1428283076e00742e7866b0bd60a6c0f982551bca37843208703063602d439b86cd022e34cc015824502d612742508dd90202365a087cf89082e3e02075c09b0c260a8c05e83b7003a00e4066829302d20dc416480eb24863b7c2d040e78796037a050c001209e01ee2e7800100e71d3c31e406582de0a6c2f381c30c81000603d800100ca039c30380d3030a043c09182750516353c7488edb0146026c1348ed90cae0454090843f1da2028473e823f00e5048e07386070c060584087866d0efa2a2403d86311d75043e03280e711ae034c2fd85f50c06181c03d8001003a45841ac812302a2195c09081b304ea3a2c21f8e8907e2103c08741b381ce181c00e80010c0617d42fd806501a6235c09181510cae04848b0835900f63ad42078eb107e206ba0a8c7bf0c32150414d82d106c9048e073806501a645841ac86072182374c03081b281cf019403d80010f4608d412886010246054411e827505163a44051809b04d23b64039cd4f1cfa014400e8edb11ae061408a840f1d9201141f88ed1154e46e4012880301ce1e740398e18847b01ec0a88ebb04f23a140518eb508263ada0a8c07b0f461804091916100ca054413a860902c206141ac823d1d0e0fc4894902f08a218fc2c78e8b1c4610443f78e8f0582158c520423da2c240bc2078e8a82a301ec300812322c218240b0800104a208d473d8e8505323adc0a88eb107e244a48178eb308a206bc31f858f14ee2d642798b5682a3103c8178eb48247048c0bf40658002096c03281508367458403d87a31f661efc09081af04ea3a2421f8e8a835f3ad421f8eb282ff06cc13a82891b35054604583f500f61e8c919812102a209d41448d9b1b523694051843f1b4d054603d8eb71b423acc13b843f1d0a028c75a4121856208f2087ceb104ea3a1a03dc2870506000403d810f024208d4128860702a2028c8b08f871aea3e2c779802b00a201c43ca878b23723dfc1f8840f1eed0546143827305063c2c1ac8d5b1dce00ac02880710f2a1e2c0a88f03205e0fc478391b91e090546207902f1e0d0486000807b021e0a1c14187a30c06058409080a322c2195c7c591930cda08f43c2845b152504862fa828704e60a0c78583591ab600ac12284ed1dce014403887950f16048478183f124663c143df91b91e0d043e12d806480f7034c141828502fe0a1c6f1807b1b6208dc16940a1864209c203dc5eb003a457430d85cf002a0284135829b05b61bec1c0400180f60004087860704c1048e82b92408003043c0d780a3000201ec75a850502a21e8c32b8eb701a6235c11e916124ee10fc3368eb30c061d246e98a97203e0cd44d1410f835e028c000807b1d6a141404587a307ea195c7598eb7087e08f203dc1af000214140a88287050a0b4c08786010c0e048c8b0828711ae01ec6ba4123a0ae378a087c0010a0a06bc16981510f46034c46b916124ee477c33685ab0c061d243be8785021e2a24549850b203e048a169c285050e028c04587a307ea195c11e82d322c23e1c7bf843f1f150b4e6ee8ddb087e377a11eca8d154906be0d7808b0c0e08f4130c8d70002352c03d8150847b000413981af02a2181c04588d7043701ec6ad41af8436000474287a304ee36842828151003a180c2fa8a9700ca235c0c281af1516098455083430705086e000815104e605fc03288d71ab6407c0a289a0835f0d2c4d090cb20fe0414020839e80cb1e8c3018a97019a02242c987cd134100060328275050600040a886070116235c6a3807ba03e05143ab40658f46180c13a82830002054454b8065050609d400081510772351c0c28249021e142c91e838f1c462a82032c7a30bea431c0448e77134208f41a283f5011e3a2473b84f70435000600e800121e2186c135806500f606bc37b8637079602d20d7c5cf0c8101ee03280010c3609ac8ae80a102c200742e786410efa070c0b785e7063d019620e8000804f2d3c15a8bd680030a2c0a882830b36143493b800109aa1e8c3c0866c8003166c04d826923be16ac93b815105060a2c28680a307721824013825d1a9e0194005804104663864189813f0001019614582831db2166c1dc807b0176088c034806508b23b4416981af015d0b4e0f68edb087e2edc5bc834513c501ee00e8025046605a416c8114804f026c134801d007201ec013811505a60092286c23d049239f40478d4e89ab05441dc810f0f463c3c91e415189aa0a0c13a828b05123a0c75691611b3d043e0878151003a0ed40f4850d015a02ac164832f0a3a035c03e82ca8a3b0b3c1cf450d83d2007443780d324620354197807d0106067c05c81e781ce00920a8c1e90bd62b7a087c1e9003a218c08781e702a1142e50c82b3142d048e54b89a110c60d2c94b8a8b059a048c550450589aa090c11e82491cf6023c6a544d59d4609cc14382851dfe3d1c8b08dca897b12f427244c78796179406f44a38e921d64336447986d2276423c44998e1a1c2c7e54497892e38f425b8e3e892f131425f8f64890f171c2e58e74890b0b1427242b1857a0ac45a1447785aa17941d3445f88121492229c1d122e1)))) (q (q (q (ReplayFast.packedGroup 6 0xd3c5a840a1856628da014c1b30ead000601480010baa0842014c0290002007410680a11fda07a40bf80ea81db04241cf40a1805207640e1801d075a181c0d7860902c2196c3ab81e9014200047f6820d041e061406b847f073e04cc076816f06d218bc09f416f80023fb40e181be81db06bc30481610cb6181c01481c322c240bc31f85631faa0a24142816f06d20b04076416f9e7a3d042078f42814300a40ec81c3003a0eb430381af0c12058432d875703d202ac13a80011fda08340c280d701760e7c099816f042e35448ef86230141085e8b08d5882df0ee40b7836883b300a40848001031e083400e8fed073e035a0e1c2570001043e0c2847e81d7034492640a187924634134402980023fb406980011fda08340d7860902c2196c3038257046a07640509189015e03ac46b802881d702740d7826b00023fb407581c30432043a075cd7504f2356a014cd5100023fb401482790435028600086070c1206bc0b0865b041a3fb413085f9231203ac1c186ff014107660008fed04c206bc8519161015e303c287863f012e262c075821707e244a455990cb0d6a1d5c13b828503b235946b78d6d1ae235dc21f86db16b1076602881d90f9620040a28f431e8246e479f42779aaa05147744217a2c218a40008fed035e0a2410c82171ad635bc2078d7084330a647818f07081e3c2210bc0011fda043a0ecc2a5042e3cfc189831505ba3c6a087c09702c23bd408790cb01ae14a43ab81d903e208640a28f3c8433014401680710f2a1f2410c82770b2a18cc5ba42899dda3bbc2078ef0850b00047f688d70532086c77f42839fea303213bc2c1056a2d2c26e8b4284d73b9c13c8ef2822b026c08a826884c3302c06840eb81d60b04520413f9c9e04fc6ba423d8be22582073c0e70c75070e13c8f0308323c1a0dfcafb1ac906de10980b3036e0cb418c829a835f06bc00041b388f20b040b740ed81da009a087cb6d021e3dc20d7c5d5049a08420bfc109073e033a075c0eb056a05fa075c0eb149905fe59d838f145d05be01382b501d905ae2ed807281db0d1459c40eb87360e3c5ec8e2317390366021918881430074107855480f708c40b182c9009d01960e381bf03450006000807b211601ec06c80a100020194022865524320542032c06500f6000432a80a124320364056815080cb01ec000865501da19b43c2877d157e181c2f580d900ca03ac050818522e20194000828b02d6353c76d82bd04923ab46568381228a28fc22d8a4681db0284000807b01b2173c2f5866b003a02f40098655209e06140b7861280f70364050800101da3b1c03d804502a3494c057407b80f60004076914901b2019405e82af02c2375c093815105163ac420c8eb482a3353c73e823f0c122b3476d40ed81b202840328001017a03b4022817f035e3aec13c81511d0906be0508045000202f406c806504ea0a2c7488151813605420bfc74f080903b6076806500f603aa076c0ed01420a2c03d806504ea3a4404d8ec901b2000405e81852196035c76d81e9015e45c4020840f08463b6477185bd0a2e0e0429f8ead07660ee44f640ed81b2000405e92510582019403d828b01b2028413a8e9101360004057804101da353c05e87cf21963b6c0a0817788c227aa0b4c74f17010486128907c81db019470c828b1c1903ae75b8ebb084a3ac206cc0a100ca00040b4828b01b2422c32a921900720f641db801d017a413c0668089117603b41fa916302fe03ac76d866d1da23b643a4843f1302123a075c655243200e41ec83b7003a0dc4164811681b3028401c8001003a0364763812081b305a414580a10072019400083b7003a017405e80cd01160fd48b180d9013603ac0128edb1da203b40bf8ed9087e05dc16082bf154905de55e82bd176903660b4828b04ea0194000904d1d2203641ac4169814200e40328001003a3adc0bb8ebb04f23a1404d81690caa19b41fa87490f0a458c4c0908b07ea026c01c865507b20edc00e82a1022e0b2406680892286123c7e881ae82d3028403281771d7609e4742809b0072000400e81b3024302f4066807d155e0abc01281690ea604820d9c0a100ca05dc75d82791d0a026c75b8665007200041db801d00ba0a8401283f5022e458c759914d059203348a180ed1fa23ae40d791f482ff026c31285bd088e10320bbc0651d6e028400083f707ea3ac48b187bf02db103c75a40d98b9e17ac129860b1bae3802050c0652482000405e80d503da034c8ff817f01160fdc1fa916301420a2406c8da28143458c2e780bd0c360edc00e8eb71d62028432a908b022e0f1c8a685bd035e123a050ceb30b9e186c00e863b0e0605b473d82af0f4e015c2f1865d06de1b5c21b80a10cde3af43ff85c90952472a0b6c3b7054617ac073907c82d748f41ca8397143903667fa8bc881433acc1ee8ff5035d0196000801d050609cc143828500ca378c78580bd01420abc00280d906dd04860b6838081b302f404d922501b23ddc1fb81850805036604d864f1f0e103c7c540a1800202f4143828304e6019478582851bc6026c0508f77008a0fdc0a840a181b2464c05e80d703d2026c05040d98b9a0a8c05e809b076e00e402e80cd07b205dc0768e4f1f22048424f824301b23d1a0a8cab101ad028605780410141048624f864a81431be472740658002) (ReplayFast.packedGroup 6 0xe9c16f85f504d6049a03cc00500b20d840b08f0f004e056c002800100f202ac0ce819703160cfa03cc02702b6016400083a705be01e42fa8343024f078c1c24079981e016400082f5004e056c00281ed013601e405ac8d7029d0016002823102d202d2002c001004e016405a8127000a08c409985e5027d07560ea82bd057e1ce20eac23d050904fe1db90b1051e038a099c16107ca42c490c9068824f46d405e83b7027d00168b88231016a46d405e8059004e410400082f705be0bd410c86e106ae21ec1578ec7024e1d4c002836f015e1a2c6eb8039008a07542698323050e396c1078133028236146c884171afd08f611e82c1135908f64d284f51551086605e83b702c21e9c1b290b1064e0a3c10c828b00bd08c60008027016a0edc05e91b52116413c04d85eb00b23fdc134828f0caa45c4118823d0efa017a134c1e9031602b40e8807a846302d41db80590caa0004827828f01c6422c2f5809b117646d40139171015e14fc11e8041008a0e9c17b82650bf60a6c34581d509a6144415e84cc83ab21b42b541d38dfe1bec136415180fa435a05ac0270f46180c00080b5033a43cc0138260816b054433591610b9e0164013800102b60d9416f83b503c645c486085f503a60ca405a41d3866e0b443a8831f04f1054655f81d300b2009c000860302c2054433682df0bd6431c56f877d030a07a413c415182c219b43a4815083a701640138001051e41548ef927701c616ac336874909da054601389a1152e00045ea84f70141016602c8151038702f4865415180b202f41db802702b600040a8813f83d202ac0c580ad05560abc5408005027d05460a885cf00b2070c858904f24e9070e02c81510e9e173c31e800102a20a3c02c874f0b9e02f401386550cd645c4144415180b2009c0ad8151007201f48c490b1150200140b0865d06de48dc11841518386016401390410f9e05448268e011e2105468b888d70386009c8208001051e026c057804102a217ac30f823104d207543b081d284d3000430583e50ba20d341374151804e016405e904100020abc55781510f4d070e02c80270002422c2fa8269001600e40e1823084d3000402c90190efa0e9c827828f0bea422c013904104d20334158906c84d317ec2fa802702b6413c00090190efa0e9c132829b06e61d2430188bb2116070c46b8df705660c343458269097e0fe2159c67f0d4a13ac03342ab8bd6038403d41c3a032235c3a4877d05a50166013815b00b200a60f68089219602ec05c8029079d028605082bd0f59028654882b31551016601387a300020284020819705d202bc8b8809b2182180c2fd81c302c2056c82080590592218a050c0270f460004050819d0c06009c3d191a904c31fb454940a18142070e01387a30cd6070a0f1ce930309070e01387a30c062a5c4d0907b0f99028601389a1014241040e1814300b1028601389a12082026c0578039014106fe03c817f873e42720bbc5c90b9a1714772411389b22d744e784fd16e1021e2f581e28053044c1e24027804e00a4000407383e60954268402983da021c46b8c9705ea407a013c0290b9e181c0398609004d02660208098804f181c00080290eae18fc393907b004d00a6045802901a5054632e81be8053022c014413394020b044f240298c1200a492e802902c2196c10e8251049a4864303823502a2010402280a102661b742318e6b09020b040bb413388f20b04317817f08c23eac73386f91db502861d9828704c2461a014c6090052181c0508756825b477c78840a185ba0ce401381f124b6029c000836b11ae2ae483d81830a5206743b28729014202bc0ed82f705ea011427e82ab09a21544232812d05820ad43178132825b00041c3812d05662dac2258b76825b2f3c5ec863102590b76000825d0bd6009c0f882130166061446b8ab920f6078c0ce87490e520b4e3b083328053181c126860900021754021834505fe0b9c179875705a6058401482c9865e0cc4164875103b20274313402785ba009c27f9258868b026c74091c4865b1d643a586e886431b4c1de43158c4e0f7a086c10d00490b663a882d8816b02d418c83c286270c6431d42d381520ad416942dd9d5e0b0415a8b4a85b702ac1e842d98c4e0762169c0a90566250202cc0591e0209cc7564059850e0162156c183015d09e61c283a6804f0b0415a8439004d00a60148d5904f2461a155c2ab177e0acc5af40a1855a028452642ad85820ad4517421b8e3e086a155c2c1056a2d1207fc77d05561c7407f42ab8caa0a5c05483b70c6a1df431b871d04ef076402f4061876e0aac156806104ed0ac6114829701520edc1b9826306ea0b240044031806a00c2125c36510c623dc125908a85470cd416f83368527453435b41d58ef60752145c357064a1e1c0f8804e85130a5c05483b700be0abc0ec85f104610a163888aac84ef052c11840a59bee02948464275896212d4789426b8c2e1bec14d4269860619da0bfcb7f02fe2f4a130c1450286350210dc72900bd08661ba818b074d085e10b8219096212cc7a942199e9e12d47b542179fe238d42578e3e841f12ac25684a71f69076636886cd0535070e4c68a6e837f0a5c054837304ca136c18641b38daa017a0d7c71d0e4e017a0bfc34513d505be1cd89f0827f19641b788f504dd04ce5a68a2f1692)) (q (ReplayFast.packedGroup 6 0xe4c5cc409f84620e641c58ba4811f03f452e407d8b9e17dc073407b9b2e1054723405d9486293a013c01304ea09940134039803a065c0104027847e033403e805d004e1b9411f80cb0bee004c26d803900ba03bc08b826c807300e401287330355009e03e823f208201ec1368039022e009c047407b80ba01f411f80cb0bee00e4055807b04d9017611f80cd047e004c0658355047201742e8907d04e5017602e80130f4d017611f801304ea0d54820803900ba045c04f808e84eb0edc0d54273845e06aa04fc0bd0596009e05e8027015e19e40e283250656026c3a985e5013e0c22132c00104c909b600981ab024e196a135c6af09a509a63ac82d884cb02a446282b911e100d601a905284c3116c58a4255802618fa120c5f1035e1682058cfdb0162090420b8dd08497489c2d985488487049c85881aa81bf037c0d7801c847f0fdc11f42419fb6373211fc01302d20fd409381ab2162458c1414169802605a40d5420f8bca0bc2099c133041e2bb41a089b6847b0c443b0830c8143188c1bb80a104dd08ee02d80590cc108e62d6858c846328f452f838d149108be1b782ae845307545c042198b66146a0b5c01302d508560099274827b1bec09e41d780020a4200dc513096e168c205801b0b4a1222095c2130255075630a81d6839f49f41be41c3a01e08a486c41bf83c62c3a0adc15b084a1c8a0adcf5f081e3d8a0a7c15b029d068e6b382451d51056e0ad842308523d420b2c527096e117a0adcf631e9610bc7b0414f9ed23d3c2128f60829b00741cf413f9baa10547ae413d85aa0dfa050c37b061d00a6050805e80330b1427340138c0e004c0008019118a00a430180130002181c3f04135842602cc02e818501c1006609a8019002600041ae8a8703da004c0008089217a235c54184f9075229f209ac36100330064303860306c900661a98018804f0ed406a82cb055900661ab801300021f82009c235002607b400c813f004e04d409e85eb029e05340ad809901a1056e30881ed01c20d44117413d803204fc11a8013004e180c000815924da04f20acc0471a9208fc73c414f83f6004c11a887b0016005400b81be827f004c0f68019046a04fc82082f91b1d04fe00c81cf11ae004c0f68a99030607b42ff814e804f41048218a31004d011e11b82450486354a013c0471c2d00660448013a242180c00980190efa0ed42f2866d027e17d42dd8026827f1df4000866d1fce17d431a88f314fe13fc46340198032049e000815880df02ac056802480330064009860307e24534093401982b600642fd8235027e034c820816524a619e4020806e814b104c6bc406fa4a6422c82791b50946000430188d7002608d4093866107f233b443283e91fea134c13280a5034601bc191884b048a070c6c4416582b62afc00c84a30bea17ec09f88d701a6004c1da818508a608d43018001045e0b4419a82a3066e215400e82e505c64714167829b0c4e027401280ad02c9068e0d1884b0a8a150c51541a3a32610a42178f7082cb198435884d282b7180c2fd8013076a19ac32083190da6049a09fc0130c06000489083f5027d01e60ad89b680274484301801300021b12009c0130c06000409391210cc208642fa877d236a02f480c8165063d004e89080790c06000411a805b0cc2004c15b821515d1004e8da80bd211637dc6f585fb0bea004c92184a309d101e630180790002068c0ea4079a242180c03c908b0002086615b91af15d1085627f89b080f3045c03c420f868e0cec4d941d5800227045978aef016e084c10a908b15c9070e0ea84ff0385078e5148399166d01561c5805483ab116c58b41c388b626e20d1cd571661062e08481190049056e4e383991325052e3a88314827f453402d4135816604d41208239187104f61a48b0f06762bca09ac0b3187a08ec643413394f2267c19e8a74825702cc0a541278002448402d412597320e3c52440ff803a04940d14059826a016204fc3a7059a0e12041c083013e28ec1c88a50819f0a7c2b740a18bce1b5204fc389072e2912042c4f11339020e1ca839b071e2e8203cc185042602cc0f49253010d009e31a863705d609da002c08704b900060138001000a05a43d140098b9e41f43d3400580020014013800900f20fd46eb808910de01d40ea40098002001401383e5010607b404480cf017a0022041c001004e0584002807907ea020c05e82af23fe17ac149906c8107000401387a280f300140694001800a009c0008079076e02f48da908b0caa020c2e7874f01a603541e380ff03d20e9a041c603000a2a6403c908b0bd6195445d904f236a02f40028027000217ec069886f157e19b406a824b07ea020c3a4877d03d245341d38067059a0994131833305360f6417b847b0d1501e630180051532009c890826080b311d4272400983da001400080cf013e2b6c17982ff079d001600281ed00b2009c00080790f460d841db816107ca1e9c85892030bd63fdc147837506e6002203cc0050c06070c013815b000a000454b80790156065c056812b011245942278a8f09de028203cc027152e01e48b086690cd6056c002813d00b2410400081270e5a1cc4607917121820bd42fa808921960c7c1b5839f04aa01140428a8f1c3a309424d842b0ab609cc13a86911e19049e03c91610b9e009c0ad80590002) (ReplayFast.packedGroup 6 0x29cc01a90071d85033e1a9814d019d05660be801308fe05dc2a2826509fe0f9a08bc8d7030a114c1f8801d0112004c00081270cb63e9c089817d036a068411d84ff00de06fa07fc4ff02a902b60098c9300e607c40a88601003a094412b8235022e02b407f806f0abe0f5409e830f01e6056208bc0730c0217e408b81f111ae094412b82ad008a057208bc01d0efe045a0aec01324ba05dc0be8001027a061413a823501120d4c18781590c1a436487e862502c2057413786d902d905860d08d8303c605ba0aec22f08ba099c1cc8b0282b3014426881588227000458583671659037646f82bb03f901ce069825100e617941d2835f06a6057488d83f90cb60224009811301ba0e8a0aec5e50cb60e841d28945181e0f342e983f1008a0f54915818511ae030c2fc911b02ca029c116862902b901ce03980d2829b0584014407386be0d4c1288073030a235c22983f906720224009814d0f0e07220a6c1270cb605f400088d70026029c1c381f104ea2ae483d85310a5206743b2817703b60534177815909fa090a0e4c001024e1984269819d005101ce009863f0c020fc402283d511ae01cc0aec08900260004093865b1f4e0d1402d845509d240f40a581c9121105360bb8001029a0eec3f587af0302057457182bb165501ce0f8916f055900a626984d100e615ac28a8471005109d60f890ce84e718f430c819684df09bc758426b89fe2892028ce1d184a0144135426f9dda2ef46b5426b9aba2e6c61241e384d603c427e81e317b60e6c527426b837e13f403c426788ba2c62132cd911dc62ef477d4261896e0f52120c7ab048208ca121cae9161e0aec599414d96222c345818a2121aa2c2206ec0dd09a20534269423195d62c4415d8b34845f48e4586414d829a086a10ac215147208c2116c013000206d4009800102ee070c21d880b102220c43d8822d21f62b7415d8afc838715140e14177800205dc5104159802605620f6c08900260e8a0cdc545045d05fe1ce8b1082fb000404480130f2d055e000815682b300040938b05163e196c15d8ae0829b137c2f786810da9033e0678566820b066c0a68158816b1d2c3a98734811302240be80b5003a034c1218041020a05fa05ac1ed05ea02d2121c1ed016908fe009824282ef287c5134157a4f22c7a09ec17702ad01a60fd806900490396072813c81df03bc76d40af808602ba0f1c1e3072e0e5453841c383862ca2115c63f0f82044209ec13d0535076611581d8836b06d41308b2c83b34a0c2d081d8846314e4610422f8a722f341608b28836711c420481b2845b2bdc58190e1161102960528d7e84571f0428792750daa06ba073c3e301cd080e02982028433064407a4215947229aa108d1b5045d079e0ff81e683fb004c478414b8eb2052a0b2c40902c903fe0f480fe836f07fc0db41a98bae06a20ecc219172e1e1c0d941cf89ce019a0e5c3891479058e0b181a4838714e451241a3800219820a1c143028a34f20d0ce491ae2050475b8d711f1a3bc42e5855a8187030c22b401988e6161c00c408b8116009a04fc4cb02b6122a02ec05d013d064625c91cc831339140a08d6a82df0504063416d8fba05b20adca2d09a504ce8598ff8811f14f4099808e8227144485682bb0225031e72a87dd1c25030e06180c680ff1d2403f415983220624027407583963ffa02ec07509fa0172088c2eb0e6d042e0858110829307642a9408f8a7a023a088c1111f6a12447e641338a66152c533400b80162072064c1d50191045e175873481fb097402340f181fa03c44cb40fd872a05ba078c397133903be3258faa81bb13442708230810b056c7a88b1b1e9501d6278808513e20e2c4f0405d94860172023c0471bae01d4009800880fb359c0a08e3a80eb011c03a80470f9e06aa03ac785024e19b2030c77f0c7d013629883f8808f05f402685cf042200040268013001217dc2e7821501a60dac03e90b100c213b40234061a3ae1b1c284863e809b018402685fd04210136030804d000206848eb804700ea1abc19685f707f20f4c06e86c901a613b40629219039d0376069905f10f6494c8b840758d5e17dc03483ef1ba637dc82691450d92098c1168868809b01842fe85f70c06000402680750456073402388c523f237ac139404d80c21b1c28485fd0bee180c1f883eb07c603c40fd827d01de045c07e900f038619640268689081203740699219039e0104060c0ad0479013607780fd0bfa17dc08b81c30cb20f8c1f583f10d8e1424357912f0a5a03043138267039e047c026826b047a067418840f18002011c541899f029213ec09981fc80c3000402d801300c241042ea860b14623be2030c01307ca00046cc866100b6011c11c85eb20fa03bc07e85d108e205648a6887b2486002c00a84e90e921d443ac806104de21a408e84bb0b1202bc0784159835a016c1f180c1036a360c12481a2808f05640238d4482670a9c099422d823e073a0fecea916023d2a03ec22d065a07f430d807c8473174c83e423189a2134c26f8864827f04fc7b0422d8ba21b7c37186ab062508ae8a68116840b1834267410d823e04320cbc3b105ad038607090c0822f37dc921807481fb40246fb84e309ca17c492140ef840a08ac6e9822d027239c2073c3b108a1017602e8b9f07262f6a066c6491685027e04f82311786))) (q (q (ReplayFast.packedGroup 6 0x1540bf412386de42c2036c1e300d9028e88f8ebb0fba3dda03dc2712012423201ac30f03860c2a017c08b03c600bc7278e4901a6235c0c28413084a391c722922b130a1132017c07b00020074724802f1c8e103c0518e44805f01ec30c802f1c8a00d42118e331c9a03ec0918e4b00ae12743318e0d20d6004c5b9407b9b2e392403d84271c8a03d600981dc806b078c009808b1c8a18fc0658e47082e04dc01a81688197004c817403385e6032c09e810903f2010c1cf81c7039a0b9c07a80330002177c04481ed07aa11d48b7805a83db010c3dd4033839a0b9c820824d065e07e4021839f0212071c07a8301070e000405d80cb017e02f4044801307f2182429883ed08ea055c10b819d01de00cc71a410983f2010c1cf81090f7501a634e806883b3171c2ad41d78116035a0e1cfed238e034a0dbc275207903be00980ee8367004c08241a5802618f203dc07b1c91066e12b85d50026065e3e0860a806712a402b401b8b8600cc1fe400d803612dc1ea800d001e092a0b1c5c71052207c3e3885b02c6082a0bbc013036905ae04d901482c718c434b40338f8621443e280330ce2167c0d240518e560142010c01308390066010801882b707a416d40f1803a058a03cc0f100f10566044899e826f1cb43958e4c8147004c287863f2252028c2c781b4825702f4108411f8bee131a075c6b50029038e287902f07560b5a051c5d903ba065a038c5d903e9015e02b8e7500e2028c72e405781c6022c02b804681c7004c0718c7f0451038e63f808b006901c608f80eb01c6022c6a183f11cbe014c73480130906386c0158b9b00e216543ca878b07ba10fc8178e64823f03ac07183f11cbe022c6a185d3023e386c12b8824823f014c2438b9a81d7022c6a18e43028a054c73480130002034c0828e750cca270a071c08b1a86038c1228e1a81c708d482840a3884a39a2036c0e3008d015e73480571c42094c1288d4300da390a02bc607046a028c1f8811f07ee397c4018d4300da015c3ce8e4304ae386c0158070814739740758e5f00ae028c3ca87bd0256350c12c81d71c3504ae11a802d00e1028e2f18057046a1e2c3e491b9054a399414b80a3237638a2075cc7f07ea350c03680351c8501b619c806d028a054c00080ea823f07741f88e652372397a075c0eb1c36004c11a806d052a034c2e68e5d020b44a400a863e81d701b41268e210002049c069865b22c226c414c8e28819b403c0db82a6816304dc197409f81120e8a04cc25b004d01ce07580d1146201ca012c0bd0209005600a8727003a1dfc3bd87470b9e014431480130a1e2e04817816b023203341f8815b09a602640208525013e0fac03780250e66004c05840cd802a1d243bd877f0116235c274801317021d3c0f640b1800205dc0e18158802b078c0588609023e022400a80b380020fb200ac01320f6143c2e78b810b6e05ac028822b070e005481780b10c1202cc3e09275023e04ac0d9819b0112233432d862903b2044c23084dd10a6033453d41d98112004c00081ac8337066c10a41b38b9e00540098b810b6e02cc93a865b02ed04ae0d990e6823f004c5c083190162182483d86d3016b000405a40b3802601441d2822a8163022c0098229008d0056009850f0b9e07ec18d821301660eac02f80510e6e41ec00983a5074204ac00a86c90da641f410e81ec802b173c2f581fb0536022c00a86090dc2011a00ad0850c32084c05981fb0b9e004c83e81d904a20c343a7811f048209c400a9171090a119c044800107da02c2095c5eb0b9e0ba40db820480a30144095821301661c6c392801304a201d4370820e82571c6c392805102561cc42b1808b008e004c5c085cf24ea022c12680d30e9e45c411981b7061105ae009827280a3004c02885630aba14a4314808b02d208ec304921b04ba49d4817816b08a2056604488cd00260004089817d036a022400981ad09fe056453d4051848615742b1816d049e004c28785e50cb61824398801d0116004c2e7902f032e415c5a082ed11ae383c19780510112004c000811302fa0fb427f8aff1e85093e398816d0aae0fc426885cf002649d418590450c1e137c1784243825a05b611d81e302d908ee045822d86d600d20f1c08b06d5077630c840483b7076c0ee89b68393139c1f741bf88e215448cd41a58ce247a20d0c4b5088105be0008245143505b6009822882c3144c65a4031828200c20acc6470c922d62099c13302b105360a68089132505360a68a290c1205845138a15058628820b0c14d0c0628a20a6c14d04d50576304812c82b30f8c1b6910f08ad05360098a27144205dc161925d142904ce1f1874b026504f63048046825b009c0234119a1be045e01380d2820b009c06b40ff811241ec02d40ef82ae05f407c817681db04b41bc40cf8116433a063c24f004d02d6044805a815b011433c403586be00d4069407383d2069408481190209014600081b4806b094401a8073003a02b40f88050815b010446b80d701da0ab2039c2f5006b0d7c01a80d280a3049c028403584a218040568035002649d40284035815a01cc1288035016a014632d80130002044c0be80ff14e500d612b825100e602b411a8117027a235c0c2845300261e1c187801d0002049c32d811302fa0564067817303d201bc8af80db01e606d402880ef018e) (ReplayFast.packedGroup 6 0x105471c40078002001c70584271b2a0f342128e41011634e404a87dd081e108c71c8e3f0c3203ec0974007884a103c7208e390bb6001a018c72100bd009e013823f0062049c050806d0c4604640e992028143004c0448027008e09b42f59037038606ac11f82a1024e0d943e7832701521e1c02f80ab014234ec90c826324760e9a055c12704da0224013804706ca0c9c00981ab0bd640dc3e780a90f0e017c06283e5047208fc018811724a648649018041021a1c042c381dd0ad2042a054c0130112009c023836507ca08fc0138117030a22049014095848a09247054093854e089406640919f8e1c247e4408d844602c203bc1e9220a007403781a7023603c2039c363011a04f2038c0212161013e116825c8093086401a403f8082088c09d900f02fe079a01cc4f9147d000e00187b8806f022c03940318152000406e402d823200e405d8013005a00c401b80ab03160e9401c80bd215e004c089817d038e11fc2b184fb02ad00e60f481d6806f42bc2db85a903f200748da8fa10c7a067438b80ed11d623b436088e4806307a4067402d83d2033c857801b800205da008c001003600440168001002602248b489c2805b000400d801109f6004c59682c31615008e04489c080370d74246800106be1982008c15909f62a0a006c5d102d20a6a003c6190349000e003801b05f6000c0f040078006078401b80070282006c18080f70046054c000820903de0ee44db400380460a040038003095605040164003800605d41468007001a006c2ee804507e60a0477080770375001e0248031000e0124006801b098219fc83280e9008202242c38039030e063c037839f0272013a003c049006e006c0088145000d00de140802380060fd40ba4011802200dc01181ba805b15dc2b987f31931008e2bb85730922140c2ba8577105620bc40f87f5012611a2008c02d03c1001e17e82088007000c1eb808b07f1000e00680450036000c22481ba8007000c011848d092a0044003402380060a34008804900460fdc1404011800600c2003c00d003647ac63640038af215d42bb8491002211ac2348003000d00462bc857710421ff43c687f5077e0f6c2ca91f0800f001c2cc854f07b500360ef800d003610cc0e085d700221cac20d81f50379004600683cd03ed003601881df051a0124008800d03be09ec0bc801b0af215d401f8071020e2952038c1df04f605e400d85750aee04cc0838a60807f05e400d85dd0af215d42bb857314ae22f45338a63083e10d41f181bd038218641ef9135133601c401f8141050101c620083d4801b006c26185dd00921464007803f05023b840dd800d0d4e06f403881711bae4732038c01b0ade1cac21081c08023006c2ee80490af215cc03884c30a32003c008803f0502050477081bb0cfe003435384450b82039c22789f680e3077c13d81a7074a107c21a81bd00e20702018c01b09920a32016c3050035008e2bb8573028215c40f9401b8372008c00d84a90519006e00d81df0046123418b40238046006c0ef8091038206e4016828d008a00c40dd8c811046207c403885b062e13140248c8503de05ac0ce81e5012a48ac0de4031805a0a34011801b03be01142e98260805b008c0dc80910382006c0ef802d03c200c40dd8419037a144c0b080fb03ca16cc13f8c8f1bde0122018c03702c63202016c0230036077c04881c10372022c140802d006231940dd4031850200c42ba8573083203640de851301f606dc30e801321622da461082bb179900c62e18173033200c402440238122070413d8023085e0a32011c27b0196008c02485790aee15cc1fb83f1050205d40a08f748047006c0ef827b019602440e081b90e0e170c18b84bf0376008c640401b8122070400d843504f5006e0dc80910382006c219828c8037006c0dd800d084206f200dc5770ae610cc146843504f6124c6408821105a068426280490036078428086db038608220d0c433051a124c64088290f8e012c3d081e0819712940dc40918342024414681df0836032c0de419b80262e02048c1a103be17640dc80f5037a024410182050dae1b6c104801307e200240cd905702ea09440f081e503da091a102c5790aea15dc2b98501105620b43fd885d012a0f040f285970b3a14dc84c4203891a12b4843804883ef077c13d843105190686009863f002a0684009817b037218fc0fb857300020a340b884a916390686009863f03ee06f40d0828c83ef005489441a1811206e40d084af093a12d413d81bb184601220d0c02103ca02543fd87f110121ff40dc8089190206ec20b827b1846068402441f38af215dc0fb41ed8af215dc11b83e082df23dc5a383f103da05bc6b48d67085a34c20f6cea91b3e10b4756416f82de080c7ac416f8b8e05bc0298f55085a373a0f1c60900d9006600c804c83bb07740f1801300022c7c1618a7c83c7078c044925d000226ec58e84ff0c122c820e5ca23072a072a0f1c01302ad07760008b0483ab022c3e7411f83c6047a039c1e300e500a60f18028800b078c002407583c601d2064c1e3019103860f180e082b7078c0ad40df83c6037a0d7c1e3035d07460f1821a839b078c156408783c6021a031c1e300c5060e0f182c682ff078c0c1416983c607ca09bc1e303a9020e0f181d080bf078c02f404f83c6013a02ac083029a)) (q (ReplayFast.packedGroup 6 0x741b2801991ae02c200bc2f7006e005c016825b05ee007417e82e50dca174400c83f9021e06340ca806311ae0124037401984a2096c17b82fd07e20c5c237887900ca01ac03b401785fa0b9417b86e50ba2004c04585a708de007443c80b106c9005624f8d86801f3f7c6c5400b9b06057c05240098c5600a2003c00100050016002800705ee05b40024007800a173c0458013003a001c1168137001201ec0cb4009800a004c0458007045a0322003c255000a0bf417286e500421794016872b0d6a383c0388c45000e03bc017400795fe00e4041400584aa17942e7808b000a17dc0f1875101bd001612a8051188a17940458009001e179c03880050d6a1cb401686a3003a018400580b301de001a005c47d01a204fc0d4808e800b0954007805100fe01e40048c450116004c03f83a1074a17943a4875100ea01c42f3808900160bfc002400b84ba08cc00b800b003d003e00482550bca022401881af025a17e4038800f049a08cc016801500160c42007c119025a09542f2803100120144622808b0112004c8178015006a0b5c016804f000a002c01e80188013004c004800f04aa022c00980230e921c9c905927d01c600ec09d8a310a6202b201dc2550116022419a8333049a0054167802d01a63a8418840238bf2003c12a85e500a2173c049802300f209540288c450112019a011c01d0221003e12a8051188a17942e7808900261c8435a871900ea024c033400580b60004054400380e62cb4001808900da2ccc4e180051d8204ec0f880b902fe0352002c06d166601cc5968003004e0d4c586808913860d2c00280a103fa00ec0078023041a020413a8b1500962c948978b2b080e0ecc1fd83d300823d22025c06d1666022427b89c2807701b45998003004e02244e181fd06423b02002cb1f00da026a001c003000a01cc596802706be0d7459989c309fa163c58f4003800601cc55c8b2c8007001405589c300e62cb4001855f163e009c1af926e8007001405589c3166a0ce457883af00e62cb4013814d161a08bc3b682270fca0034573835f16661afc27e80b7163e0a742a880030dd62caa002c073165a00ec013800d03e2022c06980d7030a025c0578004807701cc5968b0d15e2009c04481eb13860cf4006808b22be034c06b818522de00ec00280330096042404a808480e701cc59984f9163e160c41d81ac80e7009c039858300da06b2059c08901d619d2058c3e5029102b601a83f881570d7401340a982a6198201ec1c30079029e006817c814308d4013407b8bfa047a03cc72d002901a600e80e480b70224116836480831f742558006807b083401e80468077004c03d4029800208c2011c03b0082034a00fc1830619004615380691301003609380270cb6075400f80c7045a0044006401f804e4974036800d0112000464f8127004e007c32d806d01160224000800d07da00b40388235210a05bc90c924500da02240938027003e000400683ed0cb64214038808b046a05bc01690b10cf2010404288690b79004635a801103b9003601381270cb6094404580d324a6049c013801f0cb601b40ea80130f0e000401182e1044242c403891b50cf202b40208085029e18942b7800d0051008e045806d0002022406980a70142271435f81272162097c013865b043e084c05e801f236a0fb4011815b24ba016a011c9b7138e053403c81db044e1fa43f587e50faa1ebc3ed8129063a43d44de81b1136a06048ca854d0a76008c4dd81bf137d02860008127004e007c050860915e502860008127004e007c04489b309fe4974577409ba4de270a041c083144501f60a1807c80631c640184061811202ca028c06100da022402881a2812b40ec0f58103207a067a043c2a915d1020e0e5812480f700b431f406180c241ea036c609004d0186009806080bf423426f807a80b3046401ac5d31faa00d41fb88d707e2174c922922b128a026c0d98059029613a202cc03507ee016482880450c12235c0e681f1016901660d98045006a0fdc46b81cd03e2491404d805f07e2016425f802709ca1824044801b1e22016a02cc027006a0fdc922809b22e22514915818500260fc42e985f9045a013c0b28311061a041402c8233216211dc0914059861a0c448a6823d04d241142f281d1099d00d61fb88d7030a07a408e92530106035c01a803300da07ec04390c100de0d4c167830c806b45bc009802d07ee07a400088d7030a020c929811d07e2007401a806f00b20b3c043806d20a218243c380fe80db013c013405f87e2174c5598fa721261d4c098805f02ce48aa02fc3f107ee2acc05f80d7032648aa02bc7071f11001e71d806d1c72001c02b809507fe38fc214819b1c81015e0038e3f00be36540368e3902f610a47204007812a10f402f8d95000e38d40368e3907e238dc1fb8d3900a6174c849848d008a14a4237849700ae135c33883db0ffe1ff48e1846908da38ac28380db03fe40cc30e80c2812b017c6ca80071c6a01b471c83f11c6e0fdc69c805302a6174c849848d013a01143df8fa1080e39042db850708020254294846f0aa2125c02b84d70ce2170c00984691042207c3c6885b07b6312c22e8480812b017c6ca806d1c721efc72084291c7d01b60038e3500be365420984111c8238fc009846f0209017e0038e3500be03d42168e4080bf) (ReplayFast.packedGroup 5 0x9c0458019011604640018001000a2acc91583f8800700141f1815d000602d2002c00300360012000c1e9025a000c00280130002457c0da40038116034c00380090086375c00181f903e2022c55c911b20f61d242ea88d7030a035c13a8151073e042402684e701e60122004c11907e2022c55c846f0159001e003800b0be6022c0f880091fca09c408c81fb11ae09d41f8860902fe423402f86012236004401f80170181002e83d874b1f4e1d240f88119000e022c46b813509d2002c18b804c801707c408c808b22de0734022804c8013001c0f8808b030a00940704007811603f2001c08b023200cc06b81f1001a001400980010006118408940058012009c11a80a7000a051400540058116034c002808b000e042403e80a6800f009c04580070026035c00681f10c12029c0078112800b3aa400a85c7000a3d8a00ac08b1ace3aa40158027046a000414a8a1b040e014c3e28f550fee009c003800d0c120fc40148031003d003e27f80288017022c01380190016359c1e680070112004c000800d014e180430483f100fa0fb40438021212e453415d8b11188a027a005c0270016022c04480010012008c6b3400b8116001400f8001006a005402380070112362c005800f1a6a18ac04e819d181e051c0a6802f1a7a353422187dd1b1a03e439789c6802b00546a68027041a007401680050016428c69a401d800e004c31f8d8b0c56007200ac01f000200d410087dd000a123400f80890016003c69a8a03091a0c1c69e858b002900d61a98026800f004c003403189fa3262017c3c905ce0232014c00102a9006600c822c804300bc00f8021006a00c4264802900ae3e3201ac70304a900c67c584c9005100be080801e805312640484021803e0c0c02c401f8042009c1298d7b04a2007a011c60907d9008601380210116013c00c825c8043096412b8d7b003f3d2c0a280a6803b004c00680288013009c1ae80090476009a00cc02706ba002200bd11b04ea41ec55c81f107f2235c3a4819102a20722004c6e50012005c88d81a2802f004c2e886e500121ae433d867d05fa473417281c301320bdc00b80050242006402e835b070215b40e28ab9039d006601780010032007c18b80d2803312546b98141014d002600c80090ba20944352812b05ca02640c282f7022a034a00cc6e505ca0d9404c82f7003a174400980188013070c0098008803f028c00f842516023ada00fc1891ad63ac40ec8eec8013008400f85f905ee001400080030ba21b940908a8105ca123404c80170d6a01a402a800907e2130c25e8ab9013d002600480a28043026446b401f8ba21b94172809905ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28704 : (runProg 6 (evenMask 217) (s28704,get4 s28704 0) p28704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h72 h86 h88 h90 h96 h100 h102 h104 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28704 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,Z5039,Z864,Z864⟩,⟨Z1912,Z5839,Z1912,Z1912⟩,⟨(R u116 (R u100 Z2689 100) 116),(R Z7020 u104 104),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩⟩,⟨⟨(R u72 Z179 72),Z3883,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1084,(R Z5203 u86 86),Z1084,Z1084⟩,⟨Z2125,Z6167,Z2125,Z2125⟩,⟨(R u113 Z2952 113),Z7189,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4350,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1332 90),(R Z5362 u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6608,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3166 127),Z7432,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,Z4710,Z695,Z695⟩,⟨Z1496,(R Z5605 u96 96),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6847,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7705 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3699,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z950,(R (R Z5077 u86 86) u96 96),Z950,Z950⟩,⟨(R u38 Z1934 38),Z5863,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2743 113),Z7067,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4112,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,(R Z5247 u96 96),Z1167,Z1167⟩,⟨Z2146,Z6255,Z2146,Z2146⟩,⟨Z2997,Z7225,Z2997,Z2997⟩⟩,⟨⟨Z507,Z4488,Z507,Z507⟩,⟨Z1369,(R Z5401 u86 86),Z1369,Z1369⟩,⟨Z2343,Z6667,Z2343,Z2343⟩,⟨Z3214,Z7588,Z3214,Z3214⟩⟩,⟨⟨Z719,Z4922,Z719,Z719⟩,⟨(R u90 Z1533 90),(R Z5662 u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2525 113),Z6906,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R Z7741 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z978,Z5135,Z978,Z978⟩,⟨Z1989,Z6007,Z1989,Z1989⟩,⟨(R (R Z2804 u86 86) u102 102),Z7116,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z340 79),Z4184,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1197 24),Z5291,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2172,Z6420,Z2172,Z2172⟩,⟨(R u63 Z3037 63),Z7249,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4542 u96 96),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1402,Z5452,Z1402,Z1402⟩,⟨Z2361,Z6746,Z2361,Z2361⟩,⟨(R u63 Z3238 63),Z7635,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4948 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5736 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,Z6959,Z2541,Z2541⟩,⟨Z3491,Z7806,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,Z5178,Z1025,Z1025⟩,⟨(R u38 Z2044 38),Z6095,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2855,Z7146,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4271 u86 86) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1316 90),(R Z5320 u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2230,Z6547,Z2230,Z2230⟩,⟨(R u116 Z3106 116),Z7282,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 Z645 79),Z4658,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1436 90),Z5492,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2390,(R Z6811 u104 104),Z2390,Z2390⟩,⟨(R u127 Z3261 127),(R Z7669 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z764 15),Z5001,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1791,Z5819,Z1791,Z1791⟩,⟨Z2594,Z6986,Z2594,Z2594⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z888 u26 26),Z5044,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1920 u102 102),Z5843,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 (R u100 Z2693 100) 116),Z7040,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),(R Z4060 u86 86),(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨(R u24 Z1090 24),(R Z5207 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2134,Z6196,Z2134,Z2134⟩,⟨(R u113 Z2958 113),Z7193,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4362,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1336 90),(R (R Z5368 u86 86) u96 96),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2316,Z6624,Z2316,Z2316⟩,⟨Z3195,(R Z7437 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z704,Z4720,Z704,Z704⟩,⟨Z1502,Z5627,Z1502,Z1502⟩,⟨Z2496,(R Z6865 u104 104),Z2496,Z2496⟩,⟨Z3317,(R Z7714 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R Z5086 u86 86),Z961,Z961⟩,⟨(R u38 Z1938 38),Z5872,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2753,Z7081,Z2753,Z2753⟩⟩,⟨⟨(R u38 Z267 38),(R Z4126 u86 86),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1176 u88 88),(R Z5262 u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2150 44),Z6262,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3003,(R Z7231 u104 104),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z531 15),Z4500,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1377,(R Z5408 u86 86),Z1377,Z1377⟩,⟨Z2348,Z6696,Z2348,Z2348⟩,⟨Z3219,Z7597,Z3219,Z3219⟩⟩,⟨⟨Z723,Z4931,Z723,Z723⟩,⟨Z1553,Z5704,Z1553,Z1553⟩,⟨(R u113 Z2529 113),(R Z6910 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,(R Z7750 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z987 24),(R Z5141 u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2002,Z6032,Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R Z7121 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4194,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1259 u26 26),Z5298,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2182,Z6487,Z2182,Z2182⟩,⟨(R u127 Z3051 127),Z7255,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z599,(R Z4550 u96 96),Z599,Z599⟩,⟨Z1412,(R Z5459 u96 96),Z1412,Z1412⟩,⟨(R u38 Z2365 38),Z6752,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3249 127),Z7644,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4955 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5740 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),Z6970,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3498,(R Z7829 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),Z5184,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2104,Z6123,Z2104,Z2104⟩,⟨(R u116 Z2886 116),(R Z7157 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4292 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1320 90),(R Z5325 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2240 u108 108),Z6563,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3120 u108 108),Z7332,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4672,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1452,Z5499,Z1452,Z1452⟩,⟨Z2397,Z6827,Z2397,Z2397⟩,⟨(R u63 Z3266 63),Z7683,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R Z5007 u96 96),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u100 Z1799 100),Z5825,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6993,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3679,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z913 u86 86),Z5052,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u38 Z1926 38),Z5853,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2707 49),Z7044,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4080 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1094,Z5216,Z1094,Z1094⟩,⟨(R u44 Z2138 44),Z6228,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2979,Z7200,Z2979,Z2979⟩⟩,⟨⟨Z498,Z4444,Z498,Z498⟩,⟨(R u90 Z1340 90),(R (R Z5372 u86 86) u96 96),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2321,(R Z6632 u104 104),Z2321,Z2321⟩,⟨Z3199,(R Z7472 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z710,Z4732,Z710,Z710⟩,⟨Z1509,Z5643,Z1509,Z1509⟩,⟨(R Z2504 u104 104),Z6879,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3325,Z7721,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z967,Z5094,Z967,Z967⟩,⟨(R u38 Z1942 38),Z5915,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u38 Z2773 38),Z7101,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z300,Z4144,Z300,Z300⟩,⟨(R u24 Z1183 24),(R Z5266 u96 96),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2154,Z6270,Z2154,Z2154⟩,⟨Z3008,Z7238,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z545 79),(R Z4524 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1389,(R Z5414 u86 86),Z1389,Z1389⟩,⟨Z2352,Z6719,Z2352,Z2352⟩,⟨Z3223,Z7606,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z731 15),(R Z4937 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5727 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z6921,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,Z7758,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1005 116),(R Z5147 u96 96),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R Z2024 u104 104),Z6071,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2837 127),Z7127,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z4232,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R u90 Z1265 90),Z5303,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2186 u108 108),Z6519,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3062 127),Z7263,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4628,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1420 u26 26),(R Z5463 u96 96),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2375,Z6763,Z2375,Z2375⟩,⟨(R u127 Z3253 127),Z7650,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4963,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1752 100),(R Z5747 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6974,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3560⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3873,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1075,Z5192,Z1075,Z1075⟩,⟨Z2110,Z6139,Z2110,Z2110⟩,⟨(R u49 Z2920 49),Z7168,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4302 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1324 90),(R Z5349 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2246 44),(R Z6575 u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3151 127),(R Z7346 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4684,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1471,Z5504,Z1471,Z1471⟩,⟨Z2401,(R Z6832 u104 104),Z2401,Z2401⟩,⟨(R u63 Z3270 63),(R Z7690 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R Z5011 u96 96),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5829,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u113 Z2635 113),Z6999,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3686,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R Z5062 u96 96),Z940,Z940⟩,⟨(R u38 Z1930 38),Z5858,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2732 113),Z7051,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4100,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1130 24),Z5221,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2142,Z6246,Z2142,Z2142⟩,⟨(R Z2991 u26 26),Z7218,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4470 u96 96),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1355,(R Z5396 u86 86),Z1355,Z1355⟩,⟨Z2330,(R Z6648 u104 104),Z2330,Z2330⟩,⟨Z3208,Z7572,Z3208,Z3208⟩⟩,⟨⟨Z715,Z4915,Z715,Z715⟩,⟨Z1516,(R Z5656 u96 96),Z1516,Z1516⟩,⟨(R u49 Z2511 49),Z6901,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3355,Z7733,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z972,Z5100,Z972,Z972⟩,⟨(R u38 Z1948 38),Z5962,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2800 u102 102),Z7110,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4168,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u24 Z1189 24),Z5287,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2168,Z6312,Z2168,Z2168⟩,⟨Z3012,Z7242,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z556 79),(R Z4534 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1394,(R Z5432 u96 96),Z1394,Z1394⟩,⟨(R u38 Z2357 38),Z6736,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3227,(R Z7617 u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z741 15),(R Z4944 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u24 Z1617 24),(R Z5731 u96 96),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2537 113),(R Z6939 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,Z7774,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1012 116),Z5172,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2029,Z6079,Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z7133,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),(R Z4254 u86 86),(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨Z1273,Z5310,Z1273,Z1273⟩,⟨(R u44 Z2193 44),Z6540,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3084,Z7270,Z3084,Z3084⟩⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨Z1428,Z5486,Z1428,Z1428⟩,⟨Z2381,Z6781,Z2381,Z2381⟩,⟨(R u127 Z3257 127),Z7658,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z758,Z4988,Z758,Z758⟩,⟨(R Z1786 u36 36),(R Z5751 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2573 113),Z6982,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3879,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 Z1080 24),(R (R Z5197 u86 86) u96 96),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2116,Z6147,Z2116,Z2116⟩,⟨(R u49 Z2932 49),Z7176,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z472,Z4322,Z472,Z472⟩,⟨(R u90 Z1328 90),(R Z5356 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2254 44),Z6599,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3162 127),Z7387,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,Z4694,Z689,Z689⟩,⟨Z1490,(R Z5600 u96 96),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6840,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),Z7696,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5033,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5833,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z7010,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u26 26),Z5040,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1917,Z5840,Z1917,Z1917⟩,⟨(R u116 (R u100 Z2690 100) 116),Z7025,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3885,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨(R u24 Z1087 24),(R Z5204 u86 86),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2130,Z6168,Z2130,Z2130⟩,⟨(R u113 Z2953 113),Z7190,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z485 u26 26),Z4354,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1333 90),(R (R Z5365 u86 86) u96 96),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6615,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3177,Z7434,Z3177,Z3177⟩⟩,⟨⟨Z696,Z4712,Z696,Z696⟩,⟨Z1497,(R Z5606 u96 96),Z1497,Z1497⟩,⟨Z2454,(R Z6856 u104 104),Z2454,Z2454⟩,⟨(R u127 Z3296 127),Z7706,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3701,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,(R Z5081 u86 86),Z951,Z951⟩,⟨(R u38 Z1935 38),Z5866,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2744 113),Z7070,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4114,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,Z5255,Z1168,Z1168⟩,⟨(R u44 Z2147 44),Z6256,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u90 Z2998 90),Z7227,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z512,Z4492,Z512,Z512⟩,⟨Z1370,(R Z5404 u86 86),Z1370,Z1370⟩,⟨Z2344,Z6671,Z2344,Z2344⟩,⟨Z3215,(R Z7590 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z720,Z4924,Z720,Z720⟩,⟨Z1536,Z5683,Z1536,Z1536⟩,⟨(R u113 Z2526 113),Z6907,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,Z7742,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z981 24),Z5136,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1990,Z6023,Z1990,Z1990⟩,⟨(R (R Z2805 u86 86) u102 102),Z7117,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z341 79),Z4188,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1200 24),Z5294,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2179,(R Z6424 u104 104),Z2179,Z2179⟩,⟨(R u127 Z3045 127),(R Z7250 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4544 u96 96),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1403,(R Z5456 u96 96),Z1403,Z1403⟩,⟨(R u38 Z2362 38),Z6747,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3239 63),(R Z7636 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4949 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5737 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),Z6961,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3493,Z7807,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,Z5179,Z1063,Z1063⟩,⟨(R (R Z2055 u8 8) u36 36),Z6096,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2859,Z7150,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4272 u86 86) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1317 90),(R Z5322 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2236 u108 108),Z6548,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u116 Z3108 116),Z7288,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z646 79),Z4660,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1440,Z5494,Z1440,Z1440⟩,⟨Z2393,Z6812,Z2393,Z2393⟩,⟨(R u127 Z3263 127),(R Z7671 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z5004 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1796 100),Z5820,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2610 49),Z6990,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z889 u26 26),Z5045,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1922 u102 102),Z5847,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 Z2695 116),Z7041,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z4064,(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨(R u24 Z1091 24),(R Z5211 u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2135,Z6204,Z2135,Z2135⟩,⟨Z2961,Z7194,Z2961,Z2961⟩⟩,⟨⟨Z492,Z4364,Z492,Z492⟩,⟨(R u90 Z1337 90),(R (R Z5369 u86 86) u96 96),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2317,Z6627,Z2317,Z2317⟩,⟨Z3196,Z7442,Z3196,Z3196⟩⟩,⟨⟨Z705,Z4722,Z705,Z705⟩,⟨Z1503,Z5628,Z1503,Z1503⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6867 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3318,(R Z7716 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,(R Z5087 u86 86),Z964,Z964⟩,⟨(R u38 Z1939 38),Z5891,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u38 Z2767 38),Z7095,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u72 Z275 72),Z4130,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1177 u88 88),(R Z5263 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2151 44),Z6264,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u90 Z3004 90),Z7234,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z539 79),Z4502,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1381,(R Z5409 u86 86),Z1381,Z1381⟩,⟨Z2349,Z6699,Z2349,Z2349⟩,⟨Z3220,(R Z7598 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z726 15),Z4933,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5707,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z6911,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R Z7752 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,(R Z5144 u96 96),Z999,Z999⟩,⟨Z2015,Z6038,Z2015,Z2015⟩,⟨(R u63 Z2824 63),Z7122,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4210 u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1260 u26 26),Z5299,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2183 u108 108),Z6495,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3056 127),Z7256,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z605,(R Z4551 u96 96),Z605,Z605⟩,⟨Z1413,(R Z5460 u96 96),Z1413,Z1413⟩,⟨(R u38 Z2366 38),Z6753,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3250 127),(R Z7645 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4959,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5741 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),Z6971,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,(R Z7832 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,⟨(R Z1071 u86 86),Z5187,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2105,Z6127,Z2105,Z2105⟩,⟨(R u116 Z2896 116),Z7159,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4294 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1321 90),(R Z5326 u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2241,Z6564,Z2241,Z2241⟩,⟨(R u63 Z3127 63),Z7341,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4676,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1464,Z5500,Z1464,Z1464⟩,⟨(R Z2398 u102 102),Z6829,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3267 63),Z7684,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z5008 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1800 100),Z5826,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6994 u104 104),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z5054,Z917,Z917⟩,⟨(R u38 Z1927 38),Z5854,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2719 49),(R Z7046 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4092,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1095,Z5218,Z1095,Z1095⟩,⟨(R u44 Z2139 44),Z6231,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2986,Z7201,Z2986,Z2986⟩⟩,⟨⟨(R u90 Z499 90),Z4454,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1341,(R Z5393 u86 86),Z1341,Z1341⟩,⟨Z2326,(R Z6639 u104 104),Z2326,Z2326⟩,⟨Z3200,Z7485,Z3200,Z3200⟩⟩,⟨⟨Z711,(R Z4905 u86 86),Z711,Z711⟩,⟨Z1510,Z5647,Z1510,Z1510⟩,⟨(R (R Z2505 u104 104) u108 108),Z6886,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3327,Z7722,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,Z5097,Z969,Z969⟩,⟨(R u38 Z1943 38),Z5939,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2775,Z7107,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z314 15),(R Z4146 u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u24 Z1184 24),(R Z5267 u96 96),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2155,Z6278,Z2155,Z2155⟩,⟨(R u90 Z3009 90),Z7239,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4527 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1390,(R Z5415 u86 86),Z1390,Z1390⟩,⟨(R u38 Z2353 38),Z6720,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3224,Z7611,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z732 15),(R Z4939 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5728 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6930,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,Z7764,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1006 116),Z5166,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z2025 u104 104),Z6072,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2840 127),Z7128,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4238,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u90 Z1267 90),Z5304,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2188 u108 108),Z6527,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3063 127),(R Z7265 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4634,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u90 Z1422 90),Z5481,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2377,Z6767,Z2377,Z2377⟩,⟨(R u127 Z3254 127),Z7651,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4964,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1753 100),(R Z5748 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6975 u104 104),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3572⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3874,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1077 24),(R Z5193 u86 86),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2112,Z6140,Z2112,Z2112⟩,⟨(R u49 Z2921 49),Z7169,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4304 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1325 90),(R Z5350 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u44 Z2248 44),(R Z6576 u104 104),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3152 127),Z7351,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,Z4686,Z671,Z671⟩,⟨Z1478,Z5505,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6833,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),Z7691,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5030,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1848 100),Z5830,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2636 113),Z7001,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,Z5070,Z941,Z941⟩,⟨(R u38 Z1931 38),Z5859,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2733 113),Z7052,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4104,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1135 24),(R Z5236 u96 96),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2143,Z6247,Z2143,Z2143⟩,⟨Z2992,Z7219,Z2992,Z2992⟩⟩,⟨⟨Z503,(R Z4472 u96 96),Z503,Z503⟩,⟨Z1364,(R Z5397 u86 86),Z1364,Z1364⟩,⟨Z2338,(R Z6651 u104 104),Z2338,Z2338⟩,⟨Z3211,Z7579,Z3211,Z3211⟩⟩,⟨⟨Z716,Z4917,Z716,Z716⟩,⟨Z1520,(R Z5659 u96 96),Z1520,Z1520⟩,⟨(R u49 Z2515 49),Z6902,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,Z7735,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,(R Z5127 u96 96),Z973,Z973⟩,⟨(R u38 Z1950 38),Z5966,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2801 u86 86),(R Z7111 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4172,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u24 Z1191 24),Z5288,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2169,(R Z6323 u104 104),Z2169,Z2169⟩,⟨Z3018,Z7246,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),(R Z4536 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1399,(R Z5443 u96 96),Z1399,Z1399⟩,⟨Z2358,Z6738,Z2358,Z2358⟩,⟨(R u63 Z3232 63),Z7622,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4945 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1629,(R Z5732 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2538 113),Z6940,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,Z7783,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1016 116),Z5173,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u38 Z2032 38),Z6080,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2849 127),Z7135,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z406,(R Z4262 u86 86),Z406,Z406⟩,⟨Z1274,Z5311,Z1274,Z1274⟩,⟨(R u44 Z2197 44),(R Z6543 u104 104),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u44 Z3087 44),(R Z7276 u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4648,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1430,Z5487,Z1430,Z1430⟩,⟨Z2384,Z6782,Z2384,Z2384⟩,⟨(R u127 Z3258 127),(R Z7660 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4989,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1787 u36 36),(R Z5752 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2574 113),Z6983,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3880,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1081,(R Z5200 u86 86),Z1081,Z1081⟩,⟨Z2119,Z6155,Z2119,Z2119⟩,⟨(R u113 Z2940 113),Z7177,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4326 u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1329 90),(R Z5359 u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u44 Z2255 44),(R Z6603 u104 104),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3163 127),Z7393,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,Z4696,Z690,Z690⟩,⟨Z1491,(R Z5601 u96 96),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6841 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3291 127),Z7697,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5034,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1873 38),Z5834,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z7012,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z886 u26 26),Z5042,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1918 u102 102),Z5841,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u116 Z2691 116),Z7032,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u100 Z182 100),Z4052,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u24 Z1088 24),(R Z5205 u86 86),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2131,Z6170,Z2131,Z2131⟩,⟨(R u113 Z2955 113),Z7191,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z488 90),Z4356,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1334 90),(R (R Z5366 u86 86) u96 96),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6616,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3184,Z7435,Z3184,Z3184⟩⟩,⟨⟨Z697,Z4714,Z697,Z697⟩,⟨Z1499,(R Z5607 u96 96),Z1499,Z1499⟩,⟨(R u44 Z2465 44),Z6861,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3298 127),Z7708,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z952,(R Z5084 u86 86),Z952,Z952⟩,⟨(R u38 Z1936 38),Z5869,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2745 113),Z7078,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z244,Z4116,Z244,Z244⟩,⟨Z1171,(R Z5260 u96 96),Z1171,Z1171⟩,⟨(R u44 Z2148 44),Z6258,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u90 Z3001 90),Z7228,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4494,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1375,(R Z5405 u86 86),Z1375,Z1375⟩,⟨Z2345,Z6672,Z2345,Z2345⟩,⟨Z3217,Z7591,Z3217,Z3217⟩⟩,⟨⟨Z721,(R Z4926 u96 96),Z721,Z721⟩,⟨(R u90 Z1545 90),Z5692,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2527 113),Z6908,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,Z7744,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z982 24),Z5137,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1998,Z6027,Z1998,Z1998⟩,⟨Z2806,Z7118,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),(R Z4190 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,Z5295,Z1235,Z1235⟩,⟨Z2180,Z6456,Z2180,Z2180⟩,⟨(R u127 Z3049 127),Z7251,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4546 u96 96),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1404,(R Z5457 u96 96),Z1404,Z1404⟩,⟨(R u38 Z2363 38),Z6748,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3247 63),Z7639,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4950 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5738 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),Z6962,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,Z7813,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1064,Z5181,Z1064,Z1064⟩,⟨Z2083,Z6099,Z2083,Z2083⟩,⟨(R u24 Z2875 24),Z7151,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4282 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1318 90),(R Z5323 u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2237 u108 108),Z6555,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u116 Z3112 116),Z7292,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z647 79),Z4664,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1445 u96 96),Z5495,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2395 u102 102),Z6818,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3264,Z7674,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z768 15),(R Z5005 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1797 100),Z5823,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6991,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z904 90),Z5046,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1923,Z5848,Z1923,Z1923⟩,⟨Z2700,Z7042,Z2700,Z2700⟩⟩,⟨⟨(R u100 Z187 100),Z4072,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u24 Z1092 24),Z5214,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2136,(R Z6207 u104 104),Z2136,Z2136⟩,⟨Z2965,(R Z7195 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u90 Z495 90),Z4366,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1338 90),(R (R Z5370 u86 86) u96 96),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2318,Z6628,Z2318,Z2318⟩,⟨Z3197,Z7452,Z3197,Z3197⟩⟩,⟨⟨Z706,Z4724,Z706,Z706⟩,⟨Z1504,Z5632,Z1504,Z1504⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6868 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3320,(R Z7717 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z965,Z5090,Z965,Z965⟩,⟨(R u38 Z1940 38),Z5907,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2768,Z7097,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z284 72),Z4132,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1179 u88 88),(R Z5264 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2152 44),(R Z6266 u104 104),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u90 Z3006 90),Z7236,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z543 79),Z4508,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1382,(R Z5412 u86 86),Z1382,Z1382⟩,⟨(R u38 Z2350 38),Z6711,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3221,Z7604,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z728 15),Z4934,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5725 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6913,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3455,Z7755,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z87,Z3774,Z87,Z87⟩,⟨(R u116 Z1000 116),(R Z5145 u96 96),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2016,Z6063,Z2016,Z2016⟩,⟨(R u63 Z2826 63),Z7124,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4212 u96 96),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u90 Z1262 90),Z5300,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2184 u108 108),Z6496,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3057 127),Z7257,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z612,(R Z4552 u96 96),Z612,Z612⟩,⟨Z1414,(R Z5461 u96 96),Z1414,Z1414⟩,⟨Z2367,(R Z6757 u104 104),Z2367,Z2367⟩,⟨(R u127 Z3251 127),Z7646,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4960,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,(R Z5743 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2551 49),Z6972,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3536,Z7839,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R Z1072 u86 86),Z5189,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2107,Z6131,Z2107,Z2107⟩,⟨(R (R Z2909 u88 88) u104 104),Z7161,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4298 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1322 90),(R (R Z5341 u86 86) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2243 44),Z6567,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3128 63),Z7343,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4678,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1465,Z5501,Z1465,Z1465⟩,⟨(R Z2399 u102 102),Z6830,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3268 63),Z7688,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 (R u72 Z789 72) 79),(R Z5009 u96 96),(R u79 (R u72 Z789 72) 79),(R u79 (R u72 Z789 72) 79)⟩,⟨Z1808,Z5827,Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z6995,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,(R Z5057 u86 86),Z922,Z922⟩,⟨(R u38 Z1928 38),Z5855,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2727 113),Z7047,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4096,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1096,Z5219,Z1096,Z1096⟩,⟨(R u44 Z2140 44),Z6234,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2989 u26 26),Z7215,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z500,Z4456,Z500,Z500⟩,⟨Z1343,(R Z5394 u86 86),Z1343,Z1343⟩,⟨Z2327,(R Z6640 u104 104),Z2327,Z2327⟩,⟨Z3201,Z7568,Z3201,Z3201⟩⟩,⟨⟨Z712,Z4909,Z712,Z712⟩,⟨Z1514,Z5650,Z1514,Z1514⟩,⟨(R u49 Z2509 49),Z6889,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,Z7728,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z970,Z5098,Z970,Z970⟩,⟨(R u38 Z1944 38),Z5947,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2781,Z7108,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z317 15),(R Z4148 u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u24 Z1186 24),Z5285,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2156,Z6286,Z2156,Z2156⟩,⟨(R u90 Z3010 90),Z7240,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4528 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1392,(R Z5416 u86 86),Z1392,Z1392⟩,⟨Z2355,(R Z6724 u104 104),Z2355,Z2355⟩,⟨Z3225,(R Z7612 u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z734 15),(R Z4940 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5729 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6935,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3462,Z7765,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1010,Z5167,Z1010,Z1010⟩,⟨(R Z2027 u104 104),(R Z6075 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2841 127),(R Z7130 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z4240,(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨(R u90 Z1268 90),Z5307,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2189,Z6536,Z2189,Z2189⟩,⟨Z3068,Z7266,Z3068,Z3068⟩⟩,⟨⟨(R Z616 u108 108),Z4636,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u90 Z1423 90),Z5483,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2378,Z6768,Z2378,Z2378⟩,⟨(R u127 Z3255 127),(R Z7653 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4980 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1763 u102 102),(R Z5749 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6978,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3875,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u24 Z1078 24),(R Z5195 u86 86),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2113,(R Z6143 u104 104),Z2113,Z2113⟩,⟨(R u49 Z2927 49),Z7172,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z455,(R Z4306 u86 86),Z455,Z455⟩,⟨(R u90 Z1326 90),(R Z5351 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2249 44),Z6579,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3153 127),Z7356,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z679,Z4688,Z679,Z679⟩,⟨Z1481,Z5506,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6837,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),Z7693,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5031,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5831,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z7007,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z948,Z5072,Z948,Z948⟩,⟨(R u38 Z1932 38),Z5860,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2738 113),Z7058,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4106,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1136 24),Z5244,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2144,Z6250,Z2144,Z2144⟩,⟨Z2994,(R Z7220 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u90 Z504 90),Z4482,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1366,(R Z5399 u86 86),Z1366,Z1366⟩,⟨Z2339,(R Z6652 u104 104),Z2339,Z2339⟩,⟨Z3212,(R Z7581 u104 104),Z3212,Z3212⟩⟩,⟨⟨Z717,Z4920,Z717,Z717⟩,⟨(R Z1526 u26 26),(R Z5660 u96 96),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2518 49),Z6904,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,Z7739,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z975 24),Z5131,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1977,Z5982,Z1977,Z1977⟩,⟨(R (R Z2802 u86 86) u102 102),Z7112,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4174,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u24 Z1193 24),Z5289,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2170,Z6412,Z2170,Z2170⟩,⟨(R u63 Z3024 63),Z7247,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z565,(R Z4538 u96 96),Z565,Z565⟩,⟨Z1400,Z5447,Z1400,Z1400⟩,⟨(R u38 Z2359 38),(R Z6741 u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3234 63),Z7633,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4946 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5734 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2539 113),Z6942,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3488,(R Z7799 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3843,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1017 u88 88),Z5174,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u38 Z2033 38),Z6087,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2850 127),Z7136,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4266 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1287,(R Z5315 u86 86),Z1287,Z1287⟩,⟨(R u44 Z2198 44),(R Z6544 u104 104),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3093 u52 52),(R Z7277 u104 104),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 Z622 15),Z4652,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1434 90),Z5490,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2386,Z6791,Z2386,Z2386⟩,⟨(R u127 Z3259 127),Z7663,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4991 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),Z5817,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2575 113),Z6984,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),Z3881,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1082,(R Z5201 u86 86),Z1082,Z1082⟩,⟨Z2121,Z6163,Z2121,Z2121⟩,⟨(R u113 Z2943 113),Z7186,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4328 u96 96),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1330 90),(R Z5360 u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2258 44),(R Z6604 u104 104),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3164 127),Z7412,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z693,Z4704,Z693,Z693⟩,⟨Z1494,(R Z5603 u96 96),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6842,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),Z7699,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5036,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,Z5835,Z1897,Z1897⟩,⟨(R u116 (R u100 Z2687 100) 116),Z7014,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z887,Z5043,Z887,Z887⟩,⟨(R Z1919 u102 102),Z5842,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 (R u100 Z2692 100) 116),Z7038,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩⟩,⟨⟨(R u72 Z184 72),(R Z4058 u86 86),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u24 Z1089 24),(R Z5206 u86 86),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2133,Z6186,Z2133,Z2133⟩,⟨(R u113 Z2956 113),Z7192,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z489,Z4358,Z489,Z489⟩,⟨(R u90 Z1335 90),(R (R Z5367 u86 86) u96 96),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2295,Z6623,Z2295,Z2295⟩,⟨Z3194,Z7436,Z3194,Z3194⟩⟩,⟨⟨Z702,Z4716,Z702,Z702⟩,⟨Z1500,Z5626,Z1500,Z1500⟩,⟨Z2478,(R Z6863 u104 104),Z2478,Z2478⟩,⟨(R Z3316 u96 96),Z7710,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z35,Z3704,Z35,Z35⟩,⟨Z960,(R Z5085 u86 86),Z960,Z960⟩,⟨(R u38 Z1937 38),Z5870,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2750,Z7080,Z2750,Z2750⟩⟩,⟨⟨Z247,Z4120,Z247,Z247⟩,⟨Z1174,(R Z5261 u96 96),Z1174,Z1174⟩,⟨(R u44 Z2149 44),Z6260,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3002,Z7230,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z519 15),Z4498,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1376,(R Z5406 u86 86),Z1376,Z1376⟩,⟨Z2347,Z6695,Z2347,Z2347⟩,⟨Z3218,Z7596,Z3218,Z3218⟩⟩,⟨⟨Z722,Z4930,Z722,Z722⟩,⟨(R (R Z1550 u86 86) u96 96),Z5694,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2528 113),Z6909,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,Z7746,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z984,(R Z5140 u96 96),Z984,Z984⟩,⟨Z2001,Z6031,Z2001,Z2001⟩,⟨(R u63 Z2814 63),Z7120,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4192 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1256 u26 26),Z5296,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2181,(R Z6467 u104 104),Z2181,Z2181⟩,⟨(R u127 Z3050 127),Z7253,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z586,(R Z4548 u96 96),Z586,Z586⟩,⟨Z1411,(R Z5458 u96 96),Z1411,Z1411⟩,⟨Z2364,Z6749,Z2364,Z2364⟩,⟨(R u127 Z3248 127),Z7641,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4951 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5739 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),Z6965,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,(R Z7828 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1065,Z5183,Z1065,Z1065⟩,⟨Z2084,Z6106,Z2084,Z2084⟩,⟨(R Z2880 u52 52),(R Z7156 u104 104),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4288 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1319 90),(R Z5324 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2238 u108 108),Z6556,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u116 Z3115 116),Z7296,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z648 79),Z4668,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1447,Z5497,Z1447,Z1447⟩,⟨(R Z2396 u102 102),(R Z6822 u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3265 63),Z7677,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z785 79),(R Z5006 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1798 100),Z5824,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6992,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z905 90),Z5051,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u38 Z1925 38),Z5850,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2706 49),Z7043,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4076,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1093,Z5215,Z1093,Z1093⟩,⟨(R u44 Z2137 44),Z6227,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2977,Z7198,Z2977,Z2977⟩⟩,⟨⟨(R u90 Z497 90),(R Z4428 u96 96),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1339 90),(R (R Z5371 u86 86) u96 96),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2319,(R Z6631 u104 104),Z2319,Z2319⟩,⟨Z3198,Z7466,Z3198,Z3198⟩⟩,⟨⟨Z708,Z4728,Z708,Z708⟩,⟨Z1508,Z5639,Z1508,Z1508⟩,⟨(R Z2503 u108 108),Z6873,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3324,Z7719,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z966,(R Z5091 u96 96),Z966,Z966⟩,⟨(R u38 Z1941 38),Z5911,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2769 38),(R Z7100 u104 104),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4142,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1180 u88 88),(R Z5265 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2153,(R Z6267 u104 104),Z2153,Z2153⟩,⟨(R u90 Z3007 90),Z7237,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4522 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1388,(R Z5413 u86 86),Z1388,Z1388⟩,⟨Z2351,Z6712,Z2351,Z2351⟩,⟨Z3222,(R Z7605 u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z730 15),Z4935,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5726 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z6915,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,Z7757,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨Z1004,(R Z5146 u96 96),Z1004,Z1004⟩,⟨Z2019,Z6064,Z2019,Z2019⟩,⟨(R u127 Z2834 127),Z7126,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4228,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u90 Z1264 90),Z5301,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2185 u108 108),(R Z6507 u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3061 127),Z7259,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4624,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1415 u26 26),(R Z5462 u96 96),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u38 Z2368 38),Z6762,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3252 127),Z7648,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4962,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1736 u36 36),(R Z5744 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6973,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3553,Z7842,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3868,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1074 u86 86),Z5190,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2108,Z6132,Z2108,Z2108⟩,⟨Z2912,Z7162,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),(R Z4300 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1323 90),(R Z5348 u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u44 Z2245 44),Z6568,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3140 63),Z7345,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4680,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1470,Z5503,Z1470,Z1470⟩,⟨(R Z2400 u102 102),Z6831,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3269 63),Z7689,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z791 79),(R Z5010 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1817,Z5828,Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z6997,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,Z5058,Z938,Z938⟩,⟨(R u38 Z1929 38),Z5857,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2731 113),Z7049,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4098,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,Z5220,Z1129,Z1129⟩,⟨Z2141,Z6242,Z2141,Z2141⟩,⟨(R Z2990 u26 26),Z7217,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z501 90),Z4464,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1345,(R Z5395 u86 86),Z1345,Z1345⟩,⟨Z2329,(R Z6647 u104 104),Z2329,Z2329⟩,⟨Z3203,Z7569,Z3203,Z3203⟩⟩,⟨⟨Z714,(R Z4910 u96 96),Z714,Z714⟩,⟨Z1515,(R Z5655 u96 96),Z1515,Z1515⟩,⟨(R u49 Z2510 49),Z6890,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,Z7732,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z971 24),Z5099,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z1946 38),Z5955,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2790,Z7109,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z320 15),Z4164,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1187 24),Z5286,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2167,Z6290,Z2167,Z2167⟩,⟨(R u90 Z3011 90),(R Z7241 u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4532 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1393,(R Z5417 u86 86),Z1393,Z1393⟩,⟨(R u38 Z2356 38),Z6731,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3226,(R Z7614 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4941 u86 86) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5730 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z6937,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3463,Z7768,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u116 Z1011 116),Z5168,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R Z2028 u104 104),(R Z6076 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2846 127),Z7131,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z4244,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R u90 Z1271 90),Z5308,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2191 44),Z6539,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3071,Z7268,Z3071,Z3071⟩⟩,⟨⟨(R Z617 u108 108),Z4640,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u90 Z1424 90),Z5484,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2380,Z6777,Z2380,Z2380⟩,⟨(R u127 Z3256 127),Z7656,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4986,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R Z5750 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2572 113),Z6980,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3578⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3878,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u24 Z1079 24),(R Z5196 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2115,(R Z6144 u104 104),Z2115,Z2115⟩,⟨(R u49 Z2930 49),Z7173,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z459,(R Z4308 u86 86),Z459,Z459⟩,⟨(R u90 Z1327 90),(R (R Z5352 u86 86) u96 96),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 Z2252 44),Z6580,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3154 127),Z7361,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,Z4692,Z688,Z688⟩,⟨Z1482,Z5507,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6838,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),Z7695,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5032,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5832,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z7009 u104 104),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3697,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z949,(R Z5073 u86 86),Z949,Z949⟩,⟨(R u38 Z1933 38),Z5862,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2739 113),Z7062,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4108,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1155,Z5245,Z1155,Z1155⟩,⟨Z2145,Z6254,Z2145,Z2145⟩,⟨(R u90 Z2995 90),Z7221,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z505 90),Z4486,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1367,(R Z5400 u86 86),Z1367,Z1367⟩,⟨Z2342,Z6659,Z2342,Z2342⟩,⟨Z3213,Z7586,Z3213,Z3213⟩⟩,⟨⟨Z718,(R Z4921 u86 86),Z718,Z718⟩,⟨(R u90 Z1532 90),(R Z5661 u96 96),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2524 49),Z6905,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,Z7740,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z976 24),Z5134,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1978,(R Z6003 u104 104),Z1978,Z1978⟩,⟨(R (R Z2803 u86 86) u102 102),Z7114,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z4176,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u24 Z1195 24),Z5290,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2171,Z6416,Z2171,Z2171⟩,⟨(R u63 Z3025 63),Z7248,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z579,(R Z4540 u96 96),Z579,Z579⟩,⟨Z1401,Z5450,Z1401,Z1401⟩,⟨Z2360,Z6742,Z2360,Z2360⟩,⟨(R u63 Z3235 63),Z7634,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4947 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5735 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),Z6944,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3489,(R Z7801 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,Z5177,Z1023,Z1023⟩,⟨Z2038,Z6088,Z2038,Z2038⟩,⟨(R u127 Z2852 127),Z7144,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4270 u86 86) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1315 90),(R (R Z5316 u86 86) u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2229,Z6545,Z2229,Z2229⟩,⟨(R u116 Z3099 116),Z7279,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4656,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1435 90),Z5491,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2387,Z6809,Z2387,Z2387⟩,⟨(R u127 Z3260 127),Z7665,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4996,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),Z5818,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2577 113),(R Z6985 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3882,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1083,(R Z5202 u86 86),Z1083,Z1083⟩,⟨Z2122,Z6166,Z2122,Z2122⟩,⟨(R u113 Z2946 113),Z7187,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z483 u26 26),Z4338,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1331 90),(R Z5361 u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u44 Z2261 44),Z6607,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3165 127),Z7423,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,Z4708,Z694,Z694⟩,⟨Z1495,(R Z5604 u96 96),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6846,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),Z7703,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5038,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,Z5836,Z1911,Z1911⟩,⟨(R u116 Z2688 116),(R Z7018 u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28704 ok28704)

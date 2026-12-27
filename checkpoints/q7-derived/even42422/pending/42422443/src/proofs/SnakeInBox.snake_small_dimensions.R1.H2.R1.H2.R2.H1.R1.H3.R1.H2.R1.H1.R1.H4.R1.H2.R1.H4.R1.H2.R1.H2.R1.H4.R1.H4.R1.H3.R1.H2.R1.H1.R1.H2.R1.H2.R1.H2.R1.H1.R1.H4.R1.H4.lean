import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s30448 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 31338833174565) (lf 1116985074618302504) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327135158341) (lf 127552476479496) (lf 64327135158341) (lf 64327135158341)) (lf 16846315731)) (node (node (lf 9731907717) (lf 107213658619944) (lf 9731907717) (lf 9731907717)) (node (lf 3288719401) (lf 8265069188806141919290) (lf 3288719401) (lf 3288719401)) (node (lf 8389369941) (lf 120956211920916) (lf 8389369941) (lf 8389369941)) (lf 1153058410315186360)) (node (node (lf 720655664502898824) (lf 1117015863829921888) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11585104750433446215706) (lf 1004410478170505224) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7852564517) (lf 11408900138) (lf 7852564517) (lf 7852564517)) (lf 8658067553)) (node (node (lf 14698111123) (lf 9150666003643397701648) (lf 14698111123) (lf 14698111123)) (node (lf 99739700883462732043010058) (lf 13556768842) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 13556596796) (lf 1941613) (lf 1941613)) (lf 3162419))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 57728186064937) (lf 8265123222106065813544) (lf 57728186064937) (lf 57728186064937)) (node (lf 134704470204565) (lf 828739301008605196) (lf 134704470204565) (lf 134704470204565)) (lf 16443662549)) (node (node (lf 9597722763) (lf 927848737299611694) (lf 9597722763) (lf 9597722763)) (node (lf 1990835) (lf 1080980466318344268) (lf 1990835) (lf 1990835)) (node (lf 778327) (lf 107756703318052) (lf 778327) (lf 778327)) (lf 16846119099)) (node (node (lf 1220629) (lf 8855121781696298680336) (lf 1220629) (lf 1220629)) (node (lf 175930450870328) (lf 14966489108) (lf 175930450870328) (lf 175930450870328)) (node (lf 15638257863) (lf 491568) (lf 15638257863) (lf 15638257863)) (lf 3187075)) (node (node (lf 221207) (lf 7822203197156533583896) (lf 221207) (lf 221207)) (node (lf 59928551710733) (lf 15838576735) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484325) (lf 8707854102468317904964) (lf 16980484325) (lf 16980484325)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 927837185985052718) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9076798001593970114710) (lf 8707745985290935238668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986896983)) (node (node (lf 79174300680324) (lf 1080966176089964602) (lf 79174300680324) (lf 79174300680324)) (node (lf 16577405107) (lf 7896161339924160348238) (lf 16577405107) (lf 16577405107)) (node (lf 876645) (lf 1044942872669356068) (lf 876645) (lf 876645)) (lf 141304224719069)) (node (node (lf 1253527) (lf 7822203192758487072784) (lf 1253527) (lf 1253527)) (node (lf 97926681115943859833552900) (lf 93464864096298) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803303) (lf 14093533232) (lf 136905372803303) (lf 136905372803303)) (lf 3522833)) (node (node (lf 999887088542466190) (lf 7896134288639582126104) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8781650092016033906830) (lf 828737101985251336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 127557442535506) (lf 16040714415) (lf 16040714415)) (lf 3359055))) (node (node (node (lf 13355901063) (lf 783715955561054232) (lf 13355901063) (lf 13355901063)) (node (lf 1933452) (lf 8855401021365870575662) (lf 1933452) (lf 1933452)) (node (lf 1810525) (lf 945837291111579668) (lf 1810525) (lf 1810525)) (lf 113643749955258445950943288)) (node (node (lf 9346855575561) (lf 1008919577168183374) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515689) (lf 8855446078252865290324) (lf 1515689) (lf 1515689)) (node (lf 1892515) (lf 882796790993518630) (lf 1892515) (lf 1892515)) (lf 974943)) (node (node (lf 1261038683667202056) (lf 1116971880478769168) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 15503777927) (lf 14966784056) (lf 15503777927) (lf 15503777927)) (node (lf 9150666052579048063144) (lf 1062950674377441336) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178789)) (node (node (lf 1315106069256880132) (lf 8264925063722461151272) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 102158438020455122562727954) (lf 990866690986606600) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 141303419347177) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 8855364989270316662824) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132995510293) (lf 8707908112678497615880) (lf 51132995510293) (lf 51132995510293)) (lf 2007157)) (node (node (lf 92919001391241) (lf 1008898686447255592) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703087) (lf 8855446063959214129210) (lf 7583703087) (lf 7583703087)) (node (lf 139103322218715) (lf 8707854076080038838292) (lf 139103322218715) (lf 139103322218715)) (lf 8389615723)) (node (node (lf 5570207763) (lf 1117024662070427760) (lf 5570207763) (lf 5570207763)) (node (lf 102816283967642) (lf 9127583752) (lf 102816283967642) (lf 102816283967642)) (node (lf 15638241477) (lf 97860561813552) (lf 15638241477) (lf 15638241477)) (lf 1056889)) (node (node (lf 981886983751221386) (lf 6862945483724127797272) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 129207314800843) (lf 1062972121162809418) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930637) (lf 15570108476) (lf 68727060930637) (lf 68727060930637)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335497) (lf 8855446054063609479208) (lf 101716168335497) (lf 101716168335497)) (node (lf 1098995421161226388) (lf 9395634188) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 136905641205973)) (node (node (lf 11476787339) (lf 1080959579020197934) (lf 11476787339) (lf 11476787339)) (node (lf 12416606357) (lf 1080981565829988428) (lf 12416606357) (lf 12416606357)) (node (lf 1827031) (lf 127550328537124) (lf 1827031) (lf 1827031)) (lf 68727329366109)) (node (node (lf 5704458261) (lf 6862945479326081286160) (lf 5704458261) (lf 5704458261)) (node (lf 581699) (lf 14965669924) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 909834881834975280) (lf 16577781959) (lf 16577781959)) (lf 3285391)) (node (node (lf 778263) (lf 9297942723055982067736) (lf 778263) (lf 778263)) (node (lf 59929625468941) (lf 1062970465587028060) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211047) (lf 111063962566726) (lf 7584211047) (lf 7584211047)) (lf 3342661))) (node (node (node (lf 1105927) (lf 878294295977984016) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 1008901980485681198) (lf 15772016811) (lf 15772016811)) (node (lf 104576584825608357357961242) (lf 8707773006888699510796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16712130775)) (node (node (lf 5301739535) (lf 113262784528460) (lf 5301739535) (lf 5301739535)) (node (lf 16577355943) (lf 9150539936938691559502) (lf 16577355943) (lf 16577355943)) (node (lf 942187) (lf 13556596772) (lf 942187) (lf 942187)) (lf 1153060609606975724)) (node (node (lf 1237127) (lf 9150368766067990708240) (lf 1237127) (lf 1237127)) (node (lf 1630279) (lf 14966669354) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 15838576688) (lf 136904835915945) (lf 136904835915945)) (lf 3424537)) (node (node (lf 123156108083344) (lf 9150539907251877609496) (lf 123156108083344) (lf 123156108083344)) (node (lf 15101190289) (lf 990866690986508296) (lf 15101190289) (lf 15101190289)) (node (lf 62129856946225) (lf 129757136912476) (lf 62129856946225) (lf 62129856946225)) (lf 3162451))) (node (node (node (lf 13745036271623) (lf 107212584878104) (lf 13745036271623) (lf 13745036271623)) (node (lf 25841409253391) (lf 9298167915131978907694) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241869909) (lf 101165002326036) (lf 6241869909) (lf 6241869909)) (lf 13872528070710125199416)) (node (node (lf 10035244958226898321416) (lf 963886881576763476) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16711622825) (lf 9298239993616737894484) (lf 16711622825) (lf 16711622825)) (node (lf 1990851) (lf 1044926379994775590) (lf 1990851) (lf 1990851)) (lf 2105583)) (node (node (lf 101715631349909) (lf 8043735258429244735504) (lf 101715631349909) (lf 101715631349909)) (node (lf 1908935) (lf 1004418178778546244) (lf 1908935) (lf 1908935)) (node (lf 8255266891) (lf 111063023042616) (lf 8255266891) (lf 8255266891)) (lf 3309861)) (node (node (lf 11745435815) (lf 837761894768394280) (lf 11745435815) (lf 11745435815)) (node (lf 133604958691475) (lf 101164197019656) (lf 133604958691475) (lf 133604958691475)) (lf 1153054011731837160) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 8265096200508301541416) (lf 57727112241161) (lf 57727112241161)) (node (lf 134705007206611) (lf 81373255860236) (lf 134705007206611) (lf 134705007206611)) (lf 13724918087124272316500)) (node (node (lf 6198790635083801870468) (lf 1116985077504344104) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 62125695639569) (lf 9298276008120105762874) (lf 62125695639569) (lf 62125695639569)) (node (lf 123160135155924) (lf 882796790993436708) (lf 123160135155924) (lf 123160135155924)) (lf 16980599027)) (node (node (lf 10403094675) (lf 6420151563962208682000) (lf 10403094675) (lf 10403094675)) (node (lf 1126002723126591642) (lf 1099000913752653832) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1099008067021611204) (lf 882806686598234160) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 17249050873)) (node (node (lf 6241296397) (lf 8043537104443686584344) (lf 6241296397) (lf 6241296397)) (node (lf 1053955576127045770) (lf 1004423677276291154) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788191944845590604) (lf 1062970465587003452) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 101166412513416) (lf 9298239969427482083368) (lf 101166412513416) (lf 101166412513416)) (node (lf 12618104422856248672278) (lf 801717703512834060) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980549861)) (node (node (lf 13624500363) (lf 1116988373153112110) (lf 13624500363) (lf 13624500363)) (node (lf 12349489300) (lf 1117012562409111628) (lf 12349489300) (lf 12349489300)) (node (lf 1585337444088922204) (lf 101159096746020) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 114852675792889672658419772)) (node (node (lf 10268876933) (lf 7895963147455695224848) (lf 10268876933) (lf 10268876933)) (node (lf 1630403) (lf 122609103093796) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1044942872669356080) (lf 1908841) (lf 1908841)) (lf 3178761)) (node (node (lf 1319055) (lf 927825091357147160) (lf 1319055) (lf 1319055)) (node (lf 43435743043599) (lf 630578717038575624) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194347) (lf 129755660517446) (lf 16175194347) (lf 16175194347)) (lf 3260743))) (node (node (node (lf 4765048839) (lf 963877532305375248) (lf 4765048839) (lf 4765048839)) (node (lf 129205167055019) (lf 7822347324439237607470) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510733439131) (lf 129751768203276) (lf 121510733439131) (lf 121510733439131)) (lf 16577781975)) (node (node (lf 11745239183) (lf 119859854393420) (lf 11745239183) (lf 11745239183)) (node (lf 135252279705750) (lf 8265123242996786741326) (lf 135252279705750) (lf 135252279705750)) (node (lf 1892581) (lf 15570108452) (lf 1892581) (lf 1892581)) (lf 1153060609204256988)) (node (node (lf 13745439023113) (lf 8855274904083629555728) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027664488512300269574) (lf 122609103093808) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789388457) (lf 1062977062656868400) (lf 132506789388457) (lf 132506789388457)) (lf 3440925)) (node (node (lf 417827) (lf 9298167903037351002136) (lf 417827) (lf 417827)) (node (lf 131956429406352) (lf 7231871349203642138632) (lf 131956429406352) (lf 131956429406352)) (node (lf 111225898279995991999184944) (lf 134156257230956) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3342675))) (node (node (node (lf 9740061028098481635332) (lf 1116999920173121560) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 96218744414351) (lf 927843783054819386) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555767885) (lf 107762072190996) (lf 53332555767885) (lf 53332555767885)) (lf 141303956283625)) (node (node (lf 1225005488064790536) (lf 1008923975214694486) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 16711622809) (lf 9298240000213807661152) (lf 16711622809) (lf 16711622809)) (node (lf 7315726437) (lf 882796790993616934) (lf 7315726437) (lf 7315726437)) (lf 2056415)) (node (node (lf 828750302635278484) (lf 8265105194513416765456) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15637979273) (lf 1062972120760156228) (lf 15637979273) (lf 15637979273)) (node (lf 15906726091) (lf 129754720993336) (lf 15906726091) (lf 15906726091)) (lf 3227943)) (node (node (lf 15503532199) (lf 9150422822457658785832) (lf 15503532199) (lf 15503532199)) (node (lf 8043744303020015894674) (lf 990866690986704904) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8255332435) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 3309941) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 8043744278822639026216) (lf 31338833158153) (lf 31338833158153)) (node (lf 134704470319253) (lf 76969840771084) (lf 134704470319253) (lf 134704470319253)) (lf 136905641320661)) (node (node (lf 5033271307) (lf 837765199141748782) (lf 5033271307) (lf 5033271307)) (node (lf 1378164161560985618) (lf 1008919572671742028) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 138553499295956) (lf 1044926379994693668) (lf 138553499295956) (lf 138553499295956)) (lf 16846315739)) (node (node (lf 14161207443) (lf 7822104113566684741648) (lf 14161207443) (lf 14161207443)) (node (lf 1024061) (lf 14966423564) (lf 1024061) (lf 1024061)) (node (lf 7047274535) (lf 1062950674377408560) (lf 7047274535) (lf 7047274535)) (lf 17249018081)) (node (node (lf 1279072873453092876) (lf 9297915701458217795608) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 59928551710789) (lf 14764728412) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980484331) (lf 120959433146436) (lf 16980484331) (lf 16980484331)) (lf 3506497))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468488) (lf 8264979110216524578862) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1108007568553951430) (lf 990868890009960460) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023543)) (node (node (lf 5167489029) (lf 102265520750650) (lf 5167489029) (lf 5167489029)) (node (lf 16376021140) (lf 1135030259721961548) (lf 16376021140) (lf 16376021140)) (node (lf 15101304993) (lf 491556) (lf 15101304993) (lf 15101304993)) (lf 139105067245805)) (node (node (lf 1237015) (lf 9150341744470226436112) (lf 1237015) (lf 1237015)) (node (lf 11953940565911115702338) (lf 122610311200804) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 13282160193960349040680) (lf 13556596784) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326221)) (node (node (lf 1826971) (lf 1008889885857775640) (lf 1826971) (lf 1826971)) (node (lf 16040714443) (lf 7231790284410349322248) (lf 16040714443) (lf 16040714443)) (node (lf 16040943823) (lf 127556905664586) (lf 16040943823) (lf 16040943823)) (lf 3244363))) (node (node (node (lf 13355786375) (lf 1116999919636250640) (lf 13355786375) (lf 13355786375)) (node (lf 1933482) (lf 8265096203806836424750) (lf 1933482) (lf 1933482)) (node (lf 8191345281055680184474) (lf 9932406804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 66528440393833)) (node (node (lf 13892706439) (lf 131954482479180) (lf 13892706439) (lf 13892706439)) (node (lf 3825541145) (lf 8855401042256591503444) (lf 3825541145) (lf 3825541145)) (node (lf 1876131) (lf 1099005860212703268) (lf 1876131) (lf 1876131)) (lf 1007735)) (node (node (lf 10330428896601853558792) (lf 963849490866470928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 15503843527) (lf 129757338239024) (lf 15503843527) (lf 15503843527)) (node (lf 16712081641) (lf 882806686598266936) (lf 16712081641) (lf 16712081641)) (lf 3408159)) (node (node (lf 1315073083908046852) (lf 6862972514117985091624) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 50033618214931) (lf 828737101985349640) (lf 50033618214931) (lf 50033618214931)) (lf 13577380161132188991536) (lf 3359067))) (node (node (node (lf 92919001325703) (lf 878304193193394216) (lf 92919001325703) (lf 92919001325703)) (node (lf 130853629149350) (lf 1080966172667117626) (lf 130853629149350) (lf 130853629149350)) (node (lf 6510321741) (lf 111060607123476) (lf 6510321741) (lf 6510321741)) (lf 1153058410315284712)) (node (node (lf 88520417976457) (lf 1080983770423492698) (lf 88520417976457) (lf 88520417976457)) (node (lf 32439015923739) (lf 74773166325768) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 8560172046994641551398) (lf 7852630117) (lf 7852630117)) (lf 1153058960071049438)) (node (node (lf 483355) (lf 9298140877041540218896) (lf 483355) (lf 483355)) (node (lf 50033081294923) (lf 1044943972181205062) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 990899676335603772) (lf 16846250187) (lf 16846250187)) (lf 3162411)) (node (node (lf 15503515783) (lf 963862685006004264) (lf 15503515783) (lf 15503515783)) (node (lf 1744981) (lf 108860778528776) (lf 1744981) (lf 1744981)) (lf 16443662547) (lf 3178857))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 1134999473396219944) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734814781461) (lf 129751499767816) (lf 46734814781461) (lf 46734814781461)) (lf 16846315699)) (node (node (lf 92919001325701) (lf 927848736896958504) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941189333009) (lf 8855392020763685584954) (lf 26941189333009) (lf 26941189333009)) (node (lf 8389369933) (lf 127553281785876) (lf 8389369933) (lf 8389369933)) (lf 1153058410180968632)) (node (node (lf 1204243) (lf 1117015865977405536) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 891787499385962504) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 801734196187250730) (lf 6778560549) (lf 6778560549)) (lf 1056893)) (node (node (lf 12550627467) (lf 9298239956233342550032) (lf 12550627467) (lf 12550627467)) (node (lf 99740291179273090748661770) (lf 14966931530) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930667) (lf 990902974870536252) (lf 68727060930667) (lf 68727060930667)) (lf 3227955))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 8855419032465845207080) (lf 57727649128457) (lf 57727649128457)) (node (lf 1098999269653364932) (lf 76969840869388) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139104933028069)) (node (node (lf 10403029131) (lf 954858789453594670) (lf 10403029131) (lf 10403029131)) (node (lf 12550824083) (lf 1117009263874179148) (lf 12550824083) (lf 12550824083)) (node (lf 778319) (lf 111055640854564) (lf 778319) (lf 778319)) (lf 9298289549712696230074)) (node (node (lf 46730922074131) (lf 9150269686876188377104) (lf 46730922074131) (lf 46730922074131)) (node (lf 175930450870320) (lf 990873288258060308) (lf 175930450870320) (lf 175930450870320)) (node (lf 15638257831) (lf 120952453562416) (lf 15638257831) (lf 15638257831)) (lf 3195139)) (node (node (lf 221199) (lf 8264925054926368129048) (lf 221199) (lf 221199)) (node (lf 59929625468997) (lf 15839518828) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135039063399416036) (lf 8707908145663846449220) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (node (lf 10994736881380117200906) (lf 954858784151928878) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1794139) (lf 108861046964236) (lf 1794139) (lf 1794139)) (lf 7986798679)) (node (node (lf 1140973579) (lf 1080971125435793466) (lf 1140973579) (lf 1140973579)) (node (lf 12416508055) (lf 8043735292514105196622) (lf 12416508055) (lf 12416508055)) (node (lf 942181) (lf 1062957271447273508) (lf 942181) (lf 942181)) (lf 141304224653533)) (node (node (lf 14429659287) (lf 7895990169053459496976) (lf 14429659287) (lf 14429659287)) (node (lf 15369674949) (lf 1004410480452206634) (lf 15369674949) (lf 15369674949)) (node (lf 16175145191) (lf 990907372917112880) (lf 16175145191) (lf 16175145191)) (lf 3277077)) (node (node (lf 10805780625) (lf 8265069170114444247064) (lf 10805780625) (lf 10805780625)) (node (lf 1843407) (lf 74770817515528) (lf 1843407) (lf 1843407)) (node (lf 8855513644349823500462) (lf 129756465823826) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408207))) (node (node (node (lf 13356032135) (lf 83567984271384) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 8855419035764380090414) (lf 1433647) (lf 1433647)) (node (lf 53332555817037) (lf 9932505108) (lf 53332555817037) (lf 53332555817037)) (lf 13872528070710259515448)) (node (node (lf 26939175854093) (lf 1008919579315667022) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515673) (lf 9150593983432754987092) (lf 1515673) (lf 1515673)) (node (lf 1990891) (lf 891803990382477350) (lf 1990891) (lf 1990891)) (lf 14093889000144529899614)) (node (node (lf 84122774184073) (lf 1134986279256686608) (lf 84122774184073) (lf 84122774184073)) (node (lf 127008023109831) (lf 778300) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 107764488110136) (lf 1925227) (lf 1925227)) (lf 3195173)) (node (node (lf 1368103) (lf 8855220874082240544808) (lf 1368103) (lf 1368103)) (node (lf 102158438020456222074355730) (lf 1044909887320358920) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16175177961) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 9150512894450206359592) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327672045589) (lf 666609713080860684) (lf 64327672045589) (lf 64327672045589)) (lf 66528306159701)) (node (node (lf 10268844169) (lf 1008913530189774888) (lf 10268844169) (lf 10268844169)) (node (lf 62125695688721) (lf 9150593969139103825978) (lf 62125695688721) (lf 62125695688721)) (node (lf 139103053766869) (lf 91262686642212) (lf 139103053766869) (lf 139103053766869)) (lf 8389615707)) (node (node (lf 5570256915) (lf 1135039060579942512) (lf 5570256915) (lf 5570256915)) (node (lf 137451504287914) (lf 14966390792) (lf 137451504287914) (lf 137451504287914)) (node (lf 16443613413) (lf 882803388063301680) (lf 16443613413) (lf 16443613413)) (lf 8657969249)) (node (node (lf 4093861909) (lf 756688305382555672) (lf 4093861909) (lf 4093861909)) (node (lf 129207314768011) (lf 14093639762) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429788193594314408036) (lf 15838576700) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506491))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160359) (lf 9150593959243499175976) (lf 128105521160359) (lf 128105521160359)) (node (lf 1098999269653250196) (lf 990868890009862156) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16712114405)) (node (node (lf 13624270987) (lf 1080971124630487086) (lf 13624270987) (lf 13624270987)) (node (lf 16443187379) (lf 1135024762163740748) (lf 16443187379) (lf 16443187379)) (node (lf 1827023) (lf 129749620228132) (lf 1827023) (lf 1827023)) (lf 68727329366077)) (node (node (lf 10182981044251920580612) (lf 756683907336044560) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 614467) (lf 122607492284452) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 945863679390810160) (lf 16577781927) (lf 16577781927)) (lf 3293443)) (node (node (lf 1288081172219478030) (lf 837753098675372056) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 12249052438445024641036) (lf 1099000919389798492) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584211023) (lf 115462009143366) (lf 7584211023) (lf 7584211023)) (lf 3162439))) (node (node (node (lf 1543577607) (lf 783715955024183312) (lf 1543577607) (lf 1543577607)) (node (lf 12550758539) (lf 1080959575597350958) (lf 12550758539) (lf 12550758539)) (node (lf 104576584825608357357895706) (lf 115458116829196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2040055)) (node (node (lf 5301985295) (lf 116559171977292) (lf 5301985295) (lf 5301985295)) (node (lf 16577355927) (lf 9298113889528636407886) (lf 16577355927) (lf 16577355927)) (node (lf 942147) (lf 1044946171204288548) (lf 942147) (lf 942147)) (lf 1153060609606975708)) (node (node (lf 14429642887) (lf 9297942718657935556624) (lf 14429642887) (lf 14429642887)) (node (lf 47834057990151) (lf 122607894986800) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257833) (lf 16375513136) (lf 15638257833) (lf 15638257833)) (lf 3490073)) (node (node (lf 303139) (lf 9298113859841822457880) (lf 303139) (lf 303139)) (node (lf 1974497) (lf 1044909887320260616) (lf 1974497) (lf 1974497)) (node (lf 62129856913457) (lf 134155183489116) (lf 62129856913457) (lf 62129856913457)) (lf 3195219))) (node (node (node (lf 13745036271621) (lf 963859940656201752) (lf 13745036271621) (lf 13745036271621)) (node (lf 11142049619144025096206) (lf 9150666020136072118318) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 68725718605901) (lf 9932603412) (lf 68725718605901) (lf 68725718605901)) (lf 136905775554793)) (node (node (lf 1224988445433233416) (lf 981901280086278228) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16711622809) (lf 8855446081551400173658) (lf 16711622809) (lf 16711622809)) (node (lf 1990819) (lf 801731997163995174) (lf 1990819) (lf 1990819)) (lf 2105567)) (node (node (lf 101715094446217) (lf 8265096187314162008080) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630345) (lf 13154115652) (lf 1630345) (lf 1630345)) (node (lf 7181262891) (lf 115461069619256) (lf 7181262891) (lf 7181262891)) (lf 3326245)) (node (node (lf 96218610196615) (lf 7822257249148155150376) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605361377491) (lf 8560117987306438590472) (lf 133605361377491) (lf 133605361377491)) (lf 1990771) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (node (lf 31339370061861) (lf 8855392010868080934952) (lf 31339370061861) (lf 31339370061861)) (node (lf 121510330785941) (lf 8707529812508821061644) (lf 121510330785941) (lf 121510330785941)) (lf 13724936101522781798484)) (node (node (lf 1138699) (lf 1116999921246863400) (lf 1138699) (lf 1138699)) (node (lf 7583703057) (lf 954876376337989708) (lf 7583703057) (lf 7583703057)) (node (lf 1135030266232520916) (lf 909818389160312868) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16980599019)) (node (node (lf 12013707411) (lf 6862873421732043227152) (lf 12013707411) (lf 12013707411)) (node (lf 499771) (lf 122604942032908) (lf 499771) (lf 499771)) (node (lf 1892455) (lf 12348489776) (lf 1892455) (lf 1892455)) (lf 17249050865)) (node (node (lf 6241624085) (lf 8264898033328603856920) (lf 6241624085) (lf 6241624085)) (node (lf 1053962173196812426) (lf 1044950569250971730) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788193594314358860) (lf 108864805060676) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (node (lf 127555698237606) (lf 9298275998224501112872) (lf 127555698237606) (lf 127555698237606)) (node (lf 12618104422856248573974) (lf 101164465455116) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980549845)) (node (node (lf 1155085) (lf 1116999921649516590) (lf 1155085) (lf 1155085)) (node (lf 16376070322) (lf 1135026961187029068) (lf 16376070322) (lf 16376070322)) (node (lf 1585337444088922204) (lf 12348489764) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 114852675792889672658288700)) (node (node (lf 14295441557) (lf 8043537100045640073232) (lf 14295441557) (lf 14295441557)) (node (lf 1663171) (lf 122609640030244) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 1062957271447273520) (lf 66528037642343) (lf 66528037642343)) (lf 3211529)) (node (node (lf 1826977) (lf 954846689524023320) (lf 1826977) (lf 1826977)) (node (lf 12322920488879339945998) (lf 7231754255613330292744) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194343) (lf 134153707094086) (lf 16175194343) (lf 16175194343)) (lf 3293511))) (node (node (node (lf 9597689991) (lf 1008913528579162128) (lf 9597689991) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 8265069182209072152622) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003542139083) (lf 134149814779916) (lf 138003542139083) (lf 138003542139083)) (lf 2023655)) (node (node (lf 11745222795) (lf 123156241842252) (lf 11745222795) (lf 11745222795)) (node (lf 135252279607446) (lf 8855446074954330406990) (lf 135252279607446) (lf 135252279607446)) (node (lf 1925349) (lf 15838576676) (lf 1925349) (lf 1925349)) (lf 1056887)) (node (node (lf 31337759301653) (lf 9150422809263519252496) (lf 31337759301653) (lf 31337759301653)) (node (lf 12027736546106338197510) (lf 778288) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016101) (lf 7748515314347014651954) (lf 16712016101) (lf 16712016101)) (lf 3490077)) (node (node (lf 1368227) (lf 9150666008041444212760) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 91268592222216) (lf 1728595) (lf 1728595)) (lf 13577312605488510992432) (lf 3359063))) (node (node (node (lf 84122371432583) (lf 783718705078321192) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403384971431) (lf 954865381221695546) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057749) (lf 8117450179329202356244) (lf 68725987057749) (lf 68725987057749)) (lf 141303956283577)) (node (node (lf 79724190736521) (lf 1080981571400237142) (lf 79724190736521) (lf 79724190736521)) (node (lf 136901614182553) (lf 9298276029010826690656) (lf 136901614182553) (lf 136901614182553)) (node (lf 7852597349) (lf 11140562982) (lf 7852597349) (lf 7852597349)) (lf 2023663)) (node (node (lf 828746454143238280) (lf 8855401004873196158992) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1908873) (lf 1099000917779185732) (lf 1908873) (lf 1908873)) (node (lf 15906726059) (lf 134152767569976) (lf 15906726059) (lf 15906726059)) (lf 3309863)) (node (node (lf 127004935774343) (lf 9297996775047603634216) (lf 127004935774343) (lf 127004935774343)) (node (lf 8929188018558074372242) (lf 1044909887320457224) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7718199347) (lf 3195235)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 8265105207707556298792) (lf 57728185999397) (lf 57728185999397)) (node (lf 134705007206597) (lf 9395535884) (lf 134705007206597) (lf 134705007206597)) (lf 16712114419)) (node (node (lf 5033287691) (lf 95662612267043) (lf 5033287691) (lf 5033287691)) (node (lf 11289920815357025861650) (lf 963886874261880908) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1826911) (lf 11408850980) (lf 1826911) (lf 1826911)) (lf 16846315707)) (node (node (lf 12013756563) (lf 7895891089861657165840) (lf 12013756563) (lf 12013756563)) (node (lf 4094107697) (lf 81370236190740) (lf 4094107697) (lf 4094107697)) (node (lf 6912794663) (lf 107756703416368) (lf 6912794663) (lf 6912794663)) (lf 17248952545)) (node (node (lf 1279072875734843412) (lf 6862972505321892069400) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 42336231399437) (lf 14967079004) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091621) (lf 127556503011396) (lf 139104396091621) (lf 139104396091621)) (lf 3522881))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 127555698237576) (lf 8855274920576303972398) (lf 127555698237576) (lf 127555698237576)) (node (lf 999917328870719638) (lf 7453367388276404027404) (lf 999917328870719638) (lf 999917328870719638)) (lf 8121147507)) (node (node (lf 9887797105876965343236) (lf 102259682205754) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16376070292) (lf 1117024657037197388) (lf 16376070292) (lf 16376070292)) (node (lf 17248821409) (lf 120952453562404) (lf 17248821409) (lf 17248821409)) (lf 139105067245789)) (node (node (lf 5838675991) (lf 9297915697060171284496) (lf 5838675991) (lf 5838675991)) (node (lf 11953868503918561476612) (lf 134155384815652) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282196222757368004648) (lf 990902974870536240) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3375377)) (node (node (lf 1237135) (lf 1080947480969445400) (lf 1237135) (lf 1237135)) (node (lf 13893197967) (lf 81372987424776) (lf 13893197967) (lf 13893197967)) (node (lf 16040943791) (lf 129755928952906) (lf 16040943791) (lf 16040943791)) (lf 3293515))) (node (node (node (lf 11208351879) (lf 1135014318145765392) (lf 11208351879) (lf 11208351879)) (node (lf 15839084684) (lf 8855392014166615818286) (lf 15839084684) (lf 15839084684)) (node (lf 9224371956933029675162) (lf 93468420816916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926621122665)) (node (node (lf 13892968591) (lf 136352529055820) (lf 13892968591) (lf 13892968591)) (node (lf 8120639529) (lf 8265123246295321624660) (lf 8120639529) (lf 8120639529)) (node (lf 1925351) (lf 1099008059235991588) (lf 1925351) (lf 1925351)) (lf 1007727)) (node (node (lf 1261021641035644936) (lf 981863889644388368) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 13893165191) (lf 11946156082) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803241) (lf 12348522552) (lf 136905372803241) (lf 136905372803241)) (lf 3440927)) (node (node (lf 1315106069458231330) (lf 783718699239850024) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 102158438020456222141603906) (lf 74770817613832) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 132507192107241) (lf 3391835))) (node (node (node (lf 10268778631) (lf 92364077334563) (lf 10268778631) (lf 10268778631)) (node (lf 130853629149326) (lf 1116994970222952506) (lf 130853629149326) (lf 130853629149326)) (node (lf 8389402717) (lf 8117477200926966628372) (lf 8389402717) (lf 8389402717)) (lf 9445854497302812360888)) (node (node (lf 9731940489) (lf 1117012567442522202) (lf 9731940489) (lf 9731940489)) (node (lf 67623924949035) (lf 122604673597448) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 8560199068592405823526) (lf 7315693637) (lf 7315693637)) (lf 2105473)) (node (node (lf 745499) (lf 8855446040869469945872) (lf 745499) (lf 745499)) (node (lf 43435877294091) (lf 1062958370959122502) (lf 43435877294091) (lf 43435877294091)) (node (lf 16846250155) (lf 1044942872669356092) (lf 16846250155) (lf 16846250155)) (lf 3244331)) (node (node (lf 8486285992611741450374) (lf 981877083783921704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995625029) (lf 111059801817096) (lf 51132995625029) (lf 51132995625029)) (lf 16443662515) (lf 3211625))))) (node (node (node (node (node (lf 155659) (lf 3342701) (lf 155659) (lf 155659)) (node (lf 57727112241189) (lf 8043708250025619996712) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327135158293) (lf 134149546344456) (lf 64327135158293) (lf 64327135158293)) (lf 16309182643)) (node (node (lf 10268778629) (lf 954855490918711336) (lf 10268778629) (lf 10268778629)) (node (lf 62125695688745) (lf 9150539925943575281722) (lf 62125695688745) (lf 62125695688745)) (node (lf 105181121531399715726983244) (lf 129752305074196) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 2056315)) (node (node (lf 1543675923) (lf 1135030262339436640) (lf 1543675923) (lf 1543675923)) (node (lf 138001260109995) (lf 945830694914506760) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 101166478721066) (lf 15906709733) (lf 15906709733)) (lf 8658034801)) (node (node (lf 14698111115) (lf 9298275985030361579536) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233316286277107722) (lf 1004423676739420234) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930661) (lf 1062960569982206012) (lf 68727060930661) (lf 68727060930661)) (lf 3309875))) (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 9150566937645734903848) (lf 57728185999369) (lf 57728185999369)) (node (lf 990909030104334484) (lf 882782497342357516) (lf 990909030104334484) (lf 990909030104334484)) (lf 139104933028053)) (node (node (lf 11476770955) (lf 981880387217866798) (lf 11476770955) (lf 11476770955)) (node (lf 16308986035) (lf 1135023662652096588) (lf 16308986035) (lf 16308986035)) (node (lf 1843423) (lf 393252) (lf 1843423) (lf 1843423)) (lf 2072701)) (node (node (lf 5704425491) (lf 9297843639466133225488) (lf 5704425491) (lf 5704425491)) (node (lf 175930450837552) (lf 1062930883168428052) (lf 175930450837552) (lf 175930450837552)) (node (lf 16040911047) (lf 127550328635440) (lf 16040911047) (lf 16040911047)) (lf 3219847)) (node (node (lf 778267) (lf 8855220865286147522584) (lf 778267) (lf 778267)) (node (lf 51132458639373) (lf 16375513183) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 9003056050843736145988) (lf 1957999) (lf 1957999)) (lf 3260741))) (node (node (node (lf 13221666949) (lf 13086851107) (lf 13221666949) (lf 13221666949)) (node (lf 12550791339) (lf 963865983540887598) (lf 12550791339) (lf 12550791339)) (node (lf 51133398278219) (lf 111060070252556) (lf 51133398278219) (lf 51133398278219)) (lf 16712130803)) (node (node (lf 1140973575) (lf 1116999922454822970) (lf 1140973575) (lf 1140973575)) (node (lf 16577405095) (lf 8265096221399022469198) (lf 16577405095) (lf 16577405095)) (node (lf 876647) (lf 1098986069003108388) (lf 876647) (lf 876647)) (lf 139104664527069)) (node (node (lf 1237139) (lf 8264925050528321617936) (lf 1237139) (lf 1237139)) (node (lf 14295801989) (lf 945849386612178986) (lf 14295801989) (lf 14295801989)) (node (lf 132506789404841) (lf 14764703792) (lf 132506789404841) (lf 132506789404841)) (lf 3293461)) (node (node (lf 15100813465) (lf 9298086838244058185752) (lf 15100813465) (lf 15100813465)) (node (lf 1974479) (lf 882780298319003656) (lf 1974479) (lf 1974479)) (node (lf 1974385) (lf 134154512400466) (lf 1974385) (lf 1974385)) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 89620398833688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189349415) (lf 8855446057362144362542) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725987057755) (lf 990873288056373268) (lf 68725987057755) (lf 68725987057755)) (lf 13872496543863466164280)) (node (node (lf 26939175854089) (lf 1080977173353726030) (lf 26939175854089) (lf 26939175854089)) (node (lf 2039993) (lf 9298167936022699835476) (lf 2039993) (lf 2039993)) (node (lf 1925315) (lf 11140464678) (lf 1925315) (lf 1925315)) (lf 2105595)) (node (node (lf 101715094462613) (lf 7896134284241535614992) (lf 101715094462613) (lf 101715094462613)) (node (lf 8486466157489704943750) (lf 1004411581708681284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 8560172056890246201400) (lf 7315742795) (lf 7315742795)) (lf 3227941)) (node (node (lf 88859811084653856798556166) (lf 9150368779262130241576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410953392339) (lf 1062924286098276360) (lf 120410953392339) (lf 120410953392339)) (lf 17248952557) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 9298086847040151207976) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327135043605) (lf 7231790286609372577804) (lf 64327135043605) (lf 64327135043605)) (lf 68727597867093)) (node (node (lf 11342585993) (lf 1080971124227833896) (lf 11342585993) (lf 11342585993)) (node (lf 3288670225) (lf 9298167921729048674362) (lf 3288670225) (lf 3288670225)) (node (lf 139103322218709) (lf 828753594659684388) (lf 139103322218709) (lf 139103322218709)) (lf 8389615675)) (node (node (lf 5570453523) (lf 1135043458626453624) (lf 5570453523) (lf 5570453523)) (node (lf 137451504287898) (lf 990866691188293640) (lf 137451504287898) (lf 137451504287898)) (node (lf 15906676933) (lf 11945787440) (lf 15906676933) (lf 15906676933)) (lf 1056881)) (node (node (lf 6241624091) (lf 7600815246673852039192) (lf 6241624091) (lf 6241624091)) (node (lf 1053962173398212802) (lf 14966997074) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429734148749317144652) (lf 16375513148) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3522875))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 9298167911833444024360) (lf 128104447402121) (lf 128104447402121)) (node (lf 1761367) (lf 1044912086343614476) (lf 1761367) (lf 1761367)) (lf 16712114389)) (node (node (lf 11476885643) (lf 1116988373152940067) (lf 11476885643) (lf 11476885643)) (node (lf 16443138197) (lf 1008926169741606988) (lf 16443138197) (lf 16443138197)) (node (lf 1843297) (lf 134148203610148) (lf 1843297) (lf 1843297)) (lf 68726792364093)) (node (node (lf 10268876947) (lf 7600815242275805528080) (lf 10268876947) (lf 10268876947)) (node (lf 680003) (lf 122608700391460) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 13153894448) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 1319067) (lf 8855274908481676066840) (lf 1319067) (lf 1319067)) (node (lf 12249124504285601103884) (lf 1062977062656868447) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584210991) (lf 120959567364166) (lf 7584210991) (lf 7584210991)) (lf 3211591))) (node (node (node (lf 2617319431) (lf 878297594512916496) (lf 2617319431) (lf 2617319431)) (node (lf 15772115115) (lf 1116988373153185838) (lf 15772115115) (lf 15772115115)) (node (lf 121510733439179) (lf 120955675049996) (lf 121510733439179) (lf 121510733439179)) (lf 16577880279)) (node (node (lf 9731956875) (lf 116561319460940) (lf 9731956875) (lf 9731956875)) (node (lf 101167016493206) (lf 8265105228598277226574) (lf 101167016493206) (lf 101167016493206)) (node (lf 942115) (lf 14093533220) (lf 942115) (lf 942115)) (lf 1153060609606910172)) (node (node (lf 1761431) (lf 837748700628860944) (lf 1761431) (lf 1761431)) (node (lf 56630687883271) (lf 122608700391472) (lf 56630687883271) (lf 56630687883271)) (node (lf 136905372803301) (lf 1044956066809086000) (lf 136905372803301) (lf 136905372803301)) (lf 3375389)) (node (node (lf 319523) (lf 8855446045267516456984) (lf 319523) (lf 319523)) (node (lf 1843345) (lf 1062924286098178056) (lf 1843345) (lf 1843345)) (node (lf 62129722695729) (lf 129757942218856) (lf 62129722695729) (lf 62129722695729)) (lf 3277139))) (node (node (node (lf 22541666230281) (lf 963877532842246168) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328842871013457934) (lf 9298239972726016966702) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 6241869901) (lf 990873288056471572) (lf 6241869901) (lf 6241869901)) (lf 136905775554745)) (node (node (lf 1225005488064806924) (lf 1008922875703066708) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 12416524441) (lf 9298167939321234718810) (lf 12416524441) (lf 12416524441)) (node (lf 8929278100447367282850) (lf 101166210285606) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2056439)) (node (node (lf 6789122479188201341064) (lf 8855391997673941401616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1908933) (lf 14966882372) (lf 1908933) (lf 1908933)) (node (lf 16040960235) (lf 120958627840056) (lf 16040960235) (lf 16040960235)) (lf 3162407)) (node (node (lf 127005338443943) (lf 8264979106917989695528) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605092909203) (lf 882780298319200264) (lf 133605092909203) (lf 133605092909203)) (lf 7852679251) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 9150539916047970631720) (lf 26940786647049) (lf 26940786647049)) (node (lf 134704470319301) (lf 747674506507878412) (lf 134704470319301) (lf 134704470319301)) (lf 13724936103172250566740)) (node (node (lf 1812045835) (lf 1134999476013858856) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 963883575726948428) (lf 1466419) (lf 1466419)) (node (lf 138553499295962) (lf 11140382756) (lf 138553499295962) (lf 138553499295962)) (lf 16980599003)) (node (node (lf 14161191059) (lf 684626313297985552) (lf 14161191059) (lf 14161191059)) (node (lf 8389107771) (lf 1004410478438940684) (lf 8389107771) (lf 8389107771)) (node (lf 7986815079) (lf 990893079265738800) (lf 7986815079) (lf 7986815079)) (lf 17249050849)) (node (node (lf 6241624077) (lf 8855193843688383250456) (lf 6241624077) (lf 6241624077)) (node (lf 8634058124478159274122) (lf 1062964968028889170) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091627) (lf 111063828348996) (lf 139104396091627) (lf 139104396091627)) (lf 3440961))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 127554691580040) (lf 837765193303277614) (lf 127554691580040) (lf 127554691580040)) (node (lf 135804116164807) (lf 882782497342455820) (lf 135804116164807) (lf 135804116164807)) (lf 16443547861)) (node (node (lf 1140957189) (lf 1135002774548742190) (lf 1140957189) (lf 1140957189)) (node (lf 134152768077972) (lf 1080987063388209228) (lf 134152768077972) (lf 134152768077972)) (node (lf 193522637217886) (lf 1044936275599491108) (lf 193522637217886) (lf 193522637217886)) (lf 114852675792889672121417788)) (node (node (lf 14295408773) (lf 8264898028930557345808) (lf 14295408773) (lf 14295408773)) (node (lf 1728707) (lf 778276) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 1098986069003108400) (lf 66528037642341) (lf 66528037642341)) (lf 3293449)) (node (node (lf 1269911) (lf 963853888912982040) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339913230) (lf 76974940848136) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194319) (lf 115462277578826) (lf 16175194319) (lf 16175194319)) (lf 3342663))) (node (node (node (lf 10134560903) (lf 1080971122617221136) (lf 10134560903) (lf 10134560903)) (node (lf 15906201741) (lf 9150512897748741242926) (lf 15906201741) (lf 15906201741)) (node (lf 121510733373595) (lf 8707854071681992327180) (lf 121510733373595) (lf 121510733373595)) (lf 2023639)) (node (node (lf 13892706443) (lf 123158389325900) (lf 13892706443) (lf 13892706443)) (node (lf 135251876954262) (lf 9150593980134220103758) (lf 135251876954262) (lf 135251876954262)) (node (lf 1990885) (lf 16375513124) (lf 1990885) (lf 1990885)) (lf 1056879)) (node (node (lf 31337759301641) (lf 9297996761853464100880) (lf 31337759301641) (lf 31337759301641)) (node (lf 12027736550504384708614) (lf 1826864) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835899561) (lf 107764085456946) (lf 136904835899561) (lf 136904835899561)) (lf 3522845)) (node (node (lf 1400995) (lf 9298239960631389061144) (lf 1400995) (lf 1400995)) (node (lf 50033618231379) (lf 8117315064743311228936) (lf 50033618231379) (lf 50033618231379)) (lf 13577380161132323242032) (lf 3424599))) (node (node (node (lf 92918464454791) (lf 878297596123529256) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403384938639) (lf 963872580610654266) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510321749) (lf 8707745989688981749780) (lf 6510321749) (lf 6510321749)) (lf 136905641238713)) (node (node (lf 9731956877) (lf 1135024766928781398) (lf 9731956877) (lf 9731956877)) (node (lf 1531963) (lf 9298276037806919712880) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 990883183661121574) (lf 7047258181) (lf 7047258181)) (lf 2023647)) (node (node (lf 828750302635278472) (lf 8265123208911926280208) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 127556637982856) (lf 13288333382) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943819) (lf 909834881834975292) (lf 16040943819) (lf 16040943819)) (lf 3326247)) (node (node (lf 11745419399) (lf 927833887450169384) (lf 11745419399) (lf 11745419399)) (node (lf 8929206032956583854226) (lf 107761266884616) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577896691) (lf 3309923)))) (node (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 8855401018067335692328) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510330671253) (lf 1044912086343516172) (lf 121510330671253) (lf 121510330671253)) (lf 139104664576213)) (node (node (lf 5033385995) (lf 95668450983982) (lf 5033385995) (lf 5033385995)) (node (lf 1532083) (lf 981901273039798348) (lf 1532083) (lf 1532083)) (node (lf 794719) (lf 101158828245028) (lf 794719) (lf 794719)) (lf 16846250203)) (node (node (lf 14161240211) (lf 8043465042451602014224) (lf 14161240211) (lf 14161240211)) (node (lf 175925887434800) (lf 909808494965243924) (lf 175925887434800) (lf 175925887434800)) (node (lf 16040927463) (lf 108856349261872) (lf 16040927463) (lf 16040927463)) (lf 1157563659344281824)) (node (node (lf 1279072875734843404) (lf 783709903146827800) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 59929625469003) (lf 15570108511) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175177957) (lf 129755526299716) (lf 16175177957) (lf 16175177957)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 9150422825756193669166) (lf 1400875) (lf 1400875)) (node (lf 1108007568553951382) (lf 107761535320076) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8121147495)) (node (node (lf 9731940491) (lf 1008908582051905594) (lf 9731940491) (lf 9731940491)) (node (lf 12416606375) (lf 1135039055815114828) (lf 12416606375) (lf 12416606375)) (node (lf 1153045214564941984) (lf 127550328635428) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 139105067180253)) (node (node (lf 10268893331) (lf 6862972500923845558288) (lf 10268893331) (lf 10268893331)) (node (lf 11953940561512599404548) (lf 1004410480183771174) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860044840) (lf 1044946171204288560) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3457297)) (node (node (lf 1826967) (lf 1116976278525280280) (lf 1826967) (lf 1826967)) (node (lf 16040714439) (lf 747672307484622856) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 134153975529546) (lf 16040911055) (lf 16040911055)) (lf 3375437))) (node (node (node (lf 13355835527) (lf 756694357796782104) (lf 13355835527) (lf 13355835527)) (node (lf 15839084684) (lf 9150539919346505515054) (lf 15839084684) (lf 15839084684)) (node (lf 9224371956933029609626) (lf 882786895388868628) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 66528306077753)) (node (node (lf 7600842263877932630150) (lf 138551552344140) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639513) (lf 8855419056655101018196) (lf 8120639513) (lf 8120639513)) (node (lf 1990887) (lf 828753594659766310) (lf 1990887) (lf 1990887)) (lf 1007711)) (node (node (lf 1261038683667218452) (lf 1008885487811264528) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 15503909063) (lf 14966734898) (lf 15503909063) (lf 15503909063)) (node (lf 16175145129) (lf 990893079265771576) (lf 16175145129) (lf 16175145129)) (lf 3473695)) (node (node (lf 10773348921001831055364) (lf 7600842277067709333544) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102157552558725185994768402) (lf 882780298319101960) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16175194349) (lf 3490139))) (node (node (node (lf 11342520455) (lf 92369916100648) (lf 11342520455) (lf 11342520455)) (node (lf 130853629116558) (lf 1135009369000869946) (lf 130853629116558) (lf 130853629116558)) (node (lf 68725718556749) (lf 8707773011286746021908) (lf 68725718556749) (lf 68725718556749)) (lf 1153058410315284664)) (node (node (lf 10805715085) (lf 1080987066810892384) (lf 10805715085) (lf 10805715085)) (node (lf 11584825526706189451290) (lf 74773166424072) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 7315693605) (lf 127554489745446) (lf 7315693605) (lf 7315693605)) (lf 8658067577)) (node (node (lf 6107389979) (lf 9150593946049359642640) (lf 6107389979) (lf 6107389979)) (node (lf 50032947060747) (lf 945866978798223434) (lf 50032947060747) (lf 50032947060747)) (node (lf 15772246187) (lf 1062957271447273532) (lf 15772246187) (lf 15772246187)) (lf 3309867)) (node (node (lf 1384489) (lf 1008898681950797864) (lf 1384489) (lf 1384489)) (node (lf 64327672045651) (lf 115457848393736) (lf 64327672045651) (lf 64327672045651)) (lf 16577880275) (lf 3309929))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 8265069178910537269288) (lf 31339370061863) (lf 31339370061863)) (node (lf 64327672045637) (lf 8560280116893024223240) (lf 64327672045637) (lf 64327672045637)) (lf 9224480056519836713138)) (node (node (lf 11342520453) (lf 963877533915988008) (lf 11342520453) (lf 11342520453)) (node (lf 3288719377) (lf 9298113878533520130106) (lf 3288719377) (lf 3288719377)) (node (lf 123709890978005) (lf 134150351650836) (lf 123709890978005) (lf 123709890978005)) (lf 8389615731)) (node (node (lf 3422724115) (lf 1135030264486920288) (lf 3422724115) (lf 3422724115)) (node (lf 138001260044443) (lf 1004418174752014344) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443580645) (lf 107763548586026) (lf 16443580645) (lf 16443580645)) (lf 8658034785)) (node (node (lf 14698373275) (lf 6420223625954293252120) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233317385788735498) (lf 1062960569982378058) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722662989) (lf 14764703804) (lf 62129722662989) (lf 62129722662989)) (lf 3359035))) (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 89464347826477860678582308) (lf 9298140890235679752232) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1098999269653364884) (lf 909804095509233676) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980582645)) (node (node (lf 13624254603) (lf 1008901984982138926) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 1008923970718318668) (lf 16308920467) (lf 16308920467)) (node (lf 1827035) (lf 120952453464100) (lf 1827035) (lf 1827035)) (lf 68727732084845)) (node (node (lf 1677893637) (lf 6420223621556246741008) (lf 1677893637) (lf 1677893637)) (node (lf 565315) (lf 6375735332) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 129749620326448) (lf 16040911015) (lf 16040911015)) (lf 3252619)) (node (node (lf 188431) (lf 9150368770466037219352) (lf 188431) (lf 188431)) (node (lf 59928551661581) (lf 16376389748) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211051) (lf 9003074065242245660740) (lf 7584211051) (lf 7584211051)) (lf 3293509))) (node (node (node (lf 882786900221427845) (lf 878285499884830736) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11745452171) (lf 981880382318805038) (lf 11745452171) (lf 11745452171)) (node (lf 67626072694859) (lf 8117477196528920117260) (lf 67626072694859) (lf 67626072694859)) (lf 16712130791)) (node (node (lf 3154255887) (lf 1135009371618508858) (lf 3154255887) (lf 3154255887)) (node (lf 12013854871) (lf 8855392031758801862734) (lf 12013854871) (lf 12013854871)) (node (lf 942183) (lf 13288128548) (lf 942183) (lf 942183)) (lf 9445872513900345131228)) (node (node (lf 14429642899) (lf 8855220860888101011472) (lf 14429642899) (lf 14429642899)) (node (lf 1026937276495052932) (lf 11409285162) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712016103) (lf 15570108464) (lf 16712016103) (lf 16712016103)) (lf 3326229)) (node (node (lf 15100813457) (lf 8855392002071987912728) (lf 15100813457) (lf 15100813457)) (node (lf 1695889) (lf 9127100424) (lf 1695889) (lf 1695889)) (node (lf 62129856946281) (lf 127558113624156) (lf 62129856946281) (lf 62129856946281)) (lf 3490127))) (node (node (node (lf 1122313) (lf 83567984533528) (lf 1122313) (lf 1122313)) (node (lf 26941189349391) (lf 9150593962542034059310) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510321755) (lf 97866467393556) (lf 6510321755) (lf 6510321755)) (lf 13872528070710259417144)) (node (node (lf 26939175837705) (lf 1117005970372755534) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416524441) (lf 9150666041026793046100) (lf 12416524441) (lf 12416524441)) (node (lf 1925283) (lf 990883183661023270) (lf 1925283) (lf 1925283)) (lf 2105591)) (node (node (lf 88520954912905) (lf 8265069165716397735952) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630405) (lf 1004413780731969604) (lf 1630405) (lf 1630405)) (node (lf 7315742763) (lf 108863999754296) (lf 7315742763) (lf 7315742763)) (lf 3260709)) (node (node (lf 10847144904496058220550) (lf 9297942731852075089960) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 133605092925651) (lf 828737102253850632) (lf 133605092925651) (lf 133605092925651)) (lf 17248952553) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 8043735271623384268840) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510330785989) (lf 7453151215494289850380) (lf 121510330785989) (lf 121510330785989)) (lf 66528306045013)) (node (node (lf 11342651529) (lf 1116985074618007587) (lf 11342651529) (lf 11342651529)) (node (lf 7583703081) (lf 9298239979323086733370) (lf 7583703081) (lf 7583703081)) (node (lf 1135030266232520916) (lf 91263491948580) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8255135803)) (node (node (lf 10134659219) (lf 6198790635077291409424) (lf 10134659219) (lf 10134659219)) (node (lf 137451504222362) (lf 1044909887320743944) (lf 137451504222362) (lf 137451504222362)) (node (lf 16443547845) (lf 101159096746032) (lf 16443547845) (lf 16443547845)) (lf 1056865)) (node (node (lf 4093812749) (lf 7822176175558769311768) (lf 4093812749) (lf 4093812749)) (node (lf 981897982089117834) (lf 990907373118521426) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788193594314408012) (lf 1044956066809086012) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160329) (lf 9150666016837537234984) (lf 128105521160329) (lf 128105521160329)) (node (lf 47834326425623) (lf 1062926485121531916) (lf 47834326425623) (lf 47834326425623)) (lf 139104664461525)) (node (node (lf 13624369291) (lf 1116988376039227438) (lf 13624369291) (lf 13624369291)) (node (lf 16443187349) (lf 1080983764853276748) (lf 16443187349) (lf 16443187349)) (node (lf 1585337444088922204) (lf 11945787428) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 114852675792889672658419804)) (node (node (lf 14295408787) (lf 7822176171160722800656) (lf 14295408787) (lf 14295408787)) (node (lf 1614019) (lf 111057050353700) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 990899676335603760) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3350935)) (node (node (lf 1319063) (lf 9297996766251510611992) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 5460866824533992112136) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 127556637229126) (lf 7449731119) (lf 7449731119)) (lf 3227975))) (node (node (node (lf 4764803079) (lf 107212048007184) (lf 4764803079) (lf 4764803079)) (node (lf 15771984011) (lf 1135002771931103278) (lf 15771984011) (lf 15771984011)) (node (lf 138003542139091) (lf 127552744914956) (lf 138003542139091) (lf 138003542139091)) (lf 2023667)) (node (node (lf 9731956871) (lf 117660831105100) (lf 9731956871) (lf 9731956871)) (node (lf 135252279705766) (lf 9298122896727891165262) (lf 135252279705766) (lf 135252279705766)) (node (lf 106994141370981130044981282) (lf 14764703780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1139548161054703836)) (node (node (lf 1253401) (lf 8264979093723850162192) (lf 1253401) (lf 1253401)) (node (lf 12027736550504854511682) (lf 111057050353712) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145189) (lf 1062970465587003440) (lf 16175145189) (lf 16175145189)) (lf 3391773)) (node (node (lf 352291) (lf 9150593950447406153752) (lf 352291) (lf 352291)) (node (lf 1974417) (lf 6789149491433807593480) (lf 1974417) (lf 1974417)) (node (lf 13577380161132323242088) (lf 134155988795496) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3293523))) (node (node (node (lf 9740061023700435124228) (lf 1080971123154092056) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328842871013425166) (lf 9298276001523035996206) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8389369947) (lf 7453367392674450538516) (lf 8389369947) (lf 8389369947)) (lf 136905775456441)) (node (node (lf 1225005488064806920) (lf 981902379597906006) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 16711622825) (lf 9150666047623862812768) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 8560118003799113007142) (lf 1876069) (lf 1876069)) (lf 2056431)) (node (node (lf 720660063086346376) (lf 9298113855443775946768) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1613961) (lf 1062957271447494724) (lf 1613961) (lf 1613961)) (node (lf 16846266603) (lf 127555697705016) (lf 16846266603) (lf 16846266603)) (lf 3211559)) (node (node (lf 11342766215) (lf 8855274917277769089064) (lf 11342766215) (lf 11342766215)) (node (lf 8929206034056162730178) (lf 9127297032) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 7852679219) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 9298113868637915480104) (lf 57727649128485) (lf 57727649128485)) (node (lf 117112149942421) (lf 76969035464716) (lf 117112149942421) (lf 117112149942421)) (lf 139104933028083)) (node (node (lf 2885787659) (lf 1135014319756378152) (lf 2885787659) (lf 2885787659)) (node (lf 1378164162030886946) (lf 981897974504865868) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 138553297944788) (lf 990883183660941348) (lf 138553297944788) (lf 138553297944788)) (lf 16980598971)) (node (node (lf 12013723795) (lf 7600743184681767469072) (lf 12013723795) (lf 12013723795)) (node (lf 8389107771) (lf 9396019212) (lf 8389107771) (lf 8389107771)) (node (lf 7047274567) (lf 1044936275599491120) (lf 7047274567) (lf 7047274567)) (lf 17249018097)) (node (node (lf 1279055281267048460) (lf 9150341748868272947224) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 51132458688581) (lf 1099000918718709842) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177963) (lf 115461874925636) (lf 16175177963) (lf 16175177963)) (lf 3473729))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962468488) (lf 7822257252446690033710) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 118211661586583) (lf 9395732492) (lf 118211661586583) (lf 118211661586583)) (lf 9298276040563618513108)) (node (node (lf 5167521805) (lf 102259682132003) (lf 5167521805) (lf 5167521805)) (node (lf 134152768077972) (lf 1117015860944044108) (lf 134152768077972) (lf 134152768077972)) (node (lf 17248821469) (lf 107756703416356) (lf 17248821469) (lf 17248821469)) (lf 114852675792886373586534460)) (node (node (lf 954846693886673028) (lf 8855193839290336739344) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1613893) (lf 1826852) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 13288128560) (lf 66528037642281) (lf 66528037642281)) (lf 3326217)) (node (node (lf 1269903) (lf 981868287690899480) (lf 1269903) (lf 1269903)) (node (lf 13893198023) (lf 666607514057605128) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 120959835799626) (lf 16175194287) (lf 16175194287)) (lf 3162443))) (node (node (node (lf 11208302727) (lf 1116982327450206224) (lf 11208302727) (lf 11208302727)) (node (lf 1392780) (lf 9298086850338686091310) (lf 1392780) (lf 1392780)) (node (lf 9224371956933029675210) (lf 81367081975828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2039929)) (node (node (lf 11745222791) (lf 131952334995532) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 9298167932724164952142) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 1062977062656868388) (lf 1876163) (lf 1876163)) (lf 1056863)) (node (node (lf 31337759285257) (lf 954842291477512208) (lf 31337759285257) (lf 31337759285257)) (node (lf 14430101703) (lf 120952655151152) (lf 14430101703) (lf 14430101703)) (node (lf 15638241449) (lf 127555295051826) (lf 15638241449) (lf 15638241449)) (lf 3359007)) (node (node (lf 1466531) (lf 9298275989428408090648) (lf 1466531) (lf 1466531)) (node (lf 63227757764691) (lf 8560036922513145774088) (lf 63227757764691) (lf 63227757764691)) (lf 13577380161132323209264) (lf 3539287))) (node (node (node (lf 9731907719) (lf 837761900606865448) (lf 9731907719) (lf 9731907719)) (node (lf 96218677297294) (lf 1008908577555447866) (lf 96218677297294) (lf 96218677297294)) (node (lf 68725987057741) (lf 108861583835156) (lf 68725987057741) (lf 68725987057741)) (lf 141303956185273)) (node (node (lf 9731956873) (lf 1008926174237950042) (lf 9731956873) (lf 9731956873)) (node (lf 33539064487979) (lf 666607518017028104) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258149) (lf 107763280150566) (lf 7047258149) (lf 7047258149)) (lf 1958111)) (node (node (lf 1269787) (lf 8855419019271705673744) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 14966898758) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 13153894460) (lf 16040943787) (lf 16040943787)) (lf 3424553)) (node (node (lf 15503581351) (lf 954855485617045544) (lf 15503581351) (lf 15503581351)) (node (lf 8929206034056095482002) (lf 8117450172732132589576) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846332147) (lf 3342691)))) (node (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 31339370061833) (lf 9298122875837170237480) (lf 31339370061833) (lf 31339370061833)) (node (lf 134705007206549) (lf 8560036924712169029644) (lf 134705007206549) (lf 134705007206549)) (lf 16980549875)) (node (node (lf 5033517067) (lf 107214061273134) (lf 5033517067) (lf 5033517067)) (node (lf 1466515) (lf 1008922871206674508) (lf 1466515) (lf 1466515)) (node (lf 778331) (lf 4026925092) (lf 778331) (lf 778331)) (lf 16846250171)) (node (node (lf 14161436819) (lf 8264825971336519286800) (lf 14161436819) (lf 14161436819)) (node (lf 1441222253529727024) (lf 9932890132) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16577798375) (lf 111055640952880) (lf 16577798375) (lf 16577798375)) (lf 3162371)) (node (node (lf 1279072875734794252) (lf 7600842268271616311320) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 51132458688525) (lf 15571083368) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980517101) (lf 134153572876356) (lf 16980517101) (lf 16980517101)) (lf 3178821))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380318601250) (lf 9297996778346138517550) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1108007568553853078) (lf 8117450174931155845132) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8121147479)) (node (node (lf 9731940485) (lf 1008913531397734458) (lf 9731940485) (lf 9731940485)) (node (lf 12416606359) (lf 1135043453861691468) (lf 12416606359) (lf 12416606359)) (node (lf 843877) (lf 13153894436) (lf 843877) (lf 843877)) (lf 141304224719085)) (node (node (lf 10268893319) (lf 783705505100316688) (lf 10268893319) (lf 10268893319)) (node (lf 11953940565910645915652) (lf 14966636582) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860028456) (lf 1062960569982206000) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3490065)) (node (node (lf 1826959) (lf 1134990677303197720) (lf 1826959) (lf 1826959)) (node (lf 13893165199) (lf 74770012209160) (lf 13893165199) (lf 13893165199)) (node (lf 16040911023) (lf 120960372670546) (lf 16040911023) (lf 16040911023)) (lf 3391821))) (node (node (node (lf 11208417415) (lf 878294296514854936) (lf 11208417415) (lf 11208417415)) (node (lf 15839084684) (lf 9298113871936450363438) (lf 15839084684) (lf 15839084684)) (node (lf 9224371956382669815962) (lf 909808493555744788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 13872528070710259515496)) (node (node (lf 1187857) (lf 954876383787122766) (lf 1187857) (lf 1187857)) (node (lf 66524279021593) (lf 9150566961834990714964) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892547) (lf 91263492030502) (lf 1892547) (lf 1892547)) (lf 974959)) (node (node (lf 1261038683667218440) (lf 1080943082922934288) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 14430036103) (lf 12348809272) (lf 14430036103) (lf 14430036103)) (node (lf 16712016041) (lf 1044936275599523896) (lf 16712016041) (lf 16712016041)) (lf 3490079)) (node (node (lf 10773348921001831055364) (lf 7822203205952626606120) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438002440724053245970) (lf 9127198728) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16175194345) (lf 3277149))) (node (node (node (lf 92918464454789) (lf 92364077555752) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071952929991475342) (lf 7896134307331279798330) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6241820749) (lf 115458653700116) (lf 6241820749) (lf 6241820749)) (lf 1121531563521933496)) (node (node (lf 10805715081) (lf 1080987068958376032) (lf 10805715081) (lf 10805715081)) (node (lf 11585104750433446281242) (lf 122604673695752) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7852564549) (lf 93462515286058) (lf 7852564549) (lf 7852564549)) (lf 8658067569)) (node (node (lf 12550627475) (lf 9298167898639304491024) (lf 12550627475) (lf 12550627475)) (node (lf 99740291233317385855918146) (lf 1004418179181199434) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9224444023324234301610) (lf 990900775847247932) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359023)) (node (node (lf 26940786663461) (lf 1080956277062467624) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132995624981) (lf 120955406614536) (lf 51132995624981) (lf 51132995624981)) (lf 16577880243) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p30448 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35cc27787690e5a1e9c19e833f07360e5c1fc840d08021eac6198d6d18d235ac0208e3d086e04dc0ba81c50b42126270dc09317d2358c7168721099635a41958d7309de135c26a8e1b0ed21cb43d3833f07f210342008c691ad638f41f94e1b81262fa4659821d03961c8427781de8f57024c341c53106e919fe34186e70cfd1c860158cb28997132c26b84d30e420ca46b383b707211c86265809317d213bc26b84d3196608741c881dd0ec21c843d58e2e8f6f38fc3b2476d881a101c2008c691ada35ac08a8e268997024c5f48e2d1ae613bc00d80a71866009c2658d63064e1db470d833f1c62389c6b6476d81262fa40538c33004e13bc3d3872d0ed232cc392c21d03b9132e0498be9014e30cc01380b11a0a073c00d8e2d1ae613bc2868cb31ae208742b381dd0ec21d9439087270fe2200c2658d6d0e4a35ac19685ed099e145c1b38d668e4b135c26a840f1c49132e35483a90b21024e70f80931ada1c9471883371c6a3902049ce2d1ae638ec2f68d6b0e4a006c26b84d5012635a40538e27089a30cc1fb8033085a38b46b985ed1ad6113426584c709de135c269838d075e0edc6b3833f069e13266f8879e812738b46b98e3b0bda35ac265872509de024c1cc8d710eda32cc71487690e5a1e9c19f801b09ae13545b083f907e6053432a836b087d024e3928e2d1ae638ec2f68d6b09961324049801b09de135c26a8e1b0f3e1e9c390872d0f6e1da41c2844307ea104c63480371c6e32ca720ce2d0a62144271dc7251c7635c42868d631c9238c46b68e4b1a0a02940588e409c630e941cb8e309c9713bc71d8d710eda32cc6898e470ed21cb43d3850d1ac60c9c392801b1c5a35cc7258d691c4e0cfa725c4ef1c7635c43b68cb31a26391c3b087210fe214346b18327039615ac267851706d6359a713c4d709aa0fe42008e269c9338ec71a8d709c8f085c0ee4e3589de38b46b987250a1a358c70d87a70e5a1da465981cb0eda38d270dc327067a0ce401983f91866028c70d4e45899e390e40088290fe138ee29885811c5a0dbc28847258e4a387e1b78d6283b7072c0ed4e178396387a706c5650b191c9670b8e2d1ae6135c2698e3b0ec21c843e48725007600f46198c6907360e942068d691ada38341c947259c761da439687a7196600e419387251c5a35cc27784d909ae008c71e8c69081a0cfa720cc33073635a271ec7690e5a1e9c1938e2d1ae613bc08a8d6b08020cfa71dce3b1965385e6598039064e072c7168d7309de38f401e8c691c82385a71eccb30072072c3928e2d1ae613bc26c84d7004638f4720c7a70e5a1da471a4e3d864e385c1a08c69080204546b5476d8a1a32cc01c8d628e4b1db402b8ced039a13bc65982050072358c2868d710e4a076a3b6c76d1c7a32ca3d1c7a31c7f206c4014e3d80ae33b40e684ef040a077a3b6ccb3009201646b387610e421db402b8ced039a145c10281e51c7a34141328d129c7b01646b385170ec21c8402487690e5a1e9c3d5832909de1c946b8850d04aa358c6198353067a0ebc1cd8e398b1e35a2392c05719da081427787248ff71aac30947258ec61c943fd80591ace145c70e85389c5b142c6b88e391c5a32cc2878d631c7700e42778e369c6b38d40ef4e399966143c6b18039064e142c6b884ef1c660cf4659850f1ac600e427787a70e5a1da471bc1dd1c6b085c6894e3387320e9c718cd69014e30ca716c7690e5a1e9c3b087210f5632cc2878d6300720c9c2838d6f09de135c2698e2d18d20cf41cc83a71ad230cc02080c101f62fa41c88e2f875e0edc6b38517009e0d4a716c7690e5a1e9c659850f1ac600e419384ef1c5a35a41cc833c9c5b143c6b184d709a638bc71683929c5f32cc2878d6300720c9c277833e9c5b100c2048d6d089a35aa715c655029a0b42714c1cb03c1389e6b58e25889a0fd2711c7b710521e7a710cbe901ce344a70fc03103c138762e68d129c370c9c70b8c690036002c5b0833d006600b46198be9014204dc70cc16702c6070270bc4ff006e10341a04e1589d213541a34e138a020782708c655029a10f2707c1ab09621d5c41d87e29c1b110c2268d6b065a17b408483e08e871d9c40387429c1719ac33886f89c1304ec31f815f0cce381e3a587ed1049380e2db827c8b271a5422d458f8666380a260c5930982163a702c565073a1642701c57d01620e42700c69f061537fe27685c30bee1be26fec111021e07026fdc02b01ca32926f7cdef0ed91b4625585c107811b3e36786e50da11dd603080228e5f1cbc3ba4df98ee61ece3f087b29bef1b8c2eb88391beb20ec4044df390521eda6f8c7210f5537be41487f89bd30cbc6f4477990521de26f6c39d1a5d1f3639487cc8f771c943fd47ad8e4a1eb23bec7bb0ef937ae37f85d68edf20ac3b74de98a1e10841a347bb8e5a1eea6f3c8290ed91e0e3c1881b0ef537960788de38fd23786407873c8297051c0a580229bbf05240a280229bbb04fc09e802280ff1e1c41d882c80eb01d403f802283bb072c0ee4ddb8dca092c1874dd79bae22ac14388549bb30a24149893c9baf0a24149884c9bab227c14488d898170a241498948976f0b9c0b9c14102e52ec60218346975f2ec45d780270056302a5d7cbb1176e00c45d74bb1805200bc01a8bb09ba7374c62883a51b91374e1d383a31899) (ReplayFast.packedGroup 6 0x1d2e3f6874a8ed71e3c3b547398f1e1ce239bc78f0e6d001e3f080068f9f1f843e7480d901e20323e2c80f0f891f5641087d4902f20c441747db90621f6a3dfc8310f7d1e2641887888fe720ec3f9472b90761caa3ecc83b0fb11f4e41d87d28f8320ec3e0478790761e1a403c807102d1f7e40387de8f73206c3dc47f190521fc238fc8290e3d1f2641487c88dc7210c3714839907a1b8a3fbc8410dc51fd641f86e28fe720e437144cf8fe6133a3f8c7f1099d1d7e3fb84ce8ebb1fd426741ab8ebe06aa3adc75d03551d5e3ad81aa8e571d5c0d540078e56001a391c723000d1c7e38f80069dd7011420e83468893127c2244431894210c2219c4a108650ed625183b487030cac1c0438586560e121bfc32b06fd0f8619683e0895f12742574ed5865e3b52769c4a71da5164e25385929d1b12947464bb1865e2ec2733c4a91ccd3a460ea8e909d170cd47454ee98e1e0c92121c56b0485394e1998e529cb7181472d4e31866638c2773c4fd1c2d38f61998e3c8edb0ca43b64e15808638521e0c4ab0781115e2538456868f0cbc1a3439586660e521c7c333071d0e36199838c87df0cd41f743f7866a0fda1f8c33507e111062548440887f12a421f443d895210f2129c1d504a50d96198836487230ccc1c8439386660e4a1fac33507e910e62548438887712a421d44bd894a12f222fc4a708bd116e253845a88b3129c22c445d894e1172767c3311d9d3b261758ec89d030cd47404e11895238426f4c0451bd13b9602d81fa9dc70574770c7e70e9320843a44edf88a207023acc75903553b7601b833e8eef20843bb4edb8b6e17a276cc24506112066308833f0efe206276bc74510313b5628683468b3707140ba45958b2a166c2764ed3830a164a768c05700c60dd213ac6f904ea0702767c0630a5a0d92766c0d701a6008a19fc327067d3b2e26f801903f53b263258ec782820b42762c49d0e1e12c2761c48d0979376e0c18dda9d831c3c23a81291d4e392c75c4ebd86263af275fcebf080a10046384ebf98fe10346cb43f3866a0fca75ec4751d253aee0a18e989d730c4c75bc17903353ad60bc84a11d621f6441d874d03353ace3f7819b0eab1e743aa4eb182fa1a3c1ea844898cf1a5c18544b5893a12d262dc12918ce31ac17b8c5a9d5f16cc2d884ec9d5b05041664eab893a1c1c258865f1d531f9c40fc821103d3a9e24e847509613a9616d82dd10bd3a8e29185609d43015c01e80909d3f1b9c37686c68e8f0c9c01b812b0e8e0cfa1f9c60507e53a7619a832f08513a6e389859f0d913a66254865106ba10fa74bc1c502e10fce08f83f29d2b11d423f8ab690e3224c16c88709d27127438784b11c5e0c8a748c3330afa13b2747c4a5038a1c5425e4e8d838a12f2745c11507e93a2601e81371d0f00540484e85999a0fec65f4e8383060c3a740c4a709520fba73fc52b0a4e1be273ec24506150a660e882989cf7100c5fa4e7986262a1273bc335022a0fca73ac697061939ce5ff83ff17f929ee1898a7a9c371c4c70d4e71866a0fca737c517009e14ec0388e6d8ffa1cd63f087349cd7031c1374c558d2e0c3a623c279188316fc2dd84ec86770c9c19d4c3f86ea0ef41b24c3b9876310461f839918a9310661d8c47072e3102624c4f5067d311e1ce8c3b9892311c1d18c3a9cd31bb437286809ccf050c21e4da1873e0e6c6d047eb835a06d40b74243839e027c12147a789f60d023bfc7e10f4d1d3e0d681b502e91d163f087448e8f1ea43c78746856b1c3c189817d0fc61f943f5883b10621fb43c3874f0f3238940cd8321052a048416b82b48ef714142918e408ee337241cc83a11b322ec4626473d8e1616b406382f50fc61fa441d880f0efe1cf44068e6504de03b407785d50bae146402680970ace090c3bd881b0ee2079a732c5ad0516031c1364e638e060c82259c49d0e1612ca14bc4f9005638a211fc1cf0bde0bdc14b8783047d398672087110df1369e33786770df1090604f82408f0320a43c04cc5998a140427e8da6998b330c27c8cc49cbf08541048c9099c332841018ce09cbb13b430b85a29cb7047c1fb4e5983c21e8272bc02d06793956198805d01b60d92729c0a7071d39463c88e4f90761dfa726c49d09660664725c7e51c9320c43a74e43828605d26facdf50f813906349869109d907ee0e981fa9c7b029c1c84e3b8af20e441c6801d0d3213b271bc5070cea158271ac1a301d938ce0bd844a850b16b414285d69c63029c1c94e2f8f3238b63f687ea9c4f01046fe80229c4b1a3c0be82fe9c3b1a7c70dc5b10df120ae2a386789007189436547ab899e390c2c841df89ee077a3b6c51b00a20d52399c1c302e91cb6101872983ba1c9e03787218ec607864158732812713bc0498d6f0a1232cc6b181cb007207846ad87690e5a1e9c3b38729102e1d943938803012635bc2848d63064e32cc01c85071ae614146b884ef0d561c841a085910eda15946b44721812635bc2838d730a12358c2828d7109de135c26983991c660e8c6b48d6d0eda0e4c3fd844d0bda35aa265c0fb0181024e0498be91966087439084cb1ad213bc3d5850d1ae215940ee87650e4e200c70d8e1d0b15386e3d5850d1ae238b46b986ab1ab51eae0498be9196608740e5872109de077c70d809317d2358c2988e2d0a221c842658d690656)) (q (ReplayFast.packedGroup 6 0x407e38c867c819b03340678022a03b3c74192501b82f21a3417f50198ca60b5280bc47b0339405609d863f0861404e24188368ebf1dac3af4d518b12262a604cd511812085466b5011843232a2761c503067d1ade76186b6906f0c5c41b500fa01e404465a82151a2d4046111821d1939403e5ec8beb042e2f02805c7e70fd2207c406900b0ccd40363c684aea0171b7c2e750098232008a803cddf00460a7c1685005829610fa713c0a503aa389a6e9c17b08ce3c4261dc41108bd20be61d882f1ba636527fdc179062e1a347fd5003832606546084f018a6e3c02800c68b1dd9047631f86628233047408c81c09ee327bc7b88a3098a336ec628839b1b393ffe1f284389ffb11ec23c89be9ca31c1c7b1430186021e263c4879284db39441364ffb8f0e0c0279bc68f1e6d3fe6732870d1c9e1e441924c498906162437f8da118923bb271ac73f0ea638d27fbc0b71b423fd66f180ec9fe709141874f5d81ae07d413e475b8eb603b23a8cf5d01dd05661f2843c81cb05e4072819701c6039c3ab874902b103963a8874d0e921cac0728158839b01340e64fe18b823f827f8c27703760b527f7c68b0d693fb67ee819a9fd711ec2418ab68f8b1f143f44fe988e63f927f3c14d087d3f962578ec30d65295606480c714a93bb63808eec9fc73b3413e4fe181b609f27e8c6e70dd23f427efc75503393f763a9878a906f05e43468837033931263f486db18913f6e3aa86b29fb3091c13d4e33828638ca7ebc7870e560bfc09c829505a13f560bd84489fa71eec2674fcd83d209e413b86f31f993f460f48fcf84fa3f360dd82d29f970f947084fc9848a3bee06d8efa9f8f1eec3d04fc580863b527e1c69f049a0c3a7e0cd8d18d610346bb4eb582d600f475a80909f7f032c11e8f8e9f7b1d243ca83249f3f04a47cf8ea69f7739240ce4fb9830e0c327dbc80d0ba53ed609481989f671f6c3f24fb186463ebe0ce8fad8ea61e627d5c0c901d93ea67af833e9f4f162472b4f73835a06c47b94fa58dde3d023e9c7d30fc612d27d1c23d1edf05e418b8f6e8eb737843ad47c38fb61f0a7d0c4b51f3f3b840b04f9d8dce1bb436648058e7220127cdc25304bd3e6638a86970d99309e6158c25072e309a7cbc64d0df13e561bc8f938b5e0eca7c8c69b061a17fe2ff86f89f1f16bc1364f8d8a763e2e3dd87629f131e6471684b49f0f3e1c1d2839f1a513e1e697839b1a753e162bd82529f071a7c1874f818d2a12243664e57818e16b472b4f7f848a3d040db8c549efb05e4189819c9ef70c6438183229ef336842b3c3170acd3dde063828701d93dd612286e50dd20c3c0db8f409cd71fa44068de10fc6393c14880c70b5a0a14735821101dd1cf6145873c9ee73d04377830e9ee305e47b7c68d06013db63818f6b86463da635a8f67902e1e4a7b2c1e905a606ec7014f099e1217527b1c4b51dc2057a7b0c1a31e893d7e3b587a89ebb378c25a4f5b891212f27acc68f06f2112a7abcddf05a53d5606583b49ea71a8422f4f51825205727a7c59d09d93d3605f80bd0045200622f845d07ca12622b3c68d02f211ec38087e30fca1e1c724881706020bfc0cd819d0d6a1acc43885670bde041c05b858d10021e0414c4f4b838604027a4c2931d253c562d58f149e8f01040604f4586463c740764f3f8b5a0a2479f4f4381a23d06122827a9e7f3c8479ecf0b0ba93cee2c486ff090605ec34583790d6a3c9422548378d6a1d563aa88369e7305f434783009e6f05f42254f35847a096a799c1b1037605ba798c14105a53cbe02b81fa9c6b38d40ce4f2d8a4607ea795c13b02bd3ca60bd846f1e4f1a2c2254f258f1e20d2791c1870d42117236ac12903351766379843e8ba7176436a85d29e431c341914f1f8d6a1b6c2ea4f1d8e7e1e6278dc0d104f53c6638783229e2f05040b84f1581920eca789c80d0bad3c460ce8f0f9c9612ba786c69508b93c2e3cd88129e133bfc25a4f078e961e62782c17b0d163c0e1ea84489e0316ac2eb4eff9c5a204277ec5b704f53bee2e0827a9df316bc1374ef781de1d042eb4ef58f9a1e92779c68b08913bc63ea84309ddf06ec0ba4eed895e1ad4761c8170fc93ad6029805503813ac6003875c9d4b148472fc5050ac137966f284b29cbb06ac3fb4e5781da17543a0c7411025391e0098090903313fc40c4e3b8a0a3a8a719c357087d386e345880e9c2703240774e0f994213fc6564da18e02338623d84ae989320342ea478d8f1a1fba438c6b309f21ad2421c4691d690ad623382b49083142c72e483f893a383a396c02b0e5920f672f8ce089631c1c25847fb8a021fea41dc4a51d8520c624f8eb0905f0e846d0482b805a3122414c6931c35208675288708ef7074c3bd47a7864e1e9a40dc3271cad09062b58240901f127c7194803806a384a3f6c5011c51077e0e581de8fc30ccc71d47dd8c8e20aa3cec71110050e1e27b8e4683b3072c0ec435586560e1a1a7c329069d079e1948354839b07340f341e5839a07921c1c32b07050a6e0e8829a867b0c9c19e4339864e0ce21a0c32706810f7e19683de86a30ca41a8435386520d4a1edc32d07b50f8e19683e287bb0cb41ee444b893e112a1d9c4a307651e6e3ce879a8f1b1e743c647418f3a1d020d5c7ed03551d4e3f687528f8f1fb43e3478f8fda1f7239fc7ed0e7d) (ReplayFast.packedGroup 6 0x2c640ee905d0ed21dfc19e833f21fe2cf41fd8b9a967b2e441cb8b7e8e5b106486d461596422e7c10b821b055e2d2a1cac4a70956029c1ca459188224362249c5190a2e43221c3c04d0e5902ee05d90d5017643e40b5c0b304b502ee5cf84a5094e02ec5908b3709ee00c40b5834109221da43bf8b3d083a107c30a416b81762c8459b838700622e7c27b81cb16a22d6477383a10aca2cf424983f9083a107c0b5438780622e7c27b83870f521dac70b4387a1fa2cf487f8614868300c41c3416b86561d843b4877f06822da45b9816b0bda1fc2249c4a5094e1d9471f85910d4a124a0f2c519009a08440f24b3d8826436a32dc70f064a38bc762461596da2e0c5d38b8d08020d021ecc41b220902ee05d8b208697119c55b40bb970a2e6c05d8b83069643ec37586f50cf20e7c2538b8d088a2ac21a5cb9b170a02ec5c1839f21f62e7c1a58ba70cb62e3422283d9096a1fbc3cd82d7032a0c821ecc4a5094e2ab21a5cba70cba2d820efc3d906961c7a0b5c4a90956146428b8b3d1d9e2d9205dcb6d0dea2e14375867917362e7c27a8033074a42a487787a90e721dac5d386150cba2d8405d8b37040a077a05dcb83013200cc25484ab167e3b3c1ba816b04523a8406f80baa19312a42558b3f1d9e2dda854c407174d185630a8ba695bf12a425390dc8c2b00cc27a84a5094e101c87787a5100e42a42118adf15c6119430a50a9880e13d425484a7022a0fdc2f586109dab011476a4b85a1522c846f48b9b170a1bc488790c92221442e25284a708d2442a888d0d9171943261fd90c8a21f0e7c86c86f1094a129c5b4844522164322886ceff0ba92e1686c8b7f170a2d9c1d283fb094a129c54e8467153d442e23a8aaca15342a45904e1789ee385a884c445214d42a620c842107f22e7c8548b2d16722ccc59884f5006643bc595c4450f3e1f2485382ad165542a65cf83f908422db401884f7215243bc5cd50a989ee42a2883c4a70956394a3fac81f0fe9441625284a70921440e75486669c130b7c704448f8de21bac25284a70d92123a880c41521b143fe36284a5094e107c24750fd8a1a3baa1a0c39b068143ee20b90daa1533d7c85450f9894e12ac058857d072943de25384ab071e0e3400584d3068d43d640f8666a1e70a4c87350f19ece1ac281cc03920720d02877c3a5068143b616882d3054243ae0f884ec9f1f032c7c750e9a1c612ba136c70f064a032c2d7826c9d6304242f68eb0a1cf1c342d590e59e260c92871ceff0bad3c4e7898796a1c33d9c35950df84ca079286ec11507ed436e25484a721ad43662fc8e80a1af04541f84e5b866a396a86ac4a70956434e2b8838c9ec3120c05b86ff06320a4c7b08fb0a1331a840c3830e9ed71c0c3458f6a9f0f159427d9098984f3e1c61350d183a608ca258c49d08e618342588ea90cc5433e38b8680a19b0b9c1694fc79f8e14e2834c22320d1014602881e48f0b1f3c3c250c987a6118486450cb8d2a115a864c457088a0e7c54e50c7888a2a72862c5710721200e0e58802a187136c0fd432d8afa0e4a085c099074202ea04ac32d0216025438f4743843a1d0a860c517009e0d4a0e6c519039942fe28b853aa17b072c3e8876b100542ee1d3833ca1731bb437390b78c621b2285ac65508712ece018802b176542ce1258183061142b6086829b215a38a2858c3170c254156281803907f24152857c5010bde077414c90ad8f021d82842d0850681421e2819086a14f043485350ab8a0642a601c8e28a14f17cc1f050a58e12198c19288278f36209a851c79b064942863848324a13f134c2718636a13b11141f0472f8e5e1ea284dc00d0036030284cc3410f46163284bc20303b9425605380c0a127145c29c4e058d5a3812836d06d03b94246016833f1cb201ba7d4c0391f51423e13082570ae6094a846c73520ed422e26d85a2a113002400a8136a10f00e482a50858f521dac71450838ffe1dac0ed50818a1618dc27185a2a0ff04ec08e8e079c0e057283ec5c50a7141ee2b88e3ca0f3142c3628636a0ef013c0385075806a055c10c8720a0e700e42008fa99f520772838c04f02ae01c2837c0a504a5025e04b80baa0db1da43bf833ca0d715f40588252a0d3173429c4fd39fa614ea833cf8b0a710e0e2b58382a0cb00341a35063927e0a244af4f8d89ee3e340ef47438056077a083c1070e8541863e78768a0bf156433c505d8ae238c2702c4fd1c521edc702505b8026030282ccfad0335415e1db858ea0ab3ea4714434f8a2e0d3a829c44d1c610e1604f856b07094136287904ca0a317e431b504f84ce1caa826c41b1761412e2b885a2a09314245d8504781663cd22c5ce3f0b1520562f7810705321e143c08745102a04ac16e86109daf04ac76b86108e8704ac3a181dea08b023c0ba5043806a04ac3a181dca08317cc08683dea07f201c3b3503d8bf23a2a81dc68d0fe53d1638682931e8940e67af81dca06f07540e98278a06b0fb422046038e2e156c2f445ff8c0617fa819c68d0d693f660118ecd1fb140c605b819ca05f09ec13e824903da13b2816c1c5028612f4373843e9f27032c7c9502b828605ba814c6e70de617a2219c63f027610ca813c02b04321404390c0710e4207723bac1c102321dd2812c13b0e0e408e0ae87490fce12d2810c1870d42116a7f2c7011fc9))) (q (q (ReplayFast.packedGroup 6 0x456e276915987ce3842435c86b043e403a8a9c70122a5455e176823aa2ab1834359515388ee12ba89cd1391d891f0e5c887c3172d454635987558eaa066a8a7c2dd205d453610b81ff17ad301e5e48217180d452e10a8cd0a293088c104821519312c1e05b8319160d451e258860d0db235d28a2ce070cc53b8e7718ec4a2870a744945141853a38aa89fc14d05a93ace75984aea27b07a4119513b8e0e28ba89cce4b03391db63b68050a26f0a7415c51359bc203aa218c1ad08b50f561ea8430a0cb05fc832830ca26711ec18c8b3ea2630b8415d512f891a10aa896c1e922570b841195129853a39d2893c1a11c99449614e8e75224706d416a472383c21c8a890c45d08ae0604738511f8e1612d288ec04f00dd446e027901ba036424a88cc3030381445e3858f9509690d0e1a191158c6a1442889cc010b9a300a888c70f1ec5443e08d81c08f4f0e643d3510b830e05fc1fa510980561d0c0278726a20f0534169510580720772836c6310a211d9601c906c8b17162c3b24de39bc603aa028c51b00a1440618c8e628fb71f6c3c950ff9876125287dc17b1fbe3fba85bc6ef0dd242da87cc1a1033543de23d90f59b42392c0cf50ef881a0f6272acecf1caa09da000c0010679081e1108207193143760c38310a1b7018c0fd50d9977a082c5e550cd978e082464a503d809a39626f7c0d32079079628c81e51bde14e2863c32121ea1e52856c6e90de61a02854ccd10416325202ac05700aa0b5284ec3c70b851ece38384b48ee70e6440d476d8ee61ecc3b6508587420eca838ccd10b9a334a834c79b0641419608b81c0a07b029413b4f879f0e208a81ac1bb02012cfe7628e2f167d40be3878f89167d406e736806ea02317041e850018dd21bcc33c4ff982660aea7f4d10309692dfe0f48b7e9cb300b472c4fe7830e117a72cc06f1cb2206a7eccea909693f1e06882769f2b1fa47c3c80d0b9d3d6613985c29e7f06b40db81009e3b0ee471e4f059f8e0cf2773c5f321593a0681b8fd89caf31048174e438516395a3fec64d0ff912c637e84b09c7f0e647c34e1789e241a26c1c4652001041e01a81069aeb1c047f44bb38e1a3cfa396c51d0e590f6628183d8975f00d40ee4bab89ea3b725d3c2931ff12e5e0658f94972305f47ac4b8d88d23c12588c503162118560a48614970b11fc88541cd842207325bfc14121992d9601c8bb296c3193481a4b5d862e406a5acc1c51c852d4638a883a90570c9c4154241839e090259fc70f06412c4e20c903c962300e419e48c786320c4c4634b078192398c78e80ea90db003c0088eae90d7403c109822117951ff627584e90296008c1af843e8feb13d401c8b128fa719547f347d18a3a147c37c47cf848a42623d0c0a5014209ea35bc70b0b121adc6d0475d8036003407e80c08e6f1bcc37786071d5d1cb62b6850509d9017602e81c08c2b07bc16945f1843e089480845cb83a60cc42968e408b73119c257459190d621b427645698ad20e8c1cc8d828ad335e41ce8d74899b16e427644c38516031c7fa84b2893703242d583b487b300e484243958e2219e20dfc62d0cfd0476383811c837b3b1414787ef0f363ba20d9c5ef053102ee38387d32029001e29881bf000e2c6405d83d903222e6a003c1bf0086143c1a3800709ee2cda003c1bf2192441c5c19101171a001c1948493036617c42b4875d03962cda0d9c1bf08422c84864904d1736441c5c19101171a11141b78b0b0052013c00387fd0ed204241fc86090926126c0d983e116aa1f443e582230e6e1eb429d853920e2079c31f87050cc6172c3fa41b389861084590836f16162d54014822303ba2cda003c1bf22022e342108b2102120fe48268b9b220e2e0c59f90c90f9e0e5488484cd03662e8c8838b8306520dbc585804f0052001c04f8255169106ce5ae9107170611140de81b3094e0e741b7816f161626dc0ab82bd16c10e56084909c837f43241948493094e12ac2988b6d09ea06fc05d8b210c2a1cb42c88b19166e2e8c5c68b5d039600e42f983950fe21e7c19e83990d07394c5c143958ac615941ca8b828b2306fc1568b20891f17e41fb41bf8d062db424781bf0b2213d401b833f0f421eec5cd8b110b8a2c1c07d8191163106fe5b6848f09ea00dc19f87a10f7606fc588c4930a722cdc10b8b54837f2e345b68121037e10945cd84a716aa17345d18b3d21aa2e0a0dfc683167e2d542e280570dee06fc25284ab0b9a2e8c28586c50b460f4426d8573011a09ec0fd4b07894a12ac1e84683a1920d2434147258e0e374a247c48f0e4a2db42068ba68e4b1c941fc91108e4b123c2018b6c891f1c941fc84d51d02143c5ac850d091d1c961b783f9219212a42538b5117621c9483283f08e4b1c94583840507b22c42392c121175e0fe487b8b37009e0ca427b821d16ca41dc0f087630e492d9610e84f70396048c0ee87610e3e2e0c04c8b1896b32d645d5840517212d6620583ff172d2d461fc8b5121b22e6c2058ba696a32e6c1ff8b8c967300a48384b338a1e2ec2598c03b014a132a595d03f03b904ae01a812a9627086c0ee4615964202ec5cf84a70e5a18545998b1320ba37a487f8b31165a2ce427a839707f62cac19c4b4b842e087457f4b3d87f60e5c86346158c2a2c846f48b6c8c2b18545cf84f716421cb405d84a70072) (ReplayFast.packedGroup 6 0xf2c4c2494f81d6250c8f7897d123e25fc16e8319241e1e643a980b3239e25744a784831ef9473e37791e50076030405280a3061d26164a1898523de375c075897b038a1bcc176915721a200ec0a091cf23d526164a191ef247a261289ac293226948f66eb801d2136479401d80c1014a09642b685a124770b8489581f109da475e150923ca2730a1c5365135850e296a4c2d1ef128603ac4c2897a933f25b41448940930b479401d80c1014a0f0c8eb825902b715b42d140eba472250c0ad85b5227248ec4c28707016612d43f48de101d6019c11d40eb81d644d406480c705ba267a91dc2ed016626140ad85b522720b5c38384b50fd2378489a8067247544d607591350192031c4cf523d85620acc3108136a27348e44a182e102b626148f784ad0392434405991e500ce00ec91880c1003e473c91b8139247a0b7418d8ffd2272244a91ece512266249291dc94323c9056e0ad9239928648aa89ac707096a39443f481a72269056e4c2894323de0b8486892251bae12b437b86f3047608cc033803b23d6028c05081c90f6607043f38139058e1d240ad8121056148d62b6922d8b4213b2357c8170d5d48ae047915694ab0a1c5264985930a47bc605922d245648dc91a87010b6a2954256894301663fac8f280671bc7378c2575235850e29ba4c2d1ef181602cc42c8857246e261491a923112a6258418a8477227148d642c8857246a48de37791dd0b3e42dc757523585ae44cc4c252339bba05d2881c7072205478e08f83f49bff1224363494385c2250c047823103a647bc2ae8dd70aae1474379916123c525de91082588d4f207c3f986a70cbd250e170851d0a6202cc8f785570aba375c605922512ee37fc918894305260a1c16e8a6d149628ec18c84831efa3eb490752318dde1bcc8e1c29d23860c324bbc6f3230e15b439692170b45250e9128dd7016637fc5308c0b05ba48c4144895f063246e424190c7241e25b431f879912861d4c7e58977033948c64a3893f0b1235c2917c2a50561478e276872d23c548b614388b2a4570a1c4574dff8dde1bdc37486f304b21b240ea861f099a15dc6ff5223850e292a530c94b0512260a4bbc17b12ed25ce530894392e6250a4bdd22312f529861438a60a44f0d5c3e952238526489a530c29314c125ee911897a92e70a244b95229850e299a913c28714c9302e9138c0b050e29aa913cc0b13014896912829305122442912c921050e2692911c2891289488605280c0a43f0454211401d801e0074060505b8012416a89cc179227147be04691eea43b0a748594f6382723d8a90dc0930b45486628585a2a42b485415c52178c3e0a8415952158dee045c8874ffb9ff61e42907c7090641419637786f704b241948f451efa3de17749075213822a04da908c6330d95483e8f7920d8ada0f1c8ec85c2a41730dc6c09209873635da903c289149948161cd8c74a407379c0e652018b12360a8ffc5891dd9033e0678064a3df47bc8f251fd8dde0c348f451ef86d247ba8fdcd710b9a35ba8fcc5171c2d47de0148c58a3df1ba437b86ef23de08d473f83cf078e475c1ba832f2332074c8f184eca3eb00ac39451f389fa41d2863c709218d47c60ea82588e4f00ac39381d8a3df1ba437b86ef0fa20f3c8f6c3c723c6170a8f0cbef19e60e1c65c4e959d2a47828f5c615200d47a62bb8252a06b06bc81a51e7819e052403251d789a2475a00bc017002600240f78ddf00c94796170823aa3c715dc12c51e1851229728efc9bb051226728eec61f1d3540168b89004a38317ec8e051db83aa096a61fcc3f0a4a0dd28ecc51d0a4e08d28ebc4d30b85475624191d388de2ab272cc4fb1cb1402637b86f300ca110419a9008a317137c8c551d18aea0e428e7c6f7239b028c05081c0a397002400580dca39311e44fb5069a0d21f5a8e3c2951c49471614e8e75238706d416851c1a2da10a28dfc01b026d46f616e8479167d46ee16e9132a3730b748cb51b780fe40ca771c4751dc546d609c82d49e1f11ec7879016a36745c4479478d82f2447c3c682fca36311e472651af8c3e181a881c7b30c7e440a7f8c1d503a6075c7f851ad8de605348d490b5066231040e991ab83ae0b528d4c5bb0b7e1bcc19a916d1882074c16a51a78dd21bcc82f51a5811e464a8d1c08902820b9c39951a183a608c28cfc2e322c146761f58606a33708545e9517b8632398c413917aa333137427185c2a1f343e4190519782520c642408e6321f31e543cc87490ea643e27dcc2a51f71465616882cf029207ea8a8c48122a1464e17691749f0f3e1c330519185de18b480f518f8c4e19f28c6c439082a0dd28c5c4e50b8545160949144a3130a74186518783a6075c1674ea99d52199287cd0f902b9461637786e90d91460e41686b2a30314742b0517f96ba0c5c0bc8fec899b16f4266517d854a0c328bdc6fd0c1a198a770cee102b545e66b88d63074e30ca8b9c2e103d245ca8bbc041026d45d60998172a2e70a841675171866a0cc421c516f829a0b54708916d83ae0cd430284eca2d7157c340516985c63b1a8b3c2a105a14596178867ca2c705041758732a2c30a84763515f9ade085c65950a98dd21bcc30d8cfd85ca19f20bec68f02fa1122369c1d503a63f1a334d0a9042e07fc67e46658cd21b4c332515d8c7e199a1f3c3e70871)) (q (ReplayFast.packedGroup 6 0xa245094727842a1c9a3eec3cf0fb92ef615591fd04b126164c582dd14011f765de89850eaa42dc3ee8627230218cc30f91e1179d1d1e08484030e8d2f5e8558f5f16212f3e12c857703aa1ba437786cd017e02f4620925b09da094c8e8852501ea03f41e69065201212447388fe6977b1ba437789850d9a1d5485b87dd0c4e460405f8633068e2ef24c2c755216e1f743139181017e18cc1a3856d04aa2f3c7e38984979f1d5431391810c3e074c29391e124691f7685b86ef0dd21b242b68255179e3f1c5eb87dd21392fae15d924705652f5e37786e90d9209547e3918b0ada1b2c3aa9181130a43f415c81d717ad26161ba83c713092f5e150829f246a3d3429291e6979f1bbc37486c90d962f3c87e8bca979f1ba43798cfd0dde1ba436590b70eaa46045de4bcb85762f0615e82b8977b0f348f08ed1187e03d407e92831dbe46b48ac8490842308445e78bcb177a083c5e04bcf979e086c1008bd6979f2f3c5f54211842208941068219193108469438c8d042232d2943c21d040633ba942c4fb09ea335a6d1c4f709fa140c6d152838a4e07ea940c21923e92f3e1028bcea4ff08147c64e0f9c1e14042818d34a16f168485b527d8bde184a630cd2d1a9610346314c5f8082104c9094be397c6086c5df4b3d98be319462e8b3d18c149ee2f68612a4f32f7c6728203194949de0c38e74a4eb14dc91c527397be351c1088ce4a4e349b459f926f05120c4c4ec526f862627ba936ca2905122782934d26924d70a3c14088aaa4d322341448874a4cf13dc10e91f4a4cb2f7c6528d4719ca13dc1c3526397be329410e8d46a4c32fa4659820319d9497e37786e90d9242dc30f8eaea4b30c4c92c520d862627b2874c70b21d1478e3138394a013052c80451d989fa13c4668512b8dd21bcc8c7503d98b2055c6594dd198e2055c6b14ce39b3a37442008dc29773013c0268ce292fb18148f14953806a2ee245fc4fb19891d5690686ef0dd21d542d885b50b6e0f2c13080bd04b21b243668e3d03aa094c319923709220cd47f347558dd248340fe80df0dde47642dd85c10da609844a98ff104b21b243668e3d04e618243138461011a0f3411a897d05ae40f43aa8531225619944128e2d1d8a0c4c45f503d865e40f28ecd1d9241a47b607d8260a3b348348ec91eca07b352469c903d073234b292dc6ef0dd21b2485b925aa4bb1bbc37486cca4b7187c266518b878e462a871c70b21c53c4e3868f131e411f163e28f92953b119c54e525982f23ec276fc6f71c22053476f52398e1248e419243f182320fc292bc17b08ce066a927c633084540f66528ce51a5a2f7c281903ca35f1bbc37991aea41b493c906825704e6398a92ac70d0649494e6148d2d1a723294928c39b0ecb140c3b2524fa41a09540f48fc6a49b1c342ea520d8b3e4832925cd451a5a34e459e8d409dff12cc77f85d2a41b02349064f899f123ba2924cd131a8e19746a55247822604da886d10d1d8948fe38784b51c5e3c622e8c70d0ba143b6170918721d943ae1709187029a441c8b390eaa3df363432e8d88a3c30cc41978374a257362c65c84fd23c12a3618c831315193c962358f248d6b1a340bc86b490af09141528c668f1b02cc12b44498d1605ec23784488eab1e341e680e510ae216437981e922e644ac2ab8c408d6b1d5435a4ff1848a0962670c5bf12a6187c91a478d8f1a03948f788590de63fc46708952a3df03948b0c1e91cc70b84046823092fb09cc11842a78dde1bcc01192350c3e0a9c15c81150c0d254e37786e90d9242dc30f8c408f1b03940f486f30b6e398c170823101d63f34167823d052a02344c0897d0f1a254a548c159092903ae18c83131521039607580e50bb648fa072d1ef01ca03ac37982e7230e375c8b0872d2455295652a8960823b1c1c7ec811ca48b15d41dc838ca2730a4c89c524389161b1a920cf6f201b11ec380900c9aeb18346ba523fa4560392792c703062a2e44792903281d703ac130523d816e48ee23c8f10a473209c33251d783aa095a7fdc313229d398e170923081cb03940758e5d8bba0982670c6ef0dee1ba41709217246a1cb473f912a81cb03ac8f78dd71ff647bc9128e5d23de302c075829301ca44e236ac4810da918d637e8ce081cb0b849188dd70de60b741438a3b23720c6452d8e630f221e1c5ae8635052a048471582d112e604e425080e49cbb47bc6eb80eb1cba3fee37982e104c2095c8c392310ada1684129800b003648ec8eb872c9cbb47bc9128a6123de302c38482e124620c647fd894712a20b7473187891cb93fee8f78c0b05ba47bc1709231181603ac3798ffa9cbb05e434685a50de62d747b7829504ce38ac16889730272128431f8e5c8c6b1bcc170918716ba3dbc14a823d059e0adc12d81f10c6a18842b684ec9ff7376434683190e12398c7fd87950f221e4c11e87490f0e205c12d8b5d0b020a5435882d10c1204e415b812102b93e8e3c38fa2a453162481951b7a36e3dba7fdce631ff637628e7c1af09792c1e24686ca930b14942e1494f8c3e0ae2075d23901d5250e01d80c081d747bc4a7898501d6250c8e78b07050e0b741e589a2960f00748f2803b0182007c91b80670b6a0f2c1438a6914922c1c52951cf930a253c07583cb2451253e8f78943129e26142cf8259014a473c8f4494f929e) (q (ReplayFast.packedGroup 6 0x15c422b529b8ae213b21aac0332536388c19e409f8946127c04f856b06a90e061a78b7480071ebc6f887b90f3e0e04001833ca537128c24f929a9deb101c5cc4485893e127424243db88020cfc77a849f094217b41ed529d814e008a242c6a909090dfe251849f0aca0dfa1a7c4a309420d3a94dc09907014a6601b840306764a5e77a83dd893e128408483dca52b013c1a842998be60a62039c0730e651ca601580c101be1ca2945c76b0e853fb623d83191e913f7632586f89e9f165c7a74e0980da3822196c0b1065919a6334928a9df3194421f4c8982f23dbc7ee903098eb05e47f68f6e8f0b322463a839718f9034e2c780d3072117f630085fd0df117de32686f90c021102069c0d304f501fe3468f6f00fe1aca2f7c5f70bea1be20d9c5ef021a06cc3c283de8197032c77c52578632495a7c4c70f1f114a4e323864509d93c1e16c8f06a45b166491652918abe0bbc11d45958e2e165432286170cf54a3e2d585d4a51b05040e2864b1d920bac0b882ad203d4a161758f30a507156486740efa03a03ba938c29324a93c1e036828d02be3c1c7744663827618fc38483250f2a1d243ea881f02ba40542028662a4db3c1c92a525b93d20a3c53c52518a8e154c72052358e0a12d43f387e9103e203432f91ed8dbe175a645c6170729267e324843e90bb467c4f18287126d083e89a899e840b081442e821b041e322a8f0c5ab1e79477629486f8a33f0a4c1448926a3171c6425e5173a06e008c766805704f9459e49c8293145d33be0ff821319dd123e215848f0849350e80e80ec840b345c1028c9c98cb34bc6a1840318c945362bc838ca2571bbc37285e8a20f150c2a78e40a1c741bc12c50db8dca1bb433c50658c4e1b3a2a6c54d0a823902821c5450aa23902003c007173d3cf63868f3d063d406e28184030212410a7fcc50509b615bc6d385609f73013c2e684f10446406a7b1c50d0b453d6613992869a7b2bac2378af09a6345649364c2d9a6230b41cd8d3c9eab18cc7fc4e8384963a0a78ec5771eb13b7e2819284917f160445f4e958d224772674c64f22cd3376327917299331a847dc43e78c9a0f9a41dc1c5107516be2d78f5498b7193c8cf4c3f8caa441a5dec52d21b52d862ba8f1c9563051c5b0477586621dd20efc32903bd27268f08c3e930b438c88f485d99d208046544205840a3372410c2d905b6272228ec28f0512276a153c51d054e47b23aac98505b62ef2153c51d0b3e1d5442e912b0b42460404082a70c660d1c07d83c718b60f34362861f01161bcc12b858f1562208464c86691dbe26148a48ee105ba3a52770cd99189a0e6c6db4ab19dc2309c5584ee19ad232cc6198d630cd24942153c3c70a3a03ec12b858f0dd20f3462d86ef0d96217415d90fd024211842cf8755225616848c0808b00ce1bcc1698139054e20847b186691dbe49b48a48ee109653d8e9459252854f1bbc37486cb10ba167c3aa912b0b4246041538d1298b71d5428e8077250609cc62d4ab19a2e327466e8f631a2120863798821230e0b3c1508c4086970d2c5584bbd85b226f242ec7550a3a21742db92870dde1bcc2cf8e9b04b2098483280a5036a2ef242ec51d10ba47b287cc31314f13d8e102876499e70c4c4f44c5b81f6095a181c0ad0606046c0c4485790ae3102442cd7719e61d9465c485d8a3a0dcc42e485f848e095a42ec85d05ae2214153c6f323c6118428e808100ee0f34045856d0eaa03ec1e391d704ae3d64892866910be49c42df8247054d22163aa851d10ba11842b6858105ae0f342d280fb078e43e46a38ca504ae08147ac8ce490bb1bbc37486cb055e1d542d086272302147404586330556187c379925b1ec617042de918b250e48d4892866903aa217443b8c5b11093d8e92d86ef0dd21b2c3aa85a10c4e460428e808b0c3e0f342b682d700ce1bcc07d91d704ae3d6483291250cd2217c8a68c4124da1c3c7b1525b8dde1ba4365851d0c66187c1e38c99810216841a3856d0dde0dac3e980f701fe326492d838d249533ce6c48cf3040a32e2945cca51a8e081467252898502292a943c057250549ce0da845a95b711b423c8adaa4cb0c4c51b4ffb8fba349242fcffb10bd3976140828f14b51f7664f820519bd14763ee8e5d0a39273e16d89cea4b74484862801b1ce23b4a28ec3cd0a39491e0688100a3fb0c4c53b51ad9ade082c676451d8fba098428e82e5225517462e89254a2b30a041478a648a3b1d542d091810ada14743ee9158a21b1c2c886515984ae0f1c7ac8c8d991a49ca7fdc8931ff6222a8a6c99313120c4c8174ffb9ff621e228ec7dd04c215b428e87dd0de60f1c81a82571eb20b4a8a4c9950512261a87cc65b1452428e92688138e1a428c40950d9853a319a28ec7550dde1ba486c851d1c6e1b241728e5e9f2b1c2c7ca84aea1b31f74130856d0fba095c1e38f5923ae168437786e921b20aac3658461229243e47ac82d70eaa1bcc8929270a2931f7412b856d078e3d6406f9264a1f30a848f08c40a1b31f7481a86f305a93d662938f58a0cb0aac16a5009825243e2771c1291dc52f965f2821d19553f9e81a87329ebf14941de85c28ba33c2c2e84cfd99fa3c8276fca2f05ba3cc44ca4cfd9e1649321c1c09f070532d676990c499331bdc08c8e70847f15ac11f4c8da292453486c4bcf93be) (ReplayFast.packedGroup 6 0x38bc1e1888a90f3223438683c7079a220c44585ab205e12d43f49117101a16042eb825924d209141898878910322042c488968b37220c879884885d70504175859aa7070cbc19a93819d7e367c64384031b894dfe37686c8a6fb0b74881420785ce07a41184205840e08129bdc331066a42d27a9c333066a3d4a7d9c6330d9d2e3623d8701171a3ecc257537989124dc29bbc2a71e853bde3828ef6a6eb37843f484ae9def03242d582910a6e3bda9b9d2410b021f9411e8e4904ba02cc9814903a6e6240c3858908a6e71c1438388fea6e30ccc19a90caa6df1a3418b8c14a6db02dc981536b818231129b4c29d0565379605b8de4a6cf1704198833301b60f0243ac875051a0a04426487590920a1c43a5365865e0cd49b1cdbf1b3210046e5536186620cd40a1843a91bf0cc419985a50b560f0446f46d181b61b429afc29d2589150626884dd0a824b028c1c68b171a1bf430687d923054d7630083eea06740cc4fe535b851a25726bac3151ae94d3e9a789fea6b31b0c35e86f895232a4424c53478a164d1a8dbc317236d4d4e315867ea66b17f41fa51ada6a624aa819d13314053bb614e82d499df0a748474c9388ea3c4260fc3152065305623d8eec840f33bc10391ac8417082c649839b182a07fc99a4c15983e085c60a535788ee11c450b53558ada15bc37c5353850e276a9a8c5f90571422e268908aa69f0a4c495534d86ba45be32a916e9dbf0a3c76f534b8c3e42024c1c28d13054d261228256a68f3104276857304f544661639118a6774cec4ca534595c244cc57453438e221a029a0c56d0ae63c6a547c31306322a3a4afc28f051a257a99fc24904b14cf665f8ccd0806316299dc28d12413b7e48782931329368e0608260998717e41fa4cc19b463b7c66184f11981185e30b862309d94ce6668865d19a9459e659931d1ac526068b3828f051a260299bc1b102e1488e4b6828d142533ee7f0858e99f3488c4af4ccb9896100462945298a5219241b24c9185020a344a0420b999632441058cc09997085c0ff8cf89927324c10b81ff19f5324e665820b19254c36271930ca66b082c60e515b86620d748ad532f851e0a049975333851a0a0449f5331836209f2997c28d128d4cb614f8e2aa65733b41328d04828f0cc41ae8147087a0fb427653298f420302677c21719dd4c9e3b28cb2a64b16dc072532384c2029412c53218b3e096298fc213263b140c7d4531b84261d9298cc6c520954c5e3629218844308841098cd0a62b1c643248680a6271c4436486ed07294c46068827ca61f1c4c76d513f8caa44fa986c249188d4c2e7088ecea60f104498350c387264c24861527b804e49ea229c57908a60e4a984c32d1df60e3a1ddc0ab07760e3a846c743043a42343b453078bf211341fa5045838a05041739044a50b192c9424fa3853a3b22721c0b71c8520de2418837260616043a68fa304b14c161898f20a60705e418b819ca1f711bc87d5109843a4422980c28f052624ea97fcdc70b9a372297ec5050bc6168a589c44d16253e5e00385ee895312a47cb52fb89aa168a85bc29319f9215e85b8856a5f302cc13042fd82f20bf297bc47713793b5e2f681091dad4bd62878346a5e709840598f7ca3db1c143ca8797103e20348f68666a5e306d418652ef8e0605ec2378fb09e8b03247a252ed8c9e0a8416a4ded873237b2180c3131e4205e4180517d8d3645f2914c6ff24514bae02692e989ea42426facdf5172d4b9e37786f70dd21f4471b52e58c4e19fa971c64b0d014b8614585ad130921a6434886500453ef67de81608533043414c52df89ee076a943c6f3250e0b4a96ec57107254b6e2a4855509d94a26376830c8a3b147494489fea5b325f458982b2a3b74b2c8ed52d78a0a4b3c2d152d589ea13fc6e752d39ac635ac2018c6893a70b644e952d1865a0972967c4db09a61582966c4df09ae158226cc4e109b21582965c4e709b2168a964c4e509ae168a963c7d3177a30fa887c145221e4b1632582d0a2bb0a7c1664e078e1204ec703915ca587023c0b95275851e49d2960ceaf0bd1370e6428d9d0806370a95fc2e31e614af691686c887cf189c1f352bb954a11ec54f527b81ce3ee2833d0670e852cae2808b2b24f535ce0498d731ad610042028d631dd631a21f0c109080a17b41f052b98a1a412a95bc04301813e2e27b821d0e863e2c85f4fe588f63f92717d11f1c5e49c27eac4691fa9238e314861909d91b862df86f88353128c24e8ac511c6238424f8ad10c121b740d286d703524adc2fc84ed0dc2189c56b52b7894212742518e1115991b867ed83171502093484c41a9894612745628ad509422b3430486e103521b5c094914505ae2c7c1568e2aa54b0614952529d80764a727efcfdf0d654ad638b87130c6d4ace71592b192fa38427b3cf6706454abe05b8fb0a55b061c350830c96df2e542018b6ea5570c647ed4827904e19827edc4811fb61b52954c5070c6d4a6e199850b25354a9e0228346a54b0604011516585e205ca1f3c71122c90e2e1f283e71ffe10ec3768651036a052c276838b08bd3da67b483209f5b3eb41904f538d2a117a34ec1871ea51a6634c869d09d9481e9038aba87b713fc1ed51bf801646fa951c51f0c9a13b2950c60d15ad425602190948007128c24f8002a53f0d3c58144578ade))))) (q (q (q (ReplayFast.packedGroup 6 0x84272828f24d6215406883cd11fe025497e818b205e0c4c46182a71e81062e10f831b17dd0256198832f06ea055400c8021051e215493588d9079a23fc1998095043e2fd45fd83991805025638784b50fde1e6c81791010626242c9bb88c2804314c41e583cf0ab2216442488530e0e0b6c7f4401982aa0a340aa8bdf00da0cbc696802d066234dc02783331a720cd46a08b5303160dd40108019003e0044422886926c2233c217820707960f142ac85e311aa232446d8d490f66032427d87e30fd21dcc3958de10f3e02540764207803200440c5802102aa2f7c036801f10d207f4175418b81be0554197801f00220ccc146881c82ab0cc419783750b3615740aa818b040e11c414984d725921a9c2c48907079a216a26bc15506620cbc1ba859b0316081c238829309ae1a9c2c387791b262fd402791f5197d1de6198833307322fec6d4804f005a01bc0f0876303ba3322353c15506620cbc1ba859b0316081c2388293180636c46ce804f005a01bc0f0876319a6140c0ee44d782aa0cc419783750b36062c103847105120a4c19984d71b2636545fa804f197e00ac03787310ef2379c12080511a0e33dc12a822b109a0c6c6b144d786620cbc1ba859b02aa062c103847105261a9c198832f06ea166c0aa818b040e0ccc6648bc7198e0e5c0278ccf0d8a135c404ccd509fe4242353c15506620cbc1ba859b0316081c23882930072140c0ee8fa90ed21cd426b85c917fe44746d645c986660cd41cb83fb1b69135e1fc8331065e0dd42cd81550316081c19983350d8a4e0c26b859199960e6c41f8dbc89af008400f801122ee468c060447189ca0cbc19983351a5a350469c8733072e35246a292fd0d8a32946a58e0f20e5081e2ae855f0a62235446d84d707860f3438284711192213c25182072592237414985d71a92202c3538808888f34b43b28ca4840f2324251884f09ae4de44688333066a0a4c6a08d39088e37da0c5c15506620cbc1ba859b0aba157c29880210032007c008870b0316236c23884d7223e1f9c3f4881f101a199c2eb82dd1baa081c43444d78b5a16ac44f9367119111c631c863f22e2233a0c5c1550e160cc419783750b36157c298818b08e212cc3f4880d09ae173c2c8858912191646198832f06ea166c2af818b02aa14c423884b30fd2203438584d70b9e16043f28e4906660cd42c888fb0d3a4bcc462459188e212cc3f187c10b2222cc9708b9710b20f1c473459188e212cc3f4880d0e16135c2eb87e30fb212b49b3884726ee239c5c888c489af16b42d588e726ce22ca238c46108ee118c486937111f5062e0aa818b104a38b488f418b82aa1c2c2cd8331065e0dd429884e909ae139426f818b0c721b7c31f91710b9223a423884b30fd220342eb880f05ba0a4c2c891a31091203e19a86650c124d941708d728b93062c31c91710c7e1b640aa870b06620cbc1ba8531066a172433286091d3a108c090846109661f8c80587d90b1223d424588ef02f6203c1d08e4c8b93166c31c91710c7e13a426b84e509be0b748c985908317055438584b506620cbc1ba853102aa1c2c32f86090cce12b419a818b07f211c49b28ebf107e1724248484da41230da2e4c3f905ae0cc419783750042139400883350b92338c97e8f530e9e04da41fc32f06660cd46ca84011b691cce1978333076334b41cc8d3883171fa440681550e160cc419783750a62197c0c583b10b920554198832f06ea166c2ae85310b9e16ac2d487332592300c6d88d9d009e00b427f835309920cfa399cf5326e2122c0db88de8b930554198832f003e00442c383990742364c5fa8c3d009e1ca465f43b186620cbc1ba853102aa1c2c32f866703161fa440687e51c921f8c304849d066a0ec41cc83a1073a365c69685c90fe6111c4758e9d02420c6c0cf43b186620cbc1ba853102aa1c2c2cd855f0ba6173c2d285ad0b560ec439983c7114207a49884733895a211c42643b1852605520c5c331065e007c008833317f636546d48d39009e13fc84880df01ce4daa0aac331065e0dd42cd855d0abe14c4199833511b22424440818b10aa0f1c1e688e5120623fc0aa88f908c60de42578bfb1b2a36d46d487e7009e207c1d8865e82ab0cc419783750b36157419983350d3a230c198832f06ea166c2ae85310abe062c42a83cd11fe240c1e388e51212220446c8333066a12d43f387e5103e3924333865f02aa2fec6ca8db51b52013c1d8c4ff080242420aac2d702f211e4197833110a2364c5fa83b1107e04e40aa873310dd21461cd8f7c831721440c588fe903b34b469c839b018230a20c5c3c311ca0324484818b05ba220a0c5c7090786220433390c7104a20743a5937b0316220e822886e831723cc47284a3027605740c5872a910318e431f91b290a3037c48488d9095a1ecc1e887e926ce378445580df065e0ccc6eb8f771a5a0e6c69c48498c7218fc8b88850908f0cc419a829310b2214c85a820710a24df4423459b86620cbc1ba859b10920cc41978375259a192c4468331065e0dd496682d710f24b244408d9d1a92300c6698db10a060a4c027928090f31c448c742eb86620cbc1ba92cd22c60bac94283d126ce3b2a424c331065e0dd400f8011079e178c6d1459b8a620cc419a859b079615644458893220642d4443459b8a62223443c88490b36) (ReplayFast.packedGroup 6 0x1c3c00e8313118216b414491f10b023c22134c87703ae07540cb8c67003a09a445e889911fa16b4144870d260a1e6c3c688d303ae074c89f88f1094207540cb8c67117a4964230847f08da23b447b86950f3a240431f86e305f621f2134c26910ee130c17c887c84d321dc00e81d3112a099c1348cde912b130c44a870f23ae02cc7884895832e47c42cf8877003a075c23c88d70b5a0a2444a82fb1a1122664558196912b12740eb81d30e1e3c643cc8791035622843f9487790ee065c00e81d5112a0c4c12c8cff0b3e0a2447e489590ee065c0ea91d704b2167c05983130e1e00740ea8cff0512235c0bc923a90ef075c0ea819718ce22f4261c1d703aa065c633801d04b216042cf88b9118211e4261419790ee0b84868855d032d21f600e81d703a607546818d0904ca33aa43bc8771132007414088c703a6337c64f8ffb04060dcc5ed48779132225443b91d701661c0c41b887c914318e48da489d8796125244cc1d703a6075418583090dda448a106c20d192903be06480ee91070c4c45e487388f63a4a411cfb71045218616d853710a920c623488308fbb06ec13f46d3862a0c8a00ec01d0da622020cbd2cb23e100760ea801d116a1c0c18c8257032e02cc452889d110620dc44c401d915600720cbc1d504b2095c2c080b321f505860368160803b1f7444f8899003a22a438681d702f20c4c15c82b302420b5c19087990ea6065a425c6950d951f7645a8319003a075c3ee91010f321d4c15c81211096226444188a508de0cca425c31902f2065e0cb80b323ad1f7600e81d705ae0aca00ec01d116a0c64454801d116a1824386884b114a05ec237868b0fb9212e454801d116a18243868883113205e434688a10fbb3f7c05991da820f11bc198401d915222cc00e88730fba0a3c44e8089079a229a044c4791d2500760eb81d518ce22640bc88a911661c3400e884b04ae02cc083808910c1041e45181971c921e4c19082dd0c4e22ba044c1d301120bb4118401d83fa075c0ea8c67113205e4459870d01be0a4c19187990f2e1d4c406889d003a02dc818825f183230c40cb847f0b02228c08385d28fbb22a442582930e1a0c8c3cb880d03a6075443982590fba16042e948b383ae075463383131131228e09488a29157075499048a38c66228a450c4831139220e0c38882913f075c0ea8c66912f0a3c29b90e6912740345ae48578022215a1cac0110c4a1bb49288394911b029c7a3488b8bba17942f7431f8e06438418f488781823d1c01d902a9107075c0ea86a10621220600e91d690bb4cbc42e487588be116434a849890df28448998a1690d3488c149828f125d216e4af934e90b3055c5ef48558e1a4392429cedf2675214628285a28c33004430c86291cad213e2af82ef109b023411d4849a4da0572423c4ff067d211638b8eda907f3d040db8ed890771c5c82f48258b5a37d4926481da4623d0a40cc7170ab619ea407c6ef0d95202e29881be8f131c648b546898d121a1c26747838d2e3a6a3c0cd4f1bda34ea3bcc6ed0d951dce16d92748e471a346ba45698ad236146be83971b2101c639180708e670b7493846af8e120b7480446a7854e4c42309c7151075184699285e88baf0a7415845c985b644ca2cdc2dd2201164618b8eb68b0f1abc3f244e98b5642da121c5f30485139638682890bad135e27b8ee6899716b488644c38b5a0a2488643e3a0b20c8a1c1c0b709850cee1bc8e1a866b192c33e433382f6066a198c68b0e061aca197c64b203d0bde3c48b5c837306e437c429b8a06441214cc64b059d00be01788148487043417b829b0f06090a0efc4a1093e0f8a0e8c1cb09fa15943af8e288317140c81c405198a2062c6ca83a11879007e77084d71b2a0e7c61e40199cd61cf2008c019003e01440088c1a80a3007c0288c59031e32e2028c01f00a20a640e88ccf032a32e20e8c033066633241cd833b0f4a201c3cf812101320cc46638335199a0064230832f19aa13fc2f6861103a232bc1548cb306e64ce20e8c5ed0c261f246f9878103a20434853829b2082077c858838318e90cbe20f88cc85330ccc00f8cc900a20e6c0198335199a13941978e850802333c66a82ad195e132c19e879f0f020a62265c4fb09ea334c66886c525f9007e028832f06660cd484390ab07f21da43bf8b110b92007c77084cb0b220cbc199818b18a213a427282af0d8a41e497e92c90e2e4b8a265c3350b0e0e6c62584031821007e00c8011803e0044265458786660cd46da840318f1062e1cc818a80a30cbc696832f197e166c1978587065e00646b18051042e0dcc6cd4051866a0cbc6cb83311b260064353826306e6366c27b81db0ec2379c3c0805119ee0af414c8d548d4f21d41e792688b370cbc65f83311b2600640fe859b1ac608a41178cf71b36146c27b81db0ec21d8c6f387bb00a20a2429c459b865e161e18d8d7689bf33241cd8c1a89af0e5c1d28c4488e31c04787442f854e3c6a103ccb9042a2fba0c5c3a71889055614e82cf059a1bb49784021873630a200cc32f06620dd40aa801900422f7c103818b19490bae27d877283170cbc696802d03fa08641018d1319ca062c15e8d0c840f0f3c2f1884f0e6635220c5c3351a8217cc1978d2d09be4b3471b86571a96100440c4095a19a07fc8cd402186620cbc1ba81550032)) (q (ReplayFast.packedGroup 6 0x23e647c900497132c647a34b858e2a3d6a273c48109cd05c60e2814302e12e0e02f805b03812dde10e931c96e7104c86b4b71a03205141fb4b6d89fe3b72008c62100212da605681c096cf1a3418b8fe496ab0bbc33f48d785c2235a5a6c391071e15e422d477b8ef621425a5c27323d12d261b5843e968740f45e3431189fa076a003c00706210176003805c8a7b001c29e4525800e1492445c00711152cee0039354966f001c99a4b2d800e4d62594c00722311b8600386e09643001c88743f1800e0fc22fbc0070bed2c6600391cc8bfb001c2fe45ef800e17ba58ac0071ff12c2e0038fdc9603001c70c47d1800e1f422ffc0070bfd1dd60038774919f001c4674119800e046257fc0071d692bee0038f9084eb001c13a4829800e20a256fc0071cfd2ace0038da69187001c461486b800e382a3afc0071c391bf60038dfc8df3001c37c41c1800e07022f8c2d70be221ac5f144e78dfa4552255c1790d1a3f7a253c3131f5a3ae2252c8ed0cf9124e23c84e6870f0b747c44007966e0e1c0038b9b094a129c82a8490871b015c1168f2c870f2db41b78b0b166e129425583870ebe124c5cf83d10bc62d545d182150dd61d9458c83990719124e28184a50956124c10e87430ec61eec83e83d08ebf12942558b6d0ebe0db45cf83d1043a1d0c27b85c5153b1d8c3dd9092870f2c2c59b80df070e2db43af836d22122e7a1c3c0df16162cdc28183872192013c8fa821516a91bde26a85608deb0b6c07546f19d460b52375c3a70ec91a0e019833e8bd7140493e404b809601c2132c03524fd001e1328461000e1bc4375921088cb258c232895a8ad704ec8114007800e129425384e723a62ae2273c46708f62aca1c6c4a709561a0a132c007094e2e140f2c4751539001e00381e51705001e1cb8b6d06da07945c1839716da001c1b38b76800f001c1b78b0a800f2e7c00384ab094a0f4406f9109166d079686a8d74800f001c25584a709ce0e345c14007800e0e5c1ce86f70dd62dc41b685e8800f0e5c1cf832b0b8a1bdc37886eb0dea178c5cf84930bd613740f2836f06d62c545a6852f000e2cb412a8b3b16e6072c10b8b430a7215ac3fc87ff0fe21dac2f6880316d22b7c59041e5973e2c640f28b4b1652088c57d41e5973e124c0f28aff165213dc83341e5973e1bdc37a8b492192078c297836704aa2c045968b4309ee09940f24b49973e124c37b86f10dd61bd41a4852f000e2cec29c87ff0ed62d240ed8afa96932e7c2498b3b0a721ffc3b58b9f0e862cda2f5c39f1632178c5cf8493072e17142f5836f169a2cb427b8217210614e22f5c3970bd61d7e5bb836716d917ae2f1819709ce0d241ba850d09da09542f58b9f09260cac5a481cf0ad62cdc58584f70ebe1d0a59dc4f309ee2cea273cb6709b6138c27388e696cf1bac6ba8d7d16ce2e241cb8b7096cf0e8c1ce8b669afb134c27384e306da23da6bac4a70956394c6ba44278242109a6bacba307522c625c2c4a5094e2e142618a9e8f7b191c32286f311ce180a225c4a50e2a1a5c29243ab82f60de41d587bd0f821f641d986db089534ee23b865a9a130c5459f4d038266459267fc62b0c3613b267bc287051a2782675cbbd0fa5338e20b8ed499c3182415b4cdf875234ca18fc68b08de0c7a665c5892145322e2378b9098eb120c9b6438388f20e0a45cc5ad10a905be45c816e80bb018402e4c678aa6151c2764c51816e38d2625c1870d424622623c477096531163258878866b1c4419a400783c639fc2918006988303640114c3185c63c5a60fc909049a42e42764311862207041388ee4972f442c73a4b9182f63bcc3ed910089c31384291852100ca008a588c6950d912b6e37f85891fdd257e37986e90cf524362098e768a7f121c25e81af02b114f629181d30a0e19c470585ef0af613b225fc53f097e14f2292c52523b9242e0479290802300449a346178022185a484c011245915060088540920f00447f1490380223382480c011261923fe00892da91c7004447148fd80224a7247dc01125791a660088698871700441c548f980224a8a47bc011258123d600892a491e700448b948f18022410a477c01124a11536008854c8b2b00442ca48ed80224a4a475c0111ead23a6008910691cf00447a748e5802248ca46fc01124bd237600890ec91b7004487548d9802248da00bc011002d235e00891ea899b0044266473780221cda396c0110e5923560088e80819b004406648d18022401a467c0111c4d23360088c40919300447a648c780223aba462c011188d1dc600887708ef700443bd48c380223982420c011108123060088e40917b00446ef48b9802237720a5c011029501d600880748047004401144ed802213b245ac13b222122ce0eb81d305ca0a62457c53723d922ae0eb81d305c63ab2454c5590c92433a43bc4d510ed1e3637f878c8da71c0c36941078632041a44bc2db112d0cee235833a914f1c0c60f44e58b5a1392452c31925dd0d561cd835491471a5492148a1851e467a44cc2e526bd225638784b480e704fc0394883828a4572440c645191521f60088263003a3b3235ac3170d6921de26e91c08f1b0a2c7d346e385ba431a35bc4770d6d130e23f8ada85f73bec72a419791020f340cb42f982f240c2134c7151f01065e0eb81d5032e319c13488831132) (ReplayFast.packedGroup 6 0xe4761526d810e01f40cb80228353141c0d451878e064aaa412c2891049402e382900a9daf101476b4f018e0a3c028c1c469230532269a687d2962b0c5c644456d8ada2c52468d18711a149ae1468f8884cb146413251eb8b3a065c47388c70a5d015e1e78e47032e024445e805300ae380c8f55269836a45f292fcbcb04e207dc0085251a2e64672926d0f1193946b699991ac9c8f002c723524381ba070291dcca517ae34b2205cd991b3e102c638523796320302558c1971561410e5cd9042a46700ec82d8090a4430964130803b24413246648892f050e277a706ce0d13f948b617292c4a0bf417c5f9cbf31786088c65e519ba33640ca8f8c2d1230e22f24e7c9cf23e1466e8cd8f56a297452c600522388be11742078498a42341ac12c421384262f7a8cdc483167e27b40bc919aa4131d54819498f942a0b744c7520583ee380a4d3c2db05b2269a4e7c2d9139d47c651582dd132547be5ff8d450446371a8f5ceed211d478e24c849508a210a28eed1e7119123ae8c388ea873f3514614839f1a71476e22f840f1b09475e2ae823aa3a732cc8438d62a39b1ef486751a3823607027adc319234538367ad8a02900b042c4028e0c860b095c182908ea3933b2c12d51c1a05e27f28dac7170cf50c1618282b0a367002c84751a7956e29ec81751a385b226be18989aea33f0c6418989f2a33b11fc2418ae4a33744042418faea32f0a8c1845193854a0c2a8c7c68d1ed1462655c9197153d3da63818f6896231b3c58884909aff35fc5f85067829610f2673cdc7199e36b48848bfe9563231c55845b1a2e62cfa2a0c7130a8217a42d890008ffb153483342038ffa2f846738203194d45ce256847922e53e2e31088e69aff363c65d8f8b1afd191e38b8646a2e711d495d517184ae163c00f47018af62aca323c6470bd1161e3808587095d1dc63b88db691e323c437c516ba64e358a8b1c0ff01ee0702254c4a90df1457638986cca01323b480486b90df102be057838ea2ab44446894bd58a9e13b23fec7fd17aa07fc5e44095812a49e2891cc9f07b2346a88ecd2d07b2329288cc223042e2f1a88bcc61194a421c696511197d208546594d65842e421c6b250f197ae3442810c2d91f1116562ca8ecc86c30d848764fada1e20c8a5f3cd5f196208745f34bd3826204b401146478b6216cc7d64201843208045e945958b2a191c9a1495f8b6216cc4af46a1a0420fcc35041d186560742675cceb227d443e28091f4a21b23d422c510799762fc410e8d8ea20b0ae4875c3f3270119b633690eaa1f7142c31b50ed917a008c0e0811b05a943ae59d8cfea1cf48fc54f50e5853a45a20f2c1e5155a11a454f41e588f20792870c4752391437651589ed21af1c2492c50d588da2882807c5f1201d198e16e8662a04b17bc31b4ef9931628044fe902513f117de2fb8ef909d94346328852e86bb19441ae50cd907a2f72864c999114a2642030c06102860d9285cc4d109ba18da815d02b11c942de2768f170bfe4652136c9fd13ea09b44ed50b183820c1c37c4dcd9806373466991091b61429e23c865aa127262c4fe83871401417e64f8d2517b6087482f507d994a2f7c6a391091a6d41ce0a686551dd9419e38986c8a0bf327c6928bdb1a3a13dc015911aa0b317fc15950018c2e400207cc65b153d03ce07c80f2a0ab3c5c763504383764cda820c1bb058609f264bcf1705a92ac62bf84ec8ffb08541048c96828f1ff40a38ab0a07327b43468a2ca05701040b940f381e61bf403a48bf89fe140c45f8cdaa047029c1e0501b82ae406a6ddc3971b7519f637986e90cf93d3e34d869f11fd1d7e37c875f1e9d40360978022a00f1bb4803500991da19e2803c57f1e2d1a8635090dc9ff31c4c2f4483b91da20ea471c5b111c6469a7f7c5fd1ce134f62498d3c9fd33f8c58c81889fcb0b0437c4fe381fa03d40e043efa2420fba003c29d000d3f761728cff0cf53ede7f083d09f5b33fc8004fa98c96478a7d3c71116153e46131801d1f033c5c37c4f5ba48227a25c8c9fd1442120c5c84f57933228cc51691bd14053d4e0e482c303810eae23683aa9e9f1a6c27644a9895219442764c53881a314a1aec35d0a5d31f61ba83c51d9d304e34c919c981f481463e4c0d981a304c1cc8c0e9e9b10342058d989e2f194c32784ec9e1f1a64784c8f508b93c16131801d0b7e16ec47190008af315e437c425184a213b2773c66d0ce61be2772c57309d937de1118df69dc323c4366416d836206ec5cd816c9dbf02a406e4edd91da19ea6add1ef1ab53b6629788c09d9b395c37693429d97163c0284eb7832e1c4c47486c89d6b065c46fc71311be17a2757cd5b1d3b39ac5f74e858bfe0b2459d84ec9d033b3c1ba4e7f90ea1242735c15718d5398645e81c09caf189c72ac7110d91391637686e50cf539060148fb89c4f08ac7514e1d8bde17fc15c4bf3842e08545f94e1b91da230a70cc2a50565382e35f85ee9bfb0f041e84df789ea3c126fad1990e59257e67f895e9bbf433c33f850b11d9377615180229baf044c0114dd58e221b1e46086c69b6b23b46d3c2a71185368e14089449b23238c2524d858d3211726bec30704a535d62b2832b09f217b47228e0c8307060c0bf802297c7058c0b38b889747141482547c58f8a36825cfc2e91f992e6e096813110f9))) (q (q (ReplayFast.packedGroup 6 0x26e2543c31906262a1a8d1cb3b10a119e633c85fd18cd46666aa8d971b2a090c6834885a41622128b1c2a1129d452635f86b91f013e4690c871d16753bb614e92f11dd9337e2158cdf08513db647a845e9a5718b42154021804203ec6954f63832e23227acc6fd11913a268a4828f05022692723c023022f045c8d14d4f86ba2302695d2330041342e31982ba90831ae456f8840981f1c649714c0d981a303c1d083a718dd33be10b931c99bf11441fb4c2f892a123a1c9c575072530ae6158c2519be34ba615cc2b07460e946174c2b9a9e0e9c6154c2d92ae2a84549870d01dd243664f931d1a3519ee388867a8af346642f745758aea15e207bd1d101ed240e161827491e70b5c33f48c39eb22c2a447c6250cfd220644088cd15fd1f8600f81e522bd17462d685d08bef065c46145d98bb217da010c36f00411cf67b185a2894b168476e409189063d5a040c6db1ed901663888edc80af2cec2d140538e221b2a018c36b1bf900861308021078e0c1c029809100620c6c90540318042015c04080310122129402c91d317d5129612b85732435014e0298020860f163c12b40598d8a007a010c02100620162010c3730062024402b8021060e4d4c33f862720950c1e048803106e6008472390c507860ee496e8571060e168434a84a51896423a252cfe11d423e4435f82ba860f34ac723809100ae43ac15d9249007a3a844798205211e223c4f28a2f146624e4515873d188d0bd6313826d8e22129202cc2570ae6015c42e819704da016415d426d807a0c1c37992fc841723b49a140ff853a49da07bc7e10df100c6172803080ef31340c78c8080ab166478b877c806300c40488055010201dc1e383cd239203dc07f805706e6065c16b809100ce095c2b9858f05ea09b409086fd0046091c05691630586082c990477d854e2cb217ac50b21d61afc35c8f17054e1be2136c0f701fe0ae45e582bf0582458c05690ec80ab015c018836b1a5609b402a826084db00f4154826c80ab21743e9805507a23f840fb8bcb260a187c875405590ba065c12b824900aa016628590eb0d7e1ae44818f8080ab0ae415086471a1621a2018c03100a7095c04883c70b1e0082018c091266a391c048805700a6016401e82a9060e3a2402a91cb0ca619541fc908f2666397c17a8c4b121a4b74616877d257a00c202cc3c3218a309c88b86c521d5014e6958e47032e015c677803d05520c1c01180550de60164029908e99df095c2b98e47032e015c1e88cef0a1643ac30f86bf0d7213347c04cef97960ae47f08ceea66b34b461483a71a914cce61383c3218949e61249278a65f192c46852bd80724af2951c6531e5d274e4e992a31329274e16d89d29cbb0f3442d4bcf9cba2f3a993c32d255a41aa136c05510b90246136826080ab34ac723809111e61bcc02a46f789ba1bda6e2c3fb1b894c86698870f1f424522986c28913cd4aae214842b07ee122c42852698632285a92fc2a908550e162b9921884db497c1c2826d00ae0dcc33f93530c4e49a490c857325554c160cb929b0da20f426a5cd4b1a5a101c6a252fd9c8e34ac479885ca5f70a3c55a52ef97ae101c66a52e19aee2f5c65c5009854e056a57fc7112011014e01e809100a6391c1e881c907822bfc0c392dca5b7095c339c57310a119b6339866ca2bf36645eb8cce844308848af52cd946228a49b789eea59328ac519924113e14b06466827ca57b00cc60b52ab8a3a4a969a08f1b054e168a951c2dd145d4a767ae88d4a5272ad48998abc89af0a7418686ed1dd900c66128ca10062135a940cc9f17ae346a93fc47b13a949f655189f70a6e2a821c2c37306de0e1293cc1f709d90e161368755070909b61b99269079a09b2934c05710b6497e1b7923aa397193c26e8f2f211e49a416a511d86322af2875d2191ec715cc12b4e8789c64bea695c00d1d0d342e2158429090e0fda136c2d700ae065c685850b04ae15cc78b8573047a142c90c86bf0d72187c37c82a712063d64266885b0cd209b2685c1971a1616642d08f1700ae095c69582a7165a0dbc7b1509794f643e429b8cf29ec7065c7b1851d01a2091c13e82c3212e2f2a7b1cd4b1a8a34b4203911c9a57015c42d83071a422f2c892866919e5342e695819705ae015c12b8d0b0a3a091c7b1803d117a425e01e8077004604448b14f63979619a48194d2b80ae216c685c257247615cc7b14ca3977a14b417d464787f243aa1c2ccb31ac6344c8af8764860b065c323405784c20dcc12b8057032e15cc1728dde80af095c1e78e470bba16742f2859f070a409444580570ae60dcc1b581971e2e1be418391eb24be0c12183cea1212d015e12b83cf1c8e17742ce85e5070a065c44588e70ae60f141b983cb06d63c5c02b86f923d607dc12991cb060e3d4a26fd08709bd1df661684d7210e49e465144d79942342c26b8d2a870b095c2ce85730bba17941b9836b032e3c5c02b803d179638748f5424184821df41c25279a10e0e6c60b40219a72008469651d387f2474a93ac29d0615425e723803d012223ac1548054a06f00ac84b4619832e1862471c5b311c537d62ed8df48ef715bc3bd4adb88d62b6a42bc89f10ad241e81b89069207065c481490189a62402703c2dd1c0d2c562418b1491b7195446d487789c621da462c19711891a6e34d91929d87) (ReplayFast.packedGroup 6 0x32348494dbd9b7a36626fcc47921a930d60e68df92181306660c931d18691de63738778996b32d4869536b8c3e49d448450d186c643429b3cadf12113cf62d68f3ca6c71af459685250b8545be0cb916322de4d8a4b7c31912dd01562d08054a6cb422c825845e88a30c644eb4275a116125c0fd8451089e09d29b1d08913923e029b0d0a313fd4d7e3e88e5ea6b30f441db92bb803e4aea6c6cd8d1b0d4d5e0cb85a111821b2a76cc1970b423b629a8c8bd05a93b6636586ef1db14cee8f692549b4b4b5428084f71b492b2e5748acb09d225ba8f0ca8724a2441a6a7c6ef1a9d30b66c38581078647846168a13125e3d844fb4c2d890630b44ab806d1365478657491e1159539de2fe8e76a20f441c99bccbb263a35e2752c48108fe280a1fec3fd26c53716154829d220a0b946578ea50fa532be6e28d8d23a632ba6e2cd8723a6371a657cdcf080e366a378cf170de10ff6657840707f932be6e28d9e898732bc92a41e589860792999caa5062a29ca6c6cd8d080e35da885c143087a401e373900695cb0c645724601a13225f418583090c02442a996c5ad21454c8629b85d2850b14dc14252bba6422a7a928d25125754c865508e2f12ad3e860368fa0a4eb0dd41ac83d0a42302dc0784caf9e16174a64dcccd193633241218caea3e7137c65f4683a5aa1a0a2b6c56d10a1401e37686f30951365e171802087fb0ff46cb4dbda10e306c1d28cce98a7314c1cd8c79081a36f27ecc97d26a20fd27d6c29d21ca1bb4185458d8d3e49d219ec33d0b193cc61e785c5125e284450b8f7913d5117e34c845e993b45cc2408ab88cbf1c1c7ec87070cbd30be57d8c2f0981308668c8d11193a1bac6104ee1a6463d1a718c8c10d91388678b8f3096d3013c8f947b781522da20b6c16d04fd130657d9332862313043db8310956338846194575a00e4cda29cc1971dc113d61e791ac859f1c0c7d6423992760c5449441db8aea38c2006c00d032e2ac411c85970b3a3c5c16782a111ce144c14e859f0b8a08448cf8d891aee13d40ed8538a22b467c2b450238142408a861cbbb081a3012629cc53182130f65fa80e71879342649a893b1a1224a26eec93512764dbc4944ab18bc600324eec935226624ea006c23100191e8e18c893a867b1e8c19e48a993fa280c9b789e88c5f3a0c6ee830a81ef416c0fd400d8c5e00341e58375078a31f4768933b177a14b498588a90592181476d85b7265a1c4c46a800b13ba03dc4e787552282403c5589357029a2a447e5d19f1b0d2ac689581971f96445486192791561277609881728c5f18bc00690291e6118be1e5800d2052433c1e783c5042203dc61f82d30376052470189c9266e1d544e785e90df612d43f48de1242234b46a483a713b903de1e283cf01ed187630e862f09d943862148437264127760768fab018e27726f3ca1121c2196a64ac48d1f65076e3fc87ff1bce1dac0ed8c95039a2f1a9a5c1c9246d4c4e0cb88c11d351dc63b8890ea4231dc416e8e3e801b0f2c006498f862629ca410c821131d42de2f792a8a00f0b6416d89229fdf03ac16f89ae9d7f0c644b14eab8b6e4a726c0c19724f23bf2617c24d09d90036006817302620f3c4bb8260801b15640064771850e261a07bcd631ae208349a5400da6b20f141b683690bbe179c3e9875501ee00348e485430a9e0f3c0cb87710dda3c5c989935f1e8d1dc60cb86f9269e42dc2bd8258801b1d548e48755139e2ee402080091e5a00342a1854f032e30bc3b886f8985f193c93c900687630ec46a440f7a6b21d542f385df06da0f1407b91c90a86153c0cb88831fde42dc617932311d530be1e786ed26c12ee62c7825881ef4d643aa836d078a4724005935911061d541b487d30bce177c1b683c5041a273c2a1854f0a62065c0208bb91b021be407b877191d21a6423c8495185e1dc26c0c0411106273c1e79337032e18e43278f17120236044c78e7121c23afc7558e3f850e27926c0c0410bae0fe49088d8119a64c746ce4d8187f201042eb80250b8a0aec319919f1b0238fc6bb4bb99a922f7c6968ca518c62ee427d9074a6c303049afc0a7049e15fa9acc3cf041a0f141b68d631ae24d2e659934b269a4c741cc83a31ad235b4729888d089a4b4a9a7c5b71eba4d3a9aac06311d54d4e0209328a69f234400d88d49fdf16dc4834875862628e2248c4911fde21d2989c2c90561162e2c581dc81bb037437e49af863226ba721c70d1c85005600a9312a193084c86451558a120d1a69fc3971a7d356698e8d589ddf3c5c0fb8f3080c301841ba4dfd83aa4b7467f4bdd86d237f242cc1b11ddd087e8438bdc8427344c42c8c62841b45541099155043e08329a6d179269732cc5eb8d62a4c31f442764201840249829a3cf1705a54d060ab8bf4a67738ac63e4db7873236da99bc90f05ba24e2999cf8309d94c86214842b086a2a42989c01303122e0a982cf17059d4bf636086f8a5e3141c2b052dd8aee15ec43552bd9cae1bb443c4ef780da3bda806c135201949de1a28022841b2f7c10c8ca484030804106421384262f1a106c20d178d48ce92a83251c131c245774a9b9546255c4fb89b315361c2470451cba696472a90dc627262531fe6388c7f07f6320253ec31314f9482e18c8f68a3a7467c547853701d5472e28588cd0c6e16648a45189a312)) (q (ReplayFast.packedGroup 6 0x1e8c1e180b717851dd611e885d05ae1dd46a58c61092e0aa49564661a0d6467c330477d83121ba413a82571fc2163c1228c8d233e2212330c66125011ba613a82348cc3308c68d839b1a3d10d60c490ea81ef422c07b4385977a0dd213ac77d070a09d4285860903d20624965805d0b020b5c74083cd0caa05bc02b82e5086a0fe43748d210a0303ac5478501233e1b7c33046e99a9a19321c2c27503120e121f6c1c7248d015e25b805684eb0b940f4805d179607d413a81890b020b5c1ba83c3261604541f68257086a010465788d50b4a1404326ccb9210e35da280d19f23a603ac54787050b9e0a3c40943ed80ba0f341e181e9057a09d40c492cb05ae0954122824707da1ba44348a87185909d60f4805d03120b1416181f506ea3a041e184b7097238445b28274886b3dd47b984bc87db352c6c691711d7e457c9778c3c86c30d8498e91991aed0d8664d8cb8847f316498e8c70839b426c8bb418f90ae3dfa0c4c05d032e0dd41b085990b4206240c78f5f22920dd42cc818f1ebe1c541e6885d0786065c2d083f719123c5c7c093630d2a4d748a6924a831f065c2cc85a11102063c31991ca831f16842cc8715032e0fdc0c784bd101e4cc20c7cf1706ea1af4596852522de23320c4c05d07861c541e6819706ea0d842cc85a1177a354c15e930b1d02073429685cb207e098c73e8437086a46a41f68c1304e6203c92284b91206062405191bf031e39744348fc118a6367c6838d95047e355226bc4dd1cb62dc21fdcd4107f634b21b0c05d1586065c2cc85a106ea3d7c11a81cd86ea1c5474085cb0951017643b850100ba09541b0864d07f21f8481a8f3f0ae60dd490c8bbd191a135c0e648778a0201740ea825506c219343f090350ae621da5d3c51d21a521de2d083751ebe2ef478b914900aa497c16a450180ba0d843f0864d10ee091c12282550ae648641fc8501191a07368cf81cc8a0314041ba48778b4215cc0ea83c706ea354c353464d8c9a1f8402e825506c23cfc2b981d505ae0f1c1ba858f177a323443b92190932306400f851c90ef0154894888522e233ca326c05d048a1f842b9864d243212648f082e5195d19361b0805d04aa0f1c2c7837501a23cfc0ea85a1054e09f47ae852d0c9a49e23f0cac3046a1df66d283748c9b0dd41b2864d0efa36143f046e9857207d4806436186c21bcc37486ef104640441b0c05d06c2415c1ba466d945a28cc1c3899886c3017412a82e106c221741ba8bbd0cd91dd64ef8a13174e24ba336cc8d24a50d8602e824706ea0d847db850183aa0af4768852d04e2403400882b886c301741ba83611f6e15cc12a82e50e3a0b5c90c83d1196e0d5c73b849907fa4aea1dec1d5036e02a48478e7505460aa402380d486c30f441b0805d04aa07541ba927520ae0ef4484866d1c160b843ba44dfa3e6137c2808d9e8eeb0f441de82d7058a2cb49ac801f10b6352a336c235191a3f8442e9252877f075413881eb048e391a1b0c05d03aa15cc43b83d105ae0dd493a835b077a24242f582b9026a04bc01188d50496369411a8c8d10ba435210fce872116142c94d815b078105be845866d210101761df8d1d1f8e095c6468235017e02f41b0819701660b5c1ba80f501fa01740b787750572087c60c84991b8a2f3a3bad08b032e0b5c15592190cda3804300d19f2335087e215842923c61dd202ec19705ae0abc02e8c1909322f3c6c683fd0c02467a02ec2af0242037c05983f9025e2324024805d02ee3494707821f177e32849748ca89a3b095c1df8d1d032e0dd47688f4b01ea03f46d288c90a16485478d4d1d84ae0efc0cb8d1c843f47d410f4d1d9da203d407e8f58877f3e441df8c8d046a0d840cb908b1a3a217488b866d21020fe4846cd2d263a32927c8c2af04ae0efc646823506c20b5c68e885d18320fe44868f47243a467a65bc2c51f222f2a1dfc37507a23bec6d2436184ae0efc05f80bd211a16642d0819706ea03d407e8cb722c63c5c1b08908996f02fc05e8197196d44be37e9176996f0aa445e8c96877f095c8468c8d046a065c93a8d1d26d60f4448483bf0d3632dc84d885d05ae01047a380a321aa04dc0b48165038143561fc890d1f124832846c5a11e9540fe35c86bf0c3e4d9a7a5c3751b4a3bec95283d09b4b0b845de4d259a62147438791b09a3b3bec7e383d097b7327c5ed802b193e34945ed908d1a3935ee5248289156934be98e8d2e97072e0c16192429a9b2a3c18c9300984b24244608606982f305c98e8c24997b42cc9a84ac383d208d24e2c9c5124a13a44ea4969958625a42748adc877f0efc1ba4cb790ba445a647ca171422284c7f6892e983312646a58de697db21f413d421d994e353410e8be0819b03347a5418f9a42318c0c78c2890472fb41ba46618e0a14dc4118660978727d488e85ab26c12d96985841317951cbe2d585ad0632295a341ccbd210e35ea0e6cc1916ca32f46478cb717860734397868296cb2d946d281dc9d030f0c7404d53a2b63b3a678c0d507810d8e1b187d293af4bdc4eb4c418b5a1fda06ac0d518812fb659d8f5f0df107760ee931d0ec235ec678920317d921de93a861c901f1ba440743f7891a1c545a8912f08462c1c9ab81af025e1a543488e9907ed17ae15488768a032d945958d5316ca1404714903f0bd5434e7c491fca183) (q (ReplayFast.packedGroup 6 0x46fc4848041211e16fc0fb8fce90af1c5442b82b30576044c5f591bf22ee00f412b82310476152c27682a5169617fa42bcb51160e06bc37688dc90130dbc77581728fc307c4119477d9f9a07a4123823105a6021c45e47758a9607c411b473da6ae07dc76c46ef99120af467540f9a3aa03e234dc31906262552330c483138918761608b3a89bf010c84d84de8c0f0a4c937419585c606522e1c36f06da08d20cac195075f0db40124195875e170c0ca8025068a14342d1857302b64ae415c8257053e0afc16084df09762cea1d7c1950b860b8401080250c0e14340cb85991e2e2f2c1d74607804a0b840cb85c3032a217428683451796458c15c85f7919a0a7c48343af832e0d9c1d78607091a203c29743af86ce0f441d785f6897712ec91b46078e2a230458345c3804a3f1428681950b861cf22ecd301130628c22e1d1370a1a0d1c0058fc5032e16648b18f171796423c48488cd06ce14ba26fc19706ce33c41e8419585c2009430384170552065412a909520b6137c2b6c85d0b850656012860705c20aa412b836d0a1a065c87e84170ae6168c2ec84dd101e0d9c2b6927910ba065206bc0d7145e2894505882513c9181e76a802489df07ac27745f797be351c6728c351a6d17663bc8c248b8734046908d391a1a090c6a041959a4230a40ca8d448adb1de42978c2489bf009402290fd032e14341a384df26a6203c0ad45219ff62432012c2e3004914060cb83f1213633c2012c02505c2008213bc08724da091c13b44df90be403225ad1bf010e0302215c2572162423a1fbc63307ed0fc60cb909b11f9023604683e98116008213cc61f1211080e2c084611ed105be87c8313051228d2066cc5707b23172058d13914c1014e54787050e5e3e1a012c0250162157c02980cc816300941f4805380a60f34012859905c202c40cb850525ce4522058c2e50162426c12a82e100a60094282858105ae397c71d91810dee147c1f8827920ba2174690842b165a3a3c1fb83f502de45dc59e8193040510ae5968d4a82df21740b743f18e2a1a543e840b185ca014c01282e11cbe0f0c28f8505230238ec0cb85990a62095c2c783f11d1e02c48a48c8910ba352c1fb8c2715350fc628f8b2c80a7014c012850510a2056c2b78ab300a600941f4c2e125ad0d8e6978ca681f32ae42368aec819b15b4012405d80ba09f2058d04105aa0aa414f8047120d014e07c80b1032e03341b1802507d219d4477805287d3065c05f80bd1c76397c45e85210a3e033c07e80f521d903e61b180f90049081e1038d2081f30a9c36186bd032e16642828f80816303341b18599004a141416b90351e7e02c444f869718aa39d412283e90dce19dc36186bf1cbe14841e3858f087e3c3472d842307fa079407c43e98fa2427461740b186c603340128505016219bc2a382a70bed02c628282d71c76397c8c0851f26222cb405840f9979e309c07c40b1a11e095c0588095003e2e9c8e040cd86c6009411580cd07d2227c12a8c55036a05fc4648369019d0fa6066802506c63cfc44f854b22fa24221ded21f085503361de80250a9603340cb89090a0a2304115836304aa3f1c05f80bd03fa037c2cc83c701fa03d41b485c311f20fc41fc861d08460fa44648049096a367c65f910f17e912d698e8809178d0fc683d84b5019e06d422e8e0b07e207941fe8d99263a333a25ac1971192382c08c81170ef2181a1dec6c3004a152c06681970a0a2304115836304aa3f1c2cc83c70b863e02066c02506c60da41e38f3f206a152c2af822b0a0a14c42c082d7032e095c46089090dd20ef422e86a7211e37d4005801b1c1603343bc9357087e1bec26f83f9003e19348d391fd21f2402c25a44dfa37e079488284919b7a457a1dec0250456095c374854b032e2424282836306d20f1c79f90350abe07f42cc86a50a62160416b84610d8a1b0c2ec86a7211e37d400d85ff0bfa12441fc864d09be469c8fe850121f10d8e1b180250cc2065c2cc8c67077a1a5c12a9192877b0d8c34b80250cc22acc1e885c106d2065c2cc83bd18cd19863308363004a397c28f8e3b22491986012822b06c6065c1e883690a96242433082550d3519864848fe1077b45f464c82a50c3e0ef40da894f235e1bcc407843f16e50ef612b83bd193219821b1c2e1032e1664012850505c60b9471d8e5f23021bdc8a486ef04aa09e442e909b0a42065c1e883630efa4aac09a87748ddf009472f85210dde0f423bed177222d1dd64468cf08ddf095c2828e3b23021ba47f083bd07811ba667d906a8cc30cb41e04501a01612ca13bc87d04ed13be13988d4886b28cc23d8a2a870702b412b430f9fea12ba13acbf7210e2f220eeca01070627920c4c0b7127105be4ef932d142505960b28b8881af21749b089ff0b5a276a02ecb9b1e650096171805d079a009413a81892596035c12a82350a163a1c462885d243215bc285815b191a08d4304858105ae0aac7008ee702de0fe4280890c81af10d4012c05d079a09d43308235004a21740c4805d2116323411a905b1a42467c1ba83c320e60d92012c2750cc209540c492cb1bde09dc13c81b70376035c377830f25da231427786f3191a08d416a82a9053e008c012919f1f82077465c466180ba0f34374877d031209d402e858104ae323442e82d70cc21dd41fc890d182e) (ReplayFast.packedGroup 6 0x4cc0988ed50856150c2f085db15c510ae0068c7d1d564b1a101c2b30406150c15088e684070aec0908581201e467c6ad8f57086a27c438186b482d30b8c101416582d20592101c2e10405092e2318ce68407080c12586010552010485980c08497080c30082a9255a19f42cb859d032a065c24a8f170392092c2a185e10bb61d7a125c59d26920aa467585971e2e095c993812104960b5c2158cbd008a217a215c2a919d616742cb8f17058631f476a8417201a1cdc2f2805b0855180689b820385c6080a103c69b20bd080e17088a9040602cc16b81951e8e028c0508f53012a1802101c8a905ae048433e85970b3a065410182070d3603ac4d78a8d0e123e82136c21d04da301a454c2d70cfa06540cb82b9115202cc1508bcb11ce150c646860091530ae433e85970b3a06540cb82a11796239c2a18c8d04071604101426d842a088c0738c1c8407080c136446b97de36241118d2088cb2b0c6a2426d812209b2101c581032e467c7ab85e50bba3e043428203182a273a048c8a9233e0242136cddd233e09b2231c46312ea11ac4ae446388c61192235c46b12fd2b7e2cb85e50bba387447386a315bd2c068b9919d23112bb65128a331416280479289f095c70acc47e800c959733a493c4ac99fd611e45794ac397fe039c626426d84da348a4bcc48308f228b2231c47708c625e2136c26d17e120ee0f888fc8cfb065401e426d81ce30e20cac197032a16742cb883a832b06540cb867d0b321684136467d85760cbc33e4ab38c9646548f8801b17d919f633f867d032e2b0c15981131d0e151c282819712d22acc1e88bdd04ae010406a427184e23b7a561c59d0b2e156447691b49573166470d4ab38ae2386c825468191da1a042a38d909537106c83c490789ee420c29d40dda37e037409b44a58b321b0c25244939166241a1f8d05b07e103e624980f8950f074c81f4a85879e4022530c2e5265d27260cb92c08b7b16f48684901832e24024e2c2e11b2d260e0eb8dd692d3075477240198e1600624aac0fd1fd1051e26a8146929f1a648ed49078c963f72481c1d31cc123f60eb8e848023065c008489f913e307a47dc19711f516560cb859491cb00b46fb48dd8a0a22162a584ec91032d2411d887786d210fa032c36900c91f761508f1705a623343ee416185be0582302c11f0c0a202242fcc8d003e3be242bccf313ea27fc274892a90971c54244884a902707a461f480990fa233413d473d9eba07d437988ea8e5b021403d8022815302a412b46839d4a4942293c03104750f061b483c08437261c16e89e4807b065401e82ba825b11e46f24061a01e3a8c100403d843600f40ca872d00c200f410d8527032a04b4030819505660a840cb890903ee3eda293c19505660a74150819702663b54293873d0e59149e96b8499195e49445438d5c843701840ca82b3053a00f429389cf13a61d5410d885d0d060084924900f13e21df6189923e8d07160429884791dfd086e0ca82b30542044c0cb821b0a1a0114341421b807a149c0ca82b30542044c0cb821b026a1df4096d2d7004204b23bec5a10d07233494e421b80c20654159829d007a065c42f821a8a4f01840ca82b3053a0a84089803d032e04c40998ed5043616642d089090e7a3c5c7108ebb03f2149c42e8b2d1d460fcc0118d4b24923b4c73c8ae303ca3a4a10dd2d7093232bc6479251150e32ec10d86828e7b16642d08eef12111cb642e8d1285973564658413f8efa3f3489e8fd10dda1bcc2b985571f0100f6030873d0e3a065415d82b30226065c39681c9007a04d4165934b027e095c3db926c85970b2c16391a304651cb6743908b011e455c11885570e5a3a1239ec5a10b3206541598197242e3c5c46e82c71212152c119449782820ff678b88dc807b0aec5f58041007a04fe96d823a80c301840ca82ba81af1b9c8e740ab86ea0f0c1b240618156018401080d7015604fa1fbd19f23a603ac4d78a8f0ba60b7c409413fa5ae0654096c2b3201e0a748cf8d5b13023482055c0d701560dcc0ca82b3227a0a740968d5b18163482096c69b01d62a3c14992488157065411d813f025a1b9c0ca806101ae422c2ab8851209615cc1b686150566155c089819706d21f4c055813508463c3c72d413f896e04b60ca823b01ae065c743872d032a155c159908b1d0a08c2055d17704ad01860ca82bb032e035c8458e87208a4b5c0ca813f00c2021403d86e50b0204cc0968ed50046376c1fb88f5160202ac25b845c87ef3a2c24b83fd07862a1c6ad896915962b245518f25150901860b9806122ea3b52030c1c50786018209fce8d0786035c82292d7038a06548458197057643f40988133025a125c030807b17c623d4580887d1dbe095a030c06102e9035e38a819501ae184c74786bd091216642d08809208a06540cb82bb25b204fc0b68163250e3e020b6c1c5028205d209fc12d026207140cb8b9b22164d7c1c188e51d0204fc123816c8707065c03d8be316020e0c011413f82ea04fc4e440d7832a16842cc8715032e215c010888110ee2c1c24683f707860db41b386950dda06542c0900f0e7a035c42e924890ef065443b4881832e16642d0819510ae008438a858113a61d542ba8f1710ee12341fb836d06ce1cf442e9249201e390c4f24877832e217e2d085991e2e471415d921717d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23b437040878062017401e859f032e03548e5405d832e00f4018805d010e1afc35c85990a16415471085fb26cd035601e86330061017601e80310b32142c0cb808700ba185c4768547268501760438031007a065c02e8599150e187c46e823280bb00c401e85990a16065c02e86b90d7e167c9af80210a16166478b8822810f00c42cf8025007a1664285819700bb3c5c2858633150e44947e291b3068d00ee30d8c66806300ec02e803d0a163a1c845908112d200c412b808703924a42043c03b007a142c02e8e87211625a4018825700820ab4840815b01d62aca029cfc504ad00c601d805d007a420428585a30ade412c0ad80eb10d6014c94880870562065c607829f07a20354018405380ba00f4285815b0b4615bc01d90811d0e422c4b4886b01d6036412b80b300a64594797928480a70084807805281b33a1c84589691df6303c1e8405380422174109898b1332261c487878d132900ee075803b012207f401e862107f20174285908b209625a40298419043d02461b6836f0475014e075803b056200f402e850b0c42422c4b4825701b2168c0ad8091234a18b41fc86090b02065c47e813f0dce416c15883c3012207f42c682c7110212ec1b2808706ea14c402981691219014e9128c0b12e6193411f8b430c7e4c749a0805281b3142c825815b012218b40cb83d101b204d409780d517ba149a06cc15b21160ac438e88fc812308cc1b98230807700f4310862d01d6017428585812116056c2d1896901220f0c08f8257007610541a2842106de115c994817300c22174109898b130e26444ca8825131900ee2858621211625a412b862d25ae168c0ad83f90b0200ec1568135026604bc7008bed10ba03dc1fb852080771094158850b0c42422c4b482570c5a4b5c2d1904b07f216040cb80d9002218142c681b7208600ec6c28061233e215c99b82cb15da0b7433040d984ae416c059856f032e217407b8521040a467c7c18f230c5e3a0c0d680d882d3084c4d7411f812200f4285805d0b4615bc310908b12d218b496b815b07f203ac0cb841f153612dc25c848704ae0ac4059905b11fa2404102885d121a467c3178e8301b300ec81590c8812300f4285805d0c42422c4b4862d25ae412c0ad80eb032e0f4477d80d903f6095c102816909be08a420c82b1023e142c0ad904b09be065c1e880d901220084042836b0a01024628592d7209616040b9837506ae123c79180908453142c310908b12d2412c1fc8425043f0ab41b04169807a142c02e83f9032e2a6c208885d121a12548cf818726c9036606c835b043d03ae02e8025007a03ac7e290ea81d70b8402e8025007a0d142858621211625a40ad825726520aac20a92b90ad9017601e80eb00ba15642f085db216d0176075805d0b2e00f428581971bbe05a20e4c08f096903ae01e81970392017401e81970c42239c3f0803d00ba03ac6f4822906de05ca114c03d01d6065c02e85971bbe106c1e58de90b02008480785d7012302447e540eb81d615740cb803d00ba1884103c7e111cd03ae0cb803d01d607262a18f8a81d7065c01e805d0392008431088e71d7604cc2cb8ddf00f602141e5806707f218242c083c5056202a413284251cb63c8c784868501d6081c114919f151a1a6c1468479249903ae075824b1af232ec98f8d2284cb165c05481971bbe0fe4304858108c2104424a869d1eda1a14075820784961932075c229151a1a6c0758587023a081c05b8aaa84971bd48cf4207840e08a66588d0f1aca0b2a103ca8d0d3603ac2c38709023a378c0648ace839300340e4888b11cd07262a181958a5a0dd202ec03d055e017203ec55d18fa08d202ec05d05de01f401e850b02d3222c31b407d80ba15740cb803d0a16188446383cb11ce0fe42cb83c5015205a411a85c306ba0dac03e808723d61bb40ca8f090392123a0fcc287148d072607c909b092106560cb84111eda12520b4c197007a1884473852b00ba08a42ae852d231a07cc2cb83c501520f2c1558c7d082a106c1a2910d15be03e485980c10329017601e82af007a065c02e85430bc2176c2f788e680bb27141e5803d032e222c473805d05ca42e202ec05d007a0aac956849505c605a20cac465049505a601e81971116239c15585dd107e0f1485992ad0b2e142c0e48f170dde05a465e84d7068a10920b4c197170631f40fc817f24ed017601e850b0bca17740ca82f1204a053c2cb83c50152177401e819707f218843f588e71d7605a402e8c8d233e081c3268367082a2f6c22c8d871bf246b2103c3f9153619320cac5dd0bca00f428581950932081c646919f1e623a946368cbb1b1e33d413286572049081e0ca84990bba179401e82d70b8a142c0cb81e31f2e409447386570a5a0dd47e28207233e3cc47528d7e840f12641038b0104d9065601e85970a16065c1fc86211e2e065464691eb233e0d9c32641958b2e00f431081970bba142c2f28f810d46239c31683c50152354c0fc87d302d20dd41a288f482d32b7c63e8a9b082a1162054ce3d060d00f60ca80a90b3e00f2054c0a90cfa15742318233056616742f285dd107502a60b48021010a01ec23182b30576044c4c1808517c602a41c14463938a05a2215d01d01d1080e8218efc82d319f41e5867d02d2475c0b482b30cfa06540cb829d05760acc089859d0406) (ReplayFast.packedGroup 6 0x172c66184408ba3239447683cf063229f43c285d1029e33cc425872091df0c4c29348ed8576238e770826090970c6453e87850ba209843aa80bf017a23ac0498ea28ba3065c15d86150566098408988c88a4f239453d814f063229f40cb85d10d9e1e1442585310a4e253415d82612646048405f8c5f1c0e419c53a4527863229f475b90f90d9e118416e852724e233cc3cc8e2d11dd149e18c8a7d0d9e118416e855d0a96155c87c85270526238a425c31914fa1b3c23088e514f60b74476894d1d6a0aec15990f9022649c43cc8e2d096629dc90b884b192a0fd46b9898e91df3bdc2598a71078629da476c8e514f60b741e790f9109a33cc84b828f1a2d17462e888e78062023411d900f19e5174618c8a7d0b3e43e4018858111ca29ec16e853111ce05bc2e88a3491cf0a9c2d0859f26223a8c0fe836d22d5239618c8a7d032e239417ac5a10b320bd2472c319257a29f2471c65b23f9237e14682db24711ff60cb86270ff91f0e3e18ecc8ebf1d7c90d48c785ca311245fc6270e222c42219c627079a10cc018921a88670f340188432916b1c44313859f11b23a6c2a685e8915300c413093231e8e05ca445c3cf0061220628e909290fb10345b6485f874e396242bc21523e9086610c901a9083037c464804923e920fe22f8494907b15bc435483b89ee2a745d7467b8c9619ea262c5cd09e22394262833c904b0edc1ba48239b6e372202cc711108201623fbc8cd23d11f864be82b88f8b46147fc47c3832e1c442a485551c611e3675487b28f1307bc01147858dce4dfa219c19708651d7e0cb88ef1cad1d4636086bb0bde498239bc0311f65162e27e858a827f1e1409f8c73073a31ba394c3cd00611c8e0878fe28e4307f4010900e8deb22f47f1407d879e01f2377c17b1e051b862c48d4886f30de439d87c11e291ad62c493208d470de478a469b810621f233ec5310cfd124e0aa91c30d3e07c43728f4f0925198601885e88c8f069c3a846359f4e1a4434988ff1f5118be14782d90649181631f82dd2149180632587888b6716ac665456b85ba4cea279d0a30f321cfc3e3908501d91396272870b227513965148705145510ce4778e5485ef0bdc7bd4203851213947858f188317358c0c58cb2823f18cc4514029879e00a4279893880530f2c1e78657023e00a42f487130aea2772014c3cf079624d43d987e30f8200a42da85b7125a249c2d783490fa624c208fc203079e047c49780291262050c81481591266399c1e98c8b0ad5080e81483cf005224c41e5893505ae3b1c963829d1db6080c4948713047a490449d411f879e0f2c49a90290866047c16b8ec7053a24a4391856b9d6a24ea08fc433079e0f2c8148eb5023e4394684443388660f3c1e58eb513b910ce1e786570ae900a61e583cf032e00a446f893a80530f3c27986a5086617a4014890f20520f3c49a88950fc61e1c35289dd05ae3b1c872829516ba24a2279c4f3032e1502279c3cf0e2e17a42da892d1db6249c895819712760f2c49a8da10f8a1f941bb8e4911c624ac24c83791266117479181771bba08e41d0901688670f3c49d83cf127218fc38185b70b6616942509029086613cc3fb82d70d1a450c8ca4433879e10ca279c3cf22021e64219ce2d1b420f2c49a4029879e053c2e286fb0e361c5c49a89390aea22542b59103023a22d43f3802909e61f5488d84328bef444c5ef45eb89163eca231c40908c514fe08c93068863121c1f2853f097a1bb421845e180561c822eec96f050e176e18c8a5e8b8716f434c4511816e06621afc9ed140e27843e18a208543098405e80bf032e0b841e780df117a3f8c2e1851105720a8414f82bd119201241af8cdf0c8e2f3c22c45c3832e0d9c15c829f057a4772288c0bf032e0ae42888bcb054217da037c06f1cda42fa2c3c3e501f1033e067900c84eb424413a40778b0e400c03b458798d630dc0c88d868adb0f3c1d74527832e1c547184521873a36521b1caa10512290a1afc35f06c51406286802481b3079406c44df81f2339a26bc289149d12ee0278dae84db11e413643638296033a10ecb5d1359070e10e8c6506c505d616692a31d8d022e196825880e7022c039413d8d2e1c54364407385c601cc0e18175027a3d8c7f344b5a27e40641b2438389fa0e0a252ccf3238106e636284a4815b02b40dc857b1af9124645f8cc4891f033c2474441a00e1102247d1ab21d911ce28e8465a36234c2231c3a3031511561d18dba815f11540574395872a395222ccd47194a499c5ef4421a4c644648a543f78a3a11e469843838706335c27c8cd8870713dc27984f119b50d863948cd086bb2adc7808a9886b7232481a434ba1b61172136c46d15d5099625684790695092e51489fd0b1228b2119c92b126e162449d422988de11ec5104205849a09620e4c5670c6901f603e82a9006207220ffd0cd107a2f140ff8bd080fb08140188197057209842f58b3100fa150c2a785df0bce13b42bd8fe480fb0f2c1fc8eb506ea438403e8c7d191a44dc10fd19f0c99081601882588393098499181699e8e0ae209fc3a3073231ea09ac1e91fc1047e49a8473127503de4ae8287149103ae10780b10c1a302a06cc46519cd021e24e84a109462b3202ec36719cd00f67f58ac9157d00c60cb803d0062142c2cc86b90d7e017404380d58c2e)) (q (ReplayFast.packedGroup 6 0x355a04dcc011b5e00d4091842120ed00166688daf009e37046f88035173a072c6dc832b000a1c7c0818e71085a079c26387fb1b110016027800501360dec04e812b06a20d4c0a886431de21d5a084ccd11b720f84202837d0bda042401a81cb0656200c0e887610f921c7c1ef834d06ce36ba360cdb9073a371a339c143163219ca25bc4b70d821262088c1110e46426a1f0d0bd07c1051e2718146894b189c25243f791660fda0eac1d50fed125e45584968b3b11a437745398e2a14e20bfc17f232d09c602d82708a031674280405d879e01720ebc1d70fb91b2e7749232867b13ec19e44c1832e13020a3c4eb028d19ce03988868c2f065c40445fd83aa49e22b9c50b2291155e1e7826100ba095a29cc6951bfd129617787c287ef192c46b43bd88f60ebe6d0937326dd0e7e2a8859f0f0614e4102875084170b842eb40d98ab60bbc4af40b98f7a156c17790ce8123019c298823a80c3155c442405d879a01742b980610b462144280808d23ca01cc390823d0cfe01dc6ad9369259101de9b4919e80c30a9c046805d04aa168403091e505c23cfc118877b0a4625a41e38091077a01642c780770d8645c203bc6cb0bfa39fa030c5a10ae607540308aff0a8e386a030c0730042168403b8061004a0db4210407784aa01cc0108f3f0b421a9402e857303aa0e7c06c80252252082c02a825307ee14746268dcb199e01dc8df80b919c60fe45958dbe81b301cc2d08255004240d41cf857303aa03641fb934701be2ef471d805519cd036612a8073004240d42d080d8873f09540398021206a16841cf83af01b3034406c827c875f01cc01080df0ae607549a38bbd1c7641f21cfc073212609540108f3f0b4201740ea802522520154105906b073d082e0ea80d1048e09f47ae8bc1201a4a9a06cc1d5159502a628085a280bb0234054805d0ae6075406c86b90d7e1f4448486170dee382c11883c71e390366339805c81530ebc02ec07301b21c8411d82551e7e15cc98b87292432016435c83c7015211746fc80df00ba007a06cc2551e7e142c2b98025262e486435c8633068e1ca41e383670016431422e80d880b3167c02c802506da01641708031011a082c79f83cd05ae44a40b0846b0949082e2cf87fd00490166018808d0b3201648d0820b242e2372105c031109a01662d08599100a065c105859f00b214744144059832e00c4039808d0b3e16842cc86a7031e4a9402c88e704aa1d545f383ed094920a601880730e521c8484948058062167c2d08599150a065c4028523157238ea402c19700e61a9c28e815502c2343c3aa85471b691ff612a8053006218cc02446298c52154c33f47bf8e1a1c0c55e475da0a6113427183bb07ea1d7408c47ab811a00c2308c3a11009183e1d384588c17152c4b145d1876e41ea2e5c3a118f1170e38d86108adb170c254454b850e293a168c1bb05a113860a482cc898b0e8c69f448f9d464b3c9824459805a131220bd063052633e2117c22f00410b569a882d5017e40d20f8c1f11c410eb6046836d07f208348b3435f830a1e22024c3c720f601242d3808d079e009412a80bd017e0d9c3bc80fd01ea065c45e86f521b2123c5e58111082e432c4aa4275822e1e241638b1880930ef444785a7101e02cc2c0808d00e60f3c06f859904aa02f478d823b0e420f341e3888109ca02a413a81770e4213940cb82bb02424034239804908b109d60cb83f918aa3c346fc835f095e0aec3f2900d0f7e01241d6833725aa09d21dec5a70a0a16642a5856d032e02fc05e808d06d20f1c1b680f501520ef421188f9056645b472d84e1036a3c322a5c3cf075e166428285a7011a065c2e893570d02152c81a85ca8ba3169c0cb85990a0a0234388903506da108c2e5854b22da0aca2e5c505079e38ec9a345a9832e242415390588b4f065c02a459597d235bc67692eb1ac5149e47a83f488fb11f491443fd9f4a39f20b0c31302c10bd682d826082c304e418c8a7d1356058453d82f505e24af217ac13913560c6453e816114f60bc40cb82f4832700c495e4161827226ac32b8161032614c49159096832704e44d58073129a058487c8293117622dc18c819305b633cc82291a523fa263c23a8985246a3bfc2d385a90c16183c3d54193827226ac039894d02c243e414991ed24e105860c98531063229f409c89ab0b3e058453d8073129a157475b8cf30c12237a0c9c31914fa05be2cf8eb482c30bc43fe8594827304e41708cf302720b9453d8709032647f40b781610f2905be31783cb21f10586679813905ca29ec0c991fd06260c6453e874907fa00c44a68c9502de05821feccf302720b9453d8193079a47f20c9c3130e1204e416b8193129a0f3c87c8897078e29c20c9c28d00da3ef40c9865a82df04a44c74139863229f4189813914e618cc293413991ca29ec18c8a7d0b96167c87c813919e61dcc30488ee827304a44728a7b05ba0c4c18c8a7d0b96167c87c813910920a4c0b7894d03d21a9a09cc31914fa16642d0819702720ff22e5c8e514f61c2418c8a7d0ba218243188633131e04a42e5831305ba41fc53a881311b61954414884b02de0e1c8fe484b9c5609a495845cb91ca053c3aa8cf3063229f4319898f025229ec3188609032e0c4c384877320fe43e453a871311b21954715814d187e1be4414829f0d2a) (ReplayFast.packedGroup 6 0x946390872d201d07a62db8afb0a9e150c12884c081e70b7490740b981e602e417081e884cf187c31884ec83f3157c0fc41e983d2220c13b823083f3186433f41b3832e2f4a07bcb7f03d21bcc118827d11061a6a079c0f7054a03cc32b875501ee06cc0fc902f036603dc079865701720cf42c0803100b205847a18267223a48240fc85a50a6e3e5219ec259017209140b042a580e6216a0d9ce5d01ef03dc1e580f3067a06cc32b875506c506ce05c85b71eba1b9c0cb82e3054a06cc0058bd302e50cf607983cf07964d6c389833c86c71c4c819433d851a17244b142a5a69e02e20d9c0b90b6e3d74010808501ee3aac373801b11a103de1e78031017216dc0cb85e90a9e150c07b8e03120206ec27685ff192d03de05c83c50b6e17a41b683730a9e171407b81b31ae22fa46b1802d067a158c2b280d31ad106ce079865701721d5442c8c5b1b0104e6888916a81ef02e42db85e90a86153c0cb80f70bde04de99f84ec81ef02e42db85e9078a0db42a1854f079e0f2c09b813901ee27f209cc0b9079e16dc2f4836d078a0f2c09b85430a9e4d6c07bc2d701723fc498981610b6103ce07980f70272156442d4139879a0f3c1b180bd017e04e40d987bf01ee07e40cb8da10fc61fbc3c3879b117a0a921b1c139079e06cc04680b90f7e03dc1f6903503f2099c25787e30fde1e1c3cd82a5879e0c6419082d7258a226414a8b5d24b5099e0fc847b036507e697d89fc83672af41478a0282d30174832413982720a9c09c80f701e602e40cb93110a463c6c12485531c3504e607b80f30172065c42d85b70a9a3e9a07bca0101ee05a2079c0f3140204e40b4c28d12c104e60798a0101ef0f3c1478aba81e703cc09c80f700e60084210413981ee0f3407b80731316280c4fe847b02d204e44fb8da102521f94724859113d240cc16b923082d302e40688f1b1e8208f470641399e0a02e207bc85b01721c5c2db866081e703cc07b812f8e26167c2f440f781e603dc42d80b91e36017490d40f3817216dc07980f795760a3c50040f3817216ec2df8197200102e626380b901ee481c20b80730e1205a416e81f9036618fc09d80f306c6155c8a280bf0c120b845f540f381ee04e420b84c70c66065c2ab913105c202fc05e812f01e61e2411841f981ee105c26381970aae195405f80bd11ad04e609c80f709ae2af20d9caa9051229120b4c0f7082e01cc8ef41398d4a03dc20b80730172481c09c8d7b02d20a244dd82dd252505a68dd899c827303dc1e6841681ef166c1e784c7096204e42f682dd0172222c2e18eb501ee44cc3054139879e0e7c0cb84c7111615142a8813904c24c8c10284ed0c420a940b44139879e12c409c860b03660c5451a8287129906ce1e784b10bda131c29881390c1615442a282dd0e1202e424983210c721b6431e863f0f2a1e643c8881f0f1e1e1c332839f07f217140cb83cf098e02e4072913301ee1c6c37c869903f211bc0d9920a83f307e44ad41b382f63bcc79381b31aea2d7445b4139898e14c41e781970172039413386390272124a303c59f2052099a2f6c0b914a90b261648230873f0f3c1cf84b10b371474263454b841648745e9451d8aba48aa258c99d050e24521cfc3cf01720e7c258854b079603dc6d087ef0f36166c52a44f5879e157401890288963131c05c80e50b3e1c4c2ae85e889271b8c52a439f879e065c26380b901ca258416e84930c721b9c258859f0bd214c41cf8161218d12c61e7896112ae46e44b1449381720f3c4b0895705ba065c26380e5079625741338963228e0c54258894d0c7e0b848a0895884cf167c38988f10bd1054e8238f6e8173124c1448197098e054c05c841700e626ea0a9c493050e131c0cb82ef02a6418c2ad91cc82a7124c27a8319098e0a241e7815322021e44177864b083a099c53c415389260a2426383cf09ea0c64177864b02a635ec8c88aa10252120420e8a790b22099c3a6441d85de1072133c78702f23dbc5ae868d04ce0a547eb8e2b09422aa20a9c289093a11ec76287e30fca1e1c724851d0242054c2eb8a7902f2413c7b7451d88f6495c2c88aaf189629e227ac4930512065c14384c709ea418c45a896289eb065c1e78abd0e220bbc2528627054e16642d08ab90a923b72249c4c70926213c20b44c789ea1472249c01d017110b60998e9686bf107c20d888b0d8a4b2c2168025006202341188493017e02f415880fd01ea0f3408b890306be1252216c6c50a0e10b2249c08d0d8a222c5d1850708224b2c8458f3f079a20fa203c407190d10b698b92d702b620f220ec1970c96124a1fec2931ef50fce1228309036e0ff21f0d33919650f7e0219236810701e4041818280cb0dcc03243a18b6e40421bec0790106008a1bdc52323290d4e7088ca2869b0f3c039899483a300a449b41cb809e146c10490de826f01f41e8412b851a181a091c40b1e9a10246e5406f809e01ba084c88b0049040e0d087e51c923ed204ec06d051a3ef2002cdb90742313c6dc8399000a366a04dc11122ed00163608043209a33446e78005190610741b78367022230046d78137009e053c039902702ca35ba002ccd10d8241346e781cb1b720cac01a88030ec21da43b38df10e8a1cd440381091b82103c1b78e1506ce30046d7804f000a026c38f837b06a210b41f98421215e))) (q (q (ReplayFast.packedGroup 6 0xf0c1e38aa7006214f22a8c2ad006514f61d38ba08993128c24e8a9888030a5c58b83a7074a2ea21edc0b712e90e06372815886ab128c25083cd07862a5405b8964852f0a5c5b543418a3a1ec429e8b8a852f2c5c14b8b3506ce0d043da851d16e90d061b6928b17390a5e1b6836706de2c3c57c8b03069e1ed43b5834115f9077e1b38b6a8297142c4459318821b17cc08681de81f713245d5403380660dbc1b680fb1be20d9c0a5929f161d052e01980fb1be20d9c1b6851d07022de207dc0330ec20dbc0a58ba516122e8414b8b34806700cc5b5835517322d4c1d180b880672dac0198ba501f62c240168551163e10041ed887d17161e7c2268df11ca614741db8b748aa32c24016814b17422e941ed8b8b08261d745c08b3507322f5a01bc02d006e2bda200c14b174a2e8458f8b81006e10342a840fb806603ec5d28555080210345c58b1f17c6317a2aad087166915461bf8e230f4d00ce0198b168a9b128c24e808707ca2b122a2c49f0942127455383e5155913fe250849d154d00ce0a5803317410d560a58ba0806700cc1b3836d06de2dd42a28b9c80672dac1aa836916ea00cc290879f1be20d541b9851d16110d565ce8b6b00660d5427f4545961249ec5a944ff96ea132429044858946127c2508a95152e0f9454943558a8a2e9427f8355090a052c5d284a3093e3bd45d08b81089a0e9c1db8a96890b2e9427f83550066052c251849f108e1e945d08b810fbe0e9c24283b71732113454b4545974a00cc1ed8b8a887f0d3c28e8b9306e62c121f5c0b916a5052e0a5854507d615c41b3850d06de128c24e8031078e0f3481a88e1010e401c21f43eb8a8a2e940a5850d06de128c24f849d00620f1c1b383cd206a3cfc4708ad1010e3a6422f894f133e0fac4848ac525422b522a2c10916be2d8c18d8b528a5b0e6c5c044a9a00e3ffa227c4a90ada1a64227852d21691326264834e80af0f3c15c82c10c3a015c38e414b974a09540a58b41164e00c407d8afd00561fb43b08df3013e2d3c1c5c4d720f5052e018888b0946127407d814b23ca0f341e38ad3051e281a0a5c4a3093e127426b814b079a2b420a5c2551116135c1b68505017e02f484c83cd00e6065c251849d010e2b4c5408369029610ec14483130716484c7e081688a8301247e2453d8f9a0f72290c4fb2175147625184a125290dfe1cc837e89e70b9415d44d7878e00c222ac4550a423672260c8231b310f9e987902915210bce16b87550c964a0a0dcc1b90c4e1de49a1420786da30848bc8138838f013c42f4195832a02aa08bc71b0bd103665e7886904c6045a04ec0d91922027400e80d902d2083c3de81c7219e0bbc04e41c781b205a404e8c910ab6083a06cc09d038e0b5c32580d910f2297a06cc2070a62036452d82f31342071c16c89df013a107451b86d30f2e203426085d2840f027417989a1038e3ea452f80d914b61c3416c89df083a28dc18a86d30d1a1e4c40b82070c1213043584207813a23cc0e340d9813a071c17989a10c960b644ef82d7003a156c40c80d90c36081c30141c7838e0f0c1e58a5109ae296a0e3ca59038e0c743cc8e2d1129071e0e38a5907ce13ca26bc1690a7a25020e3c3e714b6135c3cc8e2d02d202742598461006241940e343e7813a49941f385da89af027492a832514b61c0c52f926507cf1a5c2cf8e5685e70bcc0b4820f013a192c76490e507ce0a5451b82f714bd0bce04e85590796296426b8a5f148605a404e871725c60b5c1798c911a75135e04e855902d20074018854081d32ec41ba409d89ae02741e58a58813b29740b4854509ae007428e89a1013a15747c4914f264a181c2ee409d8a3a268452e870902d225042a28c9113be3ba432d8f0700da02743cc81a70e7e0644074451d82d2151428e8c911f11147628e84d68a8b29742a282dd1341151626b8a5d05b614744ef453d854a290a26bca5b02d2250426b853d1c5e296229ec4d709e7296c0b4894114860a941e18a5089af05a452d8a5d12820b5c16e82db1342277c04790450eea29647f68a5f085e499420b442f98b63eb444f90e487db14c43344169822e05a427941c794be311c5214169822e135c1e78bcf02d201cc81089a0822f05a426b85450a790056217805d0d4e0a9c0c780d100e600840e383ed0e2a09a48978e1d002a232408b82b90c6217f22a2c0730d4e0f3c2ab8021084208342918e3701362f2a29ec16900e60f3429e83cf0a8a271c16c93448a8b49440b48073051e15144e589b3063202222a2c16905b206f229ec3cf15c22b94147849924a2348a0b4c4d7003a277c0b483cd142105a64fb84ad00e614f41e78a130e1a11e425987e50fde205c3cd8321104205a450b858915b64dbc5078c4b13d505a60b48055117d14f69348313031e27aa26bd16105c2213417084d709e70f3452c44d789ae297c899807313420b742af8a5c89af01cc4d0801d09ae0b7452e85490aaa192c6d344d78a6201cc2ab80bf17d61824313878d14b9131e37f901282d305a421744c18b12290a258c6931f350bfe0bc82fe892708d46d2823a88c702347504417852648fa0acc15907ca49ca0abcc7f25a6055c73944078a8e37f2139c2730a790e7e6358d231a36327c2318d2686c711ec6d08e4b26050cf62048406854b0a4c2d580c909e649c213bc28f2619) (ReplayFast.packedGroup 6 0x1f40da8437100203e444e8297038501f61f38087014100d61e78367006a00c412c905720b60b5c19e83cb078a0da41b580d3036a3ad406b8bbd191a12d4155807c81af06dc0da9029240a0d945488421010e40ca069c3cf006a00c412c836907960f141b580d3191a09c41718f5281a70f3c1b3803104b2415c11e932306d244ac82d83cb078a034c26e836501ae4c3c1228801092a445470640d789c645f412940d386d20d9c1e5833d006a0f3c0189323018201f412c9057047a44ac84d905b078a034c2688365068638441fa906d1001034e895819710da23dc7fc92b505560c34706919f21fe15a203ec3cf00620b5c03e87c50932035c43740a18172111a01ac3c506ce0da41b5800d1d9e02841e2836706d60034767833d07960da419c83cf032e171484d8031205244ac128823b177a05342db930f07ce0cfc1c780d302b2158c84f8683222e035c01a8dc719de333a19fc173010e482219ec3c506ce0da41b583cf067a00347a38ecf014302840528efd04764b1a19ec367079e0594157807d01350ce6445836906090ca662c840d19a90c9e37c869907250c1e384866685bf03241d542c9864e0ca46c9403598e2366465f8d9d1b3e00d4354858a858300ac4a94297810e02e20e3c447052e306c5e38cbf19a6331c07381c6852f1d945fa8d9d187a364c27e804f10ad0a46148870700da0b7c3238e5084c7098c1b9817284c7222c1318785257d098e1568eac84ab0a3471f42439fe221720efc2c105910076131801d119900060008c408357000481d41a980021d6a0d2c0011fad06460008758829700040d5412380021caa086c0011071042600087f281f7260c8f840d78816048c19e8c80813f1c2c8938ee2810f1154260403397ea2ffc2048bba8007141c2f784ec800306441b4800116ea03ec0a580670066021c0018b5f166a403c5c58219163e0ab45ad829b20c20432001cb35006617e40a58087005a03ec033900f01ae2e745cc8411034a000c5d0850b20f2195c14d8f8d0ec2144c6f98969013e2d1a06bc0870eca035c1cb83a3170217445d040fb810e052c0198b9d166a04245c580fb03510426019810903530abc58f4109866e2ddc1fc8409034a000c0848ba0832300045ba414b961200041b58b7481f7100c94b882a810f00040ef8b74806f1064909400385d6388c1bf40018002000c01b8033173a2c7c1a787b5166a1dac15787f516bd000600180370296035c5c58b9d069e03ec3d783f908121ee40d28001013e2e8412a8b46806f00dc5d081910692035c01984a3093e127401880bf017a135c03983cd032e021c56889c307ca401432881a8832300dc0a580d7172a0dcc582851d0f5e1ee40c88b7d013e09545a241918716035a01bc3730322090c5b583f9029613ec01b83a306721e7c6f8843f0a8a0f0c242403787f2052c0198297006e0cfc3cf8df10a3a2c142088b0c852f00cc20f8419171d090e0c88b6b1612000427d851d1be21e7c40d83a302962e2c0d2c0d717321d745c0400383222daa000c4a3094213ec1cc837f000637cc1a8879f00010646019850f0296035c5d884151715052e06b803307a6052c8268b991bd22c7c1b783ff06822c220a5cb6b01ae00cc0a583f908062c7c156809b16b601cc5b18f47111a02945c08243168d052e0a583dd021a00cc58f82ad16b5052e3e587ad0a3a0d3c58483731739035e019830701ae052c25c81911716052c1e68031034a0a5c58b8b1f17420e9c94c4191889a0eec29f40d783220c1c0a584a309420f0c1e6803108022a4c24280d71529064614b819108122e620c8c1a5163d052e24f849d0296128c5688b17078e0f6c556414b829612742508aa70946489c54c414b83220a5c58b8033094212741d380b702960f3c0cb83a507d625c20a5cb17016e0a5c1d38191034a0cdc01984a1093a052c0cb83a512e200c41ab8355164a2dec226838916de03ec4b58bad0a0e12a20a5cb17052e0e9c0c884a3093a01cc1c889c307362e840a5803287372c5c14b839b034a2c740949087165d0e4658b8297074e06440198391071215521f5cba10b6a142c2f285e30b2e113a1d2c4a3093a2a6405b89668323064403983c7034a0a5c58b84a3093a2a644e18425074a04a45914191832200c41f54191962e0a5c1d380b9086206445ab44318172069458d4425834a0a5c19b84a3093a15342128ac487d7069458b8b2503222ea21c8c2970a5a2c5a1aac297162e0e6c1d38031170d06960d28307852e2c5c29683ea834b10e41e1843908620c1c2a8812100660abc9688269255a06941aa839106d62d621c8d1bf06d24c5484f839086ab0c1c1aa92d0834b00cc30486dd0946069436b84a115822b3c29e8a7e86ab0d541838401087210ec01982af086215441348e2b0066182436e84a3034a128456089c1230e2b3a21dc4a3094240b454a443986aa0c1c20084a3093a2a641aa830708020edc3e984fe88630d5418384010066127c24e84190ada035c21883b7087210ec37681b508b62ab2218c355060e100401984190ada132406bc4a3093e035c1db8a97070310c4373838081af10e406b843a8adb128c25084ff07862a52183c4d7060d156e28586bf0bca168a29ec31722a10d560198b130a7a384458b8355010d155698b8ba08a7b00cc58983b7216a0a5c58b84a1093a)) (q (ReplayFast.packedGroup 6 0x9e19b802317d216048bc839907e235a2011c027005a019c106804d0045009e013836d1add008e6b18d7122ce45ac1fc83990746008c04b8d68805b00b4026c88b001d00464458010805b009c6b7836d22f2344c0338138804f14c4016802723f6344a013c531004e00b46b880671a26088c04881d11562024c0488d13005a35c40268ced0a62019c6b1837508b20e641d18bbd1ad235b40539057261211341a94035806a0dd2016c5310059013628c8d13009a35c42788e170ffe1dac81b8cb2809b32cc689804d09ee03e442b40979ada1d7444692d2812735bc5f48cb30e861d8c3dd83671ace47e4689402d804e00c2011c027011a2fa41e780df001e0f1c1b68d711ac600b40118c3322f214843d48739012e042c71c8d048047009c1b68d63079e003c6b884fb011a2fa41b48d67009e0b241e380df1a2602e41d183991ada35a40578e3d0b1e394c7f185631a0a113401181cf1ad633b499582090396146c3b690910ede0f5c2674027909a009c0468d6f17d2024c1e780df001e0f341e380f51ae2344c2e68223017228a450484791d8a35b43f187c102b60d9c7758d671c8231a20adcbe91ade344c11185cd06ea358c1a483990b5e35a44f18b6120ae09ea013c08d1ade2fa41e78c33004e358c0078d710c1e344a013cc331ade02345f48027079e037c00783671ae2359c7dc8d1280470b1c01182c30561043e0018f2c80470b0c02f8141021e056c0bf8463037606bc0118041020200c49a64023821e017c161815b01263cb40e9802282ff3cb40e98509008a008e01182470711056e1b6815b03fa043c0a0805f0586074c0208023237e0fe48b3415b845a0b0c0dd81af020207f40188206828f007413d40d795ce0b6c16e8a13138e035c8228ae0828b2c643db825a81af2b9c16d8a1305ae0b744e380f712da44d406b829d0efa2a0a06bcae705b6284c16e89c705ae15742af8ae70a6241147638ae10c720acc304865e819f26ec48a8f45136102a668f8d1b0732349a03bc0b9137e0c7c4db406f937e322c4db405796a206bc74c8197091a1c5439486330d8e3a7c43b834280a7121c1c04049850e0c8a012c7111145007e05c9092802f00ac037400f802e1ca401880df011a003c845801f0022213c012850d06da0d9c0ad81bf02b20d1c00481fb04221a0c6734037817248ea012c0310022007c00792cb00ba01cc12b80bd017e00940bf8023006e42242eb40378c5a4da2012c03100ba095c07a80bf017a135c83d80fd01660044427801f001e4b2c743808d002e1ca42c0864b14c222f459082d301d21cf47f189550fa63b440bb91a30ef61bec338912105760484239805707223482008c00f003e00c4965805d011a005c008885125ae08c412b80bd017e22f42c680f501fa01cc13a82b1056600dc088845712a9004600f8031011a08ec007805d00e61ca480782570166004415d812100ee356c7ab90f714550046018805d04ae03d4007808d0e52007c11d8073201e48248458e87002e486487d801107f216348cf8f5709060e4c8838d5d17e237a4735401f801e1404012904b01524b2c00b872905ca1c7459d856f06ce0db4018805d011a037c39482c523ce014c1a28f0909bd003e2d0801f004a01241a3800f1daa0d9c1b68017019e1de44078bc122c614bc48440cf803e0094024836d01ad0126319804880ab05141ad4049806201242ab401f803e0aec067836d032e1664018805504f1033e067821f01af065c06b85990062156c02e808d09ae40d4029837500aa24242fc85790bea10f417d40d78b3200c42ad805d011a135c05e80bf1f8a035c02a89090af217d40a382fa843f007c15d40cf9a16007e018805d002e033c00f821f04ad007e018807300b2135c65a801f249e026a10fc0730136106402440cf806201746f4854104ad0156046855b0d720e9200bc031011a015413f90fd002e1b0c35e86c5074a16a200bc03100aa023413f87290932104c02e90fd092a422c1fc841f2596087c2828ba308be0da40da8185036e1a741e384610b02403400b805787f2033c80681f500ae193210fc08d06ea0f1c11d930b0422426410f427f80aa00c41e3805d0e52065c1cd850b0d8a412c0ad84952116126484c83f908360d7c208845f036e02341ba805d01be1ca411d930b0422165413f919f1d3a0e4a1d2c7d10a4a0dd21cdc0550575015e5468a8f0e5e3e54298867f23a5015601887290a02009487e80550b4e106c05484f300ad01562808499068e003c02a4397811e1d3a1c9c073079e0d344cc8e89131631244c9439182c211e4546438f939241ba1c5c043006225da1c4cf2d253a3aac30b90a9230104de65683d91a69000e2f3888b0b6e065c2a182590492000c15985b70bfe222c0cb854f0a8604da1bfc9991aa226521b2c31910e50d5624a912b244507c60cb84d109b607c204fc12908ea027a1a8c5230a0a23f21a7c13b07a90d0635d92fc867f07bc270433d879e00c42ac88448673157411b41919f760642182c0b91a250a5e2d58dea84e302e47c44253816e03246a142519a6637b469441c399ee368c49a415980ba3c6a0a6cbbb1cf62ff207cc0df006103a6009935481af0dd428780e881a7222c2ac830480fb1c246a1403586ce0f3c018836922560cf41e583c506d6096482b803503fa08d47678493261e) (q (ReplayFast.packedGroup 6 0x1a7c08540258c4a0092074c00901d100e601c82c085e71c3431741f185ce07c204ec16901390b3605c90c084e302e41ae426581b2379a06ed08901b9095605c90e683bb136424741ab8a0e1d420ccc2891e7905d60a0817482cb01cc0b24189853a0b32097cfef233d047e1e9842680ef02dc4874015823e28bc097828913ca26040678a2b00ee2244153801502b23252097ca01023e01dc0678a2b079a033c515811f145e24e40188269144a04bc3a687c10d4606aa097c0cf145606640188269144a05ec64a8a15062627c47cc8461031224e434b811f145e14447da8121132e0f0c0978379141506660678a2b023e28bc0cc893903123d140d5c3c31415066606783cd145504be7bb80f113ca019c3f58ff28103020467e411f819e0f2c51540cf823e28cc06789f1025e28bc3468317033104be067812f13e1033e0d58a01019e279408f8a331272031c12a8ff68357047c1e78076819f047c51984ad086a01dc18c83cf1272033c749411f8356063c08f8265145e077449c42658356047c51782650512063c4f24265823e12b40d5824d0d961e4472782a71e862794132823d21b109967c783c71415093616b82fa840f4364329864f113d06ae50081ab142a11d44f8811f145e12cc3f28e49040e06247be4207835628544f880731d82265a0d5c9f102f212b408f84e50626280423c8eb3167e048416b8d0a823f0f3c49c870f049a047c3198782823f047c09789f1142a11d42cf83cf1272196c7f88254825f1c3c1e781ab1271047e16b811f0e1e0f3c49c889111b204bc103824d93e206ae18981aa840f3a5409b8fc3010b02143a741e98ca610ba08fc7131122265c08f8a151d8227c43c1869711b218c486c824d1f0107863878ea70fde1e6c09484751f3e0c9407380f8835705e491e8a00823f1c3c2cf8713023e18cc1328a250f0612bc15a89f083332804081c47723fd03e63f387e50e9239240ae81a1033103be23a8ee302063b12067c0df1302224401882451dfa06dc7f98f7503d244aa03bca33019e0f3403b40cf945e24e47b08a0080ef28bc5198a2b1fda24e403980770b121d5489940a1824e205203bca2f146628ac7f6893900e60c64904920126de289462589f080df0aec0bf8bea803301bc4dc80b900323ff44df83191d2501be05c8019137e3dec3c988170f22393c18c83cd122a01dc03782d7014226ec37f80cf040e182407c86b3136e1a3413840cf817200644df8f7b0f26205c3cc87c70e7e0c641e6891500ee01bc05089bb0dfe218c43381fd078626c406785ab09d2384c24d8f13016a161483b85171cde078432e86890d6501de07783cd00ee2452077c0b9003226fc24089b31ef61e4423789b700a626d403780a113761bfc4de87550c7e312c4d581ab0b5616b44d88135133901de05c8019137e118424089b31ef61e643e3846f136e01bc16b80a11376219438c86290786462c34089b1035a136c78a83771b0901be00c89bf01de195c1e6891500ee26dc237806e80ef03bc17989b30c5a02e400c89bf1ef61e643e383cd122a02844dd848723160f0c0d689b121e63c542988377069501be05c8019137e3dec3c988170f321d4c18c80a113761bfc4db806f00ee1a2c452833310e202d476b42f3817200644df8f7b0f321d4c18c848105e626dc0378077080a0cca179c019137e120405c8f7b0f22393c3cc8753079a2454179930304e309c44d542f3803226fc05c8f7b0f22393c1e689150e5202844dd80b304e226ac3468f35060109c605089bb21321f3c18240ef937a00644df80a11376218c43380b9079a0f0c48a89b1019216ac37f8f7b01de43cc85188611a861e643c885350a66160c05a87c7076a41dc39881e10fe21a2431d8108803309c430480a1137600644c582f30ee626f2138c04d00320bcc3aa898b014226ec367846104e206f44dc4271809a1b3c230801905e61d5405089bb0e1a02e429c813d136e26ac0b09255094e1e440908787238e0ae200cc2710032016617d81608033006402c8c95136609a44db846902f602844dd870d01724be47d84305847a39944ce42fba42e471486c8653113d006617d80a1137224544dd886300b2105c0b08ff10032267217dc8650172155c05e80bf11ae1b9c37680590d9a1b24826923a84e309c41e6804d05de26f405089bb05ae02e413892550f321cfc48a8269192a26dc4d9846902b602cc7bb90d7133a063c4d5427193720b5c13842f38866189c432805905a71c441ca8b1081430b4c17981fd05ae0b1c05042d3879609c44dc42c786da0dbc16980b9058e37a4924823b201e2802163c36f058d0b4e1b7836d0cfe37a4163c173017208ec80782c68593327492842c78426262a13fc23d1e7109e62c484c684eb0fa412bc031244108b61fd8d44843f0c8c7908e0884230584970410f821e0032007c3cf001d08262bb8700840f0cbc3aa41fb92520a4c4f741cba42e24220bfc04102b7013413040d58c46035209cc3c726160dd209bc54317a9042e126830a820317e41f740f985260242066c64b24620a740aa91c31e860dec7344097945249bc59f40758dfa233c03a8100812704dc06691230d5632ac8778d3281231c0c7b38330810b01ec0428182805b157c33d40278852396c15c40198032447a011c02317d20234182802317d2387c01380311ae1) (ReplayFast.packedGroup 6 0x28416b814101c6288c42181211d2d038e0718097002a1c24003926f13de00bc49b805714260e04518848101f212aa071c097002a015c509860d14620e0402b8a13000e49bc0e289ef009228745118843024230c2050c097002a1c24003926f13de012450e863f00ae284c190917b0f3228c43c783811062288a003c049143a015c50981e91462001c5148b8d0142288a003c1e91462012450e8097002a18fc02b8a13038a45ec18c82d723060504872818914461bb42958187000d025e178802f126e015c509928d145211d47628fa313de159c0c98a30809301240e2814300ae065c04b82d702e21f4c62d8655258e384407481311736046204bc0e3005e24dc04b8a3100ae284c240831922021e643a9819f01f302dc4ff40e3809204841718170812f01240e2802f126e27fc05b8673186e49bc0b38c28809303e451880971452015c50984751d8a1fbc3cd87e51c921f8c3e087870e1e00bc49b81e91c5627bc93782951d7a05e47be804905fe0bf4712885d247a038c36d823d04823bec1d98a0882cf063c42e40979452015c50984751d8a1fbc3cd802f05ae0bc401886cb0486025a07cca291b421fbc3cd80f905ae440207cca29005e24dc7bc914113dd028602b8a1308ea00bc18c80a11d2501764e9913280af0174518802f126e015c51489ff004a454c3f287ef1c921e6c63a89ef02ce3dec51180a18f9e217202ec05700ba1894017819700620b4a02ec057145202844ca805d08c20be40f4926e80bb18cc017805c817748f44ff40a1805e24dc02b8a29002a1ecc4ff80250d4a18cc05082d7035201ac05d8ccf0916288c05b8725075603e205dc9ff004a015c51483f9263a02ec6e58d9f023a103c7088a1c817700bc02b8a2907f22cac05d819083530b5c0178a290f661f9c3a48f2b03230c1450e40a18046053c4e94057874e00bc0fa8937132a27fc05080b706de015c1e18a23143a28240bd813b019206a40c8812b10b907d630980a0825700bc49b818f025502860b38a23090e28c40b380a11445059e017893713fe28c418c817b02ce40c43a687870fb20cec50480db0b823bec7a0823d1ee1028601789ff063224dc05089ef0f9e217469140a1816e1c0c41b402f814200bc1038a130c66003c36740a1840e0d3406f8a31079a28a423d8da122661f9472481f51446312c4f792cd16ce164444984f9014107d66d087e5102e39243f187d908f60c6438192570d16360c6e98f29024f049c4388610805f081c5098073005e07d41e4848d090e274c4ff8a091462288c88087db067500be2308207142628a4017848b13fe288c3878ec5040e284c31982b513de05ec18f8121226d0c7e0398021077646c2017c0731452118476287ef0f3628c4880802f13a5081e1a68347145207d400a870900e6274c18f81290e2a27fc01284a713de0a9c34b82070df10d1e1a6870f07aa0b5c7608ea713de1f9c3f191410faa1f641a38a1c87ab0d3425683e913fe009404b913301de28c41ddc0b31e7e44a21a3c34d1d820d1c4f78c4b144507d61e68a29005e0b94011402f869a0b5c325887914621a9425683bb07aa0fe4011831b019a27bc966817911262d9c27c847b08e200bc0fa43d59426033476089ee87770e9c7498315019a27ba1d5c12124de0c645188633226d0e9e01289fe85f31c3c03989371d2612bc42e87e5031e39244ff82f913dd0d2e1a58f7a82cf037c42e89ff0e060094957416393ee0b6c551414581ee083a03dc7ab00f6059c0b1814517a50e6e32284eb09aa13746d3819283eb3ae47258ec48013002400981f511d50e566ec8a3b050e25421c9c16504c10c1e1c983cf1116238c2ac83cb06da00dc1e78373078a177c2f3888b05ae065c2ae853104b2070470e858f038604dc22a8ec50af61f9c37c881f0c720b14183809500290e4e1b68037078a222c5dc83b08383179c2f185b7079e065c130932304b2092409b8f471c3904660e081190a4d0e4633f8014871316b40b44381838a2e121bcc48318a10d4e9ba9210859346fc0bf83f6830b45cc8ce82c882970b6c29b8861064a1b7c41341338f9e27b2012c02512f20f340a58025090611b40998a26829700947528483142d04ce012848312f2052c0e281331861052e221835308c226640c28379029605e44f98f2321320f0c2c74379927603240c6c3c31419052e09d814b0f3203cc1a18014830b312c8cf405d80621b3a012c18d08f211846fc847f14221cdc34a80250f3a01741e78a290e1a01cc4c98015139e0de426b818486f3164c62a8379241a41a2012c0731326009400a89cf078e06142c98f0d06f2163c3eb8c550f3648340794185940e0f3c514870d00e6264c0c38185241a0c843ca87990faa1f1c1bc90cb06ee163c8e88f931e3627821bcc3d307ca405450d418d88da11fc2308e8f06de264450783cb00ae0f345118a19078624cc149813b140a02dc0648f45031a06a21b7c72904d10d7e16e802286bb0b74152435b80a627e21a9ca2700a6287a1a7c3fd06971f6c79443478b3a1b641a743438c9618b4172901e86630a74105921d067e01040c1928911a10cbe241910106323eba10bcbe50446085c5e6431f879e0d348dc8a3086174b3c3784305a44e0f42086c8170219035638880d483d307a4872402d85d200b2160c0090e790a1638282848217))))) (q (q (q (ReplayFast.packedGroup 6 0x141c304853105ae389c04a80150ac2147c9679181009a4c8c0cb8c8905560c2c16a92392082035e4bd8c0b023a25ca03bc04d1ca638f4134909e80c310443ae405b83a6148c02d88c11d36018402d83351d4501861158f2d009a01841e782f480c308ac02681d30a46016c4608e571d45017e1e7905b021d016e28286cf04c20964269805b20de4c8c3c2918500be0b0c15e82b902fe04447a3839311aa2554245908880bf3d745e5817f11a1016e29184d500ee1bec282878509a604f43c1850903a63fc4130825901660184796805f00b6416c1e380fd1fc638f4594817706f62f04090803708ca0ec203bc69711f5012606f807713220b7c4c6402d809200b406c8ae7005a001c16d80d715c203dc32d40d7805a001c16d870901e625b41e180a104a62b1a024c0a100922b8401680d901e611e4749865b06320b5c0c98ae8809300b406c80f312da01241e18ac70142032405b80ed1bc21e5c7bd80e315d10126016800701e601244e340c788f20c3a016c02d01ae242c01680d705ae03cc4b68197138e031c3258143083a44d40b38a830a920c4c0bc816315d21c44313839b022a23ea016c0f312da00b40b880e5014100b657482e1005903de23c80a081af035c079c0f300e6271c16c82dd000e213c57340f381420f3457084790046196c17080d881e31a2c381817b063211bc1a588a50262049c0cd4049814225b405b82d912da0a3407980f11bc21e5c7bd831d21422ba41898ae700922a0a078c96d051a01b407840f380da0b641468ae10e1e10ac0d38f0681cb02dc197402d805a039407980f701b103ce072814502bd039609a802d805a0364003815f138e0b64079402d81ca083c0a289c7005a2b9c16e80f2805b189c01640f381e60bec54140e5832e01cc15389c70c6a2b9c16e80f3150603fc8e286e701c904d617d8a83138e050c079c0f30269057e0f48a83000e04d416d8c4515cd05160f8807305c6065c0f481cb1506129406b81358626343a079c0d905c203cc4e38073028903ce06c82e103fa0c4c352814f01e601bc3c886270f0e2b9c16e8cb1009a09646b0823d06223ce48de8add04d22b82079c9c701e6231c57340ffa25206d444c8ae703d2271c07f82dd026a1e6406c90a081ff44a40da889915ce03fc56e89c7026a001c16e874b1c5a1c242dc815f15c201b41e6896c826b0a740cb82e1067e0ac40bf818281cb2b9c16e81a7034204ec56c8c3f1026450432a81e3013a2a0c189920f0f22393c0d286850db61be4072826e818f031c064809d026a2b1a0b8c17902f62a0c6258adc82cf05c40cb816715d2195c0fe83191abe32c496f87630f7612fa0b8c96d013a031c107819705ae035c0b38ae906323dec3c8864b083a2a0c34681790349059e0dc8ecc81af0b5c57380d705ba1c244e3912d028225b404e820f02e22ba40c38ead03120a540b3418795d23dec3c88e4f018e078c135823d15d23dec3cc87531f5a2a0c63a80a082e3031c62d81f1032e07a44848a83062605e419187990f221d4c727817103c609ac137823d0db6097c0d280b31f3a11847be4171811e08da0b3c2f71505058e34686d3034a1e420a1c19705ae0b6416e800715ce44b47e68cdd049223fa098c34b089211147b5412b926a11ec49d411b8332278208ac6930d2223fc72240cb836e06b437e811b0571028606582e10141032e05080cb013a045455084f51ec9045609580190262050c3cc8e2d02c62a7c05080cb013a01cc04785c5096611840c281e510b24b0c1cb83d1074209ec0bf85931fc2045427740cb814204ac00c808f017204c40a187990f2238b4727816706720f140f180cb1525059e0b18a9f223e2a820b1d0450141050e05c8f191e422a7c1e58aa0826304ac00c8161063207a4552412b804604ac02680a105ba2a8c95e841d26660952095c12b0c020282095c35f154503e63048b5481d3118474f8e328143028407480b91f46192c8b48a73009a1d7c14a82f7154903a600c802101d202844fb82d901f1046624c818517c103e605c82e517b103a605089f701d200640368957079a2a7c00788cb01720b6407c86690a8e154c899865b154a11843138dd481f327dc074801900da255c1e78aa105e61e4472781690172078c06583c7152503a603380a1251a028454f80e9154a4a1408c80f9067a2ef41ba82f1058d03e603980f912ad046605080e9154a2a7c03989570ab203e67f68aa081d30284071c07305e2064a05dc073003102864fb80a1079e255c1e58a9f02c649aa050d27d15422a8c05c80a10ad60062050c07312ae02ec550927d02c643cc05040bb954249f44fb8a9f017601cc4ab81631c5d02ee54f8aa30172006414889850712255a050c3c31525025e0178e3d185500be017878080af023412b4031811a4882017c4c504a1001e0178319000e265402b8a13025231ac0178007132a015c50991b9002a46fc844817f14c100be5188031005e064c172803080931a5c3948e568063001c0248a31132a00bc49b80571426274c00a81e114521c5409480310cc628746318e110e520abc08a8269230a2cda018c007132a00bc49b8057142628c44e9801503c228a442e812b00621abc13484691445012600389d30045001e0178937012e001c4f78179009228a4272926f0175012600389ef0092287402b8a1324de) (ReplayFast.packedGroup 6 0x2cc13c89fc808f00441e680bb06322224039899301be00b400b808d079e0b5c32580811a620a240048055113248b467489ed052a0a7c0bc8b5d11921e2c02387530016091c36a86170c5205a2040c011079a0b5c05d831901be00b41e78f7b0f2e203412583cd0102174c4058682817700b41478133027a0b6405d831901c904f614783cd011a428c26185a50b5616b409e83c714a504f60ac821682670f1c016858901760b6414780df079a234c54c811d8b562154088c531079a005c04683ed06ea3b447678529261601541728a91027a3452078c5890031037e0168011079a0f3c078828f1a6200b400880df00e60f344e791010f26205c18c83c7140e482479d8483245204cc51040f181be01cc1e689cf079e49543cb880d01e2428c2c483c704e2092a078c073079a273c92a86db0b4a16ac2d680f114ce3d0c78d8a8b047a0c02078c797101a037c1e683c7140e1ad454c40df80e60f344e78a2d15e60a3c45792548023023442782e10476037c14f8011022200ac15b4011811a08ec0fe80170022096c1e383691d96071a06fc2e1023a02340f78230805b0f341e78af101be0f3c1e68073139a213c57791b905ba00b4170808d075a08ea06fc3cd079e2bc403989cd000e0b6488087990f221d4c3c7878701be456400783c715a602e4241833b15d61f3c0a18a8881bf0f3c1e68073139a001c16c83cd079e037c03989cd15e244043cc878f0f26205c3a980f115d61e44727800f078e2b4c55a814515121f3c84c8fbf14c9051624191010f221e1c3cc87530287054c7be410f8cee19bc1048678808f29840768046814f009432d85b3140d005e1b6808d084202341b6800f06ce029c00b810f079e050c66883e105c2001c2e68ca48287003c053836d011a0d9c087838301be050c6008daf009e215c6a34143801e029c1b6808d002e0f3c0a18c050cba008c17085f7000d050e046836d001e0d9c0538017021e0f3c06f91091b66197401182e1000e173469b410f81be373200bc367001e0db404680df1b9a029c1b6800f06ce043c01182e1011a0f3c06f83830842001c2fb81431a8e34dc00b8ca4828741c42e684bb10ad043e04682d70be2043a053c50f014e2ec40ad40a781be02341b6800f06ce37341a2841b082a05140538d4717be34dc278804f17be10848fa8ca4814f037c046836d001e0d9c6f481431b9a02e41d481471802313c6d780a7009e10848ec8360828f037c046836d001e0d9c6e68de90b9a051c5fc8bbb084220ec5e34147811a37a406f836d001e0d9c6e683cf0172050c1e685cd04da13c41d483c70446051c62180a7032e2d340c08841198d051e06f910923ee3ee20a2c0df011a0db400783671bd2106c0a1907d017200141ce8c7917f639046d4414397fe32046e38dc91b5a39046a2413d8b0e061209ac217181104c62fe9310824f1624040411d832e04564648556821f19fc07fc23b002903de6f4867e81e719ac30d827305a2051a076c17f1305039e2ae803481cb120c04040af98d630340b0406185461a5c741837c807300e4714403387160982015c07706e6003403988a8801b0134130836d06e60da403b80230a0e003433585470abe0134015820d006602bc5fa8c03263a4c6c1d1839907f22ffc5fd809b00c20532057c04d0066083401180af01ca4c6c14d80250ed21cd43bf80f701fe0bac0738c771b5208640308daa81cf0a6c3b487350a064c74011804f167231e40cb806101d903966ce8d9316d231c2057c62d013500ce1068d371a922f7c846804f09fa17841fc809b042500ae652800d009a0db465f8cd301720e8c1cc8ccf19922d84053845310d500361b6837306d201dc006804d005608346528bc7198e32fc669804f09f602e41d1839901e6333c66480df078e03d407e80a700c24244057933d02fe240a015c077004601341b6837306d208340158d371a922f7c846804f09fa0fe483a809b18c500ae03b8373041a008c006836d06d2039498e931b07f2026c01580e7180600cc0a6839900c22fea073c61f00ee42ac3b48735041a008c07380f681ff36b459c8c8081ef36c459c8c8481cf141c85587690e6a01dc106852300460e640738c79167236a2073ce9104b100ae03b802b004503960728bf48057013403b8373041a0db428380e700562fd4601931d0dd60fe45da905101360532015c0e7009a0dcc006836d06d2098403b820d005607643b4877f009a148c0e9850701ca4c7428183f90c6e414404d85f51b860bac076804f18ee08646d540ed87f2178483a815718f212dc5b080a7064d03960158d9d1b2613f402780e50e4e037c6bb80ed111a36647028d9481cf013403b8373041a0db41b48507178e331c65f804f19a613ec073909110be0fe460d905101364cf2073c0df01ce306c05c80f3997e13ec1d18399199e332403080ed267a333481e8747047d003603b837306da003403b85070462136496786f703ba4d1c026829d037609641c7826081db107c0e640e5a0ea31c206dc0db0781038e474915c80ef0b8c07183cb009a039428386751c4e0db403b92cf01c60dcc1e18095088e4cd471e83b080ef0db407280e30cea01340fe8447211a4cd41d883f9078601da072c0e3079a038c11785070cea0f2c7138095032e0aac170830b000e460482088a081c70b8418380210cea)) (q (ReplayFast.packedGroup 6 0xce97f8035000d00360068032836f00344bb41ab801a0e5206bc00d01ad065e00692b680f7065c03d4085832e0212095c00d025506a600688e281d7003407541a5832e099a01dc197007506860cb8330833f0034182419d801a07ea09bc197026d066e006838a833300341214193801a070a0c8c00d07bd062e00681d0831300342ec4187832e06aa0c2c1970881060e006823281bb003406e40d5832e03520c0c197260902c600680b082ef00344a14171832e353a0b4c00d1a99059e006877082c700343d1415f801a08e20acc00d0ae9055e0cb8cfe82ab00347a34153801a26020a6c00d10a505260069094828f00344504145801a21720a1c00d041d04f6006905a827300349124133801a25ea098c00d181504760cb84cc8237003484d4119832e2302060c00d018104560068918822700344904111801a24f2087c00d124d03f6006892a81ef00344a840f5801a3762079c00d125103be006891281cb065c27640e3801a252a06fc00d127d03460068944819f003448b40cd801a2492065c00d126902fe0068910817b00344a440bb801a247a056c00d1235029e0068922812f003449d4093801a251a046c00d1239020e00683d0808f011c05040819876117203ac0f30c960dea039c05b00df01cc0b7855d060e0704037838d04c60082037c16f00de0c1c826855d00bd01ce0b7819711d23a6a037c88b24ba3fe4445819701c500a6445802880cb356c1c84061879e0104445897680b7222c1304055816e3eaa022c68d09cd00fe0aa81ef006f065c2a5402d832e020c0308e74802f0bc400b8173007e0dc433f81bf25e9005e02280f706e2340c8aa401185c2008a007c057001e004410a8c608023430c5fa400f865232fa006c02d054e003c00681970b3215ca006c073079a00b4007861f0c6618c400882a7079e003416b82590aae04c405980171a623a2407780d8802f003c0068259005a0aac31882a70c3e04c49938017076200da023c129003100360078073001a0f1c02382b100e61c8400b8cc1005a065c007862700220f3403983cf000e007c14f91c900aa41c46524055811a21042fb4047805a003c3198073007b026c130400f8aae003c0268197011a01cc07a80fd017e02f437a88bd0196232401e912f17960194150403d817e004401682a7032e02f437a80cb253a22f402686cf0f0a005c04680730916255489b912518be016c09c400f85660aec089802d032e01cc2ab806f1192003c12c86cf09160c0c0a48fe2805b023401691e5005a155c05e80bf001e096407e80f51cc6011c1df803c808f0f341e7802d109e1c741e38557017a02fc046800f04b203f407a8e631e3a240c05681df007b398c1158197056207bc03a402d805a14c40078054805b01cc02380971332024c016803d13e63b0450b82e5037d00f60498047012e00f40168081014e017413b40a78cb611e4501408185ae033202ac093008e025c01e805505ae029c7f8919f0101029e4f3827711710156049804700aa03348cf4055808e025c049803d005a023410189e7032e192c0048055245a0a7c08a4097805a11ec18c8e93017200b489982d7063236843f4880d012600f438585890d6e040c30486db0cfa173a049c047005a033c01e83cd00e6024c4cc866d229e09dc02e919e81270c64023802d019e01cc1e7914f226611ec16b8e931d12025c40e8092812f0ef401640939312453c0674081808e00b459f847908ea280c023801705de062a01ec047079e001c0cb855701020cc402383cf000e023404082310aae02f405f80fd01ea02cc016870f151e00f425787e51c9206740bb8902807b011c1e78007151e00b41e680731ffa453c427803c8103011c1e782e1000d017614e83f2808f025c040802d008e1c3c046805d095e2cfc3f187870125025e0408047079e2a3c0078ff08127065c0fe8073079e0b5c4e982d90c9600244ea8055245a226414a821c80bb02040168073079e01740408047079e0f3469e87cf151e40bc0164081851e00b402380730126020416c8ffd1d2643a40538f5a8103024c1e3800f051e02041e68047032e0344016801710aa06f492a85a508c202ec0c2879504fa3c6c695862d0eee078c1248247201a108c11380971da2043c8784093878e0a3c0408197005a0f3404680730126044401e81bc812714c416b8093044a06fc08c40a78b4a3d0a040c02d051e0b6c0de8073070e3ff2023c02d079a01cc1e780470e160204053828f0d9606f43cb880d01760e1c0a59321050a1aa44d440bb879a00f2053c081008e00b40398093851e0b6c16c845113ae3a4a040c08105b2011c14782d700e607f40168ffd1d2603347ad4081805a011c0de804703fa00b47c4847b04ed017616c927e808f011c046820c808f0b9401683cf03fa01cc4e98047010200b403983cf00b9020657a8a6d05020e1a023c073079e44cc4ea402d878e0f340088047145a01cc4e882d9005a0a3c48280df023a2b5a023c011005a0f341e780bb0632011c040824b023502060408011079a02ec02391010f26205c3cc8753063200b400b80a70f9e0fcc6878d1b144208a45c882ab0552013456d83330806024a053c081008e0f3400880bb005a40e44f68301047a3bec05389fc810300441e680bb008e44043c88787005a0f3c698804d1fe227b47b7823d04b6) (ReplayFast.packedGroup 6 0x160c7e9853b0d0e1fe40848df10c82079a018c073018603146fd812500e100be05b80c6801b16ac4fa400b801a002c01a804102b50036006800b00f605b2006c00b009a00d401e400b801a04dc005802f001a12e415c815b057e0642017c02f006a00c489880d8806300d40058489005e01343c287150142056c0ed83b0805f002c2448035005d003600682ba805f1f849c0400d80161b14006800b0d8a00bc03a8059006a002c3628049008e1aec028813d005600c203ac00b091200d49594059801631ac02486c500b201d4826810080eb002c6358059006a00ac35d80490d8a1224606813d02363f64708803180621c541d280aa805f00c40b9400b809a3e6438a86cd0d9e00bc01a8e8d001646fc0aa80b880171c54746804d1f321b3413486cf005e00d4057825d065a3e1400592f5105e01d2057c715009a1b343498f99005e438a03ac047015d00be026802f0e2a1b3c36686930c62069409c81f700e904e636786310e2a1b347ce925d005e1a442fe8fce805f0134367802f04c104de017815a826b01342f5413385ba04ec30290151d622122001c0030355001e001800681d7000c07541318006087a097c003033904ae001837e823b000c97841198006066208bc0030495044e00181828163000c058410f8006099206cc00301b1035e00180d681ff000c0a640f7800604e2073c003026503560018a8e81a7000c09840c180063a8a052c0030e39028e00181128137000c07b409380062692045c00314d5020e00180928103000c51d406f80062992030c0031495017e0018a6c80b7000c53140498006016c04183b700921b140068259006215f40c3837480b71b14244808a8093000c1dc92450912020a021d249201e03fa020c1650135009e02685eb009201040218035000618cc0cf8026809301340db4035809a3252019c0830007000c0ad402988f20d4a001c00301ce09d2001c003060e016a001c0d3000645d4073802900be00d4014c0e7008600a400d85b70f420302014c36d201e000c1b680d5032e028c0a482c7066e039c44585c5002a062c92480811bd2084c1e280488007039c00180330086412497a8028806701bc01983cb093100ce019809b000601bc073888b00c2029441085d708fe04bc69140a581ce1d52030cd111a3231a468a8409014900ce03081728007039c00d800301ce006c2db87a1004603041e5806f0be21a0c021888b093200ca02dc05b0069039e02b80e700b7066c02d40e781ce016a080cc110b96321207dc47f18a1032e14780ca808b0c5c02240ed85d2180206ec2e10341036e2e080da8027004c16040d78012054a06ac88b225502e635c84b080eb075c0c040739c9a068c1874029a492403c00a401da64603b200dc0b9009a0514814912b0b8a3ad412c932300ea035c014801d00e63bb48f4801b022e07240c94073817201cc04289c5070902e605c814480eb01d40048281002902e61838072810b0134006407380ea0354141828b000e222c039902922560f2c0c9816f003a470c7bc801a80e701d406a82830516001c4458073040a0f1409b8e1922fa48bc31081ad010a05fc06e407380ea0354141828b000e222c12c823d00e6007400d8b150171035606a837301f602cc06b814500e600740b18101079605cc0c9812b024243d2080c0d7028a01cc0b180fb003a002400a816702b246e40cd82ca81f7016c0a240d7850201d206ac075050200a40a240758012035403a80d7017a0b6c01140d785c603540a2888b01ae01d43348bbd00422fcc130813501f601bc35680e281f7222c13091ef00de06ea06bc30702890356146807480ff04f4130407580fe00740a3807513c2043c0048f792266276416b821b21ca0a74376830d02ea1d3a03fc073028901d61e5814480c710b404e401d93ce0a1c04b401b93b20a1c079400981a6051417280d30c96035c30d862b003a002400d807f00ea2c2c031814d25ca00847ba81691d5d01fe03a8e6880c7018c77d8fe101ae09240fb815680c701d4607904301a601d473490ad01ae182413e8f4104f608f412480d500c6005c46186fb0c5a08840b48189033a1a0c03f4017802e0dd2031c36b1d9e018c0b986490035035e33f807580ea05fc02681b702b501d603a8407057501d603a82bb0a0e19c430d801d118a0d4412c40cb8526032a03ac2b30a0e01d414c401b82fe235400d80fa814b0e8c050402f809a00c405283c3014a00bc319813d0e2a2ccc155807706ea02ac0ca85250d7612f40d784b4814b0b8c30f8631014a01bc041836b023a408c0bb40a5805e18cc599861f0c6201dc0378083104a0dd408e83590232039405280b90142035c080822c81af189c03b834105c20b1416640a5809a15fc313860900de0b5c12480d7076100be0268259030a187c31880a503aa00bc32a8340805f02940bb81850c662ccc03b806f009a00bc3728f851f3a0294318861f03aa17f40b8402f809a3e74155861f0c620abc31980770d9a1c540418161005e17f4993402f810606fc1ab82110da200bc09f81390252050a0b0c669046a1ba47f08145005e05841cf41858c660aac30f863100ee01bc73a8697172e39f408581b5030a06946d285bd0896020a0dfce33010505c60b886f8837b318498e8d2c837701341e283cb06ea065c051814906aa020a0dcc0770841))) (q (q (ReplayFast.packedGroup 6 0xcac04c80b50e7e226c0248090808b00a40178f61148e01140298487005e00a41fe87950faa1d247b08293008e0b745228605027640540ae8609023d011e0188a4c808b00a40178031013a3d848dc8a4c805f00c405e801185ba005c00880748007299c0178002807f000c53440338066000a01ec03d005100d601a8f128063231c018803f002e107403a40379ec22922018c031002e01d44638a690abe2d543048029006e0a4c32b870d083a011c34683150da60b3c6c48cb90f22171c4838515021100de01b88c701c600c4068831900521adc06f4037802e01d42af80f88063005c0768074805300a402f800b00de013400b8075094a01ec018402980ce00a40378319006e024c381801700ea011404e8481237204a4045841d0592011c346817922fe3f6c14a8ce0808b024c1a1835f011500a60148082806f1a9400b807505ce0184001806f02da005c03a86a500c2000c037808b02820b9c01b804500c500de00b807500f21a94030800300de0c640a082e70e06020c01b842d008e0274075868d02f2120402d8fde80c3005c03a82e70d4a4a34325806f0c2a00dc01f405b816e0182022cf7b0f26205c034804500b6312c040403f808e00fc05883130112293a01fc047007e3de4041403f9fda011c34683190206037a001c03f0005011e088808100da011c51f406d80da28f40058a3900f700b4019406d80da231c51f406d81020444023cf611469000e0018a6e8063231c017c033029e01ec00b808b115a22c40698047013a293423a870b016e04b4018802e808f011c019c03301a601b416b82fb147a0c4c0448a4c80db00cc0698f88806701ec019809301ee48fc717831305ae0bec4cd4033a29e0b747178313006500b6046803f0e0e013401681e901024be4036402d807e18cc04e807b08ea3d24016808d809a4c8c00b807505da01ce15d815502b500b600b8075011e005c03a807b007e2edc00b807505da0ab403990b3005a042c0d9823103e60692039c7070c66027423a8121055a18c400b807505da013418980f500e602cc24b833f04ba093c0d9403f80f6000c02f80b1070e26a4717841705ae005c03a8313007e28fa03dc0bd0006038c0418705009a005c03a8261016601b406e811080db013418981791e22324c2308fb30139000e01480df0052020c62387ef0f36000c7bd4067802e0b8403a4047802e469403a4029808e3fb40304003802e01d423d804d075e00a40014047816e0d8c1b2829300670204026801700ea00a606e8260802f07f402b801b0052002c0238a4f1ef61e5c40687990f8e00cc046807500da00f40338f0109360a5c52683490a62005a023c01b0052002c0268d490066023403a85890786295c02382a514de0b5c03d403d807a26a2036c01b0066023403a82f300da1e6439f921100ea023403680290016293c18c8bee8123384c033c3c3148100ce014800b011a006c02f80611ef60c6405b84831c6a1e62014c075003600a4037803305ae0b6416d809301163e8c62280d5247d00ce014806f00363e22014c01b009a352404680290b123fb4524402980661c3400d808d00ea29a452780b7214e00a423c807305ae0b64033812102e626a2019c70d0036013403a8091149200cc4638a4d0a6e0b6c1c391030296196c00c8a450c1203a2048c8c7011a1c3400d807501220c9485388af14cd024616d89a714ce07a405b847924b228f2046c0750036020c06f804d1a921624071800b01a2429c16b82db188a02f203dc03b181d01d603d89e1009a002c4f38007003601d203dc01b00f6279c0468e930cb60c4c16b82fb13b1023601289da80f7006c003804d00eb1b844ed403b809a06a415d803b009a0964038d2dd057501a67bd87990f1e1d4c18c84810d16024419984051fa901661468293000d015617d898880a3044c6a440058dfe1624241800480970b8c011404981c2048c0a88105009500161bc8811106a3c7a000c001000a01440198069014602ec25987e30f0e01540468fc901de3bec189827e800b028c02880bb00d202fc07b84ca8003001400080a6800b012446380cc800301240668051003202ec026800101de3fc407b824d214d00060288033003201a405180bb09661f8c3ec8e2d0e160154046868f1e6e05f41bb83d300b2042400085c7017e036c002406980aa0234233846f0176002c06640598c7e38440564055814601640668055017e0c640788bb280b3002c05d8135022a015407b8ebd189603ba02ac01900aa03343e780ef001602ec23c80a309661f94724804d25e5015600c80550176013402c80530f9e01a407740598032015405d8059090e01c43e780ee80e30134034c317022a028c23e88350ea61bfc2c48483236e08f40b58f7c80b302b400c84830146162402a80bb0dfe0f0c06785ab00b2045403480ef0d1a0c5c23e91b7105a20cc11e8109101a18fc2ea80a7173e0022034c2450d4101660518055017600642c483c3019e16ac18c8cfd01fe0164053918b03620bbc0fc40598632006424180a30dfe18fc3e780ef0d1a043491440558f9e0ef4077405180160334024c0a300321624024804d1b150126026831501de028c00c86e100ba03da023c0550e823c02020c659021100f67b08018806b03242d5870d05261e643c887970e7e1f1c4068e13076a4a3c03485170b0a) (ReplayFast.packedGroup 5 0x6f2004c2e10005001602b804280070134001807f0039000e0018057057605cc002400380ae077c14e8009055a08ec0b982310a4617ec28380e5009a07f4991825916963e14038906b0df20844006800b25520fe498e800301ee26bc054400d814a0d0404340098576015c11881ef000f013400e400580ae0004100900f0a0e00ec06040039ba22fd2000c027002a002400b800700023c843cc8003005e280a001c003002a002401380010032195c00f887b000e0f0c0068004803f001c01281268003005400b919f0002091400f4001804e00540038017000200b48cf8319140602dc7bb873b1c9e00a2016c027002a00240038f210f3200bc00b802d140500be0128c50805b005400c8001004e001c00180091e421e447278e65039e16b432b8005800e001443f8f21078600d44fa4027802a013400b800900a10056017802d009a009c00b80970006005416e8ff101fa044c0af812f004a463a017c027005a005c04b8003002a0b7400392550f26205c07e8113004a229c02e80f2804f00b400b801b004d00b6001801700320054003802d14060d740c6402d8006006400a80070e661e5c40687990f8e1cfc3ca87d505261c347b08319237221fc43d80a1005e27d42d58f150936384c14b928f1e8a00b404c85650a2e013c035853513f604cc1ad402f87860062016c793102e1e443458041020d00a6014801f853a22640da83088033005c0038019003e03f47f68a02803f00640268003000e005c01284b30fc6393c00f82dd01ae3a4c8cf816304b200a611e82451cca0002013c04d00a1007e003802509661fbc3cd804d24e2495459f801b1fe2057a00cc04d002e001c08b80cb1a91005e00188c7002a0b74011800b118e007c0128003002a0b740268007026e056c99180b302aa009c89b810f013e001c06590dc8023063c0974003802203fc00189930032009432d82d706320c4c02a8998802303fc00189931d26009400c4003809a03fc005812b1a91000600b80750062000400882ed005200fc7aa8031000200a401f8003002200b401781e910e900be01880010006004401680d101ce0274098879901f62922014c0010062000c008802d01a200dc014401180020044018803313450006008802f0002002c01e402f802e411403a4011805e01140058031002229ba022c031029e00cc06880291492000c39987990ea61e543a4802f007e0b74073804d002e01d405b807d0346069c7a8809d1f66118471a851110ea0484105402f8062053c019802f149200c40a78033005e03447b08028805f00a43868017005e0a4c02283fd1ec20c64237817b069e22943cc879107c6)) (q (ReplayFast.packedGroup 3 0x134001800500ae002400081a902e5002600180570419000e004800300ae06a40dc82b8801300141718000800f016414783130135001602681a905c20ac4001c0850006001400382ab0552003c02b804d092200e43b4877f1d860af40ff400783fa015c80782010a460134991826104b2001c139811c800f055415d4005800a000417180050002000c02b8173009a004c00e400585c200140018057046207b400385fb0a0e013499f80e4800f0aec0018057046207ac00340058012000417180090002000c02b8173055a19fc032800500b20c4c0088162801344b4001c00300ae0aac1548009003631845e5908703fe) (q (ReplayFast.packedGroup 1 0x1340d482e1000601dc171800117820252001c003000e0c6c002400780460134025800305c20004010846b00020464003400380063292002ccb90007) (ReplayFast.packedGroup 0 0xc0158001009a4c8c039400180ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30448 : (runProg 6 (evenMask 217) (s30448,get4 s30448 0) p30448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h14 h32 h44 h78 h82 h86 h88 h90 h91 h94 h100 h102 h104 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have good : Claims4 f s30448 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z972,(R Z5283 u102 102),Z972,Z972⟩,⟨Z2144,(R (R Z6875 u44 44) u108 108),Z2144,Z2144⟩,(R u113 Z2955 113)⟩,⟨⟨(R u100 Z180 100),(R Z4220 u102 102),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u32 Z1187 32),Z5683,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u14 Z2367 14),(R (R Z7163 u44 44) u108 108),(R u14 Z2367 14),(R u14 Z2367 14)⟩,(R Z3122 u108 108)⟩,⟨⟨(R Z400 u88 88),Z4714,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1471 u31 31),Z5992,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2550 49),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z657 79),Z4901,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1893,(R (R Z6611 u44 44) u108 108),Z1893,Z1893⟩,⟨Z2753,(R (R (R Z7707 u44 44) u94 94) u108 108),Z2753,Z2753⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,Z5303,Z988,Z988⟩,⟨Z2182,(R Z6947 u88 88),Z2182,Z2182⟩,(R u90 Z3001 90)⟩,⟨⟨(R u65 Z221 65),Z4340,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u91 (R u90 Z1265 90) 91),(R Z5799 u102 102),(R u91 (R u90 Z1265 90) 91),(R u91 (R u90 Z1265 90) 91)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7205 u82 82) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3166 127)⟩,⟨⟨Z459,Z4748,Z459,Z459⟩,⟨(R u32 (R (R Z1629 u16 16) u31 31) 32),(R (R Z6152 u44 44) u108 108),(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u32 (R (R Z1629 u16 16) u31 31) 32)⟩,⟨(R u113 Z2623 113),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3318⟩,⟨⟨(R u15 Z731 15),Z4959,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1934,(R (R Z6683 u44 44) u108 108),Z1934,Z1934⟩,⟨(R u86 Z2797 86),Z7764,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1046 u22 22),(R Z5473 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2241,Z6999,Z2241,Z2241⟩,(R u63 Z3030 63)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4502,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u91 Z1371 91),Z5817,(R u91 Z1371 91),(R u91 Z1371 91)⟩,⟨(R u49 Z2510 49),(R Z7254 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3215⟩,⟨⟨(R u91 (R u79 Z544 79) 91),Z4806,(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,⟨Z1737,(R Z6295 u88 88),Z1737,Z1737⟩,⟨Z2678,(R (R (R Z7552 u44 44) u88 88) u108 108),Z2678,Z2678⟩,Z3399⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5030,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2029,(R Z6752 u82 82),Z2029,Z2029⟩,⟨(R u127 Z2852 127),(R (R Z7834 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4062,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),Z5496,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2348,(R Z7089 u88 88),Z2348,Z2348⟩,Z3093⟩,⟨⟨Z354,Z4634,Z354,Z354⟩,⟨(R u91 (R u90 Z1422 90) 91),Z5847,(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R u113 Z2533 113),(R Z7310 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3242 63)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4874 u102 102),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u100 Z1801 100),(R (R Z6476 u44 44) u108 108),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2695,(R Z7641 u94 94),Z2695,Z2695⟩,Z3488⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5218,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2108,(R Z6802 u88 88),Z2108,Z2108⟩,Z2896,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,Z5289,Z976,Z976⟩,⟨Z2154,Z6881,Z2154,Z2154⟩,Z2965⟩,⟨⟨Z184,Z4238,Z184,Z184⟩,⟨(R u32 Z1191 32),Z5702,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2377,Z7168,Z2377,Z2377⟩,(R u63 Z3126 63)⟩,⟨⟨(R u1 Z415 1),Z4724,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z6011 u44 44) u108 108),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2570 113),(R (R Z7490 u88 88) u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R Z669 u78 78),Z4925,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1911,Z6624,Z1911,Z1911⟩,⟨Z2767,(R (R (R Z7724 u44 44) u94 94) u108 108),Z2767,Z2767⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1004,Z5307,Z1004,Z1004⟩,⟨(R Z2186 u108 108),(R (R (R Z6954 u44 44) u88 88) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3005⟩,⟨⟨(R u65 Z232 65),Z4358,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1317 90),(R Z5804 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7212 u82 82) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3194⟩,⟨⟨(R u14 Z472 14),Z4772,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6180 u82 82) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R Z7523 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3324⟩,⟨⟨(R u15 Z737 15),Z4965,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1944,Z6695,Z1944,Z1944⟩,⟨(R u63 Z2811 63),(R (R Z7771 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3641⟩⟩,⟨⟨⟨Z88,Z3984,Z88,Z88⟩,⟨(R u86 Z1053 86),(R Z5477 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2318,Z7014,Z2318,Z2318⟩,(R u127 Z3050 127)⟩,⟨⟨(R u15 Z309 15),(R Z4592 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u91 Z1382 91),Z5821,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u49 Z2518 49),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z4811,(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,⟨Z1765,(R (R Z6332 u44 44) u108 108),Z1765,Z1765⟩,⟨Z2682,(R (R (R Z7559 u44 44) u88 88) u108 108),Z2682,Z2682⟩,Z3434⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5040,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u104 Z2065 104),(R Z6760 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2863,(R (R Z7844 u44 44) u108 108),Z2863,Z2863⟩,Z3697⟩⟩,⟨⟨⟨Z146,(R Z4088 u102 102),Z146,Z146⟩,⟨Z1141,Z5505,Z1141,Z1141⟩,⟨(R u14 Z2355 14),(R (R Z7113 u44 44) u108 108),(R u14 Z2355 14),(R u14 Z2355 14)⟩,(R Z3097 u44 44)⟩,⟨⟨(R Z374 u16 16),Z4652,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u91 Z1429 91),Z5851,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u113 Z2537 113),(R Z7317 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3250 127)⟩,⟨⟨Z603,Z4884,Z603,Z603⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6548,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2717 49),(R (R Z7662 u44 44) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3495⟩,⟨⟨(R u91 Z948 91),(R Z5249 u102 102),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z2119,(R (R Z6824 u44 44) u108 108),Z2119,Z2119⟩,(R Z2907 u88 88),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,Z5294,Z980,Z980⟩,⟨Z2168,(R (R Z6896 u44 44) u108 108),Z2168,Z2168⟩,(R Z2989 u26 26)⟩,⟨⟨Z188,Z4246,Z188,Z188⟩,⟨Z1201,Z5707,Z1201,Z1201⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z7178 u82 82),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z437 65),Z4736,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1499 u95 95),Z6028,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2593 u82 82),(R Z7502 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u14 Z689 14),Z4932,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R Z1920 u102 102),Z6660,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2778 u22 22),(R Z7728 u94 94),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5311,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2212 u44 44),(R Z6960 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u90 Z3009 90)⟩,⟨⟨(R u65 Z239 65),Z4363,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5809 u102 102),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R (R Z2477 u16 16) u44 44),(R (R Z7227 u82 82) u94 94),(R (R Z2477 u16 16) u44 44),(R (R Z2477 u16 16) u44 44)⟩,Z3199⟩,⟨⟨(R u90 Z499 90),Z4778,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6204 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R Z7528 u88 88),Z2647,Z2647⟩,Z3351⟩,⟨⟨(R u79 Z744 79),(R Z5021 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1990,(R Z6714 u82 82),Z1990,Z1990⟩,⟨(R u127 Z2834 127),(R (R Z7789 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4028,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1064,Z5481,Z1064,Z1064⟩,⟨Z2328,(R (R Z7029 u44 44) u108 108),Z2328,Z2328⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z334 79),(R Z4604 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5828,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u113 Z2525 113),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R Z3229 u94 94)⟩,⟨⟨Z567,Z4846,Z567,Z567⟩,⟨(R Z1787 u36 36),(R Z6372 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2686,(R Z7564 u88 88),Z2686,Z2686⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5053,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6769,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2881,(R (R Z7848 u44 44) u108 108),Z2881,Z2881⟩,Z3706⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4116,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1167,(R Z5672 u102 102),Z1167,Z1167⟩,⟨Z2359,(R (R Z7132 u44 44) u108 108),Z2359,Z2359⟩,Z3108⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4678,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u90 Z1436 90),Z5870,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2542 49),(R Z7343 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z614 u108 108),Z4890,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u100 Z1860 100),Z6564,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2732 113),(R (R Z7680 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3501⟩,⟨⟨(R u91 Z952 91),Z5256,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2131,(R Z6835 u94 94),Z2131,Z2131⟩,(R u49 Z2929 49),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3848,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z984,Z5298,Z984,Z984⟩,⟨Z2172,(R (R Z6906 u82 82) u94 94),Z2172,Z2172⟩,Z2994⟩,⟨⟨(R u1 Z201 1),Z4322,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1259 u26 26) u27 27),(R Z5792 u102 102),(R (R Z1259 u26 26) u27 27),(R (R Z1259 u26 26) u27 27)⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z7185 u82 82),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z447 65),Z4744,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R (R Z6084 u44 44) u108 108),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u49 Z2598 49),(R Z7510 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4936,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1930,(R (R Z6675 u44 44) u108 108),Z1930,Z1930⟩,⟨(R u86 Z2788 86),(R (R Z7759 u44 44) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1021 u88 88),Z5450,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2236 u108 108),(R Z6988 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3018⟩,⟨⟨(R u14 Z265 14),(R Z4478 u102 102),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z5813 u102 102),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u104 Z2495 104),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3208⟩,⟨⟨Z512,Z4782,Z512,Z512⟩,⟨(R Z1733 u36 36),(R Z6220 u82 82),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2670 u36 36),(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3380⟩,⟨⟨(R u79 Z750 79),(R Z5025 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2006 104),Z6738,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2846 127),(R (R Z7809 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4044,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),Z5490,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2343,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2343,Z2343⟩,Z3073⟩,⟨⟨(R u79 Z344 79),(R Z4612 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 Z1411 32),Z5840,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2529 113),(R Z7291 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z586 u16 16),(R Z4870 u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u100 Z1797 100),(R Z6396 u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2690 100),(R Z7633 u94 94),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3462⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5210,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2096,(R Z6794 u88 88),Z2096,Z2096⟩,(R Z2885 u40 40),Z3733⟩⟩,⟨⟨⟨Z175,Z4208,Z175,Z175⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5677 u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u14 Z2363 14),(R (R Z7147 u44 44) u108 108),(R u14 Z2363 14),(R u14 Z2363 14)⟩,(R Z3118 u108 108)⟩,⟨⟨Z390,Z4700,Z390,Z390⟩,⟨Z1464,(R Z5963 u82 82),Z1464,Z1464⟩,⟨(R u49 Z2546 49),Z7359,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u15 (R u14 Z621 14) 15),Z4897,(R u15 (R u14 Z621 14) 15),(R u15 (R u14 Z621 14) 15)⟩,⟨Z1873,Z6591,Z1873,Z1873⟩,⟨(R u113 Z2743 113),(R Z7693 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3517⟩,⟨⟨(R u91 Z963 91),(R Z5279 u102 102),(R u91 Z963 91),(R u91 Z963 91)⟩,⟨Z2136,(R (R Z6851 u44 44) u108 108),Z2136,Z2136⟩,(R u113 Z2946 113),Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,(R Z5284 u102 102),Z973,Z973⟩,⟨Z2145,(R (R Z6876 u44 44) u108 108),Z2145,Z2145⟩,(R u113 Z2956 113)⟩,⟨⟨Z181,Z4224,Z181,Z181⟩,⟨Z1188,Z5690,Z1188,Z1188⟩,⟨(R u14 Z2368 14),(R (R Z7164 u44 44) u108 108),(R u14 Z2368 14),(R u14 Z2368 14)⟩,(R Z3123 u108 108)⟩,⟨⟨Z406,Z4716,Z406,Z406⟩,⟨Z1490,Z5995,Z1490,Z1490⟩,⟨(R u49 Z2551 49),(R Z7412 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u79 Z658 79),Z4902,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1894,(R (R Z6612 u44 44) u108 108),Z1894,Z1894⟩,⟨Z2755,(R Z7708 u94 94),Z2755,Z2755⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,Z5304,Z989,Z989⟩,⟨(R Z2183 u108 108),(R (R Z6948 u88 88) u94 94),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3002⟩,⟨⟨(R u65 Z225 65),Z4342,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1267 90),(R Z5800 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7207 u82 82) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3175⟩,⟨⟨Z463,Z4749,Z463,Z463⟩,⟨(R u32 (R (R Z1630 u16 16) u31 31) 32),Z6155,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u32 (R (R Z1630 u16 16) u31 31) 32)⟩,⟨(R u113 Z2624 113),(R (R Z7518 u88 88) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3319⟩,⟨⟨(R u15 Z732 15),Z4962,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1941,(R (R Z6684 u44 44) u108 108),Z1941,Z1941⟩,⟨(R Z2800 u102 102),Z7766,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1048 u22 22),(R Z5474 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2295,(R (R Z7004 u44 44) u108 108),Z2295,Z2295⟩,(R u63 Z3035 63)⟩,⟨⟨(R u15 Z302 15),Z4504,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u91 Z1375 91),Z5818,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u49 Z2511 49),(R Z7255 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3217⟩,⟨⟨(R u79 Z545 79),Z4807,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u100 Z1752 100),Z6312,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u100 Z2679 100),(R Z7553 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3417⟩,⟨⟨(R u79 Z789 79),Z5032,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z6753 u82 82) u94 94),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2855,(R (R Z7835 u44 44) u108 108),Z2855,Z2855⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4085 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,Z5500,Z1129,Z1129⟩,⟨Z2350,(R (R (R Z7090 u44 44) u88 88) u108 108),Z2350,Z2350⟩,(R Z3094 u44 44)⟩,⟨⟨Z356,Z4636,Z356,Z356⟩,⟨(R u91 (R u90 Z1423 90) 91),Z5848,(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R u113 Z2534 113),(R Z7311 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨Z593,(R Z4875 u102 102),Z593,Z593⟩,⟨Z1808,(R (R (R Z6515 u44 44) u94 94) u108 108),Z1808,Z1808⟩,⟨Z2700,(R (R Z7647 u44 44) u108 108),Z2700,Z2700⟩,Z3489⟩,⟨⟨Z917,Z5219,Z917,Z917⟩,⟨Z2109,(R Z6803 u88 88),Z2109,Z2109⟩,(R u104 Z2897 104),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z977,Z5290,Z977,Z977⟩,⟨Z2155,(R Z6884 u82 82),Z2155,Z2155⟩,Z2968⟩,⟨⟨(R u100 Z185 100),Z4240,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1192,Z5703,Z1192,Z1192⟩,⟨Z2380,(R (R Z7174 u82 82) u88 88),Z2380,Z2380⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z424 1),Z4728,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z6012 u44 44) u108 108),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2572 113),(R Z7491 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u14 Z677 14),(R Z4928 u102 102),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1917,(R (R Z6655 u44 44) u108 108),Z1917,Z1917⟩,⟨(R Z2775 u22 22),(R (R (R Z7725 u44 44) u94 94) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z5308,Z1005,Z1005⟩,⟨(R Z2188 u108 108),(R Z6955 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u90 Z3006 90)⟩,⟨⟨(R u65 Z233 65),Z4360,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1318 90),(R Z5806 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7213 u82 82) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3195⟩,⟨⟨(R Z483 u26 26),(R Z4775 u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6184 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R Z7525 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3325⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),(R Z4993 u102 102),(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,⟨(R Z1946 u40 40),Z6700,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2814 63),(R (R Z7782 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3990,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1057 86),(R Z5478 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2319,(R (R Z7022 u44 44) u108 108),Z2319,Z2319⟩,(R u127 (R u91 Z3051 91) 127)⟩,⟨⟨(R u15 Z320 15),(R Z4594 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u91 Z1383 91),Z5822,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u49 Z2521 49),(R Z7269 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u79 Z556 79),Z4812,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1783,(R Z6356 u88 88),Z1783,Z1783⟩,⟨(R u100 Z2683 100),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5041,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6761 u82 82),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2866,(R (R Z7845 u44 44) u108 108),Z2866,Z2866⟩,Z3699⟩⟩,⟨⟨⟨Z152,Z4098,Z152,Z152⟩,⟨(R Z1150 u31 31),Z5506,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2356,(R (R (R Z7123 u44 44) u94 94) u108 108),Z2356,Z2356⟩,Z3099⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4656,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u91 Z1430 91),Z5863,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u113 Z2538 113),(R Z7321 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3251 127)⟩,⟨⟨Z605,Z4885,Z605,Z605⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z6551 u44 44) u108 108),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2719 49),(R (R Z7673 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3496⟩,⟨⟨Z949,Z5251,Z949,Z949⟩,⟨Z2121,Z6826,Z2121,Z2121⟩,Z2912,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z981,Z5295,Z981,Z981⟩,⟨Z2169,Z6899,Z2169,Z2169⟩,(R Z2990 u26 26)⟩,⟨⟨Z194,Z4248,Z194,Z194⟩,⟨(R u32 Z1202 32),(R Z5789 u102 102),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2397 u78 78),(R Z7180 u82 82),(R Z2397 u78 78),(R Z2397 u78 78)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z440 65),Z4739,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z6036 u82 82),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2594,(R (R (R Z7507 u44 44) u88 88) u108 108),Z2594,Z2594⟩,(R u127 Z3292 127)⟩,⟨⟨(R u14 Z690 14),Z4933,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨(R Z1922 u102 102),Z6663,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2779 u22 22),(R (R Z7736 u44 44) u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5312,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2214 u44 44),(R (R Z6977 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u90 Z3010 90)⟩,⟨⟨Z247,Z4364,Z247,Z247⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5810 u102 102),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R (R Z2478 u16 16) u40 40),(R (R (R Z7233 u44 44) u82 82) u108 108),(R (R Z2478 u16 16) u40 40),(R (R Z2478 u16 16) u40 40)⟩,Z3200⟩,⟨⟨(R u90 Z501 90),Z4779,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6212 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,(R Z7529 u88 88),Z2652,Z2652⟩,Z3352⟩,⟨⟨(R u79 Z746 79),(R Z5022 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2001 u40 40),Z6721,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2837 127),(R (R Z7790 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4036,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1075,Z5484,Z1075,Z1075⟩,⟨Z2329,(R (R Z7030 u44 44) u108 108),Z2329,Z2329⟩,(R u127 (R u91 Z3062 91) 127)⟩,⟨⟨(R u79 Z340 79),(R Z4606 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5832,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u113 Z2526 113),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3233 63)⟩,⟨⟨Z568,Z4847,Z568,Z568⟩,⟨(R Z1788 u36 36),(R (R (R Z6383 u44 44) u88 88) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2687 100),Z7591,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5054,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,(R (R Z6774 u44 44) u108 108),Z2083,Z2083⟩,(R Z2882 u40 40),Z3716⟩⟩,⟨⟨⟨Z172,Z4194,Z172,Z172⟩,⟨Z1168,(R Z5673 u102 102),Z1168,Z1168⟩,⟨Z2360,Z7133,Z2360,Z2360⟩,Z3110⟩,⟨⟨Z380,Z4684,Z380,Z380⟩,⟨Z1440,Z5871,Z1440,Z1440⟩,⟨(R u49 Z2543 49),(R (R (R Z7348 u44 44) u94 94) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z615 u108 108),Z4891,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6568,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2733 113),(R (R Z7681 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3505⟩,⟨⟨Z953,Z5257,Z953,Z953⟩,⟨Z2133,(R Z6836 u94 94),Z2133,Z2133⟩,(R u49 Z2932 49),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z985,Z5299,Z985,Z985⟩,⟨Z2179,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2179,Z2179⟩,(R u90 Z2995 90)⟩,⟨⟨(R u1 Z207 1),(R Z4333 u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1260 u26 26),(R Z5796 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2401,(R (R (R Z7197 u44 44) u82 82) u108 108),Z2401,Z2401⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z449 65),Z4745,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1617 32),(R Z6115 u88 88),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2610 49),(R (R Z7512 u88 88) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z4954,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨Z1931,(R (R Z6676 u44 44) u108 108),Z1931,Z1931⟩,⟨Z2790,(R (R Z7760 u44 44) u108 108),Z2790,Z2790⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5451,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2237 u108 108),Z6993,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3019 63)⟩,⟨⟨(R Z270 u22 22),(R Z4479 u102 102),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5814 u102 102),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u104 Z2500 104),(R (R Z7244 u82 82) u94 94),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3209⟩,⟨⟨(R u15 Z519 15),Z4783,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1734 u36 36),(R Z6232 u82 82),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2671 u36 36),(R Z7542 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3392⟩,⟨⟨(R u79 Z751 79),(R Z5026 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2007 104),(R (R Z6743 u44 44) u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2847 127),(R (R Z7810 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5491,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2344,(R (R Z7077 u44 44) u108 108),Z2344,Z2344⟩,Z3082⟩,⟨⟨(R u79 Z346 79),(R Z4616 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1412 32),Z5843,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2530 113),(R Z7292 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4871 u102 102),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u100 Z1798 100),(R (R Z6431 u44 44) u108 108),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2691,(R (R (R Z7638 u44 44) u94 94) u108 108),Z2691,Z2691⟩,Z3463⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5213 u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2104,(R (R Z6795 u88 88) u94 94),Z2104,Z2104⟩,Z2886,Z3735⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4217 u102 102),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5678 u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u14 Z2364 14),Z7148,(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3119⟩,⟨⟨(R u104 Z392 104),Z4704,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1465,(R Z5964 u82 82),Z1465,Z1465⟩,⟨(R u49 Z2547 49),Z7374,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3264⟩,⟨⟨(R u15 (R u14 Z622 14) 15),Z4898,(R u15 (R u14 Z622 14) 15),(R u15 (R u14 Z622 14) 15)⟩,⟨Z1875,Z6595,Z1875,Z1875⟩,⟨(R u113 Z2744 113),(R Z7694 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3521⟩,⟨⟨Z966,(R Z5280 u102 102),Z966,Z966⟩,⟨Z2141,(R (R Z6858 u44 44) u108 108),Z2141,Z2141⟩,(R u113 Z2947 113),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3817,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z974,Z5287,Z974,Z974⟩,⟨Z2146,(R (R Z6877 u44 44) u108 108),Z2146,Z2146⟩,(R u113 Z2958 113)⟩,⟨⟨(R u100 Z182 100),Z4226,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1189,Z5691,Z1189,Z1189⟩,⟨Z2369,(R (R Z7165 u44 44) u108 108),Z2369,Z2369⟩,Z3124⟩,⟨⟨(R u1 Z408 1),Z4718,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1491,Z6007,Z1491,Z1491⟩,⟨(R u113 Z2568 113),(R (R Z7429 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z659 79),Z4903,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1896,Z6616,Z1896,Z1896⟩,⟨Z2764,(R Z7710 u94 94),Z2764,Z2764⟩,Z3560⟩⟩,⟨⟨⟨Z35,Z3863,Z35,Z35⟩,⟨Z990,Z5305,Z990,Z990⟩,⟨(R Z2184 u108 108),(R Z6949 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3003⟩,⟨⟨(R u65 Z226 65),Z4350,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1268 90),(R Z5801 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3177⟩,⟨⟨(R u14 Z466 14),Z4750,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u32 (R (R Z1631 u16 16) u31 31) 32),Z6163,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R u32 (R (R Z1631 u16 16) u31 31) 32)⟩,⟨(R u113 Z2632 113),(R (R Z7519 u88 88) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3320⟩,⟨⟨(R u15 Z734 15),Z4963,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1942,(R (R Z6687 u44 44) u108 108),Z1942,Z1942⟩,⟨Z2806,Z7767,Z2806,Z2806⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3938 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1051 86),(R Z5475 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2300,(R (R Z7011 u44 44) u108 108),Z2300,Z2300⟩,(R u127 Z3045 127)⟩,⟨⟨(R u15 Z305 15),Z4508,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u91 Z1376 91),Z5819,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u49 Z2514 49),(R Z7256 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3220⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z4809,(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,⟨(R u100 Z1753 100),Z6327,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2680,(R (R (R Z7557 u44 44) u88 88) u108 108),Z2680,Z2680⟩,Z3418⟩,⟨⟨(R u79 Z791 79),Z5035,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6754 u82 82),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2859,(R (R Z7836 u44 44) u108 108),Z2859,Z2859⟩,Z3684⟩⟩,⟨⟨⟨Z139,(R Z4086 u102 102),Z139,Z139⟩,⟨Z1130,Z5503,Z1130,Z1130⟩,⟨Z2351,(R Z7091 u88 88),Z2351,Z2351⟩,(R Z3095 u44 44)⟩,⟨⟨Z359,Z4640,Z359,Z359⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5849,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R u113 Z2535 113),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3248 127)⟩,⟨⟨Z594,Z4877,Z594,Z594⟩,⟨Z1817,Z6536,Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z7649,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3491⟩,⟨⟨Z940,Z5220,Z940,Z940⟩,⟨Z2110,(R Z6804 u88 88),Z2110,Z2110⟩,(R u104 Z2899 104),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,Z5291,Z978,Z978⟩,⟨Z2156,Z6891,Z2156,Z2156⟩,Z2977⟩,⟨⟨(R u100 Z186 100),Z4244,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u32 Z1199 32),Z5704,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2386,(R Z7176 u82 82),Z2386,Z2386⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z426 1),Z4732,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1496 u94 94) u95 95),Z6015,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2573 113),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u14 Z681 14),Z4929,(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R Z1918 u102 102),(R (R Z6656 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2776 u22 22),(R (R (R Z7726 u44 44) u94 94) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1006,Z5309,Z1006,Z1006⟩,⟨Z2189,(R Z6956 u88 88),Z2189,Z2189⟩,(R u90 Z3007 90)⟩,⟨⟨(R u65 Z237 65),Z4361,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1324 90),(R Z5807 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2454,(R (R Z7214 u82 82) u88 88),Z2454,Z2454⟩,Z3197⟩,⟨⟨(R u90 Z488 90),Z4776,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6196 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3326⟩,⟨⟨(R u79 Z742 79),Z4999,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1950 u40 40),Z6703,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2815 63),(R (R Z7787 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3992,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1058 86),(R Z5479 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2326,(R (R Z7027 u44 44) u108 108),Z2326,Z2326⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z328 79),(R Z4596 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5824,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u49 Z2522 49),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R Z4840 u102 102),(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,⟨Z1785,(R Z6364 u88 88),Z1785,Z1785⟩,⟨Z2684,(R Z7561 u88 88),Z2684,Z2684⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5051,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6762 u82 82),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2872,(R (R Z7846 u44 44) u108 108),Z2872,Z2872⟩,Z3703⟩⟩,⟨⟨⟨Z158,Z4100,Z158,Z158⟩,⟨(R Z1153 u31 31),Z5507,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u14 Z2357 14),(R Z7124 u94 94),(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3101⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4658,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u90 Z1434 90),Z5865,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2540 113),(R (R Z7338 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3253 127)⟩,⟨⟨Z612,Z4886,Z612,Z612⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z6552 u44 44) u108 108),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2727 113),(R (R Z7678 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3498⟩,⟨⟨Z950,Z5254,Z950,Z950⟩,⟨Z2125,(R Z6829 u94 94),Z2125,Z2125⟩,(R u49 Z2920 49),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,Z5296,Z982,Z982⟩,⟨Z2170,(R Z6901 u82 82),Z2170,Z2170⟩,(R Z2991 u26 26)⟩,⟨⟨(R u1 Z199 1),Z4250,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1235,(R Z5790 u102 102),Z1235,Z1235⟩,⟨(R (R Z2398 u78 78) u102 102),(R (R (R Z7183 u44 44) u82 82) u108 108),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z441 65),(R Z4742 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1504 32),Z6064,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2596 49),(R Z7508 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u14 Z691 14),Z4934,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨Z1923,Z6667,Z1923,Z1923⟩,⟨Z2781,(R (R Z7743 u44 44) u108 108),Z2781,Z2781⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5445 u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2229,(R Z6982 u94 94),Z2229,Z2229⟩,(R u90 Z3011 90)⟩,⟨⟨(R u14 Z258 14),Z4366,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z5811 u102 102),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R (R (R Z2479 u16 16) u40 40) u44 44),(R Z7235 u82 82),(R (R (R Z2479 u16 16) u40 40) u44 44),(R (R (R Z2479 u16 16) u40 40) u44 44)⟩,Z3201⟩,⟨⟨(R u90 Z505 90),Z4780,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2658,(R Z7530 u88 88),Z2658,Z2658⟩,Z3357⟩,⟨⟨(R u79 Z747 79),(R Z5023 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2002 u40 40),(R (R Z6726 u44 44) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2840 127),(R (R Z7803 u44 44) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1112 86),Z5486,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2330,Z7032,Z2330,Z2330⟩,(R u127 (R u91 Z3063 91) 127)⟩,⟨⟨(R u79 Z341 79),(R Z4608 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5833,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u113 Z2527 113),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3234 63)⟩,⟨⟨Z573,Z4848,Z573,Z573⟩,⟨(R Z1789 u36 36),(R (R (R Z6384 u44 44) u88 88) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2688,(R (R Z7592 u44 44) u108 108),Z2688,Z2688⟩,Z3458⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5055,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2084,Z6775,Z2084,Z2084⟩,(R Z2883 u40 40),Z3719⟩⟩,⟨⟨⟨Z173,Z4196,Z173,Z173⟩,⟨Z1174,(R Z5674 u102 102),Z1174,Z1174⟩,⟨(R u14 Z2361 14),Z7135,(R u14 Z2361 14),(R u14 Z2361 14)⟩,Z3112⟩,⟨⟨(R u104 Z383 104),Z4692,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1447,Z5872,Z1447,Z1447⟩,⟨(R u49 Z2544 49),(R Z7349 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z616 u108 108),Z4894,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z6583 u44 44) u108 108),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2738 113),(R Z7689 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3506⟩,⟨⟨(R u91 Z960 91),(R Z5277 u102 102),(R u91 Z960 91),(R u91 Z960 91)⟩,⟨Z2134,(R (R Z6843 u44 44) u108 108),Z2134,Z2134⟩,(R u113 Z2940 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,Z5300,Z986,Z986⟩,⟨Z2180,(R Z6914 u82 82),Z2180,Z2180⟩,Z2997⟩,⟨⟨(R u1 Z212 1),(R Z4334 u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u91 (R u90 Z1262 90) 91),(R Z5797 u102 102),(R u91 (R u90 Z1262 90) 91),(R u91 (R u90 Z1262 90) 91)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7203 u82 82) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z450 65),Z4746,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),Z6139,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩,⟨(R u113 Z2621 113),(R (R Z7513 u88 88) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R Z3316 u96 96)⟩,⟨⟨(R (R u14 Z695 14) u16 16),(R Z4957 u102 102),(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨Z1932,(R (R Z6679 u44 44) u108 108),Z1932,Z1932⟩,⟨(R u86 Z2792 86),(R (R Z7761 u44 44) u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5452,Z1023,Z1023⟩,⟨(R Z2238 u108 108),(R (R Z6996 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3023 63)⟩,⟨⟨(R u86 Z276 86),Z4498,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u91 Z1369 91),(R Z5815 u102 102),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2503 u108 108),(R (R Z7245 u82 82) u94 94),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3211⟩,⟨⟨(R u79 Z539 79),Z4801,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1735 u36 36),Z6256,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2672 u36 36),(R Z7543 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3395⟩,⟨⟨(R u79 Z753 79),(R Z5027 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2009 104),(R Z6748 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2849 127),(R (R Z7811 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4054,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z5492,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2345,(R Z7085 u88 88),Z2345,Z2345⟩,Z3086⟩,⟨⟨Z349,(R Z4620 u102 102),Z349,Z349⟩,⟨(R u32 Z1413 32),Z5844,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2531 113),(R Z7308 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3239 63)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4872 u102 102),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u100 Z1799 100),(R (R Z6432 u44 44) u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2692 100),(R Z7639 u94 94),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3464⟩,⟨⟨(R Z887 u22 22),Z5214,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2105,(R Z6796 u88 88),Z2105,Z2105⟩,(R u104 Z2888 104),Z3739⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4218 u102 102),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5679 u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2365,Z7150,Z2365,Z2365⟩,(R Z3120 u108 108)⟩,⟨⟨(R u104 Z394 104),Z4710,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1468 u31 31),(R Z5975 u88 88),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2548 49),(R (R Z7389 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z634 15),Z4899,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1880,Z6607,Z1880,Z1880⟩,⟨(R u113 Z2745 113),(R Z7695 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3524⟩,⟨⟨Z970,(R Z5281 u102 102),Z970,Z970⟩,⟨Z2142,(R (R Z6869 u44 44) u108 108),Z2142,Z2142⟩,(R u113 Z2952 113),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z975,Z5288,Z975,Z975⟩,⟨Z2153,Z6878,Z2153,Z2153⟩,Z2961⟩,⟨⟨(R u100 Z183 100),Z4232,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u32 Z1190 32),Z5692,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2375,(R (R Z7166 u44 44) u108 108),Z2375,Z2375⟩,(R u63 Z3125 63)⟩,⟨⟨(R u1 Z414 1),Z4720,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1493,Z6008,Z1493,Z1493⟩,⟨(R u113 Z2569 113),(R (R Z7448 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z660 79),Z4922,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1897,Z6623,Z1897,Z1897⟩,⟨Z2765,(R (R (R Z7723 u44 44) u94 94) u108 108),Z2765,Z2765⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,Z5306,Z992,Z992⟩,⟨(R Z2185 u108 108),(R Z6951 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u90 Z3004 90)⟩,⟨⟨(R u65 Z227 65),Z4354,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1271 90),(R Z5803 u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7211 u82 82) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3182⟩,⟨⟨(R u14 Z470 14),Z4769,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6179 u82 82) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z7520 u88 88) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3322⟩,⟨⟨(R u15 Z735 15),Z4964,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1943,(R (R Z6688 u44 44) u108 108),Z1943,Z1943⟩,⟨(R u63 Z2808 63),Z7768,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3639⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3976,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u86 Z1052 86),(R Z5476 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2312,Z7012,Z2312,Z2312⟩,(R u127 Z3049 127)⟩,⟨⟨(R u15 Z308 15),Z4510,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u91 Z1381 91),Z5820,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u49 Z2515 49),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3224⟩,⟨⟨(R u79 Z551 79),Z4810,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1763 u102 102),(R (R Z6331 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u100 Z2681 100),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3420⟩,⟨⟨(R u79 Z793 79),Z5039,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2860,(R (R Z7843 u44 44) u108 108),Z2860,Z2860⟩,Z3686⟩⟩,⟨⟨⟨Z141,(R Z4087 u102 102),Z141,Z141⟩,⟨Z1132,Z5504,Z1132,Z1132⟩,⟨(R u14 Z2352 14),(R (R Z7102 u44 44) u108 108),(R u14 Z2352 14),(R u14 Z2352 14)⟩,(R Z3096 u44 44)⟩,⟨⟨Z365,Z4644,Z365,Z365⟩,⟨(R u91 Z1428 91),Z5850,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u113 Z2536 113),(R Z7316 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3249 127)⟩,⟨⟨Z602,Z4879,Z602,Z602⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6540,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2707 49),(R (R Z7655 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3493⟩,⟨⟨(R Z941 u27 27),Z5221,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2112,(R Z6818 u94 94),Z2112,Z2112⟩,(R u104 Z2902 104),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,Z5293,Z979,Z979⟩,⟨Z2167,Z6893,Z2167,Z2167⟩,Z2979⟩,⟨⟨(R u100 Z187 100),Z4245,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u32 Z1200 32),Z5706,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2395 u102 102),(R (R Z7177 u82 82) u94 94),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z434 65),Z4734,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1497 u94 94) u95 95),Z6019,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2575 113),(R (R Z7501 u88 88) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u14 Z688 14),Z4930,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R Z1919 u102 102),Z6659,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2777 u22 22),(R Z7727 u94 94),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1016,Z5310,Z1016,Z1016⟩,⟨Z2204,(R Z6957 u88 88),Z2204,Z2204⟩,Z3008⟩,⟨⟨(R u65 Z238 65),Z4362,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1330 90),(R Z5808 u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R (R Z7222 u44 44) u82 82) u108 108),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3198⟩,⟨⟨(R u90 Z495 90),Z4777,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6203 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,(R Z7527 u88 88),Z2645,Z2645⟩,Z3328⟩,⟨⟨(R u79 Z743 79),Z5001,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,Z6713,Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R (R Z7788 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4016 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1059 86),(R Z5480 u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2327,(R (R Z7028 u44 44) u108 108),Z2327,Z2327⟩,(R u127 (R u91 Z3057 91) 127)⟩,⟨⟨(R u79 Z331 79),(R Z4600 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5827,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u49 Z2524 49),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3228 u94 94)⟩,⟨⟨Z565,Z4845,Z565,Z565⟩,⟨(R Z1786 u36 36),(R Z6371 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2685 100),(R Z7562 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5052,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6767,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z2880 u40 40),(R (R Z7847 u44 44) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3704⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4112,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1154 u31 31),Z5508,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u14 Z2358 14),Z7129,(R u14 Z2358 14),(R u14 Z2358 14)⟩,Z3106⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4676,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u90 Z1435 90),Z5869,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2541,Z7340,Z2541,Z2541⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z613 u108 108),Z4888,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6563,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2731 113),(R (R Z7679 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3500⟩,⟨⟨(R u91 Z951 91),Z5255,(R u91 Z951 91),(R u91 Z951 91)⟩,⟨Z2130,(R (R (R Z6834 u44 44) u94 94) u108 108),Z2130,Z2130⟩,(R u49 Z2921 49),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z983,Z5297,Z983,Z983⟩,⟨Z2171,(R (R Z6903 u82 82) u88 88),Z2171,Z2171⟩,Z2992⟩,⟨⟨(R u1 Z200 1),Z4252,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1257 u26 26) u27 27),(R Z5791 u102 102),(R (R Z1257 u26 26) u27 27),(R (R Z1257 u26 26) u27 27)⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z7184 u82 82),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z446 65),Z4743,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u14 Z1510 14),(R (R Z6083 u44 44) u108 108),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u49 Z2597 49),(R Z7509 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R u14 Z692 14) u16 16),Z4935,(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,⟨Z1929,Z6672,Z1929,Z1929⟩,⟨(R u86 Z2783 86),(R (R Z7754 u44 44) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1020 u82 82),Z5447,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2230,(R (R (R Z6987 u44 44) u94 94) u108 108),Z2230,Z2230⟩,Z3012⟩,⟨⟨(R u14 Z262 14),(R Z4477 u102 102),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5812 u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u104 Z2494 104),(R (R Z7238 u82 82) u94 94),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3203⟩,⟨⟨(R Z507 u78 78),Z4781,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1712,(R (R (R Z6216 u44 44) u82 82) u108 108),Z1712,Z1712⟩,⟨Z2665,(R (R (R Z7534 u44 44) u88 88) u108 108),Z2665,Z2665⟩,Z3359⟩,⟨⟨(R u79 Z748 79),(R Z5024 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2004 104),(R Z6731 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2841 127),(R (R Z7808 u44 44) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),Z5487,(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2342,(R (R Z7039 u82 82) u88 88),Z2342,Z2342⟩,Z3071⟩,⟨⟨(R u79 Z343 79),(R Z4610 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,Z5834,Z1394,Z1394⟩,⟨(R u113 Z2528 113),(R Z7290 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3235 63)⟩,⟨⟨Z579,(R Z4869 u102 102),Z579,Z579⟩,⟨(R u100 Z1796 100),(R Z6387 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2689 100),(R (R Z7624 u44 44) u108 108),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5056,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2086,Z6776,Z2086,Z2086⟩,(R Z2884 u40 40),Z3724⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4206,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5676 u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2362,(R (R Z7140 u44 44) u108 108),Z2362,Z2362⟩,Z3115⟩,⟨⟨(R u104 Z386 104),Z4694,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1452,Z5959,Z1452,Z1452⟩,⟨(R u49 Z2545 49),(R (R Z7357 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3260 127)⟩,⟨⟨Z618,Z4895,Z618,Z618⟩,⟨Z1871,(R (R Z6584 u44 44) u108 108),Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R (R (R Z7692 u44 44) u94 94) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3510⟩,⟨⟨(R u91 Z961 91),(R Z5278 u102 102),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2135,Z6844,Z2135,Z2135⟩,(R u113 Z2943 113),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z987,Z5302,Z987,Z987⟩,⟨Z2181,Z6929,Z2181,Z2181⟩,(R u90 Z2998 90)⟩,⟨⟨(R u1 Z213 1),(R Z4336 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u91 (R u90 Z1264 90) 91),(R Z5798 u102 102),(R u91 (R u90 Z1264 90) 91),(R u91 (R u90 Z1264 90) 91)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z452 65),Z4747,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R (R Z6151 u44 44) u108 108),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2622 113),(R (R Z7514 u88 88) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3317⟩,⟨⟨(R (R u14 Z697 14) u16 16),Z4958,(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,⟨Z1933,(R (R Z6680 u44 44) u108 108),Z1933,Z1933⟩,⟨(R u86 Z2794 86),(R (R Z7762 u44 44) u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1045 u22 22),Z5453,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2240 u108 108),Z6997,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u86 Z285 86),Z4500,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u91 Z1370 91),(R Z5816 u102 102),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u49 Z2509 49),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3214⟩,⟨⟨(R u79 Z543 79),(R Z4804 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1736 u36 36),(R (R Z6276 u44 44) u108 108),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2673 u36 36),(R Z7544 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3397⟩,⟨⟨(R u79 Z755 79),(R Z5028 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2010 104),(R (R Z6750 u82 82) u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2850 127),(R (R Z7833 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4056,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5493,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2347,(R Z7087 u88 88),Z2347,Z2347⟩,(R Z3092 u44 44)⟩,⟨⟨Z353,Z4624,Z353,Z353⟩,⟨Z1414,Z5845,Z1414,Z1414⟩,⟨(R u113 Z2532 113),(R (R Z7309 u88 88) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4873 u102 102),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u100 Z1800 100),(R (R Z6475 u44 44) u108 108),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2693 100),(R Z7640 u94 94),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3465⟩,⟨⟨(R Z888 u26 26),Z5215,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2107,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2107,Z2107⟩,(R u104 Z2891 104),Z3746⟩⟩,⟨⟨⟨Z179,(R Z4219 u102 102),Z179,Z179⟩,⟨(R Z1181 u95 95),Z5681,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u14 Z2366 14),(R (R Z7158 u44 44) u108 108),(R u14 Z2366 14),(R u14 Z2366 14)⟩,(R Z3121 u108 108)⟩,⟨⟨(R u104 Z397 104),Z4712,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1470 u31 31),(R Z5976 u88 88),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2549 49),(R (R Z7400 u88 88) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z656 79),Z4900,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1892,Z6608,Z1892,Z1892⟩,⟨Z2750,(R Z7701 u94 94),Z2750,Z2750⟩,Z3536⟩,⟨⟨Z971,(R Z5282 u102 102),Z971,Z971⟩,⟨Z2143,(R (R Z6874 u44 44) u108 108),Z2143,Z2143⟩,(R u113 Z2953 113),Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30448 ok30448)

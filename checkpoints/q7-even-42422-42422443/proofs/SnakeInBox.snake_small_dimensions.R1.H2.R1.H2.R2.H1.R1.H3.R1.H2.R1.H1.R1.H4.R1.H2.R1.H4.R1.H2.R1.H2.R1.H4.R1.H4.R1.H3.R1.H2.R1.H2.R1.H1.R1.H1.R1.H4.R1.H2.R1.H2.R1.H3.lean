import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s18891 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896071233846752313360) (lf 57349) (lf 57349)) (node (lf 11342766217) (lf 9298239996915272777818) (lf 11342766217) (lf 11342766217)) (node (lf 53332287332377) (lf 8117450179329202356244) (lf 53332287332377) (lf 53332287332377)) (lf 114852675792886373586534460)) (node (node (lf 2885902347) (lf 1116998268757737496) (lf 2885902347) (lf 2885902347)) (node (lf 3691405351) (lf 1004410478975811604) (lf 3691405351) (lf 3691405351)) (node (lf 876645) (lf 9002983994349209714758) (lf 876645) (lf 876645)) (lf 3424537)) (node (node (lf 1946361877) (lf 113260972589096) (lf 1946361877) (lf 1946361877)) (node (lf 614467) (lf 936853738470637628) (lf 614467) (lf 614467)) (lf 8255283307) (lf 3195235)) (node (node (lf 86441664369572614215221262) (lf 131954281152576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15101206735) (lf 1099000919121363032) (lf 15101206735) (lf 15101206735)) (lf 112434676557187077582389332) (lf 927848738104918074))) (node (node (node (lf 1204363) (lf 9150548910053085855760) (lf 1204363) (lf 1204363)) (node (lf 12684976269) (lf 882810539452432392) (lf 12684976269) (lf 12684976269)) (node (lf 138003407790235) (lf 7969876236634862157862) (lf 138003407790235) (lf 138003407790235)) (lf 2105583)) (node (node (lf 10537279629) (lf 1135026961187029016) (lf 10537279629) (lf 10537279629)) (node (lf 532521) (lf 1004406082137194534) (lf 532521) (lf 532521)) (lf 7315726437) (lf 3359023)) (node (node (lf 14429642899) (lf 8264961095818015064110) (lf 14429642899) (lf 14429642899)) (node (lf 12027736550504384708614) (lf 1044942878508122180) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1639378441600868452) (lf 3482023)) (node (node (lf 2214830105) (lf 9150666030031676768320) (lf 2214830105) (lf 2214830105)) (node (lf 102158438002440724053245970) (lf 7969795155348894924808) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577880247) (lf 16913031292))) (node (node (node (lf 1613957) (lf 1134992876326060056) (lf 1613957) (lf 1613957)) (node (lf 4362461201) (lf 860278797688422412) (lf 4362461201) (lf 4362461201)) (node (lf 68725718556701) (lf 9003001997752602951730) (lf 68725718556701) (lf 68725718556701)) (lf 8658067553)) (node (node (lf 11745222791) (lf 9297996768450533867548) (lf 11745222791) (lf 11745222791)) (node (lf 4362575931) (lf 1099000915765919782) (lf 4362575931) (lf 4362575931)) (lf 7986798631) (lf 3260741)) (node (node (lf 6107389979) (lf 9150512897748741242926) (lf 6107389979) (lf 6107389979)) (node (lf 14832771275) (lf 1099000917913403462) (lf 14832771275) (lf 14832771275)) (lf 7584211053) (lf 13087408144)) (node (node (lf 417827) (lf 123159664394326) (lf 417827) (lf 417827)) (node (lf 51132995624981) (lf 9003001974662858768392) (lf 51132995624981) (lf 51132995624981)) (lf 141303956283609) (lf 819734300642705424))) (node (node (node (lf 79790579942186610048679940) (lf 864791188308672536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 133053390700723) (lf 1004423672578670604) (lf 133053390700723) (lf 133053390700723)) (node (lf 1843423) (lf 8560226106682844512324) (lf 1843423) (lf 1843423)) (lf 3219847)) (node (node (lf 936836693155233928) (lf 1116978477548601372) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 516155) (lf 105014769844266) (lf 516155) (lf 516155)) (lf 13282196222757368004648) (lf 3227987)) (node (node (lf 85837127537679366701088780) (lf 9150666024534118629430) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 61028331806791) (lf 1044949475577888848) (lf 61028331806791) (lf 61028331806791)) (lf 7852679219) (lf 1008913529384468508)) (node (node (lf 127005875364007) (lf 1080981565829988436) (lf 127005875364007) (lf 127005875364007)) (node (lf 103367511432038939215151126) (lf 6936741465019331723284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16980598971) (lf 92368640737296)))) (node (node (node (node (lf 548869) (lf 9150449830861283524624) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 122605479125012) (lf 1400875) (lf 1400875)) (node (lf 136354476007638) (lf 9002947938064399990804) (lf 136354476007638) (lf 136354476007638)) (lf 141304224719037)) (node (node (lf 13624500363) (lf 15033171992) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974220161190) (lf 1004418175557320724) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1892581) (lf 972891875969794128) (lf 1892581) (lf 1892581)) (lf 3522845)) (node (node (lf 83418980732527781374738436) (lf 136350717116456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1663171) (lf 122608163848252) (lf 1663171) (lf 1663171)) (lf 7181262891) (lf 3178857)) (node (node (lf 1564833) (lf 981890277923520576) (lf 1564833) (lf 1564833)) (node (lf 15101206673) (lf 127556167499880) (lf 15101206673) (lf 15101206673)) (lf 1135043461982863588) (lf 1116999922454822970))) (node (node (node (lf 872488965) (lf 9150666003643397701648) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 909832137216704520) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956933029609626) (lf 9002812842170206535722) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056431)) (node (node (lf 1155205) (lf 1117024657037197336) (lf 1155205) (lf 1155205)) (node (lf 991273) (lf 909832139229970470) (lf 991273) (lf 991273)) (lf 7315693637) (lf 3309873)) (node (node (lf 1677910025) (lf 102266258800686) (lf 1677910025) (lf 1677910025)) (node (lf 963883583311200390) (lf 1098986074036666436) (lf 963883583311200390) (lf 963883583311200390)) (lf 16175194347) (lf 3187075)) (node (node (lf 4362346521) (lf 119860592590926) (lf 4362346521) (lf 4362346521)) (node (lf 133605361344659) (lf 7674728314962298044424) (lf 133605361344659) (lf 133605361344659)) (lf 2039929) (lf 136352529055828))) (node (node (node (lf 4764917767) (lf 963862685005709336) (lf 4764917767) (lf 4764917767)) (node (lf 7583834153) (lf 1004400582834143244) (lf 7583834153) (lf 7583834153)) (node (lf 16980353243) (lf 7969876248729490063420) (lf 16980353243) (lf 16980353243)) (lf 17249050873)) (node (node (lf 1140957193) (lf 9150449837458353291292) (lf 1140957193) (lf 1140957193)) (node (lf 4362575901) (lf 1004410480452206634) (lf 4362575901) (lf 4362575901)) (lf 15638257831) (lf 3211591)) (node (node (lf 14698127515) (lf 9298239972726016966702) (lf 14698127515) (lf 14698127515)) (node (lf 14832722061) (lf 972888583004946506) (lf 14832722061) (lf 14832722061)) (lf 7584194641) (lf 107214866432024)) (node (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (node (lf 51133264076821) (lf 7969741114352389636108) (lf 51133264076821) (lf 51133264076821)) (lf 1153058410315284696) (lf 963849490866044944))) (node (node (node (lf 9740061028098951421956) (lf 1116992771199516696) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 499763) (lf 122604942622732) (lf 499763) (lf 499763)) (node (lf 1843297) (lf 8117513256112264724548) (lf 1843297) (lf 1843297)) (lf 3326211)) (node (node (lf 5570453523) (lf 9298167905236374257692) (lf 5570453523) (lf 5570453523)) (node (lf 1564859) (lf 882810542271004722) (lf 1564859) (lf 1564859)) (lf 132506789404841) (lf 3490135)) (node (node (lf 85837127663781805736230924) (lf 12482936890) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 131405666967755) (lf 972892981051457618) (lf 131405666967755) (lf 131405666967755)) (lf 16846332147) (lf 1135014319756378152)) (node (node (lf 1035927981128999046) (lf 1117012562409111636) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8191327264458147414166) (lf 7305757411287486660628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846250171) (lf 95667175669776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131951059927056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 1004384089891045384) (lf 12550791339) (lf 12550791339)) (node (lf 136354476007638) (lf 8560262109091584475156) (lf 136354476007638) (lf 136354476007638)) (lf 1153060609606975676)) (node (node (lf 1206980094371930122) (lf 1008919572671741976) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 450601) (lf 1044957719029415956) (lf 450601) (lf 450601)) (node (lf 1925351) (lf 1098997064119713880) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 10000416900) (lf 1116985074618368040) (lf 10000416900) (lf 10000416900)) (node (lf 1459212463387459588) (lf 1004411581708681284) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16846250155) (lf 3342697)) (node (node (lf 1564827) (lf 1135012667535818816) (lf 1564827) (lf 1564827)) (node (lf 63227757764691) (lf 5460866824533992112136) (lf 63227757764691) (lf 63227757764691)) (lf 138555110105316) (lf 13826023502))) (node (node (node (lf 4630683653) (lf 783712100156669976) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971431) (lf 1004423672310235144) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057755) (lf 7969930282029413957674) (lf 68725987057755) (lf 68725987057755)) (lf 2023647)) (node (node (lf 5301723147) (lf 7084333436405832597532) (lf 5301723147) (lf 5301723147)) (node (lf 1531963) (lf 1004421475300212774) (lf 1531963) (lf 1531963)) (lf 1908965) (lf 3391803)) (node (node (lf 2214797321) (lf 9150449847353957941294) (lf 2214797321) (lf 2214797321)) (node (lf 1663051) (lf 1004417079401119814) (lf 1663051) (lf 1663051)) (lf 16040943823) (lf 3416479)) (node (node (lf 10805813393) (lf 138552290541646) (lf 10805813393) (lf 10805813393)) (node (lf 1089990970752647314) (lf 7969903241739952013320) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8121131113) (lf 1117012567442522202))) (node (node (node (lf 13355786375) (lf 837765192095219736) (lf 13355786375) (lf 13355786375)) (node (lf 1369155863667130408) (lf 891817738975625228) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 139103322218653) (lf 8560226102284798001212) (lf 139103322218653) (lf 139103322218653)) (lf 17249018097)) (node (node (lf 5435957257) (lf 119857237147676) (lf 5435957257) (lf 5435957257)) (node (lf 12685107357) (lf 936853737262678058) (lf 12685107357) (lf 12685107357)) (lf 16577781927) (lf 3195211)) (node (node (lf 14698111115) (lf 8855301946572114755638) (lf 14698111115) (lf 14698111115)) (node (lf 14832672909) (lf 1044957722653294666) (lf 14832672909) (lf 14832672909)) (lf 1153054011731804368) (lf 117660831105048)) (node (node (lf 88859811120685952419553314) (lf 138555109113976) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 64327672045637) (lf 7674728317161321299980) (lf 64327672045637) (lf 64327672045637)) (lf 2056315) (lf 1134986279256260624))) (node (node (node (lf 79174032212100) (lf 981886979388424216) (lf 79174032212100) (lf 79174032212100)) (node (lf 7852236851) (lf 1004393986301149204) (lf 7852236851) (lf 7852236851)) (node (lf 106390194929471084095537184) (lf 972885278900027460) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326217)) (node (node (lf 14161191059) (lf 6863008542915004121128) (lf 14161191059) (lf 14161191059)) (node (lf 532541) (lf 1004423675128807474) (lf 532541) (lf 532541)) (lf 136904835899561) (lf 3318163)) (node (node (lf 6936696433977169445004) (lf 9150566947541339553850) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8781650092016033906830) (lf 122609640243282) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16309182643) (lf 13087719478)) (node (node (lf 2751782921) (lf 1117024657037197396) (lf 2751782921) (lf 2751782921)) (node (lf 1777753) (lf 7969840197942238478356) (lf 1777753) (lf 1777753)) (lf 68727732019293) (lf 8855256889685120040976)))) (node (node (node (node (lf 1597573) (lf 1008885487811330064) (lf 1597573) (lf 1597573)) (node (lf 15772115115) (lf 860285394489851912) (lf 15772115115) (lf 15772115115)) (node (lf 67626206978123) (lf 9003056024455457079316) (lf 67626206978123) (lf 67626206978123)) (lf 1056891)) (node (node (lf 10537246859) (lf 138546787287064) (lf 10537246859) (lf 10537246859)) (node (lf 4362526745) (lf 860280998456541222) (lf 4362526745) (lf 4362526745)) (lf 1925315) (lf 3162411)) (node (node (lf 3691192343) (lf 9298275998224501112872) (lf 3691192343) (lf 3691192343)) (node (lf 125357547602052) (lf 1004417079266902084) (lf 125357547602052) (lf 125357547602052)) (lf 13429788193594314408036) (lf 3309933)) (node (node (lf 1564815) (lf 8855419045659984740416) (lf 1564815) (lf 1564815)) (node (lf 63228026216531) (lf 9002677715489687502856) (lf 63228026216531) (lf 63228026216531)) (lf 16712130791) (lf 14631329882))) (node (node (node (lf 10000375941) (lf 981870486713761816) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 122604674187272) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605853) (lf 9002893911361545863218) (lf 68725718605853) (lf 68725718605853)) (lf 1827007)) (node (node (lf 9731956871) (lf 100066027552796) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150620029082) (lf 1044957720237375526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1892455) (lf 3547567)) (node (node (lf 1946378251) (lf 131953073193006) (lf 1946378251) (lf 1946378251)) (node (lf 14698537163) (lf 1044943978019749958) (lf 14698537163) (lf 14698537163)) (lf 16040714415) (lf 3408255)) (node (node (lf 15100813457) (lf 16107044948) (lf 15100813457) (lf 15100813457)) (node (lf 64327403610195) (lf 8117540244724680163336) (lf 64327403610195) (lf 64327403610195)) (lf 8121032793) (lf 1135030264486920288))) (node (node (node (lf 13355901063) (lf 1080959575597105176) (lf 13355901063) (lf 13355901063)) (node (lf 3959873587) (lf 1004417075508805644) (lf 3959873587) (lf 3959873587)) (node (lf 794719) (lf 7969885260326791331908) (lf 794719) (lf 794719)) (lf 17248952513)) (node (node (lf 720655664502898824) (lf 138548935098396) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16980123837) (lf 1004421475568648234) (lf 16980123837) (lf 16980123837)) (lf 66528037642343) (lf 3359055)) (node (node (lf 33537319477261) (lf 131953610063926) (lf 33537319477261) (lf 33537319477261)) (node (lf 120959836651660) (lf 1004418179583852624) (lf 120959836651660) (lf 120959836651660)) (lf 1153054011731804368) (lf 138551552344088)) (node (node (lf 96218610196615) (lf 8265105228598277226574) (lf 96218610196615) (lf 96218610196615)) (node (lf 102762974726248130400518164) (lf 7969930265536739541004) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8255135803) (lf 9150287701274697891856))) (node (node (node (lf 1138699) (lf 12885426200) (lf 1138699) (lf 1138699)) (node (lf 958485) (lf 860290892853379092) (lf 958485) (lf 958485)) (node (lf 123709622460577) (lf 1098986069003436100) (lf 123709622460577) (lf 123709622460577)) (lf 3293453)) (node (node (lf 14161240211) (lf 9297978760649094119464) (lf 14161240211) (lf 14161240211)) (node (lf 140750441922720) (lf 1098976173398679602) (lf 140750441922720) (lf 140750441922720)) (lf 1117020816129425576) (lf 3473761)) (node (node (lf 8117414155484147122316) (lf 113262583201856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 62127843434513) (lf 1044957723592818776) (lf 62127843434513) (lf 62127843434513)) (lf 68727597867093) (lf 1008913531129298998)) (node (node (lf 335881) (lf 9298167937122211463254) (lf 335881) (lf 335881)) (node (lf 66526963769431) (lf 9002857866071852417044) (lf 66526963769431) (lf 66526963769431)) (lf 68726792364093) (lf 8855274904083629555728))))) (node (node (node (node (node (lf 90117) (lf 8043645186436697161744) (lf 90117) (lf 90117)) (node (lf 15637749927) (lf 9150666047623862812768) (lf 15637749927) (lf 15637749927)) (node (lf 66526426865689) (lf 882786898073387028) (lf 66526426865689) (lf 66526426865689)) (lf 139105067245789)) (node (node (lf 5033517067) (lf 13825064984) (lf 5033517067) (lf 5033517067)) (node (lf 3691307031) (lf 1004411578487455764) (lf 3691307031) (lf 3691307031)) (node (lf 876647) (lf 8560262138778398425162) (lf 876647) (lf 876647)) (lf 3375389)) (node (node (lf 46731190542357) (lf 11274977320) (lf 46731190542357) (lf 46731190542357)) (node (lf 680003) (lf 972882535489667132) (lf 680003) (lf 680003)) (lf 7315742795) (lf 3228003)) (node (node (lf 1319067) (lf 136352327729216) (lf 1319067) (lf 1319067)) (node (lf 16174948559) (lf 1044957723861254236) (lf 16174948559) (lf 16174948559)) (lf 139104933028083) (lf 981891933633462330))) (node (node (node (lf 1597587) (lf 8855419019271705673744) (lf 1597587) (lf 1597587)) (node (lf 1548429) (lf 1004410478170505224) (lf 1548429) (lf 1548429)) (node (lf 9224371956933029675210) (lf 7969930279830390702118) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105567)) (node (node (lf 1187981) (lf 1080987063388209176) (lf 1187981) (lf 1187981)) (node (lf 532505) (lf 882810541465698342) (lf 532505) (lf 532505)) (lf 7852597349) (lf 3178801)) (node (node (lf 12282159239) (lf 8855256906177794457646) (lf 12282159239) (lf 12282159239)) (node (lf 127008023109831) (lf 1044957722250641476) (lf 127008023109831) (lf 127008023109831)) (lf 1957999) (lf 3277173)) (node (node (lf 2214830097) (lf 9298239982621621616704) (lf 2214830097) (lf 2214830097)) (node (lf 102158438020455122562727954) (lf 9002812823478508863496) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577781975) (lf 1080977167783411747))) (node (node (node (lf 1105927) (lf 837761893560287256) (lf 1105927) (lf 1105927)) (node (lf 7583834159) (lf 1004393985764278284) (lf 7583834159) (lf 7583834159)) (node (lf 12839492374438441811996) (lf 9003056040948131495986) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8658034801)) (node (node (lf 13892968591) (lf 105563585773596) (lf 13892968591) (lf 13892968591)) (node (lf 4094124061) (lf 1004400584847409194) (lf 4094124061) (lf 4094124061)) (lf 6912794663) (lf 3293509)) (node (node (lf 10537361555) (lf 9298140893534214635566) (lf 10537361555) (lf 10537361555)) (node (lf 14027415693) (lf 936859785985917002) (lf 14027415693) (lf 14027415693)) (lf 70926084186217) (lf 107212852920344)) (node (node (lf 1384581) (lf 131955757547606) (lf 1384581) (lf 1384581)) (node (lf 64327135158341) (lf 6936642381429482881036) (lf 64327135158341) (lf 64327135158341)) (lf 136905641238745) (lf 837748699420622864))) (node (node (node (lf 9739988966106397196292) (lf 12214255640) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133053122240658) (lf 1044940126306500620) (lf 133053122240658) (lf 133053122240658)) (node (lf 1827035) (lf 936856481880997956) (lf 1827035) (lf 1827035)) (lf 3227907)) (node (node (lf 936836693155217544) (lf 1134992876326518812) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 516151) (lf 122606955888682) (lf 516151) (lf 516151)) (lf 13282196226605860044840) (lf 3277139)) (node (node (lf 85837127663781805736280084) (lf 105565599039546) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 100949364644900102929465358) (lf 1044957723055947856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7986896979) (lf 1116999920441557020)) (node (node (lf 819750800968704134) (lf 1117010363385823316) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 119311441748119) (lf 9002776801278559600660) (lf 119311441748119) (lf 119311441748119)) (lf 16846315739) (lf 8855193839290336739344)))) (node (node (node (node (lf 90119) (lf 9298023783451228373008) (lf 90119) (lf 90119)) (node (lf 10994736881380318601250) (lf 122606687084582) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15034163414) (lf 7969939277134040809492) (lf 15034163414) (lf 15034163414)) (lf 141304224522429)) (node (node (lf 7453250302387237781643) (lf 16107044888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974220161174) (lf 972882532805312532) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925349) (lf 9002984000946279481426) (lf 1925349) (lf 1925349)) (lf 3359007)) (node (node (lf 85771907383428) (lf 138549740404776) (lf 85771907383428) (lf 85771907383428)) (node (lf 1728707) (lf 1098983325056270396) (lf 1728707) (lf 1728707)) (lf 16040943819) (lf 3211625)) (node (node (lf 1826977) (lf 1008911876090396736) (lf 1826977) (lf 1826977)) (node (lf 16174948497) (lf 127558314983528) (lf 16174948497) (lf 16174948497)) (lf 138555110105330) (lf 1135014320964337722))) (node (node (node (lf 1409359877) (lf 9298239956233342550032) (lf 1409359877) (lf 1409359877)) (node (lf 3154436111) (lf 936853734980976648) (lf 3154436111) (lf 3154436111)) (node (lf 9224371956382669815962) (lf 7969840210036866383914) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056415)) (node (node (lf 1286285) (lf 1135039055815114776) (lf 1286285) (lf 1286285)) (node (lf 991257) (lf 1004413778718703654) (lf 991257) (lf 991257)) (lf 7852564549) (lf 3326257)) (node (node (lf 1677893641) (lf 9150422825756193669166) (lf 1677893641) (lf 1677893641)) (node (lf 1035941177349128326) (lf 1099000917779185732) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175194343) (lf 3219847)) (node (node (lf 6509830169) (lf 123159127523406) (lf 6509830169) (lf 6509830169)) (node (lf 1089990970954113218) (lf 7969876220142187741192) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 66528440393833) (lf 138551552344148))) (node (node (node (lf 4765048839) (lf 1008898681950502936) (lf 4765048839) (lf 4765048839)) (node (lf 7583637521) (lf 1004406080392364044) (lf 7583637521) (lf 7583637521)) (node (lf 14832853149) (lf 7969885255928744820796) (lf 14832853149) (lf 14832853149)) (lf 17249050865)) (node (node (lf 44531361882121) (lf 113260167282716) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389140541) (lf 891817740988891178) (lf 8389140541) (lf 8389140541)) (lf 16040911047) (lf 3227975)) (node (node (lf 12550627475) (lf 9298276001523035996206) (lf 12550627475) (lf 12550627475)) (node (lf 14832771269) (lf 1004421477716131914) (lf 14832771269) (lf 14832771269)) (lf 7584161873) (lf 107215269134360)) (node (node (lf 56628003266567) (lf 136354475212896) (lf 56628003266567) (lf 56628003266567)) (node (lf 64327403610181) (lf 7969759128750899150860) (lf 64327403610181) (lf 64327403610181)) (lf 1121531563521933528) (lf 1008885487810838544))) (node (node (node (lf 92918464454791) (lf 864793387331960856) (lf 92918464454791) (lf 92918464454791)) (node (lf 417813) (lf 1098983321835044876) (lf 417813) (lf 417813)) (node (lf 53332555800657) (lf 9002956971651933814852) (lf 53332555800657) (lf 53332555800657)) (lf 3211529)) (node (node (lf 10134659219) (lf 9150666010240467468316) (lf 10134659219) (lf 10134659219)) (node (lf 1564855) (lf 1004410480989077554) (lf 1564855) (lf 1564855)) (lf 136904835915945) (lf 3277145)) (node (node (lf 103914386137229) (lf 131953878499386) (lf 103914386137229) (lf 103914386137229)) (node (lf 131405666967751) (lf 1004421478253002834) (lf 131405666967751) (lf 131405666967751)) (lf 16443662547) (lf 878304193596047406)) (node (node (lf 1035927981531652230) (lf 1135026961187029076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9076798002144061571222) (lf 7453331363877431509012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16846119099) (lf 9150368766067990708240)))) (node (node (node (node (lf 1106053) (lf 136349106503696) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 860278797419986952) (lf 11745452171) (lf 11745452171)) (node (lf 16644833497) (lf 972858890620960788) (lf 16644833497) (lf 16644833497)) (lf 1153060609606779068)) (node (node (lf 1206980094170578948) (lf 119852807913496) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 450585) (lf 122605479493652) (lf 450585) (lf 450585)) (node (lf 1990887) (lf 1099005860212736104) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 85771907383428) (lf 1134999473396285480) (lf 85771907383428) (lf 85771907383428)) (node (lf 1459221259480481796) (lf 909834889686761540) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 15772246187) (lf 3178861)) (node (node (lf 1826971) (lf 8855401031261475225664) (lf 1826971) (lf 1826971)) (node (lf 47834460741651) (lf 7969624018563054534664) (lf 47834460741651) (lf 47834460741651)) (lf 8121147447) (lf 1597524))) (node (node (node (lf 10000343173) (lf 864776894657298456) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 1044940126038065160) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555816989) (lf 972870985248866346) (lf 53332555816989) (lf 53332555816989)) (lf 2023615)) (node (node (lf 5301723143) (lf 95667980976156) (lf 5301723143) (lf 5301723143)) (node (lf 33539064487979) (lf 990896932522786854) (lf 33539064487979) (lf 33539064487979)) (lf 16443547845) (lf 3506491)) (node (node (lf 5972893705) (lf 9298023799943902789678) (lf 5972893705) (lf 5972893705)) (node (lf 58829979639883) (lf 1004418178912763974) (lf 58829979639883) (lf 58829979639883)) (lf 16040943791) (lf 3506557)) (node (node (lf 12953329821) (lf 14362001492) (lf 12953329821) (lf 12953329821)) (node (lf 8929206034056095482002) (lf 7969930263337716285448) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8121131097) (lf 1135026965952036954))) (node (node (node (lf 11208351879) (lf 864786790262095896) (lf 11208351879) (lf 11208351879)) (node (lf 1369155862459121680) (lf 1004411577950584844) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 16980353181) (lf 8117540273311982485564) (lf 16980353181) (lf 16980353181)) (lf 17249018081)) (node (node (lf 114908697059465) (lf 123155772080156) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091067) (lf 1004417077522071594) (lf 16980091067) (lf 16980091067)) (lf 15503777959) (lf 3244363)) (node (node (lf 14698373275) (lf 9150449851752004452406) (lf 14698373275) (lf 14698373275)) (node (lf 120960239354052) (lf 111063493083210) (lf 120960239354052) (lf 120960239354052)) (lf 140753663541480) (lf 119859854393368)) (node (node (lf 88859811084653856798556166) (lf 963883575726997582) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132995510293) (lf 7969876222341210996748) (lf 51132995510293) (lf 51132995510293)) (lf 8389615707) (lf 7084252365015470014480))) (node (node (node (lf 92368171745412) (lf 1008908577555300376) (lf 92368171745412) (lf 92368171745412)) (node (lf 7852154901) (lf 1004396185324437524) (lf 7852154901) (lf 7852154901)) (node (lf 106390194929471084095471648) (lf 9002983993249698086980) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3178765)) (node (node (lf 12013723795) (lf 100066832859176) (lf 12013723795) (lf 12013723795)) (node (lf 106115624304800) (lf 1044957721042681906) (lf 106115624304800) (lf 106115624304800)) (lf 136905372803241) (lf 3375457)) (node (node (lf 8117288054694580748428) (lf 9150593969139103825978) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1712209) (lf 1099000918718709842) (lf 1712209) (lf 1712209)) (lf 9224480056519836713138) (lf 927848737836482614)) (node (node (lf 7046766631) (lf 8265123247394833252438) (lf 7046766631) (lf 7046766631)) (node (lf 53332287348821) (lf 8117414150532183326740) (lf 53332287348821) (lf 53332287348821)) (lf 68727329366109) (lf 9150404794865009737744)))) (node (node (node (node (lf 1138823) (lf 1080943082922999824) (lf 1138823) (lf 1138823)) (node (lf 1053944579064422538) (lf 1004400582565707784) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 104576584825608357357961242) (lf 1098959680724369428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 115457138689183988937637950)) (node (node (lf 1155211) (lf 1008923970718318616) (lf 1155211) (lf 1155211)) (node (lf 8120705079) (lf 860285396503117862) (lf 8120705079) (lf 8120705079)) (lf 1990851) (lf 3195179)) (node (node (lf 5838675991) (lf 6863008546213539004462) (lf 5838675991) (lf 5838675991)) (node (lf 1630279) (lf 1004418178778546244) (lf 1630279) (lf 1630279)) (lf 1639371844329750628) (lf 3342701)) (node (node (lf 1826959) (lf 9298140903429819285568) (lf 1826959) (lf 1826959)) (node (lf 50033618214931) (lf 7969741112153366380552) (lf 50033618214931) (lf 50033618214931)) (lf 16712130775) (lf 15033983072))) (node (node (node (lf 1155205) (lf 1008892084880637976) (lf 1155205) (lf 1155205)) (node (lf 4362461225) (lf 1099000913752653832) (lf 4362461225) (lf 4362461225)) (node (lf 68725987057749) (lf 9002902918560800620594) (lf 68725987057749) (lf 68725987057749)) (lf 9445859000902036996286)) (node (node (lf 11745239183) (lf 9297978754052024352796) (lf 11745239183) (lf 11745239183)) (node (lf 9224227824150619963546) (lf 105014501408806) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7986815079) (lf 3178821)) (node (node (lf 3959660571) (lf 136351119769646) (lf 3959660571) (lf 3959660571)) (node (lf 14698504331) (lf 1044957722384859206) (lf 14698504331) (lf 14698504331)) (lf 8855513644349823500462) (lf 3506559)) (node (node (lf 15101075617) (lf 16643981396) (lf 15101075617) (lf 15101075617)) (node (lf 48933972369429) (lf 8560262102494514708488) (lf 48933972369429) (lf 48933972369429)) (lf 136905775554793) (lf 1135043458626453624))) (node (node (node (lf 13356032135) (lf 1116988373152940056) (lf 13356032135) (lf 13356032135)) (node (lf 102816619585683) (lf 1004418175020449804) (lf 102816619585683) (lf 102816619585683)) (node (lf 778331) (lf 7674755369545411149892) (lf 778331) (lf 778331)) (lf 17248821441)) (node (node (lf 7674566190327676371080) (lf 7896134290838605381660) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 139101174472861) (lf 1004423674591936554) (lf 139101174472861) (lf 139101174472861)) (lf 13282196226605860044900) (lf 3457359)) (node (node (lf 51129237020685) (lf 136351656640566) (lf 51129237020685) (lf 51129237020685)) (node (lf 120960239304844) (lf 1004421478118785104) (lf 120960239304844) (lf 120960239304844)) (lf 140753663492304) (lf 878301993364799516)) (node (node (lf 127005338443943) (lf 8855401038958056620110) (lf 127005338443943) (lf 127005338443943)) (node (lf 1761367) (lf 972854492574449676) (lf 1761367) (lf 1761367)) (lf 16980599027) (lf 9297861653864642740240))) (node (node (node (lf 1812045835) (lf 105558753935384) (lf 1812045835) (lf 1812045835)) (node (lf 7852236821) (lf 846758100181942292) (lf 7852236821) (lf 7852236821)) (node (lf 9445746397716005191840) (lf 7969903275824812474438) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326221)) (node (node (lf 14161436819) (lf 102265856147496) (lf 14161436819) (lf 14161436819)) (node (lf 1597507) (lf 1099000916571226162) (lf 1597507) (lf 1597507)) (lf 1117024664621465768) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 12885590080) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 62128917192721) (lf 118760074477656) (lf 62128917192721) (lf 62128917192721)) (lf 8389599349) (lf 1116999922186387510)) (node (node (lf 860201) (lf 8855446081551400173658) (lf 860201) (lf 860201)) (node (lf 53332287348761) (lf 7674728321559367811092) (lf 53332287348761) (lf 53332287348761)) (lf 114852675792889672658288700) (lf 9150422809263519252496))))) (node (node (node (node (node (lf 155653) (lf 8265006115321614434320) (lf 155653) (lf 155653)) (node (lf 15637749897) (lf 9298240000213807661152) (lf 15637749897) (lf 15637749897)) (node (lf 66526963769369) (lf 9002893894868871446548) (lf 66526963769369) (lf 66526963769369)) (lf 139105067245757)) (node (node (lf 11476770955) (lf 688152) (lf 11476770955) (lf 11476770955)) (node (lf 7986405415) (lf 1004413777510744084) (lf 7986405415) (lf 7986405415)) (node (lf 942187) (lf 972888577434910794) (lf 942187) (lf 942187)) (lf 3391773)) (node (node (lf 5704458261) (lf 123156577386536) (lf 5704458261) (lf 5704458261)) (node (lf 1614019) (lf 1004423675799896124) (lf 1614019) (lf 1614019)) (lf 7315742763) (lf 3309923)) (node (node (lf 1319063) (lf 138551351017536) (lf 1319063) (lf 1319063)) (node (lf 14027448465) (lf 122610311331932) (lf 14027448465) (lf 14027448465)) (lf 139104933028069) (lf 1008913531397734458))) (node (node (node (lf 873778601320824964) (lf 8855446040869469945872) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 12617859212) (lf 891817738707189768) (lf 12617859212) (lf 12617859212)) (node (lf 8191345281055680184474) (lf 8560262118987189125158) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105535)) (node (node (lf 10537246853) (lf 1117015860944044056) (lf 10537246853) (lf 10537246853)) (node (lf 991297) (lf 1004410480183771174) (lf 991297) (lf 991297)) (lf 7047258181) (lf 3211569)) (node (node (lf 14429642887) (lf 9150404811357684154414) (lf 14429642887) (lf 14429642887)) (node (lf 118211393151111) (lf 107764958199876) (lf 118211393151111) (lf 118211393151111)) (lf 7584211023) (lf 3252619)) (node (node (lf 6509830173) (lf 9298276011418640646208) (lf 6509830173) (lf 6509830173)) (node (lf 133605361377491) (lf 7969840191345168711688) (lf 133605361377491) (lf 133605361377491)) (lf 16577781943) (lf 131948912214051))) (node (node (node (lf 2617319431) (lf 11274616856) (lf 2617319431) (lf 2617319431)) (node (lf 7583686673) (lf 860280996711710732) (lf 7583686673) (lf 7583686673)) (node (lf 15101305051) (lf 1098976173398786098) (lf 15101305051) (lf 15101305051)) (lf 8658034785)) (node (node (lf 1187857) (lf 864776895999770652) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 1004406082405629994) (lf 8389107771) (lf 8389107771)) (lf 16040927463) (lf 3342661)) (node (node (lf 10537361547) (lf 9150593962542034059310) (lf 10537361547) (lf 10537361547)) (node (lf 14832722117) (lf 1004417079669555274) (lf 14832722117) (lf 14832722117)) (lf 62129722695761) (lf 107214061027352)) (node (node (lf 1876137) (lf 136353804124246) (lf 1876137) (lf 1876137)) (node (lf 46734814781461) (lf 7969660049559096819724) (lf 46734814781461) (lf 46734814781461)) (lf 9445854497302812360920) (lf 864770297587499024))) (node (node (node (lf 9740061023700435124228) (lf 1008906378532012056) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 133053390676114) (lf 1044957718492545036) (lf 133053390676114) (lf 133053390676114)) (node (lf 1827031) (lf 9002947964452679057476) (lf 1827031) (lf 1827031)) (lf 3285391)) (node (node (lf 3422724115) (lf 8265123215508996046876) (lf 3422724115) (lf 3422724115)) (node (lf 516143) (lf 1099000916034355242) (lf 516143) (lf 516143)) (lf 13282196226605860028456) (lf 3391829)) (node (node (lf 85837127663781805736280076) (lf 8855301948771138011194) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 100949364644900102929432590) (lf 114362027966544) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7718199347) (lf 878304193193394216)) (node (node (lf 1035927981531660455) (lf 1008926169741606996) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119311441649815) (lf 9002812830075578630164) (lf 119311441649815) (lf 119311441649815)) (lf 16846315707) (lf 6715398548333900709904)))) (node (node (node (node (lf 155659) (lf 113259361976336) (lf 155659) (lf 155659)) (node (lf 10994736874783047434250) (lf 860264503768612872) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 136354476007638) (lf 8117513229723985657876) (lf 136354476007638) (lf 136354476007638)) (lf 139104664395965)) (node (node (lf 1155085) (lf 16643981336) (lf 1155085) (lf 1155085)) (node (lf 1107989974220062870) (lf 1004421474092253204) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990885) (lf 9003002015344788996178) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 85771907383428) (lf 963862685006069800) (lf 85771907383428) (lf 85771907383428)) (node (lf 1613893) (lf 1099000917242314812) (lf 1613893) (lf 1613893)) (lf 16040943787) (lf 3228009)) (node (node (lf 1269911) (lf 1080969471202066496) (lf 1269911) (lf 1269911)) (node (lf 1080987069898670224) (lf 1099005867393450088) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 136355885498596) (lf 13087801408))) (node (node (node (lf 4630585349) (lf 9298275985030361579536) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 1004418174752014344) (lf 7449468967) (lf 7449468967)) (node (lf 1810525) (lf 7674728333653995716650) (lf 1810525) (lf 1810525)) (lf 2056383)) (node (node (lf 3154255887) (lf 1135043453861691416) (lf 3154255887) (lf 3154255887)) (node (lf 4362412057) (lf 1004418176765280294) (lf 4362412057) (lf 4362412057)) (lf 16443580645) (lf 3424565)) (node (node (lf 48929945329673) (lf 105564793733166) (lf 48929945329673) (lf 48929945329673)) (node (lf 1035945575395639430) (lf 909835989198389318) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175194319) (lf 3375485)) (node (node (lf 6509830161) (lf 131955220676686) (lf 6509830161) (lf 6509830161)) (node (lf 981902380672499858) (lf 8117450172732132589576) (lf 981902380672499858) (lf 981902380672499858)) (lf 70926621122665) (lf 1080981565829988387))) (node (node (node (lf 10134560903) (lf 1134999473395925016) (lf 10134560903) (lf 10134560903)) (node (lf 7583834129) (lf 882810539720867852) (lf 7583834129) (lf 7583834129)) (node (lf 16980386013) (lf 7969903270327254335548) (lf 16980386013) (lf 16980386013)) (lf 17249050849)) (node (node (lf 5435957261) (lf 10469670940) (lf 5435957261) (lf 5435957261)) (node (lf 8389107741) (lf 1004411579963850794) (lf 8389107741) (lf 8389107741)) (lf 16040911015) (lf 3293511)) (node (node (lf 14698111123) (lf 102266795671606) (lf 14698111123) (lf 14698111123)) (node (lf 14027366541) (lf 1004423676739420234) (lf 14027366541) (lf 14027366541)) (lf 111225898279995991999184976) (lf 1597464)) (node (node (lf 56628540137479) (lf 136355548954736) (lf 56628540137479) (lf 56628540137479)) (node (lf 48933972254741) (lf 9002812825677532119052) (lf 48933972254741) (lf 48933972254741)) (lf 1153058410315186392) (lf 1080943082922508304))) (node (node (node (lf 92918464454789) (lf 12482723864) (lf 92918464454789) (lf 92918464454789)) (node (lf 958515) (lf 1099000914021089292) (lf 958515) (lf 958515)) (node (lf 106390194929471084095537232) (lf 8117540277710028996676) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3227913)) (node (node (lf 10403094675) (lf 9298239962830412316700) (lf 10403094675) (lf 10403094675)) (node (lf 1564847) (lf 936853737799548978) (lf 1564847) (lf 1564847)) (lf 136905372803301) (lf 3391835)) (node (node (lf 121506572181645) (lf 136351925076026) (lf 121506572181645) (lf 121506572181645)) (node (lf 131405666967695) (lf 1004423677276291154) (lf 131405666967695) (lf 131405666967695)) (lf 16443662515) (lf 13087653934)) (node (node (lf 1384489) (lf 1117015860944044116) (lf 1384489) (lf 1384489)) (node (lf 9076798002144061472918) (lf 7674692292762348781588) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9298289549712696230074) (lf 7084369458605781860368)))) (node (node (node (node (lf 1138821) (lf 138548129792016) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 1004393985495842824) (lf 15772016811) (lf 15772016811)) (node (lf 1794139) (lf 9002983966861419020308) (lf 1794139) (lf 1794139)) (lf 1139548161054572732)) (node (node (lf 1206980094371930116) (lf 123151745450008) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 991287) (lf 1098983322371915796) (lf 991287) (lf 991287)) (lf 1892547) (lf 3227943)) (node (node (lf 10470203524) (lf 8265105207707556298792) (lf 10470203524) (lf 10470203524)) (node (lf 11953940565910645915652) (lf 1004413780731969604) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 68727060930667) (lf 3195245)) (node (node (lf 1237135) (lf 9150548936441364922432) (lf 1237135) (lf 1237135)) (node (lf 63228026200147) (lf 6936642379230459625480) (lf 63228026200147) (lf 63228026200147)) (lf 7986667575) (lf 14362001443))) (node (node (node (lf 1122437) (lf 10469212184) (lf 1122437) (lf 1122437)) (node (lf 1071961176664260774) (lf 1044957718224109576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718605909) (lf 9002857882564526833714) (lf 68725718605909) (lf 68725718605909)) (lf 1958111)) (node (node (lf 5301985295) (lf 9150368772665060474908) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550665754) (lf 1004423674323501094) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2007269) (lf 3522875)) (node (node (lf 84628054144109948558278664) (lf 11677630510) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12175328513094792527882) (lf 1004421477447696454) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16040911055) (lf 3539325)) (node (node (lf 15100813469) (lf 14630469716) (lf 15100813469) (lf 15100813469)) (node (lf 51133264076883) (lf 7969939270536971042824) (lf 51133264076883) (lf 51133264076883)) (lf 70926621024345) (lf 1080987068958376032))) (node (node (node (lf 13355835527) (lf 11677319192) (lf 13355835527) (lf 13355835527)) (node (lf 1369155863667081232) (lf 909832137485139980) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 1135030266232520860) (lf 972880880853516348) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249018049)) (node (node (lf 114908697043081) (lf 131951865233436) (lf 114908697043081) (lf 114908697043081)) (node (lf 139100906021021) (lf 1004418177033715754) (lf 139100906021021) (lf 139100906021021)) (lf 9076870068535266164902) (lf 3260747)) (node (node (lf 1286173) (lf 12214501430) (lf 1286173) (lf 1286173)) (node (lf 990906280788394124) (lf 122609103372362) (lf 990906280788394124) (lf 990906280788394124)) (lf 132507124957392) (lf 123158389325848)) (node (node (lf 88859811120682653817520134) (lf 1080977167783460942) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327672045589) (lf 7969885229540465754124) (lf 64327672045589) (lf 64327672045589)) (lf 8389615675) (lf 85771570872336))) (node (node (node (lf 92368641532038) (lf 1080966172666970136) (lf 92368641532038) (lf 92368641532038)) (node (lf 499733) (lf 1004400583371014164) (lf 499733) (lf 499733)) (node (lf 106390194929471083827036192) (lf 9003002007648207601732) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3195149)) (node (node (lf 14161207443) (lf 819747496795750440) (lf 14161207443) (lf 14161207443)) (node (lf 140750441922748) (lf 122607492759602) (lf 140750441922748) (lf 140750441922748)) (lf 1117024664621465828) (lf 3408225)) (node (node (lf 8117414157133615939732) (lf 9150666026733141884986) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 62128917192783) (lf 990910678095855704) (lf 62128917192783) (lf 62128917192783)) (lf 2007157) (lf 107214598209590)) (node (node (lf 2751782921) (lf 9150566962934502342742) (lf 2751782921) (lf 2751782921)) (node (lf 66526426882133) (lf 8560136008302017871892) (lf 66526426882133) (lf 66526426882133)) (lf 68727329366077) (lf 7084387473004291375120)))) (node (node (node (node (lf 1204359) (lf 8265105194513416765456) (lf 1204359) (lf 1204359)) (node (lf 1548459) (lf 860290892048072712) (lf 1548459) (lf 1548459)) (node (lf 121510733439179) (lf 9002812839971183280166) (lf 121510733439179) (lf 121510733439179)) (lf 2105595)) (node (node (lf 9731940485) (lf 1117010363385823256) (lf 9731940485) (lf 9731940485)) (node (lf 3691323417) (lf 1004400584578973734) (lf 3691323417) (lf 3691323417)) (lf 1089999768121016514) (lf 3244331)) (node (node (lf 5838921751) (lf 7084369475098456277038) (lf 5838921751) (lf 5838921751)) (node (lf 47834057990151) (lf 1004421477313478724) (lf 47834057990151) (lf 47834057990151)) (lf 1639378441600868458) (lf 3285391)) (node (node (lf 8191210140627507527822) (lf 9150593972437638709312) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 63228026183699) (lf 8560036922513145774088) (lf 63228026183699) (lf 63228026183699)) (lf 16712130743) (lf 16107724912))) (node (node (node (lf 1220741) (lf 1080949679992307736) (lf 1220741) (lf 1220741)) (node (lf 3154452497) (lf 860268902083624972) (lf 3154452497) (lf 3154452497)) (node (lf 53332555767837) (lf 9002920932959310135346) (lf 53332555767837) (lf 53332555767837)) (lf 8658067577)) (node (node (lf 13892722831) (lf 102265050841116) (lf 13892722831) (lf 13892722831)) (node (lf 9224227823600260169882) (lf 122606687453222) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7047274567) (lf 3195205)) (node (node (lf 6107144219) (lf 138550143057966) (lf 6107144219) (lf 6107144219)) (node (lf 8634058124478159274122) (lf 108864469827654) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1974385) (lf 3539327)) (node (node (lf 319523) (lf 16912449620) (lf 319523) (lf 319523)) (node (lf 51132995625029) (lf 972852293551194120) (lf 51132995625029) (lf 51132995625029)) (lf 136905775554777) (lf 702640708586242064))) (node (node (node (lf 7305658333200028598407) (lf 1135002771930857496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133602945163411) (lf 972882532268441612) (lf 133602945163411) (lf 133602945163411)) (node (lf 778327) (lf 7969903274725300846660) (lf 778327) (lf 778327)) (lf 3162371)) (node (node (lf 936828446616682632) (lf 981870486714220572) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16980091037) (lf 1044940128319766570) (lf 16980091037) (lf 16980091037)) (lf 108807751488355205487820840) (lf 3211601)) (node (node (lf 51131384569869) (lf 138550679928886) (lf 51131384569869) (lf 51131384569869)) (node (lf 1695823) (lf 990906280049344592) (lf 1695823) (lf 1695823)) (lf 1990771) (lf 13087506460)) (node (node (lf 100616656707719) (lf 981902372551442516) (lf 100616656707719) (lf 100616656707719)) (node (lf 48934106587207) (lf 6936723450620822208532) (lf 48934106587207) (lf 48934106587207)) (lf 16980599019) (lf 6420223621556246741008))) (node (node (node (lf 2885787659) (lf 1008911876090232856) (lf 2885787659) (lf 2885787659)) (node (lf 1387172460931465236) (lf 1004406080929234964) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 9445746397716005126304) (lf 8560262136579375169606) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326229)) (node (node (lf 7748434236364146507923) (lf 8855274917277769089064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 565315) (lf 882810542942093372) (lf 565315) (lf 565315)) (lf 1117024664621449384) (lf 3539297)) (node (node (lf 270363) (lf 119859653066816) (lf 270363) (lf 270363)) (node (lf 1513271052884099088) (lf 122610042896472) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 8121131093) (lf 1135014320695902262)) (node (node (lf 7046766601) (lf 9150593986731289870426) (lf 7046766601) (lf 7046766601)) (node (lf 66526426882073) (lf 7748515297854340235284) (lf 66526426882073) (lf 66526426882073)) (lf 114852675792889672121417788) (lf 105562780467216))))) (node (node (node (node (node (lf 286725) (lf 8855301925681393827856) (lf 286725) (lf 286725)) (node (lf 127554691580040) (lf 9298276037806919712880) (lf 127554691580040) (lf 127554691580040)) (node (lf 12691900403601495457816) (lf 9002920916466635718676) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 139105067049149)) (node (node (lf 13624369291) (lf 14362001432) (lf 13624369291) (lf 13624369291)) (node (lf 855784546461073558) (lf 1004417076045676564) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 106994141370981130044981282) (lf 8560262142076933308496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077)) (node (node (lf 5704491029) (lf 131952670539816) (lf 5704491029) (lf 5704491029)) (node (lf 1630403) (lf 1044957721713770556) (lf 1630403) (lf 1630403)) (lf 7449960523) (lf 3342691)) (node (node (lf 1319055) (lf 9150512907644345892928) (lf 1319055) (lf 1319055)) (node (lf 16175079633) (lf 1099000919389798492) (lf 16175079633) (lf 16175079633)) (lf 1135043461982863588) (lf 1080971125435793466))) (node (node (node (lf 1089541) (lf 9150593946049359642640) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 1004411577682149384) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 972868786225610790) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056439)) (node (node (lf 10537246853) (lf 1135030259721961496) (lf 10537246853) (lf 10537246853)) (node (lf 335897) (lf 1004411579695415334) (lf 335897) (lf 335897)) (lf 7852630117) (lf 3244337)) (node (node (lf 14429905047) (lf 9297978763947629002798) (lf 14429905047) (lf 14429905047)) (node (lf 1035945575865442498) (lf 122608700719172) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7449731119) (lf 3449251)) (node (node (lf 2214797329) (lf 117661569302606) (lf 2214797329) (lf 2214797329)) (node (lf 133605092909203) (lf 8560136001704948105224) (lf 133605092909203) (lf 133605092909203)) (lf 16577650871) (lf 136347495596067))) (node (node (node (lf 4764803079) (lf 92364614205464) (lf 4764803079) (lf 4764803079)) (node (lf 4362412049) (lf 1004396184787566604) (lf 4362412049) (lf 4362412049)) (node (lf 123709890977949) (lf 7674728343549600366652) (lf 123709890977949) (lf 123709890977949)) (lf 8657969249)) (node (node (lf 1140973577) (lf 8855301932278463594524) (lf 1140973577) (lf 1140973577)) (node (lf 68723570860061) (lf 882810541734133802) (lf 68723570860061) (lf 68723570860061)) (lf 15638257863) (lf 3162439)) (node (node (lf 12550643867) (lf 9150666020136072118318) (lf 12550643867) (lf 12550643867)) (node (lf 13624713357) (lf 1004418179181199434) (lf 13624713357) (lf 13624713357)) (lf 7584194665) (lf 107214597963800)) (node (node (lf 15302197380) (lf 136354072559706) (lf 15302197380) (lf 15302197380)) (node (lf 64327135158293) (lf 9002677717688710758412) (lf 64327135158293) (lf 64327135158293)) (lf 1153058410315284712) (lf 9663873040))) (node (node (node (lf 9740061028098481635332) (lf 1080963973643681816) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1089973376620322962) (lf 105012756578316) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1827023) (lf 7969939303522319876164) (lf 1827023) (lf 1827023)) (lf 3318163)) (node (node (lf 5570207763) (lf 9298140883638609985564) (lf 5570207763) (lf 5570207763)) (node (lf 1581247) (lf 1004406082942500914) (lf 1581247) (lf 1581247)) (lf 136905372803303) (lf 3408215)) (node (node (lf 85837127663780156267462668) (lf 9298023806540972556346) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 114912858300615) (lf 122609506025552) (lf 114912858300615) (lf 114912858300615)) (lf 16577896691) (lf 1008913530189774888)) (node (node (lf 1035923583082487942) (lf 1080983764853276756) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 9076798002144061571270) (lf 7231970434992514236436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16846250203) (lf 7084333429808762830864)))) (node (node (node (node (lf 286739) (lf 123154966773776) (lf 286739) (lf 286739)) (node (lf 10994736881380117200906) (lf 1004379691844468744) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16644776150) (lf 9002956945263654748180) (lf 16644776150) (lf 16644776150)) (lf 1153060609606975708)) (node (node (lf 1206973497100812292) (lf 16912449560) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 532535) (lf 1004423673115541524) (lf 532535) (lf 532535)) (node (lf 1876163) (lf 1044953868054364248) (lf 1876163) (lf 1876163)) (lf 3522847)) (node (node (lf 10470203538) (lf 1008898681950863400) (lf 10470203538) (lf 10470203538)) (node (lf 1459221260487139394) (lf 891820491177246788) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16846250187) (lf 3309929)) (node (node (lf 1269903) (lf 1116998268757901376) (lf 1269903) (lf 1269903)) (node (lf 50033618231379) (lf 134155384815724) (lf 50033618231379) (lf 50033618231379)) (lf 138554908754148) (lf 1116999922857476160))) (node (node (node (lf 4630618117) (lf 756690501989793816) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943849737030778894) (lf 1004421473286946824) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332555817045) (lf 7969876238833885413418) (lf 53332555817045) (lf 53332555817045)) (lf 2023663)) (node (node (lf 5301739535) (lf 92369446043676) (lf 5301739535) (lf 5301739535)) (node (lf 8120705049) (lf 972882534013272102) (lf 8120705049) (lf 8120705049)) (lf 15638241477) (lf 3359035)) (node (node (lf 5972893717) (lf 8855301942174068244526) (lf 5972893717) (lf 5972893717)) (node (lf 8486466157489704943750) (lf 1004413780866187334) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175194287) (lf 3391869)) (node (node (lf 6510092321) (lf 136353267253326) (lf 6510092321) (lf 6510092321)) (node (lf 1089988771729391762) (lf 7969885227341442498568) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 66528306077785) (lf 1008926176385433690))) (node (node (node (lf 11208302727) (lf 819750793317302296) (lf 11208302727) (lf 11208302727)) (node (lf 1369129474180055056) (lf 1004410478438940684) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 15101304989) (lf 7969930291925018607676) (lf 15101304989) (lf 15101304989)) (lf 17249050817)) (node (node (lf 2214731785) (lf 117658213859356) (lf 2214731785) (lf 2214731785)) (node (lf 12953559227) (lf 1004413778987139114) (lf 12953559227) (lf 12953559227)) (lf 16577781959) (lf 3162443)) (node (node (lf 12550627467) (lf 105565330604086) (lf 12550627467) (lf 12550627467)) (node (lf 14832771213) (lf 1044946177043005514) (lf 14832771213) (lf 14832771213)) (lf 132507192074449) (lf 113262784528408)) (node (node (lf 88858040197222780681601030) (lf 138554572243056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 64327403610133) (lf 7969840193544191967244) (lf 64327403610133) (lf 64327403610133)) (lf 1153058410180968664) (lf 1116971880478343184))) (node (node (node (lf 756683911430455428) (lf 927843783054671896) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4094058517) (lf 860278798225293332) (lf 4094058517) (lf 4094058517)) (node (lf 106389051217826615441096736) (lf 8560262135479863541828) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3293449)) (node (node (lf 12013707411) (lf 95668786282536) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 972882534818578482) (lf 1581121) (lf 1581121)) (lf 132506789388457) (lf 3277149)) (node (node (lf 121508719730837) (lf 1116994970223018042) (lf 121508719730837) (lf 121508719730837)) (node (lf 8781650092566125265038) (lf 1044957723190165586) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846315699) (lf 878304194132918326)) (node (node (lf 335911) (lf 1135030259721961556) (lf 335911) (lf 335911)) (node (lf 9076798001593970114710) (lf 7748479269057321205780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701) (lf 100065222246416)))) (node (node (node (node (lf 1204357) (lf 8855364976076177129488) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 860280996443275272) (lf 12550758539) (lf 12550758539)) (node (lf 51133398278219) (lf 9003001981259928535060) (lf 51133398278219) (lf 51133398278219)) (lf 1153060609204125884)) (node (node (lf 9731940491) (lf 136347495596056) (lf 9731940491) (lf 9731940491)) (node (lf 4362526761) (lf 1099000914557960212) (lf 4362526761) (lf 4362526761)) (lf 1990891) (lf 3309863)) (node (node (lf 1237015) (lf 9150666016837537234984) (lf 1237015) (lf 1237015)) (node (lf 11953940565910645915652) (lf 936856487451033668) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 68727060930661) (lf 3244397)) (node (node (lf 1826967) (lf 8265123235300205346880) (lf 1826967) (lf 1826967)) (node (lf 50033483997203) (lf 7969660047360073564168) (lf 50033483997203) (lf 50033483997203)) (lf 16712130803) (lf 14362894422))) (node (node (node (lf 13221568645) (lf 85767544340504) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260750) (lf 105012488142856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398294557) (lf 7674728338052042227762) (lf 51133398294557) (lf 51133398294557)) (lf 1958079)) (node (node (lf 9731956875) (lf 9297942725255005323292) (lf 9731956875) (lf 9731956875)) (node (lf 94905178124558541550600218) (lf 1044940128051331110) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1876165) (lf 3350935)) (node (node (lf 1269787) (lf 123156980039726) (lf 1269787) (lf 1269787)) (node (lf 12175328519691862294538) (lf 1004423676470984774) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16040911023) (lf 3383707)) (node (node (lf 12953329809) (lf 15033172052) (lf 12953329809) (lf 12953329809)) (node (lf 48933972369477) (lf 8117513223126915891208) (lf 48933972369477) (lf 48933972369477)) (lf 8658034793) (lf 1117015865977405536))) (node (node (node (lf 11208417415) (lf 1008901980485435416) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 1004413776973873164) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 7674737355146901635140) (lf 1826911) (lf 1826911)) (lf 17248952545)) (node (node (lf 114909770817673) (lf 136349911810076) (lf 114909770817673) (lf 114909770817673)) (node (lf 12953559197) (lf 972882534281707562) (lf 12953559197) (lf 12953559197)) (lf 1908841) (lf 3293515)) (node (node (lf 33537051025421) (lf 123157516910646) (lf 33537051025421) (lf 33537051025421)) (node (lf 114362766885004) (lf 1099000918181838922) (lf 114362766885004) (lf 114362766885004)) (lf 140753663541456) (lf 136352529055768)) (node (node (lf 100617059377319) (lf 1117005965339295822) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327135043605) (lf 7969903243938975268876) (lf 64327135043605) (lf 64327135043605)) (lf 8255332443) (lf 8855139796094808195088))) (node (node (node (lf 92368641532036) (lf 1116994970222805016) (lf 92368641532036) (lf 92368641532036)) (node (lf 958525) (lf 846758098034458644) (lf 958525) (lf 958525)) (node (lf 123709890961617) (lf 1044942872938086468) (lf 123709890961617) (lf 123709890961617)) (lf 3244301)) (node (node (lf 12013756563) (lf 8264961092519480180776) (lf 12013756563) (lf 12013756563)) (node (lf 1153027620231151776) (lf 1098976173398417458) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1080992019110461608) (lf 3440993)) (node (node (lf 8117414157133615939724) (lf 9298239979323086733370) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 53331750412305) (lf 1004423677678944344) (lf 53331750412305) (lf 53331750412305)) (lf 68727597867123) (lf 963877534855512118)) (node (node (lf 57727112241161) (lf 9150593984532266614870) (lf 57727112241161) (lf 57727112241161)) (node (lf 48934106603545) (lf 846758101054357524) (lf 48934106603545) (lf 48934106603545)) (lf 68727329235005) (lf 102264245534736)))) (node (node (node (node (lf 1597575) (lf 8855401004873196158992) (lf 1597575) (lf 1597575)) (node (lf 1400973) (lf 1004406080123928584) (lf 1400973) (lf 1400973)) (node (lf 121510733439131) (lf 7674728331454972461094) (lf 121510733439131) (lf 121510733439131)) (lf 2105591)) (node (node (lf 10537279629) (lf 1008926169741606936) (lf 10537279629) (lf 10537279629)) (node (lf 8120623129) (lf 860290894061338662) (lf 8120623129) (lf 8120623129)) (lf 1876069) (lf 3309867)) (node (node (lf 12282159251) (lf 100067235512366) (lf 12282159251) (lf 12282159251)) (node (lf 12027736546106338197510) (lf 1004423676336767044) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1639378441399517284) (lf 3457393)) (node (node (lf 1318945) (lf 9298167925027583557696) (lf 1318945) (lf 1318945)) (node (lf 102157552558725185994768402) (lf 7969759126551875895304) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16577880279) (lf 16644595832))) (node (node (node (lf 13221666949) (lf 1116978477548142616) (lf 13221666949) (lf 13221666949)) (node (lf 7583686697) (lf 1004384090159480844) (lf 7583686697) (lf 7583686697)) (node (lf 68725987057693) (lf 9002947954557074407474) (lf 68725987057693) (lf 68725987057693)) (lf 8658067569)) (node (node (lf 11745222795) (lf 8855274910680699322396) (lf 11745222795) (lf 11745222795)) (node (lf 1548349) (lf 1098983323579875366) (lf 1548349) (lf 1548349)) (lf 7047274535) (lf 3227973)) (node (node (lf 3959644179) (lf 8265069182209072152622) (lf 3959644179) (lf 3959644179)) (node (lf 14027415749) (lf 122608834936902) (lf 14027415749) (lf 14027415749)) (lf 62129856946281) (lf 1597475)) (node (node (lf 352291) (lf 119861129461846) (lf 352291) (lf 352291)) (node (lf 64327672045651) (lf 9002983960264349253640) (lf 64327672045651) (lf 64327672045651)) (lf 141303956283625) (lf 783705503086870544))) (node (node (node (lf 22541666230281) (lf 837769590141796376) (lf 22541666230281) (lf 22541666230281)) (node (lf 102266796662930) (lf 1004421473555382284) (lf 102266796662930) (lf 102266796662930)) (node (lf 778319) (lf 7969930296323065118788) (lf 778319) (lf 778319)) (lf 3187075)) (node (node (lf 936836693155233932) (lf 1008892084881096732) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1135012671898730652) (lf 1044957720505810986) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 13282160193960349040680) (lf 3162451)) (node (node (lf 85835946946058649289785356) (lf 1116992771199762486) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 44535523139655) (lf 1004423677142073424) (lf 44535523139655) (lf 44535523139655)) (lf 7852679251) (lf 981891931620196380)) (node (node (lf 127005875314855) (lf 1008923970718318676) (lf 127005875314855) (lf 127005875314855)) (node (lf 103367511432038939215151174) (lf 9002758786880050085908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16980599003) (lf 7084306408210998558736))) (node (node (node (lf 5033271307) (lf 1080969471201902616) (lf 5033271307) (lf 5033271307)) (node (lf 1499191) (lf 882810540257738772) (lf 1499191) (lf 1499191)) (node (lf 9445746397715736690848) (lf 972886378411655238) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3375385)) (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 1004413780195098684) (lf 581699) (lf 581699)) (lf 1925227) (lf 3162467)) (node (node (lf 221207) (lf 123158187999296) (lf 221207) (lf 221207)) (node (lf 1513271053890756624) (lf 1098997069152944216) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 8389566549) (lf 13087752250)) (node (node (lf 7046766601) (lf 9298167939321234718810) (lf 7046766601) (lf 7046766601)) (node (lf 66526963769429) (lf 7969876226739257507860) (lf 66526963769429) (lf 66526963769429)) (lf 114852565098911132447113276) (lf 864770298930003984))))))
set_option maxRecDepth 524288 in
private def p18891 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b62357c7370d5d1c1e38e87228ddf1c7437746eb8e3a1baa369c7250da51a9e39286a68cef1c9433b46dd8e561b72352c72b0d491bfe39486fe8cbb1ca432e46df8e521b7a30dc73d0c351c1639c861a8e071cec30d44878e06121a380c701090d1bfe37f84868d1f1c1c243468d8e0a121a0c0c68d03011a2e34781808cd31a2c0c040118cd20042331c6630021197632e80108d0b069422c84730dea1cc4342813b02c61cbc2ea85fb0de61cdc3578273056b0b8415a42b785c20ada1efc45d07bd0f8622e83e086cb117c1b2433786020cda1d1c303074511c622c847088db1164236446f88b211ba18cc3050631043e231810e80df080403742f983760be2698c2e91a6134de1858d3699ff06b467f4d0d8a1234321d9c5710765335617f8cd4822b0bb408a44af895e32a211ac2ed04690dc623383708847118c211433d86120cf21b7c46706dd0a261758288851b0bac14642bd85d20af21d6c30b07590cb6183832c87df11941f743ed88ca0fb21f5c46507d50a1e175828685170bac145432b860e0caa193c307064d0ca6183832887630c2c1d843e788ca0f9a1f4c46507d10bd617382f485e70b9c179447b88c211ea215c4630855109e2318426884b118c212442988c610a223ec46108f90cbe183832e87570c2c1d54d47896a33d216dc1b305b532c62328cb099730bac65c4d458dee1a0639386808dd31bec3744c9b8a5e154a605c14702e12ffe0f181e5002612240e3432f80b6134c19740bf818202fc01243c799d6264a18ac2fd06290ab60a78c9a853b0a741dc83cf07962ff214ec29d078e0f0c5ff429d98160f5c6334297853a0a5c422829911e50a5e1568296853b21e44a7829d11fd0ebe18583ae9a8704ec0b14c69878e31a26a0c64507fe10f44c98d3f834a1bf40b186898d721a2220dc1410bb20e3c20d447588b211d218cc0370631226e26484f887eb100c1ff83f51135266629585290939264e22c81a5087a11c24c6c98d13260e3c4cc4c8d980a31cc1dd8c6a98eb305c63a83c5191934f630f86270c1d0ebe2b880fb075d34ee1848513093934e624a801f03d10ae617482b880df00d4027806e992f227464b838f13ed34de07883b09a6b006400f806e9a671194230840c8757118c23283aa89a31344266863a926309144984d318bc20ae266dc64b19b534be18583ae852f218c14b88789a5b12f402384e100ce34ae387866f8de219ba694c307098e0caa693c4c903c90aee17482ba9a4b0ba42f082ba9a4718f42bd85fa9a4306c404f80de84730bb411c4d1585ce06cc17947e39a2a346a3efc4a509c11f763ee87df04861f8a68fc2351a3b14dc299849c880f0f74203431185fa0c4268dc1bf00fa083a5e2c3fd07f6272a32dc13302562f1217cc65b05f1346625283149a2f0a2c0f54d158da219ca689c63f0bf5344617485690ada0af236bc3010a121b5c6864d0f805e0c5a686c1bf0106083a18bc4a9062d1a66254850505fa06fc03e802f041e1a6418b46c38de21b0a685c4b70082071a5e0c4b50b112ede306858a8cfb1adc33e4bad976e2f041e18bac9a13124424985ec9947134c6514d07820e058a682c64f0c25340e32d81bb05ed0b6e16d8d018c9e0bda67fc4590c8e0dec2394cfd836e0bda67dc07d19991b8e25386e299f3339c324863a99ef0c1c2338465065d038e041820c81bb038c0c380dc99eb00f40e347e7847e09243f343b381f60eca679c02d0626018c678c66b0d7933be016802917a133b6016831284bb0094652825d05151a8639b86a099d71bd4674c7310d09339e2ee85db09393396285853a99c70b9c32a82f899c30b9c17c4cdf8176037266ec03901d6009266dc5290c7533660dd82f899af15c407d826282f702ec0db80d882f305e40c1817a998f121c663851e99ab130c02583208cd71cac3354cd38a5e155a2e7c5031965172e2e7861f0b95334601e8112999f17cc28f4ccd8052032c0474ccb85620992664c487198f1c4c39486fe998b1514661c5030a353306282851a997f00d40384cbd8626147c65dc6bf0e2f1c9438b4cb582aa043234cccb50d3132e62d38127051532de064808e996b1ca435d4cb38a8e146a658c5a7024e0faa2adc5bb0b7e18ea2aac3830a4314b42ab451d830e061411c862f051904562978238821f177c2134077822a005c087407580ee004c03a447f88c211fa240c52109021472076c5550c42156a075c0ed01d6067211bc2ed046d185e233853906e1185630a861d0c2d32b6004800319591b3637886cc8d9f12dc182802706311b1e39486ce8cbf197c36346d18e521a62364c6c90da132be00380030a0a0832371c5f50a3d199633286e28e17002400084bd063d1986330870a8d9319843644cad8a060cd236bc3350cce1a7a349c72b0d2508ce17682328ccf199c36b4cab8d261cac34d46918e521a42654c30506311a76392869c994f04840928024994b048c08f802485ef0b9c17b4ca380b607a24a9c6af0e6e1cb22c8c06b00da00922c5c591091a162a434c86912a62186155829510c1254e434895305262202434c2a5051e0a8c434489d88020ffc1f9889c994303bc2b68262993f06140c68176993b061c0c781769937189430e82170575326615182a50ead1fae121824d0fd5325e64b83ff07ea27ca64bc9fd07e627d264ac0390225) (ReplayFast.packedGroup 6 0x290607d857104cd12be01f84ae808301044b3c4b7195109be0208ca880f3375403c8027038a09bc520802f154509be17482eb04462a7c1378a6f1b4609a454d407980f2259c5374a13894232ca4b3c2e905d609ac13c896684df0ba4175827b04de259e55f8a9b041715b4130407980f22afc17582e91b4609b454d407985d20bb4105807702aa259c54c821f1482024c03c807f1bcd259e0aa88bb0156290245dc07d0125082e55d8a130cf61c6c33986d1153e0bac1748da315360b9c45d8a41043e2a6415985051a1a082c5548de91bd62acc2fc8967048612026f5c16d00ed37a631686250692184a45dca9f05d60ba46d18a9b11762acc55b8a9900ee114c01e84b505d20bb42c78497043600840884d1b8bde163a55bc2b3155f141468d48bb811a18b4174862503120644175842d02ba17e40bb8613117609644604a138cf61c6c01e84b505d20b9c10e8abb1532141450982df0bde2abc28f4a1385ba162c01e84b5043a2a6433986d10446290403e8abb0a0a083433d871b1426146c557c4a9154732a45514a139baa06640c482e70486151c1228ab7040a170c50980d9155e04cc3e24de79552144c10d4de5807e357a6f1c4ad0b19378625e80470641377e25e87de9bbb00fc6544ddb89660c6269bc56b1a6d37566ea8a9b1bb609b455f4ddb9baa2a6c6a3826b14dd376601a8dd7896a071a6eac2e905d6098412f848d002e071a6e9c2eb05da013c0f14da5830e063c6d24dd1858a0b2c4b149ab9ba2374c4d58379101d374e1bd83751019374640889ad06ee27221d3c49306560e9c1f74dcf8ca213cc2a94dcd8baa17f26cac025017e36526e5c237047208540ed849c9b93187c31785529b8f10c42e98641034a35941668d9a9b4f06b40578da708e937160a985eb084d36763208d9c9b8702dc05c8024856b04ec2ea82b488f7113432682d30c2506d60da847a9b830b5c17b4dbf836e338a6dec43f02c91f9e3f3860099bb021466e49af935e2732649c37511a916ce2dc85b3192536ee4448bc513810ffe1ff888c9b73049c1f748418862210207cc3f907f6223207ac0f901ea06726dbc40113750ffe1ff88849b6b005400d80729b67051c15d4db190120ddc4c349af86ea26ba6d7c53901860dba6d6c81306ee26ba6d5c4530c2534c60a38d3089fb15b42c644fb89f6122427e4d25828e349239cc45907f6046c39c84748adf15bc0a6825e9b1f14e46c7456f99ae15bc1304d13820206840b149739a26058a2e8c5d112e6260a2b7c56f084d36a608f82869b4f0d8c36dc6db0df1369605581709b3f10ec0d58d9e9b4703bc12f4da1824e0fb26cfc4011b3b11c46cdc7e70bf5250605780ad1281109618583090849363e061823892e70b5c17945d191ae204c2e889cd13060be40d189ed0882363c4b94d9984ba12724b8c5d50ba625c26c8cce11b1b187c3108d8c9b1f09146b089449a271a1c359497393da25cc2bf8107027617540b187351a2517466c785d1119223ac3ec8d6119ff091445a45d19026363c4e68d91126210fc67f86f50e3a33a437b86ad034a17426cbc7350bf51a1621f86849b1f363c46b4d95842608da6c7c8131b1e27326c9c2e10d5e19a415a811704ae0a2a6c7c43f0c820dec6c745d18422263c2bf81071a0e344c09b85d1057a095c13e4d8b83ae08d4119862f1b15364616782f29b1f1a144b64d8d83ae08e46c5c19505193626269805b065935861678d609b0f084465ec0c3197936161898d83811e360633d86c49aff198435e4d7d843a08da6bdc7e708e135e60c780e09aef03bc0884d758916125c2c64d73842e35ca6b1c20501d9347e3268d1e9ac3358c10882f70306061c6b04d7384b600920a1c143028a1642692c2111a490ade09d82b69ae3050c0a28024856f0b1c15b4d01836e34026b7c67b0e3535b61018d469ad7167c31d4d698cb20bda6b3c5670b19359621f864108e5358e108861d0c420aec0c78d509ac3354431482ba856f175415b4d5f896632a26aec6610e29356e326844d19b53566652828c9aaf02d41b24d558bd610aa04ec09d012e00926a9c0bb1aa3084411b4d4f867a0d5a39ac6890e69353605d8d209a97013c0f34d498992079a68fc1b508a211f268cc10302c533ce05d823699db00d40e34cdb83720e2423e4cd9806a1cea667c52f046d32f629c8236992f00d40394c8d8cca1b023f3c71d0de90be617382f88e7b1b0c346473b8962071a39cc6690de51cde0c087028e6314bc11a46b58d6a1bf2397c0fb0ae2099212ec2eb04b91cae17e8cbc8e530fd464b472785da347a392c2fd19e51c8e14e8c8c894f129c667441b88b6106a390c02d1a311bee2ee8cda8daf020c36b46f184961f9a18bc2fd062d1ae617e8cec81c71424071451d8312147235bc65719b1082e0df820a841f06fc107420d837e0832239c45908e50c8617f832083ab06f40ea41d1837a07420e9c1bd03a5073e0de81ce866b0c0419a422f85ca08ba189c2fd06250c3e17e830e87430c0c1d0431f85fe0c7a1cfc303073d0d8e22f83628d171ae434546b58d721ad20c0c6fb03011a1e37d868680231adc00846ab8d6e1aaa33dc6b70cf519c635b86708cf31bc433c471f8e421c7a36dc7210db51ab639386ac8e3b1cc439746ed8e621bb2372c7310dc91ac639886b08cd31cdc33446d98e6e)) (q (ReplayFast.packedGroup 6 0x2de439488949aff2e3458b862308c218c45bc85c5079e225644b83f9112933262f98b8a995b062c0c980ab02ed20de2308463106d324e232846315292ce6232846308ce0c9c194849100360cf2449cb3900ed20e641c8893113e10fc4504893886610e4453483791262254219883697ff10445bc4b898ada163a5b2cce110d12d865708af2967318ac3118b3896bb171c2084b53851a09825a7c40b16f12d0e1eb83c5171a2cf65688b6e96730b743094b2d8cee198a58bc465110d2c2e027807295db08a40e94aa988ca118c5544ae181de3342568c56b07552aa607883ac952b0c2c1d94a7988c211942d4841094d701441944a678c8218020dac64d08a206d246ec43111b9232e2f581530575210664988ca907320e4420883a94c719442e64a55894a0e3429e830f14a335fc26f4a4583fa2afa51ec65319b5207640e8820946f012c0e94a3399922a7a515c5df084528a60658094944b03245654a1d8826166c205433580fe140c19a4a178b4e36e2506c1d304a61a9c34a481785d20b9c0b788168fbb03a43ee48178c1a0b7a3eec56507451c5609680668e17141428f46d789c61b2c36b8a9514d6088c13a8b0a8daf138c13c8a3d044609dc53c46cb85d20bac105466b808a04ac03044e385d20bac6d1425184520942253c3c5062911f628284a686f301fc20b833686df12f402384df00ca0de418f42678a8a137a0ccc54b09bd01e603c8df109c6066436786f083331b2c2718dff00f21b5c0cc802d095228cc6f3821f142e380c2a385051439066636b86cb1bfe01e45548637033218940c4866b04ce0d241a3834308fa2c5c1b7855101c226aa335cdff03320624590834d01c219aa133c6d70d9637fc03c8aa90c6e066431281890e2a1c2c587826714491c566ff8637033218940c48b131452099e1a6855104ce038438a87dc8e171b2c28184bd0dae138c3648267069a288425081fd0a8e2872133c1990312038438a8267043e2b42364c35f195a1b2438546d79be201e2365c4e300f237c436586d68de31bc4016802914991bc6510802f14191b5e5338029146d1b2e0018dff00f22aa436b834d068e2d945a98b89167a0d7c38586cb0da60cd4284821f15c11b5e03c8df1164a00b451b44e38de2138c36b8b2500f237c46ff8637033218940c4834d0aa22d940708b89146e152c0688aec8daf138c36b86f101461c5631b86251bfe154c03c8df10cd6151c38a8aed0a0a140c6fc834d068e2d0c0688a288cd737fc590866b068e2d3a38ac03b00f237fc25085470a361c5433089671bdd19ae31b80791552066419883710c4a37fc2a98b21167228cc1a68b610a920d7c068881689c71b5c0f686f11bfe01e45548637033218940c48df101b2154c2718b21167228cc5c48a63008e0324576854916c20cfc5a7807f011e19d4335806489c718dc3128dff00f2154c0cc81891be203640f684e314a214142818a450a8e28aa522ca451baa2952515c0791be22bb406480cd144228ac19f8a2895db0bac1738807051e1fc2271c6370c4a37fc2a981990312036403c8aa9164a2cf451b8a67097a011c06480650cda19c433b871109c6152c5b2833f16a62b2e03f808e89c70bac17384e3100e0a6c3f84a51942601e46f881ed15521c6438a86790cc2294457684a10a8e2c0403c8aa9144a2b2c0648dd5011e01fc5964a51894229442a38b01897a137a576c7150cc21c6433c87130da201e403e820d011e12840f682eb05ce151c12080c912a2379c14a84dc9433286438c4ab79bd21c5250ec4df1aba146a50cc6791bd91f7606887dc91fb2adc34f867911751b5e03c82ed05d62ffa133c07904ce374c6ff8aa90c6e189405182230aa623f45128a21143228741a68347056628ac514835f0dad23f647e8ae9069a1f740688aec91fb0ba45808b2515fa07f42a382b311f92c0631682e90c4a0d341a886130fba03445b28b0116ba151c15985f912ed1f7617682e703fa1f72378c0791be20c346ff80791be61bc45198de706261af43308e0309be151c51b46f180f20bac1768e010de20c346ff8df30d721af43308e0905d60b9c7058df509c9382e03c8aa90a8e2cf2704c6f1061a37fc6f986b90d7a1984362867105da0b9c02384bd00ca137c702c24515bb093449646f180f20c346ff8df30d721afc38b86c50ce21aec3688aa916721bc456e8047037e381403280c901a2298c5b0834317122d3c28280e31c0f091428d4e0580f2380e17582ed1c0307b45ff4853848a09344294dff80f20bac17682031a4d37f62e184f49bf701f403f8df9958e37545894df7805a0c5467880649beb16a44344def95522c3c25e81ed1be6137c2a38b248de32aa459c8df11466011c016819903120bb41738dd5169e2e2428183130d8a1afc3388717043e146c53180d90de237ba6f9cdf3164212a45c44df3894212945924df18402374a086c16f021937be064806484cf0ba417582ed03c6079400e8266810b021410d4ded80fa023a6f4c66109bd379e55482eb05da12e425e81eb009e28926eac2e905da3436289808904352afe2a384de9577141437f42678926099a4f9c40513e527f61fd89fc903b0ff4202881c904320843e783fb104d2ace3e0829b0f892aa617582ed1547134c02d81ea953f151428d4a9b8106142419b4a9988ee102a537c2e905d6) (q (ReplayFast.packedGroup 6 0x2d1406f80cd04cd0e7605984a115520ccc1ce803f807e259a1cec50300fe0c0431a86230aa602cc250846506262c6c4f1855f0a8e32cc38986c70dfe0cdc3d2838f0f590cce281807f04df118423186c50d7e19ec38b80930a3e05542f7845484cf206c411838f103d07de59f832f157907060b7846108c6368a07ccd81062500460078a85002203e4540802f0166129418986bf0e2e173c54940f9869602cc31a862308ce2a1c1af8a930aa215144d64011950a003c0598a83002203e45408a9308ce11941978a7114d6284402281f700520eb454481bd00fe0c044e284a10a060704384826706962a1a0e0c65d073a1bfa07cc00f150a0044233846515060cbc53881bd060202cc4e284a5005e0c4c3618a930a06070434685ef0aba0eac544839501f1070635f8717094a140c2a3851881f32a14059846708ca2a0c1978a71037a271401784a5062a1b0c180868d0aba1afc38b86bd0cc2151c28c84db0aee16a45e08a9680232a0c0088a8114d6284404680b30c6a066c311818b08c60d2c54380db15261544065854510450046059807f094a00bc18986bb0d8e1e9c19b400f811a02cc0c5819304de00445478a8502e6003c07c8a97151e2a04046818b032605cc1f881c1152e2a3c54083d1063f118c4da41c1938a0f44251802f062a1b0438386c50cf61aec32f807f06022824232845708c6105c20c8a8906160ecc53a81c10ac223842d585ad0dfe141c19987030dd2236c1ef83e100920c7a46dc46108ca119c4ec843311b527162328467097e12f453889a9865e2a0a470c5610b0210e404940f9952e2a3c54083d10166188c230863108c62a342e285af01f227a2007ca97001e02ca07cc9ed08662382007c4a301f22a242af83bf13522a0c25e800e9353119423383270972003e00787a78a062a4a36ac46308ce0d7c4d440f988ca118c6e9401184de004436a87a7162e2aa431186310b8a03e42318b6b082e271a3d3c01104de1b545548a7908c2119423189c517022dcc1da87a6938b02cc315862308c616bc5b583bf082e183c4f58b7c8dab02cc5ab89c50daa16bc6998b4a938b188c23084650c62102c2e246d581f22c5c5a540f988c211944e580f9138919962328467097e12f4555832f165d0de61cd831d0cb9003e20b830106f21b5433386650d1a003c1d149e388ca119c25f84bd13af2a941978b1093a7011c25e84a508c2119c52a80c51bed23f6232846715620cbc59a47a7882e27941fc89dc8d1f11942338ac1065e2d02008c26f0022009c0178967163d00465c38aa916da157c05989c309462d3403f83010c4611943188463170a140c58b85c516ee0ee42d789e313d21e9c1cd83dd0d1e23f400849c388ca119c25f84bd13632ad41978b3691fb2cdc468c04308ca119c1944895877a0ed440ccb1716391ca623089b68ddf02341ac426f811a0d64259826e8dc3198426d46d38ada0ff6077826482d7118423289c106ea270a059c0b302d62c8c25989ef02d62c8c05987291bb604ac51a416b81662b445b7816b077a2e0c5a18a91007a044403b80ef02aa05b40b78af314ca2c1c5c5802f09520c4c47e86c515be19ec6dc86e1012505ae394846108ca102c4d989b707f62de2059cb3d016605ac5918b8d0c56188c230846507fa0d441a686d287fb18c431183f10b8a1ca42308bc481671ca431184610c622c5c5bc85c5178a2e340b58b230dde02cc58b8b790c62188c2e289f307fa2d44315846108ca0d1419f86d397062d8c5c5860f08d617cc4fc43fd94d62cec3698b830e521194233834b16c60d7c4eb83fd13a51b4e182846508c6105c3698b6e901b105c46840b3962e02cc5a8816b1646188c3188b790b8a0cfc51a8a650e52066c230846503162d8c06d80cb103902ce51a880d01662e0c58b872916f227cc0968417112902ce0b580b2901b203451a8a650dde066c0c58b6301b6032c31a862308c220641ba855110350eb62328463075a0eac00e849319ed20360b58b23101a2e34315862308ce0d2c5c58b830c1e17cc4d8480d946a29940cd818b08ce2d8c06d80cb10191bbe5c6846108ca1bbc54883cf169d1bbe5c6846108ca2aa45b783b9169d05ae5c68de702d5110e311846108ca18c45ae416b888600c4548802f14ca2e3413b816b13f9110e5c6827908851b8603f8b5088871b845488b8d09560c5436086ef0af633245c18bff13ea110a5ffc5a90e521184232840517fd33265c6807702de2c1c1388af316c303bc01e81108dc32a445c686e10abe12ac18a86c10e0e16046648b83171617d4583816f00ed27f61368b6093eb055403b46e1971a119423186e116dd27ce394862308c21194318846316f217144f989fd13e927ce230846508c60ff44f946e186161b4e1d98af3155209cc54843178a061b8433286d30d820cdc00183169bd3014467b4de787ae0f0c44ac895152127ae2f989ea9ba70eb41d58017091a32a20b5c16b160d29ae232846714d527be6ee8a9091c7118423188e313d610cc4f749438486250a6dcc46308ce144e04485130679368e30684549aff15b413248418aa221024d7c9af13951ca63948b3d96f22c5e230846508151ca658b8b3d0c620fc431185cd0e512c5e1f886230c6235fc2e28a910e5222565548b6e81670d2c59140b1816202cc32e4729962e11842328463081a) (ReplayFast.packedGroup 6 0x17dc5348223161100465308b850bea088c582400f8012001c05986350c56188c0c581930aa600440078a61170a088c10f854705ee2c1415d89a3058225da008c6350336188c0c584631402151c5348223043e0bdc11b89431335003e00785470a9629a45b3834315520042007c62308c2062c0078dc113460a8c455400f801e23b2008cb55082e2dc2004ca8f1526001c51f80b30c6a18ac0cd86230316088c10f80a314fa184c11b855305ee17e42a389a3129209044154007800e02cc0138009002236e453984a1068a2a0401781f70625004600480071b7229cc0138a8f00222a5c1ca847d15021c6425b833f063219e45438cfb1421004605980270012001c6dc8a73151e023431a819b0c46062c5688a8900222a0419f8ddb0aa22a1c50880db0a8a032c1334011896a14144e284a1005e0eac395855d1a35002605980270942001c6dc803f00122aa41bc826f0166001c013803f00120de40088aa91b720cdc0cc83b715a90666250802f06261af433086c10e0e36e40cc8ae50b5e16041cd84830a2a136a1cdc4a1005e0c4c35f87171b720d0454f8ad2866f02cc01384a1005e001c01f800900220c4c35f87170d8a19ec35d86d105fa0de41f8842d1b72188c22b863108c606fc03e850503320cdc557808f0e5622ec28d86ff0b8a0b84158897102760b1c0d1853f0a8612ec0b186890c350de655484a11b7212142ae8379005e0c4c35d86d10736157c2b2819915f62b940778ccb155d0e6e250802f06261afc38b8a9f06822d62008caa900220e6c6dc855f03322c5c5c04379955218ac0c98b1b0abe15945958aeb03820aec3694011955212846dc801104df2b244f18b1b037e14141818a3306822c62008cdb904de2b6453c801084df0bf455484a11b7206fc2828b1716d606645c083c31a1e1aec37f84bf097a23f20ccc08d033107de282807d005e09ba008c4a1011a00440cc8ae480232aa456a82fd08c2118c1e18d0f0d821c1c2c085ef0bea11540b78ac4801300fc05984a11b720de40048adb15920bf45548ad5077a343c36086bd0e0e19840fb855f002107de6dc80b315ca351c0f68ddf16722b32008c5f30b0100260df803f016612846dc8aa9073a0eb40fb8b1b06060044389800883ef02cc01f8aa9073a0eb428284a105fa00bc0fb83ab0aba0ee45b983bd0aca1a6457d82b107f90ee625a88930b1d0eb66dc80b30c7218d40cd81970c62118c23384b9097e12f434784b51126163c24b856d067a006c67b8aa7046e345a1d5c02f05fa14140df84870dfe331c33b86bb1176110468741f7837e00f4059846308ce270c5c384b51126163c2ae8497090e0cf433b802103ed0e7628281bf09420e7417e839513862db41e1855f0e7a343a1cec505037e128458d89e3073a2c7a1bcc03f14f20de21cec3030be6157c66343799b7202cc1bc85af15b22c745bb839585fa0f4423e8cbb1a1d0de66dc80b306f22b6458e8b81005e14142d484a10e560cdc2f7855d17810de62dc80b2866f14140df84a105fa0c4c35d86bf0dfe1c5c26c851a804f02cc549803d004e127c2528ca9164d0cce30982dd00ed06660e08224804f02cc01380071b722b8c0cc8001005e00a45938a39067e2d9c68581ed04022af4066854b045228320ccc0b3000e18d4311833306262c9c19f8551067e2d9c6dc8d0b03da0664387867915c611842338ded018a26aa199c6bd0cc20ccc19f8b67033207b46854199804e0662199c6bd0cc21b1433d8a93007a009c6dc8ae308c6119c593833309c216a419b8b8f096a163424b88bb067a05540108112866f16a41ce8d3316f90cce35d8aa916e20c0c6dc8ae3037e009c231846703da351c5c7855f0dfe13fc19e80210d8a19ec01e81f7996a22ea013c46508ce12fc25e81f68023141436886ff155e15942af82b115d61b4c595400f88662812004cb27159214146594007801e004419980b30c6a188c2a98029005e009c5548379000e2d1c58d8a2d14d60d2c59986c916b1001e36784a1005e0024001800708ca2c544f185030a8e32cc38986c70dfe0cdc1cc839513c1099e232846304cd0de64b38b268667003c0088aa9016618d4311863106660de42ba855316aa2dc42af8b1716fa17142d783b907562c9c1a589f10a962d9a1d5c5af00fe128c0c583150d8a1b0435e867b0e0e198404780930b020e7406282cd048e17421cec46508ce16bc3ef8ddf097e07da1cdcb1716d50de631a86230aa6003c0088333155202cc311818b0c622dc45c781c116120bdc1bc854b16ce0d2c5938b1716fa17341db82f10b72263a1cbc0c91b090de6232846307550cce008800f016618d43118553073a2aa41d683790a8e0cca1bcc503094211842338cb30e3219e456580c5019a0e345ac43338a0601fc18084a108c211942318cb306661c4c38c87170d8e19e419a83371596024c06680c902aa11542f78397062a1e944f0839907360de466386630972278c0218cf706962cc21cbc4a108ca0e3c1cb83950f5a198c6638043097212fc25e8cf70d1e289c55382011a8d0eb6554862308ca062c2318b4716ae151c0e082f715fe0eae178898c873b18d4311855301661284007801115520e745a386650606157c2a383ab06962c541e183150f4a1aec35f86ff0e2e14142408acf0bea087457f43ab811a066c232818b08c6)))) (q (q (ReplayFast.packedGroup 6 0x362235c4831425115e028832a888700bc20cca510625101e1b58318880b12fc26f43f59a3a372a1efc1ab0e71097624d825c87bb12a439543c98062129a0fac1f50cd50eee0178312877300a451443b3894229121d6c3771b4d0eae0d28dbc874f19046cf43a1858a1a12058c3f50161003e219800e873f10146db439d8cb23382181c12306050ad616382b48737178423d439985a634921c8c1a51ac90de617e8d0e81c706fc071436f85ce1ada01bc03715710d960c1818f01bd0d8603e85050419043601e810c806700cc088434b8b4e368219bc1b31b810cce23986db06c90cbe00e8121074d0c86285833c8633132c195430f80aa0672181c1dd05190bfe06880cd172507fe5d980c917b105ae25f81d282b7081466c412f88ce02f40ce412d8ea21272084c5a91b7503fe07f8107020221ea07fc833020a2312058c89d114a22741fb89f6814f0b6468040438a621272007c13d001d00460d28162801f06940b2400781b6062c0c984d7162e029c568800f0022297c5b5800701fe07fc058817309ae001c5bb815b08c6010c19f880d1695010e26b804316b502c631a862308ce135c1a2834b16962df42a8810916b5004600780a715a2036c31a862308ce135c00880b114b62db40038345069607fc5a38b710aa22d64084c35f0a8a2752058c4d701b60f74232800903fe26ca008c0db001e029c26b8011076a0f74216846108ca062c0c98109119e05cc07f80070162277c20b846b14ae0cfc52c410987ba11842328463137e10cc4e04011801e2b4426b8a5b000e04bc007818b085a064c26b8ad114b6001c07f817302b620d2007c0a715a2036c1a8800f068e18d4311846508ce135c1a6855100222d7c5b68b4d170a15141af83dd13b5004608486350c46135c2a8831b08ca119c00883dd082e269c0b58b4482131194231810907ba26fa084c6350c46135c2a8846108c62dc45ac854508d627ea058c46508c60f741da89dc801f2c5c053835116ee0d1c5a58ad116d6105c06d831b068e2d2c1a6800e814f135c00480a7016207fc2528031062a1af433086c50ce21aec2308465021204b40ccc9b307f626da096c65f006207fc2528b1701b628bc0fe89d306de2d6a084c1ff110902c658b8b1d033207fc053812d1445029e1808036809312d42c640438c6a188c23084671082234a01bc037162e2ac201bc4d700862a9400481ff006e04b450a404389ae002426b8319094a036c50582ff04ce1184232845708ce07fc18a86bb0d8a1b0432f86df0cfa1bac0218303061e2ab41ee83a1073e1e544d389c10642158c2eb80b10092029c08484070b6a04f40d281810cd21c0c379836108e50c3e232846306160ecc568830e8607119423180e701ca2ab454a8a9c814f036c23284d713660fc431184610c620f745e28aad15a21712021c4d70632036c25281ff062a1aec32f80ff04ce1184232818b0326118c2168303137e270419084330086011c4678a1502e6029c05080708607036c1ee830315590c6601880088607119423184d706160ecc5688a9d06060022187ca9d060709cc5604037806e07fc1f886230c62135c6af85c513762b042d78ab083ff010426b81ff06062cac1e7844316390c0e1eb83cd08862e020ffc3030082036c5688b1b155a129401883cd16d60c040ff8a2c860701041e283bb103107fe69981ff025616a469641f787920f045b540db89ae002406d804103ee0c3a06dc04109ae002418180db061e0c6417e830301b61c8435e866104ce1184232840d0b5207f43ef431991fa04b60968884861f119423389d6860729ac553830309120804676430389ae37a455383030011099e26b84b9097e12f413380db1bd2002425f84bd04ce036c5538303860209e4347430184023762133c30107e2188c31884d70b9a04cc1334301897a12fc58b88fc83ef0f5c1e2868f15a207da137c0ff0011099e2dc888c83ef11942338aad065e2cca0ccc4d70011036e2328467144e0cbc50a403f837e08a4071400f96b61b5459a400981660024007803b007e271406d84b506a22a042528a9306920d3c5428a870a8a071c0f68ab71989036e01f8a97007e036c05984a3138a003c00486350c460d241a8834f150a2a045498551150e0c04281854503ee1c040cc86e083ef119423381bd0f4629c41af89a88333121c34687170d8614642bc830e81b71194231855f0ac22a2454a8a74807f00246f5800e8023119c5b88b59168e2ccc2a2835f1359003e0048007147e02cc0cb86230c62003c1468a430022171c53685b1002229b45548a5b007a00fc4af8281149203bc089816f04ee292a01fc3c312ce293a008c1c11942292c1348a48801f119c232832f14a629a405986350c46062c3188ce103f6154c2a3800f0402351c2e38a6d0b62245a007c547097a12845548a5b060611942318a0f008e2914384865f064200440078a47131a0bc410e8a4a80232aa452d846307320e444f3400f837e128455d40098c56188c00483330012001c00780b30c6a066c0cb86230c620044146802714c229a452185f30bf229b45258ca1043a292411b8a470aa60a0411485471245009e05580768023004425a858f092615b401e86390c6a066c0cb818b032618c403b8111003a345c11b821f043a05da008c01114da2e3c5c385f904462c32008c0110be6) (ReplayFast.packedGroup 6 0x24ca3f8c24110a91f963f687e50fe11fce3f98ab3055e0a7c3f647f390121f3c14c87f28fb7091448e474b85960b243ed47458e9609043a248678eda09043c648598482248a3f2c2430fc9214e12c82b4905325141228a0290432734122893a903b090443c481382de204a1b6c7c9103a09141b6481d8f922b7449c47c982de1cd63fe873510210fe640e88210a860fe43e447eb90fa090442b47cd9306090449d47bf928a09044ce47a39102090442d45319c0a14c239ac2430fd10da61b48735134209044a347358fd624c21b4c36910511c7e4338245109d1ba6454885b048a1f3a32dc65b10a61f1412187be8cb721fc3e6824110b1150e42b88a3048a1f2a1cfc7c71116091442a43698fd6202212fc3ff0e6a0e7a0ffc369021210440b786210c5e07fc076871f11fa081c0e181c5043a236c16c82cf19c20bfc0c18185030e097c14586e915c21e9c045865b177e0d0419f8bbd17562e4c2a18b9e84bf1e8c00e8cd104be196c5d0826b172d1ba631788cf05161ba44cc465b8192196a4a1c91f01922e7c1148b9a923f2f241148bca91fb1c7c084841102de188417a82ff11fa0bc4489c2ab130523f65d280c9179d1c7e111862105ea236a0ffc369021210440b7854f0e3e07fc17f471f84461c7a460cce110330614146471f86d213bc2a785290a560424208816f0c4218bc17a82ff03fe070c25cc09b11810bfe155881283ff0bfc0ff436986d20424208891309720aac4e6453192720db6120898086d305bc1c683690a6223f41b686210c5e20641678ce10386071410e8183030a022c38f85750ac6091448bc91f053e24ea489c1c50da923f631082f5103123b65018a07087e23aa29ac827105a10fc3ec4531844614c431082f48a6305bc04d80a9071a14c429a862f038a230246dc2ab0546260a0c6c6290c5e0632117c0b5045d208e12c86da82df05bc411868d0a9e358a390c7211111236616189628b8b18dc31a80f30b89208e31084db1045234e10b808a8aef053c2bb48239046121a449c2010519208e4698819855623644c1471f8606097414580430dd3008c13245518a8e31422a6c81912ca0b0c4634543872a2ee229dc4a90aa1142e57082d107f90ece25e83b28973150c2a58549191d05be0b78840843706bc0d281ab106505be1c286eb02de208c0e18ca882df028c1c2816f0dd60d643ca8ce482df028c31084db070a142c23d88db0dd618a438f88230b120d0429d84b9016e05bc1128da50a1a070c08880ef043505be0b7854c8a77236c37586e91126089428687950a75224e283847b0c5e0b7c43488930606096c0e1821d1b86022c01248db90820e1437586290c421c7c41188db0b1a183a470c4cb064d141e0c2850691b71bac28580a70f2a14ec051850d044a183416e80770a9b153446cc4870546234a411c4891045142e285884091a721e41218854919f0c0c12e48c190d21e3c45fc3031b311e3e64c878f05561d2a45bc2c105920b2c460489d82021b6a084c0b107fe0422449c62f051621a22a6c97b10f215344c146f9882218bc37c47df92fe1f7c4e448418146037210dc2250572086a375c0a30dd5208e245853a903f0b2446c481b895212ea40cc2c9058222fa374c4950dd12036406824305920b2c45b480d85920b2c47647a38c6e18a431a86210f451f9e15e82de8fbf090c49b47ad8f1a0b243ae47a78ada2f0202ac05506551e961d484268f4713440f54795898a13341034751830635e21cfc39f13951c060c287008e73254c6e64735880626da395c72f05151c861ba8882874f15fc1d3471f8926125c29d47078e6a348a381c28b0512048c0f34701832a037a37cc41307d91bae1c580dc8cfb110433e46e9893214ea370c13b0586341a050c1b1017a02841c280de8db70ad4163813b12e51b5626284f4808714d402146d388161722237c43d020611bc6a281348d9f113c66d46cd9826151c60841bb8376338a1f3c3eb07ce049419546c986160c1c1f346c1861615c424e451d9b22075c28e46b781de0432347c57d0af6244a346c38b01d91a264e8857d13790636215818d07dd1a162e9813d0cfb17ec335c73502c51996277861a8cc70524225842881272cb404945ab820216aa30dc38701d917de08082cd072210fc37b86f50d0233a409a817f002116ae16685aa8be735ec53343e1823a0f822ebc43f07220b343f344739a7e11ca251c3750356128a2e8c1a1118513862708b008947191c25184748b9f2eec2a38bbc8b8b03dc0ce43db87b610422dac7090d2205f22d7c127051905f62618a3682d306e41c480de82cf059c0be81688b5b041c6a045ab887e0e4467581688b5319041d045818656030411945799302256414c888a8aef052c2c845758aea0aac14a87c08aeb1fcc14987ce8ac7158c155829510cd158e4b082931151157602d81e680d333c40344551808a12ea2a6c57d020a100c60a43ff873e0ffa2a2c54718c5042608489ec8a87321c2a38c888a7f164c08c87368a3319bc34f45158d2e1b3466a450b8712104a283c19501b11386695806489b706dc67040e18b62324204ac38501c1024604a8003012112ee01684ba89b3014469444bb80ca33c435c44b98362028406c44a7817608ca251c6f90e3e1532243c487054a0a8c454448793420aac43f447d846214ea23dc183031e)) (q (ReplayFast.packedGroup 6 0x15842af87d195e2324c5b645f38c8217ca3e7c6590aa51f3621f81a51b391bb60c28ce08dcf1bb437347bd85da14dc31d4327898e0c9a0a8c1510f791f2e16b8d688f8706dc179415382a617ac15c47bf8882365c3e647bd829a00923ddc1531aa9179e22484228bc7026c27c420f8bc6179c24e413f817a3482040c6d10102083c09f865c8b27114c2c947a98c9e0bd23d1cced0912352a3a2c5830b0a010a396c2eb0b3a18ea383c05b0e0d1c8627684e709391c7e2cd85c68e0f134c19546898d1215fc2bd89ba8afb1c1c3d5857d0f751c1e2bf857b0f511c161c385568df315a42b3863a8dd312d42c746b58ca2334a236c641087615fc2ea8d9b08d91ac62cc859709391a3e2408d6f0121133e267863a8c8b1a3c322466b9b1208e429c88e08ccb009405f804f04711916488857f123117f6184830506b11716249858c8b5f12b427a84931bc516b624984f48b3f124c02a459385ba18522b8c6290c3a154a277c0ab02f113a627484ef19cd001e00380b288ff194c23f450d898e13da270c0470a8e12840fe84e083eb00ac0fa43758a1a0dd22aec5271aad0cbe2cf832e8a87169c2d7453589a6157216ac2d51a6114c60f781fb184901ce00b801d00e50ede391829d079a0edc607452b93162314219898886db0db4295893904762602295c23f049224b223ec50705190ffe05d80d887db13340f243b191fe2424157884487430fdc48a4375899a11f21b7c72111150c5e18b87dc86db23bc47f8243120d0da64e083f711110d8e25084a918dd01a635c802d00d10d2e2b883b0863330341e18c00802304f42198010857b25fc15e898084bf0ffc12f888882130fb408441a9835204d215ec37512f1086e12f83ff10f907fe2ea813b033d052e314814b0b8a0af20cfc66b0bf905a6051816882df03c42b9412787221ad415b40a98152203416688a281531f3c126887e8137026c31083370151026e310821b0a62086c093816f01360dbc0cf416f833e1994093c859024e1e8c1b6816f06d204ec16187f110fa16b443d416f90b2049c3a2821b05a60d8c4344127833e14b40b7862f038621a4181831900e207fc09386f906950dbe0e18ca9089a0e1c1ad436d90660904418436990d609044284363833e14ac294809b0c5e08940e181c5042e22fa10dc19f04360dbc054c0a910b10ad6166880a8437067c296816f0c42086c1b1836d114a1f2c41d889110ae0da40d1845f05ca2324453883b059a18a431085230c5e21cc09d85d5056a21946708d9303060614396828b1a461cbc216842710710ad62ea863d0b26096438286b105690db61b182ab13950d8e10d819f0a5a0db43ed888f0a6a0d8c1bb888286c714b441a86410c4218a4291862f07221bcc36c857b0742371c2a180af06c60cc414a82f519c20b3c0c1818510e2217c145872f0855150e31088c910dd14d63208621033e14b40b78dad10ee20fa1b6c2ab06da086c0cf852d02de27446d688d70c8206ac31085ab074203242fb82f508020b3c4b7436d8556204a12ec72f142d086e0b7880904361fac0b7880904361efc157897e843705bc0cf852d1012148c10d825d054a21e2199c04b03a90976291816f033e14b440482ab0437086c3d188b511622504320843f0546261c6d885ab0666032418d88690bee0fc41fd834b1329067e310819f066e0db20cfc16f0c4218bc38f836d05ea338417c82bf059e0b640cf81850516095c397825d0a6a1ba42a186450e0e2174066883d10ea0e8445545358a6a0aac67f88ea8a6b0aac41481010a6a25d43f28a068a6b0914323837b12560e844a5425d84ba14d437487bd0f861f442a1857b0baa10fc6ce45358a6a0aac3ec453585561fec416853511391f362208d188e3f05bc2bac5750f9a0aac14a871e8f9b1ba414987cd12c11f9647686da8e731ce415b47db82de1f1a25cc245126d0fe63ed87e486d302bc056893e813718841fc83690972026c076838712fe12e44138369013603b41c38241126d209e1b484b9013605bc0768387101d1f261118d028a630b6417a436982de12e4298836905f2150a1b4c4b902de0aac1b445318a621f223e7c87f048225223e4c16f09720da43e482f90f9d208e0d0810110451f3e155854286d30da43e782f910511f3e17c8826897318841fc87cf0a5614a431781c3038a12e23e7c62107f21f3a456c37b11151f3e3e7816f0556196a42cc16f10111f6e3ed824d10b11f3e04d816f0c52231c3e786e90f46236c46788fd1159233e3108337107e190443bc3a110ee232616782f4918f02ac46388c9119e026c31488fd85b203b41a78d04919f026c46488cf11b70dcc07648cf811a235c0d585ab13a123264108812918f05bc1b4808d102614b446388b5035622c42d582a31b61231e0b78369013603b43148621069e088c30948b59192090445a48b1929609044d247078c8a217441e8875115604ec21f85d50e0e0eaa42ec24506f620c442883a110b91f3612289248137188404d83f984460bd212ec3f119620fe2054c8b10f99026e12e862f10d20c0c27780a90c5e219c04d425d8a6202a63178869060605bc3e484ef0c5e1d0404dc999013602a412e43b181f60ec2458c2a511530aac43c48099152202415587c491530a8c15287ce8fb71f6c4a847358a621cd2451c8c7048a22c243fc9a3048a) (q (ReplayFast.packedGroup 6 0x1b9621987b28dc70c241858a2a826f1e0c09b84248daf0a4c3ac46cb8d9610e421f87ae8d971d84218875e8d93147436487610eb610c414a875f0ec610940c18ce28d9310e421f87af0ef2109414a818319c61eda33ec59b0d91111e083857f0cf9052622381488bcf0c2418585df0bcd1b0e29c83070612030c1b8469f803e0064038469b8936123c2c741498292109230bc0c30c2d1a665f58bf3082e2fba349cd7f0e5e03dc08744e78b3a0a2c0c28ce282eb122424984e702e918b664683a2824f15240934355871a0d5211fc23f0fd1090647f824111dd16e668683588ac30b446054545920e0914477414f829e234a272c8af0b5223ea271c1a5086611ca23fc051192d11ae0dc847e885315fc200843b0be50f3630e85728797167432485cc8793107422a43978c8210fc39c4395830e188411b43798c5e18842e643178b06161424e42eb85ae3452159c2b30a961512159cc610a9231da070c0e1191d0a6e1bd85a884f719541cb42738372037a129c25318260f2c60d4253879a0f5c648420d805e0c4c35e866109be139425f82530b72309a0b5c2290a0a05ac005820c807f00fc61641cd892e0732138c4a5097e106212ec52f0135094e35e86bf0cc21c5c23584de84a302ec11c41cd842a1c9a0e5c69b0d4a094a0dec1f30a8e12fc25080e704521a6c34986610d4a074426e829b04a106be01487e48323089c1b0418989da1ac20b2c493091a13d20aac1e91a4e014c11b40e983ae08e2072c13b058e0592049c25d1971020e24584970b1d01f603e8041010501f65bd82e905d601f45bf809304162bba049c09304460392049ca5d005e024c56b84a903120554112807905d20b9c16f85ef0e1603a4389418980f222ec078c67301d31b44073c22906c1024e04980e584d22c0a049c2ed05d2343403e8b7f061a088404980e90c1a0d62049c07d16fe0bb41748d0d169201e40de822101ce2a2c28184a901260f245b4856b031206440b9860d0dd1024e17682e91a1a039c54580e50442297415f807d16fe0c3403c83590c1a03a40aa8093039a072c078409385da0ba46868b4900fe00bc17e8079037a024a078c42d05d20bac17682e71236249c48e844f0baa24840d78d9c81d30ba417382de81cf2d2403e8b7f0c5a064440b842916ea34dc5b48417077a0c5a03ec07d07ae2a2c1e88b7507862da40788a6f15de09c41bc407d80fa2b5c0738a8b04f6087458140e789c609b4577407d81ce03a403e8b6881cf2a2c13980e715dd03a615980e914b90ace0788a6f15de0e5434c8b7505660de60868b0281d312a403c869f0e261c6436886c3045232bc18a407d81ce2bbc2b084a900f203a403e831506f229741148caf0da21c4c34f407d8a0a12a417e8079037a1aec35f86d10dfe1c5c34f8a5d00fa0d840e5802f0cb91a7e28286e304462c0a073c50509520bf403c81bd09c629bc36b8a8b16d200bc03e837901ce157c35d865d0da21bfc0e583608d1711946b5466789f2326a2b2c6570e09156605d81688a9b06cc3e5411181d604421e4c2fd0792159439e42d585aa0ae42f2858e82330b8c08c868a87b311c41ec86e50de9142632c82f489b30b643d444678912124c2c743978b3a17321afc491092e0994381433589e603b2193c4eb09e21272137c4f314c5099e2ce828a82eb26642a9408380f20ba417582ed04ce2b1c0ba8083149a1b5c574822315fa0acc140891a810701e41378267158e2c940ba83610d361a4c03c817d161e0c9c5898267158e2c940ba83610da21c4c282863714262c8419a808306ce136219ac267158e2c940ba83610d3e19e46fd808d14421bc465b432784ce2b1c592817506c21b44389869f0cce19e40468505066a284c1ae8b2109b228843788a2484df07c40f98a2102b62c82133c21d15fa09bc1338ae884df1b2c2718b2904f629fa133c21d04d22bf20bac07904522b1a041c4c7040a12c427b84f90ca2155a019c0eb0065012e02580830166152c31a862306e61564137862b0316064c133821f04462c1415d82f702ea1532133c04b010618d431183730ab2066c230818b08ce037c4d5408384ce020c025837306b5099e5c2804b01062c7c254854904ce1afc38b821f19822b6a133c083163e12a435c87ea8107012c1b986350336188c230818b08ce099c1a380df0105099e5a68b85064e2cdc025835f06e618d431184670aae15244d640838aae26aa025cb5f00822c7c1cb80b3094a002401883130d7e1c5c362867b0d761f6c5a6826714c2087c56d80830095099e0208b1f072e02cc252800900620c4c35d86c50cf61afc38b87db0ddd012e0208b1f072e002401887d10166099c25282fd037e142432e86ff11a21f6459b8b870096001a3edc6d100822c7c1cb8009006202cc2528db906862b6c5308b8506c237b41228cc0872f0e5c5c244098b8610221cbc397169a010458f815b146200b425884a90a061ae436286bf0ce21c5c3f88a8f0fb6071c01d83588fb71f6c0f6812b00cd1fc6254815b146200b43ed84b10c6a066c0cb8623031618c467a81ed0406146c25d806704720a34670853d018a0a4c1fc439780822c7c0ad8a31005a36e41a18adb14c22e1403e84a9072d1fae0ad8a308fcb0324270432788ca119c19347dd9b061ae23edc46508ce011402389b08fa3039c07287d08fb3) (ReplayFast.packedGroup 6 0x1e5c0a081a7015a117408d86690cfe04d4082879282631db4094813102560c1c185820d142e017c09b8113003e0064038806500221dfc3a08797015a1174122879d028219a434183330192219c0af854d0eb905060a0813b0f321d740a4840a85c30994071420d85261dc202fc2a300bd02be2ce828c80ff1904238405f80221e3432a88c8802301fc008805f07361dfa02fc05f002300443d0405f8bce01fc6ad805f0226007c00c840f0419017e182807f05c21e642ec8309070e050422d879f060e0c2c50b874d0f3a1d043b886430a4a02bc02f43098f220c141c0807e860b01fc1828309089a0d4a03fc41300fd0b0e1c783e0841b01c4032413785c20b943b540f98362027c1ff401182260c24185878f026e1d5c17c82eb0f6e1d8c32081ab059a10fc08084710dea33a4008820d01f104de089857b05560be43aa82eb0e860b343e685d50ba604da074c0bb01d104de184830b026d08361638d4280ff01fc089c1130e9a0fdc3c941138f2e1e4c1f8867d0e9a100c3cf40f98f121eec3d840e38b3a0a2203fc065060a038c03f82f7040a08046378c2101f231cc13b8113189103e603f830500ca0bdc1008c21040a31bc07180f9022731c410e81bd185d03e6182807f0936312407c82f1022501fe2478019038e0c2403f8065040a320c252820103da038c64285470419044e3c687a9178101fe032807f095212940ad8c8e80ff044c071807f005e123c00c83130d761b1435f86910cf61c5c0478cc3038e019418381ed040a08042a3824518fa05f4612411381c601fc0178065060e31fc18986bb0d8a1a4433d808f022607b41028201191e309c106824502f9044e0628d3500c903e6182811281c7123c00c81c701f2038c3e182c30f190bee5808d5d1981038e03282010446087448f82c301c5044e1998c4881f31a7c03240f18caa33f2032c0f106160c140328c670612317424d8023091e006407c85e70f32105c63684530f261634089872281f303c43cf80650936123c18287a10b1215ec63940f1860a01940788c6f17560c1c62c83331892088c5e981af18e103c617b830500ca2eac1848c5d040630841998c49044608745e98c71185e00a406480f11595038e007876c80cb038c03280f905f60bbc007876d048a14243ce42fb8f1a219c3d682cb05821e841cc877e81f30194071874101f2027c3d6875d1a020b343d040f9891e00640e38355060e0c2c3a0850707d21e5c06e873f05f60c241c28791063a03e45da8b93062201fc5d84311805e023c339867b0cba1b141c9831081f31d0406e838b0f3a0e143c8852507121e6c0f6881b09761294251874c80cb038c2478019038e07b41aa8309174a3134016804701f21d04032866d0cee028c5658bce81f3038c5d2802d0612313406880c9189e2f3c10f8c55185612a428186b907ba1aec055834f0d8e1d7462984391535038e2478019038e07b41aa83090446087407c83b701922f5c5e58bdb0a0612a407186b8876f2ec45c98b9f177a140c01784a90626038e35d86bf0da21c5c70380e281f30edc5c98b9f177a00bc6f684a901f10ede016804700ca19b433b881b17b637b46194355860e0c245d78c7b005a0d54625822317aa31fc064807f09521f721aac307175e00b463f8307061231ec24d850307ba17bc2fa86e919010cce15f82f10f1a0b8e32a82f483d3080c0f442c385461d320d9c4a90347146c65d86b88307189c30e85c88303130c199412d982a0f1464541198b8e045e313861082170fc41db400f8302003c08b878d036e0bcc0db8ce30f3e123c15f80190046042c08c8183034504662be849b091e16246b0811905561d2208cc49b00463584132812d023204ec0d0810117ca09643ba877d0baa18f422341a3852a1d6a0c0c00f014e1e3208ec40b143a0fba08bc2eb0f19003e3c6800f05d61d72072c1b319c5003e3c6800f0e8210b436183070616068c0728d61023a0604161812d0ee61dbc22f80af058a0404170813b0baa058c34186870cd21ccc08b811b1a461ddc3bd859b07dd0b0e24780190efa060e28e81c683030a4c08ec7410d860474057874e823b1d0408e8747025b147417b411d8d8604b46b0811d02761d22096c45f0e9d04766b082e303461d643a4811d03021acc429411d8936123c24c8495060e0c2c08b811d025a0fbc2cd82950ead04de3a987bb0e91039626c878c801f1d043c680e5001d046614a874681cb153436182d71a060c1418480ab06a9017e0d3853e801f1e3424d84990bfa02346b0875d001e0464212818309b217b402f86cb009603942978659026e142439682211a721cc202fc4d90d360b0c3d58769060a0c2c69a875900be2eb2161c6e50f71060e0c18221084504de24784950cb2199a072c1a3026e03943b2824b0f0d04de67486f507221d9c12587b482331f242fe400f85f214740d18d61011a1b0c21282c30d321e043b780af001e13643c5400f88b20e4437a86fd19d2003c15f81830e921e0c09e8118801f0eac00781368d33109428e85a909b21b5c3be42c38a3a068c6b0808d0f0a1de416187b90d92039434186af10a50b0e011830906161b8c16c8c950f5e1d5408082c30d311096182830906e60d4a211c30906161094211818f0c5208da17bc48f0032071a0c1c3090616109421181830c3a0bda1cbc2c7072d))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa43fe823b0fc10da621083558a1e0cf2174c7e106ee2402032c2e900ca02ca19dc1510676022a18cc0a30e0101a609581f900d10c460148cb68577136c3e1861f044611f2135cd3b06ad015e02b805300bd098e131826b181e0f445fe426b877a0efc60242638632305a0fbc59d0b8d07062ea82c70f9901662d68586800f001c02c419d800e100a09bc007026d044e00381128223001c088419b800e1ef2019c0070065065e00386f88327001c396418b800e0d5207ac00701e905b600386fa8217001c26840eb800e0c4206dc00701d502ce003863a80bf001c0ce404b8096017c48783fb1219017e20083a08097211c42483f3109500160068005011d00de249848d09ed007e09e84e280130da41f98401110d001e311818b19c20024003815b0336065c318801f0096017c06c80b3051621a42e180db151a284451f80370266032414787c081b7065c318828b000e056c135842f1436032409587c1051e1f12059c009000e12c431c86350c56066c31180b30846080c0e38013002e079c6a88d7e816700242b6818b000e056c0cd801f0096017c06c81970c46338425886350c620a3411c886904c6005c0e384f30e69017e0048007096218ac0cb81930c6200ec111821f038e29f415d820304d60a341058ae68097007c00480070962056c3158197032618c415f827504d20bc453a856d006e00ec10f81c70576080c5a940379422062c3118ce1033611842328a3f01b20324404880510021f142e183fb03ed007e311818b19c20024003815b00be012c315819b032e118423281930c62118c01e8d6d03820a346bb82b9006e09a41788a1b0166036452480c90ffe1fb43fa8803100a20041f9801e8167056c01e805f009635dc50d846108c60d440b6821f15d62bd422a8ac3005a14142f783dc806f00f46b6805f009635dc0cd8635047218c40cb828d0382351c311818b19c2056c5508ae7050200dc204834f0aae0fe201bca1f0c46062c670819b01b2292c1fc80c909e61fca004c18b032e18c400481c9051a188c230846519c21b4c4344009800e017c025800904f209b413b8037085a2a7435b8aa0806f12c431a819b14e229f410184c9043a071c11b801303cd002600384b10c6a066c560842d0406132454b81c704ea004c5868d7d03cd001e31a819b0166002413c82750216001c01b80db161a088c10e8a6d046e2e3c0d782c31475042e08586310c46171c0cb81c9051a10c2085c00904d609d425a80b3039210d40858ae7085e087456181bd15e9042e02f804b096a18c40cb828d0c6a18ac0c9856d0dd2098c130860d002e0aec0e38219001e081c535810a886b017c0258bb70b1a15b4573443183162d92217cae704462922216c4b1040633d20f4c4c903d110260cd818b014603621dac3b5054e0a8443c43b5908a0a8c47f431f869a155a16bc4c909ed07de18f8a2e80bf017c231846105ae188c0c58ce10a560a8c0fb431f82562a320fbc05f05ae20da02fc05f08c211940fb83c1076a0c7c216840909663774546442d83ee0f04004431f912a07de02f8ad105ae07dc58d83d300ee2a220fbc05f15a212cc0fb8ddd151107de02f8ad1162e07da02fc6230c5610b430782d700be0c7c471405f88c2118c02f8431085e10d4474443188c6118402f88e70876239218fc2d708c2118c18f88dd11bd0c7e2308463087e10e44f242d7886e0b7421b831f087a10d421882d708c2267c15188a6887b10c421b846108c60b5c4cb82a3113d10c618f843708c610ec217843105ba0b5c4cd4431886e0b7418f842f0876118c15188a0863f0c7c21b8431087a0b5c4c882a3113110f616e8436886310c43944437885a32b2212c62f1b9d0eae34383aa850f15fc1434131870e04c42b2430f895a163a02cc059061d0fde1fb81728847072426884c9000d072e0e5836080bb1324263805d0049106e2ef8610845f149c117409381261c1c2a144178c5e18842e3440f85ba05e20c0c5150301100e26484ad0b7e156c37c851105ed0c5e2b684b51afe098400b81d7038d00ae0158714826f132c267401f826e007a007c00f062d05d600781748313003c0c441cd801e0732193c00f064d083e007820e82a3003c0a843ff801e19921fbc00f1ae10fd600784e887d3003c35843e1801e35621e2c00f0e890ede00787208737003c6b94399801e15da0a1c00f0285010e00780428727003c6ca438f801e370a1c5c00f07e90d560078cdc86a7003c68e409d801e0272199c00f13310c7600787268623003c67c430b801e339a184c00f19490c1e0078ca6860b003c2c84025801e009217bc00f09390b862bf843b0bf50a662548724829305241ab41a588020a6200cc1a500310b0e10087a2817f003c05f41ff858e07fa14ec1a508e50a660d0846e850f10e4342420d834a17da0d3c1a10b55057e32085d682930d6c225833c8283113c64e41378dce106a098c33504b904b614482870c3e1bb208dc6010c3217fa089c5bd0b8218ea085c59909a902b614e8723021604b2032c00f0bca17a4390405f886e110421e89fe8047194464d401f8b2a0b0a00cc43d0dc1003e007874c80230e24420400f8022003c6df82a30f19003e17b805f0022126c0118019001e0a643b881d705c10066089801f003201c4032805f060e0c2c09b820d142e04c43bf87410eda) (ReplayFast.packedGroup 6 0x96e0eb8d8e8337003c1f4819a82d7096c133414d83e605aa087c14d021d0b0604f84ca810f021c1b442b58c92118a156c02d07e5083e17a839505e5051630f820e8117051404540539946185c0294267855a0092054c1d9015107ae1c981ea82e3084c05f4033806605c2061ccbd04cd030633580c101860ca2133c2670e0e12242c042a59216139448240bf817e08ca054c2310725029605480a4848f0c3c123881104921ff2148c00b05a9091e12582471301099e65e8707063a167c11941e3867234220b7c235063a08cc3178629017e03bc0b740538a6a078c1f6805306e1097e3f0890706f62412120c2c1117908ee1a588cb0e5d083e313862f0c66111a04cc0990a350676107842a831329042f5834a82ab0c2c3084115802e0992004c1150c36002208ac009070e00240aa84f3022a0554279835e82ab00241c386570aae131466984b10bc5045632b85570a5214841d880150e7501f66868224801301f408a820700120a5c2a1840a80fb055432883370a120b3c16c84c3022a081c03e80ed06e606240ccc1f903de07ec5ce418989d2062414988f511e20b1447c418991ee0a4c42540f781ee108208ac1550ca212142798189015e16744608195022a00720c4c15509e60a420aac15503070f44152848e82ab0e740c381150a120b64167865900fa1214111821d05fe05542a188c1025a10442d0850b0e5e1e9c4a180ad1269055624282ff08b2104c4a140a58e960ad43e9409999760c4a03ec3f10012081c279825e801300246e48a6304c50196052809907c1012e07182968013002417c83b4803b08ec120400984c6015c00e82630ca200240c1845d00c9002613184ed00120ccc2b680e305210026131800900fa13b402b80ea8013098c32880090a9e012c0c1806583260a42025c0650096150c148406584c600242a784ed00ae1234075400984c613b432883a30b920ddc004401d82aa153c00e806482ab13b402b86510d6a0e8c2ab8d270e0611942e440658ca2060c2e48193031206640f2401d8a9e072403c86510b7606740cb806502aa0edc00e8ccf032a0c5c133437780ae19442ab852106ee0cca120c2410fc10d7e01d873a833308540aa400980120662187c7e111fe093448342e985d22412146c42f051905562648154859710bc14442a789620b5a00ecd49003a0d7a075c5bf0b7603ac0cb830e85230a44153426384c60aa627b8908854f211414988f285230a9c148886284c70a9c154888c838307044c282cd11850706165881e829305241e4407380ea028c03940f3804a017e079805e80e7117c03a838900e505d60ba826307aa0f02039c15b1bb2070420980751b7e125c1b681c1082601cc6da8035082e0ffa0e0cdd902b6172c24b84fb00ea0a8405387c304be0bac1678035161614c432281c089d3212c274882e89ef0aac42244e9908616a442644e38a8e31c222fc07508be0ed2222c445147913564428101119913460078454899f02f41ee4199833222121aac3550642064a1dec5050779117e039803508bd132e0d88560898f161407544c38caa167446044b39a5e02b20f0c21503c109ae248848b04d5107e2fc815d0d1d070648588fb120a0704457418d871218dc1a08455031a0f8c20f8470880f0144203441d883a343222fc38f07b90f261e4835a883b054c289435786ae10741ad43b188be0d6a11cc35304710a8615083b083c3078417b44a3885e0f8224bc48500e90196328806485c3190417041cd89160732085c1c9021511b60d087be85ab00b43ee41bf828e0b52040c1bf01010b16162846c84d7125c135423b847608f4123892c81fb15b407e449d9a92004c39d43d3916e0f4a24dc30905150f4e6e8898487830f041e98c6a89330aac4c74495854a0a8c44b448f85462232147c21d0fcd04261f8810882db13cc0b640f7851e0a8c431405f81ee017a246c1ef00f11216375815b0d1911f632885c6852b0a5446b44738452072a20ccd110dd10fae18383ea881301b4182830701ea0fba14ac29511710f5e4e888d70b5225b20bacc7507ae31a4131416d8c9610646e48175081205b4007447181ae034c02f4447888e02ca02bc65102e9013e0e48079009e1d4402b40fd8ad603f20f3c05703cd11be314861288d7286466044658ada0cca085c07902150ea61d780ac85430a9c15082a91101043e1d4810e88c7003c3084461810e054419e43e5800e0f9402f445f888a353a22cc91708b2216a1bbc56b06ed117631786210b91116e1c4846a88b30a54427443d887a255a0fbc65503ed113602b81e282e706c40b944318c0e10c2225c64903250f4e1e9826287af098c1eb8c748887110c4e844478d16168c17b4443911e0a7c4ae4429835610a221ec295139510ee14a886285ff0bfc3e3443799e6188426d40e18b66038220ec41d0a2510d607a8d2e8863182c05943c987920d5a217c5a50b420bda211c25318e10fce0fe83f28843253c149887887eb0fd4309412b826604aa20cc6250c6e154a204c4171b9d04ae0958bf0880715242a843fb8c9218421fcc6270c3a171a1f2c3e506510fce252841887cf129422143dd836e037a157c92d10aa0abc49d43d19152260a1dfc0ef00490ef63f18dec863302bc14b404d809a0c6403843a38c3e18bc2ab43a1890a13fc1d1841506790dde2cd83e68477)) (q (ReplayFast.packedGroup 6 0x4d60d485d10269074e05d8238836702ec1c541a3890a0dbc15182ab057a36fc4d7419b911222b43e34113997e081a04cc811127208f448340919b1e134c6d740318062306c0488c190082066a048c09102b62e6404c81ed03e20a9c5ef409982b62e640208c05183612a404c8bc70192044a04cc1a30082301460d84a906261afc38b8099043e088c6048be317f214141db834f182d068e0208c05005a00c204cc15b1732306c0208c050a920262047c4b1011d06461b38456806300c45cc4113852212ea048c0410a7a306c0c88bc700622e6401480c9180a068c5f1821d17f206445e38c1b095200c45cc80c90a7a044c36286bf0cf61c5c04882cd0901068e254846a8323010460d8191180e140c0188b990a7a06cc602419b83be30120c8cc1b00622e6429e8347180a0266254802d0132141410f8be28063306c0188c0503222f1c0cd821d17f2068c0ad8c190a8e12840f6820117be0bc420287110e1a1aac38b825519860334603833f1811068e25b8cec83372f1c0ad8c190a8e12845f18cc10e261b441b080e7044e0b0c5ef419182b630642a384a1032100c60ad8c19094a066c6048c1b0a8e068c01880d5043e2f8c66087130da21a440a6806f17bd068e0ad8c191836151c0cd8c09094a0c4c04c86bf0a0a140c38b8be3180e120410e8bf90bf20d0460b419b9836056c60c854b094a066c5e380310776026435e84830cc2137c0f680728337056c60c854b094a064610f8be319821c4c3688691029a2f7c0bbc20100e505be02083c082bb15ac19c4159860e0dc20abcd49001100e617382ed0072028c39a40398c6e18942a9815700721cea0abc6370c4a0c7c1e0412d842608c431781c307c103060608dae81e7375404480f2803310041e38018815707ec0fc8ba6814b07c440d408f84060b5a032c4ad1bf900ee27d889b001100be65c832c80030004111821d188a2f346148505005e2e8c01480c91bda19cc33d86d10e36039c1b08a13183a089c1338c42805f0004622821d185214141118bcd02b6310c0de8a13183a1c4c16186d10321000661a8001179a00ec10f8c4518520bc40178c4309620d7c1018c1d04520294032808f18720d4462086150bf224ca047cc3500022f3401d821f005e310c258835f040630a460e8229014a01941788c45061a0f04047892f0a9230fa052c2e3041e04b422c408f80022f340178c4306be0c341e0821f040612c461a803b00ca02ac051834f0c2a0292032c16f04ea2f92017c065005e30e2032c001179a31142a384d700ca0d34076406580022f340328c3505e231141a88c410c2a17e44d140658a120bcc17182f5030a187c1458562805f31142a38c3505e200bc24287c3130100be0008bcd188a087c6148505005e30ec0328c450a8e12840d18ba2805f07ec2a384a105f50006000815d1746023c1008c1d03da033461f815b188612fc0178c39067e311461e84a10a8e137c6ae8cc2805f00bc0bb8270811f056c6218d0b19da311461c849f005e023c18986bd0cc211fc2a38b011875023e0ad81fb188500060ae8ba302b6310c0fd815d1746056c6218c3515f22bdc000808f0402066c60e86a30d521aac25f86910cf21c4438d81d303aa08ac1168283050a311425085471426024426e850102ae0562047c15d00e62e8a000c15d174630d40058001011e19d4352819b82b6310c178825502ef151c622415982b216dc39b415d80523114064815d187212a40bb8c4303363074216806917c9066e622815d187207e4064853a82bb03240148c351a160ab46218203183a07d4336867701222b2c0ae819a83eb03240fa84af17c90ab617881f9019200a42a3841f04aa3104354867915960d1461e4267840612720efc02d02ed066e61e8345188105e6254809882ef151c25082ad09060262089c3130d72099a018c031005e2f1a03ec0b30226359a032c051197d003616d817705ba0034434864902320b6c006829710d2019416e81790336178430180ab00fa0d620cdc2db001a0e0443440658b06161432482dd071602ac64e82250c0608540cd400d88a60b6c03282a1001a0d0c206854303be32e416e86151aea15b425a82f680cb05dc16e86490b3a171c2c283810c060c2c03281df1a8e0f0a032c59d00ca327c05743c3862e103a1c0c64905ba36aa1a1c17707960b6c0c141b5910a125424c4179815605e46f2859282ab192427584f102a905de2c984ad036a0b740bb864909d60c2c6d5417782ee16ba08bc61f022d05e616e8178836b0b7405585931a8e05e20bbc64b05ba02ac229859302f20fd46a34075890a226c03a8008801b0b74228800d09dd021e30783150bba176c193400d801a347c1a1800d1a3e06d423c864d08a20b740bb86130702021a006c2dd08a202ac006431587f2183a006c6151bca0d62001c55f001a000c1e1862d0629072666b8dc50add01e60e48079098d0a26144856d05ed012e02582a0879b12142bc4059895a01621e4c62108dd0f06101820500110ede2fc851e82f3114c0bc43a390aa20743e3439d8c3e0f3219cc3e308690b262298176826f04dc196424186720b241204395883a0d621c9c5e107f50e1e2e184fa86ef12242e24371828a0fba1b4c4e318dd0ce646c88c2866f0b9c23d817b08990cce04e8506862f00ec0e3430f8c8211d2133c02f1721) (q (ReplayFast.packedGroup 6 0x3ec23840a181f60f9204cc0fb0861001e07d8006812f03ec088408d81f6065a040c0fb025d01fe07d80f480f703ec06d407181f602ca037c73b1a16004c0ab4067804235d42c6810f067900f600a803c80bb16142c181b280b7362c0eb812d04a100f60108170805f0874055402d83da0264125823e805307b40398198800b00a410e8c47000a351c01e84b50ada0ff40058ca08053351c0f68c2d005a00a4623822317a2318c02e8ba919de032423981cb183e089c2168c6109c2315c02d84d3154600bc2b683fd05620ef202ec205060231840de8c1e805b30b46a381ed0052311c1118bd118c60acc6b68205183e2ea40228229014209fc1408ca1186d00a65b0800480170e6c0ee811a800b09a461b4003800601045f3400380062e54002807f00dd00160018b9517ba00145fa800b17d200d4028807f00e1002e25f8bf70a8e07cc02e822917c2087c1f38bc2800b000c0ad8b9480072fdc00181df17e9000e5fb84a90d721b1433d800317860324005831080072fdc25486b90d8a19c401686bb0d7e1c5c0018bed000a00a45ee81f1008a019c06780c714ee29ec094834f17e601ec10f8be080f71a4425482fd0a0a1c2c6608aed010218fc2f8854109821cda014cbf7043e2f84660853d011d00165fb84a90d721afc38b821f17c2330429e8135008a0292001cbf7005a03ac2828be10006087c5e1400397ee00b4075850317d614145f080d109521ae435e86dd0a920df41ae8513082a022435f871709020dfc320850106e61b1433d86bb0dbe0c34046831100520ee4002835700f62fbc001846d074101fe0208be717ee038c5fa807f03be2e5203fc0e317ea2fdc2a38097006201045f384a9090a00d403981ed038a08043e18bdd0b6215e425f827f09ba1c2438686d10d221c5c0a681d100fe2f841138beb02363432071c15b172a2fdc0208be7095203140518bc305aa002e00581f91035025e04b87c30305025e2428bf701e204ac0e1813d17ea151c09c8b95060201ac2bc859d07c2038c0578021012e02dc6bf8185044a03cc0a7413d825603c425a85bb040613ac07b8011039a0a22095c4b517ee01045f384a9018a0c5c6768bc3172a04e45fa85c302560a4414c413997ee01040ef8be6826b023c5ee413182b6037202ec5b500b9046e10c82170945040e1a7822481f70bb41738010814302841b040cb84ba1f3a00bcdd7002e35fa031c317044900a606580290ce219ec031800b199903ae2a48178816b18a41a487a50641028665581ce800712ac001407f8952330a02ec4a5160100e601c818a803f101c0c6401d8762052200dc01b0675006625680ea802300742428131130221e403f8019003e25f40518d5b02d200441c489850282056c31f85d3118603fc0e081a1027a10e4201819e803f006400e84450305006600e813110f212144c0836d0fbe191c00f898502b2230c02e801912c5017600e8485014201fc098836d003e26140ac898101fe232c10c821702a6177c0ac84491b8a0f240e481c503862b8407d86c108960c24182838f00ba086c20986cc814304c400e848506da007c4c28159118621e43ef81ab1302191c03f892d05ca07b44be8433027a25ec081840113261bcc37a86a10db233a40b18161011a07140e182410526253c1128209042e0864184842f112621041b9838512f202d42ae822f07be060200fc01d090a1f7c03f813110f20db40508963003e0b040e281c3023625f409a897b1aee15fc0df8269000104d62e983a712f5046e6bb8152803f04c405089630bde007443c84850fbe06ac03f89811186070407f801f12fa054c0ea8257072225ec37b857f0d5a09f200fc43f0c8e04f42e9801f0a92067a050c01d026221e424287df0356260432380a106e6152415e813f118603fc21f81fe814304c409a887880ff00740988879090a0db403f809f028e0b74168898512c6028408d87df057a04d64bd84010589046e04f81690022113c3678195017202dc0368173147a187c1df89830516218203fc131118601fc4c282d312c600740988879090a26046ad87df0c8e006600c897a80ff04c4461807f088225ea03fc01d090a04c44c0863f10f2230c0d082bf02be03fc03f844512f60a1c4be407f8262007424282bf1186046c07f83f1130218fc43c81a1018a1f7c03f86f70dea1a046748d1302ce05fc09c81ad026a17cc28b82d507b225ea0afc13107a1046e0988879122604c400e8485130218fc43c88c303420afc062845b0fbe06b407f811b02fe04e40ea81a702be145c4bd840107b20b540d241d593021524214897a823718fc689829d0d0e1524399811a835b15fc4bd41598362027c0a382dd0591051e0a1847a8263007424282a310aa090c445401d83aa060c0fd83f10456261439a801d09e61ff46e785710a4614b44bc813103ea25fc32083ad0662198c39a801d1b9e14b44bc892d066a0dcc1f887fd03ea25fc0d6822b130a0c3c37986d90aba0c6c37a871d026214a4279857112f625f42e9897f07e20b141708963057e051c6d9840b0572085c0e281c306960562098c735003a04c41158735003a1ff4461833506e60fc44c283a3041a03240d3422b8e6a05b400e4131826225fa0fdc183003a1cd4212826e83eb0074098873483ab0a8c1d1416b838605aa0d4c2cb10d105160a283e90821) (ReplayFast.packedGroup 6 0xd4015800918c203b4159890703fa03441618ba8801300cc01a802b001200b401d4009805601cc004802b006a3524009802b0e7500ee2a287e08057040c01d802b006a00f4015803500660b8c17a82f30aea187c0c28892807b0b0c1028223043a307c6318c6117a206f4616402b8056009c015816f175200d40198c5f02660e7a01dc0350021009e01d8c6504f209dc1368bfb188e30dc01380ef021a0d6a015c035002231845d481ed18ae318c0d783b317a21c243878223004e197c33782e31a062fec6f083db005500d6019803d00a22f4401a8ba903f2016201ac03d006a017c39d804680bf07bc0bb8c1e80a3088c0138c4704ea2fea023c0ed007f0acc483403d9b5e089c62b81ed038607140238203040a307c01e8ba9008a05f434b86950cde1a743538051043e02fc119831d046a00fc0c780b480a32f4467780c900a20182023c047043e088c08182b3188e083c1788980808f315c1138c61097a07b45e880470402307c0be86910e12036c631404798c2315c5d481af18c500ae62b8ba9008e00ac62f405981921f82028c2a3049d00ce420848500e608040ad8c1f056600cc10f8223185a129c62387c304520bc4497403382b60acc63080730402307c0e28c6317a21c040de8c2d04d6087414687c30799007e3d3827b041500560ad8033002a36fc00f80d3082e08dc008403383060e2405382eb06e6035c17982cf006600da01cc4850556222a01bc3d7139500ce1c4803305562222019c0d705e60b3c17580a706e60aac447886d0b5220d2012c5a91299007e020801f043a1f0c008401f80e600540e2838900d601b406980d7044e085410981b3004a00e402f807f073a007c2b98145013d007e26d801500e6056c313862901d2171c434401580b2162c02c80730116170401b8a99002a00cc00f808c802b022c01b847715320164041807301a6035c23385bd01aa0144055821d002900de02080d506b201cc03680d301ae025c06a808b00d600dc02c84670b7a36fc0c8808905be0e6405280bd1b8a0e142898418811301cc06a80d301ae089404483890156102a046c08d0dd1022e6df80f700e636fc0ad837901d2004200ac341002a022c268405980b2160c2c280a702ee074c0084059814e01cc6ba81c509fa07140bb81a880a30e14039806b01a6035c19580a11bb60e241c2807301aa051c028806d02a21154248846106b1002e145823b00161cba02bc6550c9e0162021c61f103100ee02b80410086170c256803a821f1364008410b899212c400b410581460e3204fc0ad013d00fe62d803f183d00c60828030820f19240aa811881eb362c10980f481bf180c22a401b86320a8200ac0150035033e0db8336818f192418a40bd832a033a04ac9cf102a091449e4075852a10f403a809480f7108c1298c03079e31e200cc4eb003101e63248d89018e01e438f403980f600e418280d8812b21b4155896c811f0dcc05180de80eb16a4221406f834626aa021c043070d0196004850c80af170c0b7837700c9014e08284d48067034c019403783620fda017c11f0665005e27c816f09e9003e01b81ed001e07dc27382e3059e005a007c00f03da00dc0148053005e0b8c16c865502160b3c0f1402f83da00dc014800f0caa01cc0f28cbd05ea0afc0174037801e19542aa8037011e363a01bc02d001e07b403980bd036e0252007c65503da00dc02b806f0052154c64d81e50a5207dc27384b5001e2e22037c03703da01cc03780370caa33840c38075199d04160828107106900de0f6865509b60be467082f5030a061c10e810f006e12c4047831d0059043e0148707005a08dc317841706f2133429984b505ee102c2b583ee820705bc07640fd8146121407e84b10da903f60ad85070c42121426d808f015f02bc07b40fb8c1a040a054c507024a02a2063c6270b36031a075c16f090a03ac08940f5839a128a03ac21d05e90006344895512d209640004043840a376c25685c300e90086306860501f601042c282230ada182407a819300860b4c010835881f715b402440218c1a18242b682650d26008207ac2d30415019e6438c23186232240de8bd88043008419e83550916019a079c6090c0a01c2078c3bf093503ae0288206810f192404340df81be02f40d140db894200a455f4007800e0ca2068c4d7005102a6090809c813f027c06d8485049226e204fc09f120500ce0d8814301aa00ca04fc935013e02a410080f88153027c1008935013e07640eb81e900ee24d404f81d903ae076c07580bb01b60bbc0e281c30716034402e80a3017607141c5856d0ad2070c283847b01fa0a3c054822481a3165c2e385cb082e194c2058cf303d6087c068832e813f03ac49a809f01e203d41038559017608cc12885370c52188431781cd09e20c9c10e821f056a337c23d8455068203cc0ce40f5817605a407880bb0466094431481cd0c4218bc6c78207064e010410f847b06b2144c21380f38ad60e9436940f1817605a412880f11b1e00f418280bb08160cbc0e2838a81e3056c1bc409f926a02ec11981b101f2027c0a3821d006503ae24a80db81b624d2071c41307d5036e4bd8437043a1f0a018c689006103461c28cde819f03ec0ae407d81f601f2063c0fb026d02ce07d81e6806703ec019401981f6006202fc0fb00bd02ae07d8408814b)))) (q (q (ReplayFast.packedGroup 5 0x6dc3e184db1b7e029c05b821d0c3e003402a800709220074071400d8212104c033400b800601cc0bb800100da01340578182801315ac08e400381460374000c001002a03e400540018002002403b8053000600441da80f70422362a001c2df07a6000a005c0010021002600580010542004c2c1858500120d4c0058001002a121414b800d00420f1400f806306ea006a006c2970c5e1c0c266804a8013002c00080090b3a0a5a004c00d0026160c2c2864900160004020838901e601c403185dd0bbe178406f801700120a5a00bc0850b71002e0098389003200ac32480170b9a102c00a8029002600ac02e85850c9200640068041071212142e68207038600bc1f78385020a002c3ca8ce506ea03ec1ac400b81e601f4112800b0bbe037c0c48394805f1c1c1b58325064601e2015c001030500a600a80a88033004c000801900ba004200cc0130ace0122009c001002600644348107052d00660098117071200a432480190b9200ac20540298026045c0068077000201041c48015054206d400f828b005e1cbc1d7834b0052106a017c4130159004e00680770002010400a82d3002621a40da801f005e34f43958174805f000400988690542016c15781b5090a121c006807700820e2401785a10b4e103405884b300f60ea41218da90a8e03fc0858c10805f026c04c4013805e181c00083890026112c04c8297143a165c2e584f10366043a017c64900020e242428d3d0b92102c0178087052d00be0638543010e0a9a014c30302d632e200fc123005d00661698392802f03f400c40018f8606dc00a80a301b202e405b8507002e36fc000804107120dcc06284db014e187c17582cf0052042415280370072070c03a8413051603c42e78369003e1b34070836300d100a617580a7036e0054283847b0102005c000838906e61c1c10382a4802f000401481ed036e00543e184db0c3e088c283847b02f6033c14580b30912124c1678115038d00066df84b1090a136c0b2801700ae132400a82bb014e1f0c17582cf04c201dc018800080570e1404940278a72354a009c0fd082d00260f08250800b00ac004801302b612c4002853500c90016009815b175207e46318203183e0114013800518be311c0998223043a2f446778c2d0192039c28c8060802703b4009802b8012030c10e803a80270acc009802b006a00cc5d480c900a22f4201dc005188d00ce01982c3007a0b8c17a82f3008615d201ac2f905d61364019882b0fae209400285a9188e0b3c3fc402b80260acc0198005188e088c5e8803d1752032440382a30cb5001613b827518ca00145fd4013801214d4014803e8013) (ReplayFast.packedGroup 4 0x4ec15b85a90d6603341d5400585de0a8c002400b838607140eb80f48013001c008852f02de154c6c68007002205bc0118868800f001c0058ce3030a06ec0b7816d01da0e0c004870701d500260b7842514c611f400486e88017001c0b780ca800f0be4009800b001a001c00a40138016003400381bb0031002e003851d00150036003839f111214740dd8012800f0034003851d0026001c28e800d05260aac4ad400d85c6039426c82cf001a222c3e3886d106a0a6c447400d800e1474072800d052622e2006c0070a3a0b8c16784d9001a11a44d58293004a2572006c00704b6003400b81bb111200661498956802f0034003825b00260be400ac957053e272a009c43b111900360038cbd1b0e096c234800d0336005410e82e2801b001c12d800d05261fba006c00704b6361c006846906f6004c00ac4d905d601d2009c00704b6361c00680e509b20a4c4ae88b905362532006c29312b1001e00384d90129001e003800b85f20032003c641073e06ac175800b02020aac21f801305c60b3c00388230b521b6c0ff82570a92139c4ac401390420bfa006c9c90972203a005c7d511aa0914459400792d61fdc1228928800b21e4445824d0f8d000e000800300820012001c00302b60c34000807300da028c026836502ee002c17c83dd099e)) (q (ReplayFast.packedGroup 3 0xa004c003017612146a980270422129c0378001037209cc0a5804f0139001e00282f9036e023c0014005800a002400386590a9a142417c84d9059e002c007826280170a941b9852105d1001e00280090769001600280f7000a091c0058010800b0014003800d0fc2091447782a91ac2039417c84d904be0a92006c005049600b46b087f705f21364175880f102a1f540068209024e0e5a006c2eb0faa136440a82f9101e35843fb8cbd135616a2002c0051302001c483802d1ac225ac0068cbd09b2273c17c82eb139226ac2d488d4801b00144c08007120e00b46b0896b1022082417c84d905d627244e788d5058e) (q (ReplayFast.packedGroup 1 0x363c001400981460012003c005000e004405d8169000a001c00880011a9a002416f80030a72024465e8daf018208841928131030601e46c740038346) (ReplayFast.packedGroup 0 0x50002001c3e180110176002406e827302ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18891 : (runProg 6 (evenMask 217) (s18891,get4 s18891 0) p18891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h28 h36 h76 h82 h86 h88 h90 h100 h102 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u92 := (R u28 Z1394 28)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s18891 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4853,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z999 82),Z5867,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2255,Z7133,Z2255,Z2255⟩,Z3203⟩,⟨⟨(R u1 Z211 1),(R Z5010 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u28 Z1343 28),Z6132,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u49 Z2510 49),Z7790,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3434⟩,⟨⟨(R u26 Z471 26),(R (R Z5269 u36 36) u100 100),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6506,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2705 49),Z3767⟩,⟨⟨(R u15 Z741 15),(R (R Z5714 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z2058 102),Z6688,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z2986,Z4484⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4892,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1110 86),Z5990,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2341,Z7357,Z2341,Z2341⟩,(R u127 Z3250 127)⟩,⟨⟨(R u102 Z288 102),(R Z5050 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u28 (R u26 Z1405 26) 28),Z6252,(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,(R u49 Z2542 49),Z3536⟩,⟨⟨(R u79 Z551 79),Z5439,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1789 u36 36),Z6558,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z2779 u22 22) u38 38),Z3830⟩,⟨⟨(R u15 Z759 15),Z5750,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2107,Z6813,Z2107,Z2107⟩,(R u127 Z3057 127),(R (R Z4588 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4920 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u24 Z1190 24),Z6038,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2367,Z7629,Z2367,Z2367⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z343 79),Z5137,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1501 26),Z6292,(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u49 Z2609 49),Z3637⟩,⟨⟨(R u15 Z634 15),Z5486,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1952 102),Z6600,(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u24 Z2863 24),(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5775 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2143,Z6880,Z2143,Z2143⟩,Z3109,(R Z4738 u76 76)⟩⟩,⟨⟨⟨Z162,(R Z4980 u76 76),Z162,Z162⟩,⟨(R (R Z1283 u81 81) u90 90),Z6088,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7751,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3320⟩,⟨⟨(R Z404 u88 88),(R Z5176 u106 106),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6342 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2671 u36 36),Z3701⟩,⟨⟨Z693,Z5650,Z693,Z693⟩,⟨Z1983,Z6642,Z1983,Z1983⟩,(R u49 Z2921 49),Z4176⟩,⟨⟨Z961,(R Z5840 u106 106),Z961,Z961⟩,⟨Z2212,Z7071,Z2212,Z2212⟩,(R u127 Z3154 127),(R (R Z4774 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4857,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,Z5882,Z1023,Z1023⟩,⟨(R (R Z2289 u100 100) u106 106),Z7157,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3216⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1389 u92 92),Z6148,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2525 113),(R Z7825 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3458⟩,⟨⟨Z481,(R (R Z5275 u36 36) u100 100),Z481,Z481⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6528 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2719 49),Z3793⟩,⟨⟨(R u79 Z745 79),(R Z5733 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z2071 102),(R Z6702 u118 118),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R Z3013 u90 90),Z4508⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4901,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1130 24),Z5998,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2345,Z7422,Z2345,Z2345⟩,(R u127 Z3254 127)⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z5054 u76 76),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u28 (R u26 Z1409 26) 28),Z6262,(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,(R u49 Z2547 49),Z3550⟩,⟨⟨(R u28 Z573 28),(R (R Z5444 u36 36) u100 100),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R Z1813 u100 100),Z6566,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 Z2834 127),Z3866⟩,⟨⟨(R u15 Z764 15),(R (R Z5763 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2128,Z6841,Z2128,Z2128⟩,Z3071,(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4931 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1200 24),Z6052,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u102 Z2382 102),Z7692,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u24 Z365 24),Z5146,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1512 26),Z6312,(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u113 Z2624 113),Z3644⟩,⟨⟨(R u79 Z648 79),Z5507,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1959 102),Z6610,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u24 Z2875 24),(R Z4076 u76 76)⟩,⟨⟨Z917,(R (R Z5783 u36 36) u100 100),Z917,Z917⟩,⟨Z2149,Z6927,Z2149,Z2149⟩,(R Z3120 u92 92),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4989 u76 76),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u28 (R u26 Z1289 26) 28),(R Z6096 u118 118),(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,⟨Z2454,Z7755,Z2454,Z2454⟩,Z3327⟩,⟨⟨(R u1 Z426 1),Z5189,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6410,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2680,Z3722⟩,⟨⟨Z697,(R (R (R Z5665 u36 36) u100 100) u106 106),Z697,Z697⟩,⟨Z2006,Z6654,Z2006,Z2006⟩,(R u113 Z2943 113),Z4252⟩,⟨⟨(R Z967 u81 81),(R Z5845 u106 106),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2237,Z7119,Z2237,Z2237⟩,(R u127 Z3165 127),(R (R Z4803 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4865 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1051 86),Z5960,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7164,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,(R Z3225 u118 118)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5032 u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u28 (R u26 Z1396 26) 28),Z6160,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R u113 Z2530 113),(R Z7848 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3498⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z5296 u106 106),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6536,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u113 Z2744 113),Z3800⟩,⟨⟨(R u79 Z749 79),(R Z5737 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2086,Z6713,Z2086,Z2086⟩,(R (R Z3017 u90 90) u106 106),(R (R Z4560 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4906 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1168,Z6016,Z1168,Z1168⟩,⟨Z2351,Z7469,Z2351,Z2351⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z315 15),Z5091,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1447,Z6276,Z1447,Z1447⟩,(R u113 (R u82 Z2571 82) 113),Z3591⟩,⟨⟨(R u28 Z582 28),Z5462,(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1871,Z6576,Z1871,Z1871⟩,(R u127 Z2846 127),Z3875⟩,⟨⟨(R u79 Z786 79),(R (R Z5767 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2134 u106 106),Z6858,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u28 Z3086 28),Z4704⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4954 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z6066,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2390,Z7715,Z2390,Z2390⟩,(R u127 Z3295 127)⟩,⟨⟨(R u24 Z372 24),(R (R Z5152 u36 36) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u86 Z1534 86),Z6322,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u113 Z2635 113),Z3663⟩,⟨⟨(R u79 Z659 79),Z5605,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1968 102),Z6620,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R Z2906 u118 118),(R Z4100 u76 76)⟩,⟨⟨Z939,(R (R Z5788 u36 36) u100 100),Z939,Z939⟩,⟨Z2153,Z6994,Z2153,Z2153⟩,Z3124,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4997 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u26 Z1295 26),Z6108,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2477,(R Z7761 u118 118),Z2477,Z2477⟩,Z3359⟩,⟨⟨(R u65 Z441 65),Z5235,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 (R u24 Z1617 24) 28),Z6436,(R u28 (R u24 Z1617 24) 28),(R u28 (R u24 Z1617 24) 28)⟩,Z2688,Z3756⟩,⟨⟨Z718,Z5700,Z718,Z718⟩,⟨Z2029,(R Z6668 u118 118),Z2029,Z2029⟩,(R u113 Z2958 113),(R (R Z4432 u36 36) u100 100)⟩,⟨⟨(R u24 Z976 24),(R Z5850 u106 106),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2242,Z7123,Z2242,Z2242⟩,Z3185,Z4835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4885 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1058 86),Z5978,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2303,Z7171,Z2303,Z2303⟩,(R u63 Z3232 63)⟩,⟨⟨(R u86 Z281 86),(R (R Z5041 u76 76) u106 106),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u28 Z1400 28),Z6234,(R u28 Z1400 28),(R u28 Z1400 28)⟩,(R u113 Z2535 113),Z3517⟩,⟨⟨(R u15 Z518 15),Z5312,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6544,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R Z2774 u38 38),Z3816⟩,⟨⟨(R u79 Z754 79),Z5744,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2095,Z6747,Z2095,Z2095⟩,(R u127 Z3049 127),(R (R Z4572 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4916 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1180 u88 88),(R Z6024 u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2358,Z7596,Z2358,Z2358⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z5117 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1496,Z6284,Z1496,Z1496⟩,Z2594,Z3620⟩,⟨⟨(R u15 Z620 15),(R (R Z5470 u36 36) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u102 Z1899 102),Z6590,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z2852 127),Z3882⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2139,Z6874,Z2139,Z2139⟩,(R u28 Z3091 28),Z4720⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4963 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1236 26),Z6076,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7736,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3299 127)⟩,⟨⟨(R Z400 u88 88),(R (R Z5156 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u86 Z1541 86),Z6332,(R u86 Z1541 86),(R u86 Z1541 86)⟩,Z2652,Z3680⟩,⟨⟨Z685,(R (R Z5614 u36 36) u100 100),Z685,Z685⟩,⟨(R (R u102 Z1975 102) u118 118),Z6632,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R Z2910 u88 88),(R Z4120 u76 76)⟩,⟨⟨Z949,Z5824,Z949,Z949⟩,⟨Z2162,Z7017,Z2162,Z2162⟩,(R u63 Z3140 63),Z4766⟩⟩,⟨⟨⟨Z194,(R (R (R Z5002 u36 36) u76 76) u100 100),Z194,Z194⟩,⟨(R u28 (R u26 Z1304 26) 28),Z6126,(R u28 (R u26 Z1304 26) 28),(R u28 (R u26 Z1304 26) 28)⟩,⟨Z2498,(R Z7768 u118 118),Z2498,Z2498⟩,Z3378⟩,⟨⟨(R u65 Z450 65),Z5246,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6447,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R Z2697 u100 100),Z3761⟩,⟨⟨Z722,(R (R Z5709 u36 36) u100 100),Z722,Z722⟩,⟨Z2040,Z6680,Z2040,Z2040⟩,Z2977,Z4456⟩,⟨⟨(R u28 (R u24 Z987 24) 28),Z5859,(R u28 (R u24 Z987 24) 28),(R u28 (R u24 Z987 24) 28)⟩,⟨Z2248,Z7127,Z2248,Z2248⟩,Z3197,Z4846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z1000 82),Z5869,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2258,(R Z7135 u118 118),Z2258,Z2258⟩,Z3209⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 Z1349 28),Z6136,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u49 Z2514 49),Z7809,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3451⟩,⟨⟨Z472,(R (R (R Z5270 u36 36) u100 100) u106 106),Z472,Z472⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6514,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2706 49),Z3769⟩,⟨⟨(R u79 Z742 79),(R (R Z5715 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z2059 102),Z6692,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z2992,Z4496⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4895,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5992,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2342,Z7378,Z2342,Z2342⟩,(R u127 Z3251 127)⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z5051 u76 76),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u28 (R u26 Z1406 26) 28),Z6254,(R u28 (R u26 Z1406 26) 28),(R u28 (R u26 Z1406 26) 28)⟩,(R u49 Z2543 49),Z3545⟩,⟨⟨(R u79 Z555 79),Z5440,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1808,Z6560,Z1808,Z1808⟩,Z2806,Z3847⟩,⟨⟨(R u15 Z760 15),Z5751,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2108,Z6817,Z2108,Z2108⟩,(R u127 Z3061 127),Z4637⟩⟩,⟨⟨⟨Z88,(R Z4925 u76 76),Z88,Z88⟩,⟨(R u24 Z1191 24),Z6040,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2374 u38 38),Z7631,(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z5138 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1506 26),Z6300,(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u49 Z2610 49),Z3639⟩,⟨⟨(R u79 Z645 79),Z5502,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1954 102),Z6602,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2870,(R Z4052 u76 76)⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R (R Z5776 u36 36) u100 100),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2144,Z6890,Z2144,Z2144⟩,Z3111,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6090,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7752 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3321⟩,⟨⟨(R Z405 u88 88),(R Z5177 u106 106),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6344 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2672 u36 36),Z3703⟩,⟨⟨Z694,(R (R Z5653 u36 36) u100 100),Z694,Z694⟩,⟨Z2001,Z6644,Z2001,Z2001⟩,(R u49 Z2926 49),Z4184⟩,⟨⟨(R Z964 u81 81),(R Z5841 u106 106),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2219,Z7081,Z2219,Z2219⟩,(R u127 Z3162 127),Z4781⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1045 u22 22),Z5890,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z7158,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,Z3219⟩,⟨⟨Z244,(R (R (R Z5018 u36 36) u76 76) u100 100),Z244,Z244⟩,⟨(R Z1390 u92 92),Z6150,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2526 113),Z7836,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3460⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5276 u36 36) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6530,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2738 113),Z3794⟩,⟨⟨(R u79 Z746 79),(R Z5734 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z2072 102),(R Z6704 u118 118),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R Z3014 u90 90) u106 106),Z4512⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4902,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1135 24),Z6002,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2347,Z7439,Z2347,Z2347⟩,(R u127 Z3255 127)⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z5055 u76 76),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u28 (R u26 Z1410 26) 28),Z6264,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,(R u49 Z2549 49),Z3551⟩,⟨⟨(R u28 Z579 28),Z5452,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R Z1814 u100 100),Z6568,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z2837 127),Z3868⟩,⟨⟨(R u15 Z765 15),(R (R Z5764 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2130 u106 106),Z6843,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3073,(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4933 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1201 24),Z6060,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u102 Z2383 102),Z7700,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3292 127)⟩,⟨⟨Z366,(R (R Z5149 u36 36) u100 100),Z366,Z366⟩,⟨(R u26 Z1513 26),Z6314,(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u113 Z2632 113),Z3645⟩,⟨⟨(R u79 Z656 79),Z5508,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1961 102),Z6612,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u24 Z2878 24),(R Z4080 u76 76)⟩,⟨⟨Z936,(R (R Z5784 u36 36) u100 100),Z936,Z936⟩,⟨Z2150,Z6941,Z2150,Z2150⟩,(R Z3121 u92 92),(R Z4747 u76 76)⟩⟩,⟨⟨⟨Z173,(R Z4991 u76 76),Z173,Z173⟩,⟨(R u28 (R u26 Z1291 26) 28),Z6098,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2465,Z7758,Z2465,Z2465⟩,Z3352⟩,⟨⟨(R u65 Z434 65),Z5190,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6412,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2682,Z3729⟩,⟨⟨Z714,(R (R Z5669 u36 36) u100 100),Z714,Z714⟩,⟨Z2009,Z6656,Z2009,Z2009⟩,(R u113 Z2946 113),Z4324⟩,⟨⟨(R Z969 u81 81),(R Z5846 u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2238,Z7120,Z2238,Z2238⟩,(R u127 Z3166 127),Z4811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4866 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1052 86),Z5966,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z7165 u118 118),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,(R Z3227 u118 118)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5037 u76 76) u106 106),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u28 (R u26 Z1397 26) 28),(R Z6164 u118 118),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R u113 Z2531 113),(R Z7852 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3500⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5297 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6538,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2745 113),Z3810⟩,⟨⟨(R u79 Z750 79),Z5740,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2087,Z6726,Z2087,Z2087⟩,(R u63 Z3025 63),(R (R (R Z4564 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4910 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1176 u88 88),Z6018,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2352,(R Z7481 u118 118),Z2352,Z2352⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z318 15),(R (R Z5092 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1452,Z6278,Z1452,Z1452⟩,(R u113 Z2575 113),Z3595⟩,⟨⟨(R u28 Z585 28),Z5463,(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1885,Z6580,Z1885,Z1885⟩,(R u127 Z2847 127),Z3878⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2135,Z6864,Z2135,Z2135⟩,(R u28 Z3087 28),Z4708⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4955 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z6068,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u102 Z2394 102),Z7723,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3296 127)⟩,⟨⟨Z386,(R (R Z5153 u36 36) u100 100),Z386,Z386⟩,⟨(R u86 Z1535 86),Z6324,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u113 Z2636 113),Z3665⟩,⟨⟨(R u79 Z660 79),Z5606,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6622 u118 118),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,(R (R Z2907 u88 88) u118 118),(R Z4104 u76 76)⟩,⟨⟨Z940,(R Z5817 u106 106),Z940,Z940⟩,⟨Z2154,Z6996,Z2154,Z2154⟩,(R u63 Z3127 63),Z4757⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4998 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u26 Z1298 26),Z6112,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2478,Z7762,Z2478,Z2478⟩,Z3372⟩,⟨⟨(R u65 Z446 65),(R (R Z5237 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1653 u88 88) u92 92),Z6440,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,Z2691,Z3758⟩,⟨⟨Z719,Z5703,Z719,Z719⟩,⟨Z2030,Z6672,Z2030,Z2030⟩,Z2961,Z4440⟩,⟨⟨(R u24 Z977 24),Z5853,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2243,Z7124,Z2243,Z2243⟩,Z3194,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4886 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1075 u81 81),Z5980,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2318,(R Z7172 u118 118),Z2318,Z2318⟩,(R u63 Z3247 63)⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z5043 u76 76),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u28 Z1401 28),Z6242,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u113 Z2537 113),Z3519⟩,⟨⟨(R u15 Z519 15),Z5431,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1765,Z6548,Z1765,Z1765⟩,(R (R Z2776 u22 22) u38 38),Z3817⟩,⟨⟨(R u79 Z755 79),Z5746,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2096,Z6774,Z2096,Z2096⟩,(R u127 Z3050 127),(R (R Z4576 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4917 u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u24 Z1187 24),Z6028,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2360,Z7604,Z2360,Z2360⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z334 79),Z5126,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1497,(R Z6286 u118 118),Z1497,Z1497⟩,(R u49 Z2596 49),Z3632⟩,⟨⟨(R u15 Z621 15),(R (R Z5471 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1906 102),Z6592,(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z2855,Z3885⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2140,Z6875,Z2140,Z2140⟩,Z3099,Z4732⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4964 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1273,Z6080,Z1273,Z1273⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7741,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3300 127)⟩,⟨⟨Z401,Z5166,Z401,Z401⟩,⟨Z1542,Z6336,Z1542,Z1542⟩,(R Z2668 u36 36),Z3684⟩,⟨⟨Z689,(R (R Z5615 u36 36) u100 100),Z689,Z689⟩,⟨(R (R u102 Z1976 102) u118 118),Z6636,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,(R (R Z2911 u88 88) u118 118),Z4140⟩,⟨⟨Z950,Z5825,Z950,Z950⟩,⟨Z2189,(R Z7029 u118 118),Z2189,Z2189⟩,(R u127 Z3151 127),Z4767⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5005 u76 76) u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1307 26),Z6127,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2503,Z7771,Z2503,Z2503⟩,Z3380⟩,⟨⟨(R u65 Z452 65),(R (R Z5248 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1659,Z6448,Z1659,Z1659⟩,(R Z2698 u100 100),Z3763⟩,⟨⟨Z723,(R (R (R Z5710 u36 36) u100 100) u106 106),Z723,Z723⟩,⟨Z2050,(R Z6682 u118 118),Z2050,Z2050⟩,(R u26 Z2978 26),Z4464⟩,⟨⟨(R u28 (R u24 Z988 24) 28),Z5863,(R u28 (R u24 Z988 24) 28),(R u28 (R u24 Z988 24) 28)⟩,⟨Z2249,Z7130,Z2249,Z2249⟩,Z3200,Z4847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4855,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1012 82),Z5870,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2261,Z7136,Z2261,Z2261⟩,Z3210⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u28 Z1350 28),Z6140,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u49 Z2518 49),(R Z7810 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3452⟩,⟨⟨(R u26 Z475 26),(R (R Z5273 u36 36) u100 100),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6520,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2707 49),Z3773⟩,⟨⟨(R u79 Z743 79),(R (R Z5716 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z2060 102),(R Z6696 u118 118),(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3002,Z4500⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4898,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5994,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2343,Z7389,Z2343,Z2343⟩,(R u127 Z3252 127)⟩,⟨⟨(R u86 Z290 86),(R Z5052 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u28 (R u26 Z1407 26) 28),Z6256,(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,(R u49 Z2544 49),Z3546⟩,⟨⟨(R u79 Z556 79),Z5441,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1809,(R Z6562 u118 118),Z1809,Z1809⟩,(R u63 Z2814 63),Z3854⟩,⟨⟨(R u15 Z762 15),Z5752,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2121,Z6834,Z2121,Z2121⟩,(R u127 Z3062 127),(R Z4661 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1192 24),Z6042,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u102 Z2376 102),(R Z7632 u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3270 63)⟩,⟨⟨Z353,(R Z5141 u106 106),Z353,Z353⟩,⟨(R u26 Z1507 26),Z6308,(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u113 Z2621 113),Z3641⟩,⟨⟨(R u79 Z646 79),Z5504,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1955 102),Z6604,(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z2871,(R Z4064 u76 76)⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R (R Z5777 u36 36) u100 100),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2145,Z6896,Z2145,Z2145⟩,Z3118,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4987 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6092,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7753,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3324⟩,⟨⟨(R u1 Z414 1),Z5183,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6348,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2673 u36 36),Z3708⟩,⟨⟨Z695,Z5660,Z695,Z695⟩,⟨Z2002,(R Z6646 u118 118),Z2002,Z2002⟩,(R u49 Z2932 49),Z4208⟩,⟨⟨(R Z965 u81 81),(R Z5843 u106 106),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2224,Z7106,Z2224,Z2224⟩,(R u127 Z3163 127),Z4800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4860 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1046 u22 22),Z5954,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2291 u76 76) u106 106),Z7159,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3222⟩,⟨⟨Z247,(R (R (R Z5019 u36 36) u76 76) u100 100),Z247,Z247⟩,⟨(R Z1392 u92 92),Z6152,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2527 113),Z7839,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3465⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5292 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1712,Z6532,Z1712,Z1712⟩,(R u113 Z2739 113),Z3795⟩,⟨⟨(R u79 Z747 79),(R Z5735 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2081 u100 100),Z6708,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R Z3015 u90 90) u106 106),(R (R Z4516 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4903,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1136 24),Z6008,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2348,Z7446,Z2348,Z2348⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z308 15),(R Z5056 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 Z1411 28),Z6272,(R u28 Z1411 28),(R u28 Z1411 28)⟩,(R u113 Z2569 113),Z3566⟩,⟨⟨Z580,(R (R Z5454 u36 36) u100 100),Z580,Z580⟩,⟨(R Z1815 u100 100),Z6570,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z2840 127),Z3873⟩,⟨⟨(R u15 Z767 15),(R (R Z5765 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2131 u106 106),Z6844,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3082,Z4681⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4936 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1202 24),Z6062,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u102 Z2388 102),Z7707,(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u24 Z369 24),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1519 26),Z6316,(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u113 Z2633 113),Z3649⟩,⟨⟨(R u79 Z657 79),(R (R Z5588 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1963 102),Z6616,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2880,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨Z937,(R (R Z5786 u36 36) u100 100),Z937,Z937⟩,⟨Z2151,Z6970,Z2151,Z2151⟩,(R Z3122 u92 92),(R Z4748 u76 76)⟩⟩,⟨⟨⟨Z179,(R (R (R Z4992 u36 36) u76 76) u100 100),Z179,Z179⟩,⟨(R u28 (R u26 Z1292 26) 28),Z6100,(R u28 (R u26 Z1292 26) 28),(R u28 (R u26 Z1292 26) 28)⟩,⟨Z2475,Z7759,Z2475,Z2475⟩,Z3353⟩,⟨⟨(R u65 Z437 65),Z5191,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6422,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2684,Z3735⟩,⟨⟨Z715,(R (R Z5670 u36 36) u100 100),Z715,Z715⟩,⟨Z2013,Z6660,Z2013,Z2013⟩,(R u113 Z2947 113),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨Z970,(R Z5848 u106 106),Z970,Z970⟩,⟨Z2240,Z7121,Z2240,Z2240⟩,Z3175,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4867 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1053 86),Z5968,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2295,Z7166,Z2295,Z2295⟩,(R Z3228 u118 118)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5038 u76 76) u106 106),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z6166,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,(R u113 Z2532 113),Z3501⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z5299,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R Z1736 u36 36),Z6540,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2755,Z3811⟩,⟨⟨(R u79 Z751 79),Z5741,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2089,Z6737,Z2089,Z2089⟩,(R u63 Z3037 63),(R (R Z4565 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1177 u88 88),Z6020,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2354,Z7587,Z2354,Z2354⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z320 15),Z5100,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1470,Z6280,Z1470,Z1470⟩,(R u113 (R u82 Z2576 82) 113),Z3596⟩,⟨⟨Z587,(R (R (R Z5466 u36 36) u100 100) u106 106),Z587,Z587⟩,⟨(R Z1894 u38 38),Z6584,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z2849 127),Z3879⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2137,Z6869,Z2137,Z2137⟩,Z3088,Z4712⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z6070,(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R Z2397 u106 106),(R Z7725 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3297 127)⟩,⟨⟨Z392,(R (R Z5154 u36 36) u100 100),Z392,Z392⟩,⟨Z1536,Z6328,Z1536,Z1536⟩,Z2645,Z3666⟩,⟨⟨Z671,(R (R (R Z5610 u36 36) u100 100) u106 106),Z671,Z671⟩,⟨(R u102 Z1972 102),(R Z6624 u118 118),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R (R Z2908 u88 88) u118 118),(R Z4108 u76 76)⟩,⟨⟨Z941,(R Z5820 u106 106),Z941,Z941⟩,⟨Z2155,Z7004,Z2155,Z2155⟩,(R u63 Z3128 63),(R (R Z4758 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4999 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 (R u26 Z1300 26) 28),Z6120,(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨Z2479,Z7765,Z2479,Z2479⟩,Z3373⟩,⟨⟨(R u65 Z447 65),(R Z5240 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6444 u118 118),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R Z2694 u100 100),Z3759⟩,⟨⟨Z720,Z5705,Z720,Z720⟩,⟨Z2038,Z6674,Z2038,Z2038⟩,Z2965,(R Z4444 u106 106)⟩,⟨⟨(R u28 Z978 28),Z5855,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2245,Z7125,Z2245,Z2245⟩,Z3195,Z4838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4890,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5986,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2326,Z7331,Z2326,Z2326⟩,(R u127 Z3248 127)⟩,⟨⟨(R u86 Z285 86),(R Z5045 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u28 Z1402 28),Z6244,(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R u113 (R Z2540 u81 81) 113),Z3521⟩,⟨⟨(R u15 Z531 15),Z5432,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1783,Z6552,Z1783,Z1783⟩,(R (R Z2777 u22 22) u38 38),Z3823⟩,⟨⟨(R u79 Z757 79),Z5748,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2102,Z6776,Z2102,Z2102⟩,(R u127 Z3051 127),(R (R Z4580 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4918 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u24 Z1188 24),Z6030,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2361,Z7611,Z2361,Z2361⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z5128 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1499,(R Z6288 u118 118),Z1499,Z1499⟩,(R u49 Z2597 49),Z3633⟩,⟨⟨(R u15 Z622 15),(R (R Z5472 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1923,(R Z6594 u118 118),Z1923,Z1923⟩,Z2859,Z3886⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2141,(R Z6876 u118 118),Z2141,Z2141⟩,Z3100,(R Z4733 u76 76)⟩⟩,⟨⟨⟨Z139,(R Z4965 u76 76),Z139,Z139⟩,⟨Z1277,Z6082,Z1277,Z1277⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7743,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3317⟩,⟨⟨(R Z402 u88 88),(R Z5173 u106 106),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u86 Z1546 86),Z6338,(R u86 Z1546 86),(R u86 Z1546 86)⟩,Z2669,Z3690⟩,⟨⟨Z691,(R (R Z5616 u36 36) u100 100),Z691,Z691⟩,⟨Z1977,Z6638,Z1977,Z1977⟩,Z2912,(R (R Z4152 u36 36) u100 100)⟩,⟨⟨Z951,(R Z5838 u106 106),Z951,Z951⟩,⟨Z2191,Z7057,Z2191,Z2191⟩,(R u127 Z3152 127),Z4769⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5008 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 (R Z1313 u18 18) 26),Z6128,(R u26 (R Z1313 u18 18) 26),(R u26 (R Z1313 u18 18) 26)⟩,⟨Z2504,Z7788,Z2504,Z2504⟩,Z3420⟩,⟨⟨Z455,Z5255,Z455,Z455⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6494,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2699 u100 100),Z3764⟩,⟨⟨(R u15 Z726 15),(R (R Z5712 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6684 u118 118),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u26 Z2981 26),Z4468⟩,⟨⟨(R u24 Z989 24),Z5864,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2252,Z7131,Z2252,Z2252⟩,Z3201,(R (R Z4849 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4856,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5872,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R Z2266 u36 36),Z7151,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3213⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1388 u92 92),Z6144,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2524 49),Z7824,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3456⟩,⟨⟨(R u26 Z478 26),(R (R Z5274 u36 36) u100 100),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6524,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2712 49),Z3774⟩,⟨⟨(R u79 Z744 79),Z5730,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z2070 102),Z6700,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R Z3012 u106 106),Z4504⟩⟩,⟨⟨⟨Z35,Z4899,Z35,Z35⟩,⟨Z1129,Z5996,Z1129,Z1129⟩,⟨Z2344,(R Z7390 u118 118),Z2344,Z2344⟩,(R u127 Z3253 127)⟩,⟨⟨(R u102 Z291 102),(R Z5053 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u28 (R u26 Z1408 26) 28),Z6260,(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,(R u49 Z2546 49),Z3547⟩,⟨⟨(R u79 Z557 79),Z5442,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1812 u100 100),(R Z6564 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u63 Z2826 63),Z3861⟩,⟨⟨(R u15 Z763 15),(R (R Z5762 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2125,Z6836,Z2125,Z2125⟩,(R u127 Z3063 127),(R Z4665 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4930 u76 76) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1199 24),Z6044,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2378,Z7690,Z2378,Z2378⟩,(R u63 Z3272 63)⟩,⟨⟨(R u24 Z359 24),Z5145,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1510,Z6310,Z1510,Z1510⟩,(R u113 Z2623 113),Z3642⟩,⟨⟨(R u79 Z647 79),Z5506,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1957 102),Z6608,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u24 Z2872 24),(R Z4072 u76 76)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5781 u36 36) u100 100),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2146,Z6900,Z2146,Z2146⟩,(R Z3119 u92 92),(R (R (R Z4741 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4988 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1287 u81 81),(R Z6094 u118 118),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7754,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3326⟩,⟨⟨(R u1 Z415 1),Z5186,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6408,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2678,Z3718⟩,⟨⟨Z696,Z5662,Z696,Z696⟩,⟨Z2004,(R Z6648 u118 118),Z2004,Z2004⟩,(R u113 Z2940 113),Z4240⟩,⟨⟨(R Z966 u81 81),(R Z5844 u106 106),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2236,Z7118,Z2236,Z2236⟩,(R u127 Z3164 127),Z4802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4864 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1048 u22 22),Z5956,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z7162,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,(R Z3224 u118 118)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z5020 u36 36) u76 76) u100 100),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u28 (R u26 Z1395 26) 28),Z6156,(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,⟨(R u113 Z2528 113),(R Z7846 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3467⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z5294 u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6534,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u113 Z2743 113),Z3799⟩,⟨⟨(R u79 Z748 79),(R Z5736 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2084,(R Z6712 u118 118),Z2084,Z2084⟩,(R (R Z3016 u90 90) u106 106),Z4548⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4904 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1155,Z6012,Z1155,Z1155⟩,⟨Z2349,Z7448,Z2349,Z2349⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5063 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u28 Z1413 28),Z6274,(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R u113 Z2570 113),Z3589⟩,⟨⟨(R u28 Z581 28),Z5461,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1817,Z6572,Z1817,Z1817⟩,(R u127 Z2841 127),Z3874⟩,⟨⟨(R u15 Z768 15),(R (R Z5766 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2133 u106 106),Z6851,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3085,Z4696⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4953 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z6064,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R u102 Z2389 102),Z7713,(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u24 Z370 24),(R (R Z5151 u36 36) u100 100),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u86 Z1528 86),Z6320,(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u113 Z2634 113),Z3661⟩,⟨⟨(R u79 Z658 79),(R (R Z5598 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1965 102),Z6618,(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z2891,(R Z4092 u76 76)⟩,⟨⟨Z938,(R (R Z5787 u36 36) u100 100),Z938,Z938⟩,⟨Z2152,Z6987,Z2152,Z2152⟩,(R Z3123 u92 92),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4994 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 Z1294 26),Z6106,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2476,Z7760,Z2476,Z2476⟩,Z3357⟩,⟨⟨(R u65 Z440 65),(R (R Z5212 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1606,Z6430,Z1606,Z1606⟩,Z2686,Z3746⟩,⟨⟨Z716,(R Z5691 u106 106),Z716,Z716⟩,⟨Z2028,Z6664,Z2028,Z2028⟩,(R u113 Z2956 113),Z4424⟩,⟨⟨(R u28 (R u24 Z975 24) 28),(R Z5849 u106 106),(R u28 (R u24 Z975 24) 28),(R u28 (R u24 Z975 24) 28)⟩,⟨Z2241,Z7122,Z2241,Z2241⟩,Z3177,(R (R Z4828 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1057 86),Z5970,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2300,Z7169,Z2300,Z2300⟩,(R Z3229 u118 118)⟩,⟨⟨(R u86 Z276 86),(R (R Z5040 u76 76) u106 106),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u28 Z1399 28),Z6168,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R u113 Z2534 113),Z3505⟩,⟨⟨Z512,Z5310,Z512,Z512⟩,⟨(R Z1737 u38 38),Z6542,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2764,Z3813⟩,⟨⟨(R u79 Z753 79),Z5743,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2090,Z6743,Z2090,Z2090⟩,(R u127 Z3045 127),(R (R Z4568 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4914 u76 76) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1179 u88 88),(R Z6022 u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2355,Z7590,Z2355,Z2355⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z328 79),Z5101,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1471,Z6282,Z1471,Z1471⟩,(R u113 (R u82 Z2577 82) 113),Z3613⟩,⟨⟨Z618,(R (R Z5469 u36 36) u100 100),Z618,Z618⟩,⟨(R Z1896 u38 38),Z6588,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z2850 127),Z3881⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2138,Z6870,Z2138,Z2138⟩,(R u28 Z3089 28),Z4716⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4962 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1235,Z6072,Z1235,Z1235⟩,⟨Z2401,Z7734,Z2401,Z2401⟩,(R u127 Z3298 127)⟩,⟨⟨Z397,(R (R Z5155 u36 36) u100 100),Z397,Z397⟩,⟨(R u86 Z1540 86),Z6330,(R u86 Z1540 86),(R u86 Z1540 86)⟩,Z2647,Z3668⟩,⟨⟨Z679,(R (R Z5613 u36 36) u100 100),Z679,Z679⟩,⟨(R (R u102 Z1973 102) u118 118),Z6628,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,(R (R Z2909 u88 88) u118 118),(R Z4116 u76 76)⟩,⟨⟨Z948,(R Z5821 u106 106),Z948,Z948⟩,⟨Z2156,Z7011,Z2156,Z2156⟩,(R u63 Z3136 63),Z4765⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5000 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u28 (R u26 Z1301 26) 28),Z6125,(R u28 (R u26 Z1301 26) 28),(R u28 (R u26 Z1301 26) 28)⟩,⟨Z2491,(R Z7766 u118 118),Z2491,Z2491⟩,Z3375⟩,⟨⟨(R u65 Z449 65),Z5243,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1656 u88 88),Z6445,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R Z2696 u100 100),Z3760⟩,⟨⟨Z721,Z5706,Z721,Z721⟩,⟨Z2039,Z6676,Z2039,Z2039⟩,Z2966,Z4448⟩,⟨⟨Z980,Z5858,Z980,Z980⟩,⟨Z2246,(R Z7126 u118 118),Z2246,Z2246⟩,Z3196,(R (R Z4839 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4891,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5988,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2328,Z7355,Z2328,Z2328⟩,(R u127 Z3249 127)⟩,⟨⟨(R u86 Z287 86),(R Z5047 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u28 Z1404 28),Z6250,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2541,Z3524⟩,⟨⟨(R u79 Z550 79),(R (R Z5433 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1788 u36 36),Z6556,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2778 u22 22) u38 38),Z3829⟩,⟨⟨Z758,Z5749,Z758,Z758⟩,⟨Z2105,Z6788,Z2105,Z2105⟩,(R u127 Z3056 127),(R (R Z4584 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4919 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1189 24),Z6032,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2364,Z7617,Z2364,Z2364⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z340 79),Z5135,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1500,Z6290,Z1500,Z1500⟩,(R u49 Z2598 49),Z3635⟩,⟨⟨(R u15 Z630 15),Z5484,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u102 Z1951 102),(R Z6596 u118 118),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2860,(R (R Z3934 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5774 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2142,Z6877,Z2142,Z2142⟩,Z3108,(R Z4736 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4979 u76 76),Z158,Z158⟩,⟨(R (R Z1282 u81 81) u90 90),Z6084,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7749,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3318⟩,⟨⟨(R Z403 u88 88),(R Z5174 u106 106),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1549 u90 90),Z6340,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R Z2670 u36 36),Z3697⟩,⟨⟨Z692,(R Z5636 u106 106),Z692,Z692⟩,⟨Z1978,Z6640,Z1978,Z1978⟩,(R u49 Z2920 49),Z4172⟩,⟨⟨Z952,(R Z5839 u106 106),Z952,Z952⟩,⟨Z2210,Z7067,Z2210,Z2210⟩,(R u127 Z3153 127),Z4773⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5009 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1341,Z6130,Z1341,Z1341⟩,⟨Z2505,(R Z7789 u118 118),Z2505,Z2505⟩,Z3432⟩,⟨⟨Z459,(R (R Z5258 u36 36) u100 100),Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6504,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2700,Z3765⟩,⟨⟨(R u15 Z731 15),(R (R Z5713 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6686,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u26 Z2984 26),(R (R Z4476 u36 36) u100 100)⟩,⟨⟨(R u28 Z990 28),Z5865,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2254,Z7132,Z2254,Z2254⟩,Z3202,(R Z4852 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18891 ok18891)

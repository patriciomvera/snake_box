import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s35979 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 738665112927502344) (lf 57349)) (node (lf 1466531) (lf 102265520914490) (lf 8560090982201348735014) (lf 1466531)) (node (lf 8486430125394151096454) (lf 113255335444520) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040714415) (lf 860288693293219852) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731907719) (lf 3375457) (lf 76969840640012) (lf 9731907719)) (node (lf 11142112669538808283150) (lf 702640709391581200) (lf 101162318004280) (lf 11142112669538808283150)) (node (lf 63228026216531) (lf 7896044232040197341236) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147507) (lf 828752497765449764) (lf 8121147507) (lf 8121147507))) (node (node (lf 88520417976457) (lf 878300893047848976) (lf 1098955282677858316) (lf 88520417976457)) (node (lf 93091568025198314593337364) (lf 783712100156768284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826911) (lf 9298059835337991585850) (lf 1826911) (lf 1826911)) (node (lf 68727732019261) (lf 891810587452366898) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698111123) (lf 138549404860456) (lf 6789149506826970382372) (lf 14698111123)) (node (lf 138001260109995) (lf 1116978477548601372) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781927) (lf 1117010363385905238) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 1044957722653294666) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 3375425) (lf 8560054936911655288840) (lf 1597575)) (node (lf 30239724199943) (lf 105559559241763) (lf 8560235097389424853030) (lf 30239724199943)) (node (lf 15638012041) (lf 1117024657037197352) (lf 15638012041) (lf 15638012041)) (node (lf 2105585) (lf 1044912086343999500) (lf 2105585) (lf 2105585))) (node (node (lf 11476787339) (lf 3309929) (lf 747674507984289804) (lf 11476787339)) (node (lf 1974447) (lf 79170474672144) (lf 9003056044246666379320) (lf 1974447)) (node (lf 64327135158293) (lf 900818887963639860) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 90167202013220) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 1116999919636250640) (lf 945847186716147732) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 7084333436405832597532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942183) (lf 927847082797678656) (lf 942183) (lf 942183)) (node (lf 139105000128732) (lf 909832140437930040) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 121506840682637) (lf 981891932828155950) (lf 990889785562644516) (lf 121506840682637)) (node (lf 68723839311901) (lf 981880382318559272) (lf 68723839311901) (lf 68723839311901)) (node (lf 108807751488355205487820840) (lf 105012487421960) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440913) (lf 127558113624159) (lf 3440913) (lf 3440913)))) (node (node (node (lf 303109) (lf 3260743) (lf 828737105475076104) (lf 303109)) (node (lf 31338833174537) (lf 963883583041880142) (lf 828760191998033970) (lf 31338833174537)) (node (lf 1053962173196812426) (lf 9297978763947629002798) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 122607492284436) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720901) (lf 3228021) (lf 9002812825677532119052) (lf 86321394720901)) (node (lf 100617462112403) (lf 7084360451406527102992) (lf 127550597431356) (lf 100617462112403)) (node (lf 1761481) (lf 9298276004821570879540) (lf 1761481) (lf 1761481)) (node (lf 141303956283625) (lf 909818390569893926) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691175955) (lf 85768349704220) (lf 891813885987192852) (lf 3691175955)) (node (lf 1515577) (lf 9150395794262824747036) (lf 1515577) (lf 1515577)) (node (lf 1990819) (lf 1135012667535917120) (lf 1990819) (lf 1990819)) (node (lf 2105535) (lf 111063492804668) (lf 2105535) (lf 2105535))) (node (node (lf 1564833) (lf 981883685752750132) (lf 1098968476816998436) (lf 1564833)) (node (lf 1581121) (lf 864791188308672552) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 122604673794056) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 6789032397843495747592) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 9002920909869565952008) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 1080981571400237142) (lf 9002920932959310135346) (lf 10994736874783047434250)) (node (lf 8781650092016033906830) (lf 1135002771931168814) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676543674628493180980) (lf 14764728340) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892706443) (lf 3506557) (lf 8560181039900245147660) (lf 13892706443)) (node (lf 33538661834773) (lf 864770298930003984) (lf 1044956073385853002) (lf 33538661834773)) (node (lf 138003407855819) (lf 9150512902146787754038) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332411) (lf 93464864194602) (lf 8255332411) (lf 8255332411))) (node (node (lf 1515671) (lf 107215269134376) (lf 1098987168514752532) (lf 1515671)) (node (lf 12953526455) (lf 7379562406379015110684) (lf 12953526455) (lf 12953526455)) (node (lf 1892455) (lf 981897974907617358) (lf 1892455) (lf 1892455)) (node (lf 8658034801) (lf 945864779774967878) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830161) (lf 107214598209590) (lf 1044956070835716132) (lf 6509830161)) (node (lf 1630279) (lf 900825483422728232) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 122604674187272) (lf 8389533805) (lf 8389533805)) (node (lf 3162411) (lf 909801896485748744) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 90119) (lf 3522871) (lf 747672308961034248) (lf 90119)) (node (lf 10773132748219717271556) (lf 1116994973108994106) (lf 990893084231794726) (lf 10773132748219717271556)) (node (lf 7047028807) (lf 6443139112) (lf 7047028807) (lf 7047028807)) (node (lf 70926084186217) (lf 891817738975625228) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13490069641) (lf 3490145) (lf 1044912086343385100) (lf 13490069641)) (node (lf 11745452199) (lf 7084252365015470014480) (lf 9002902921859335503928) (lf 11745452199)) (node (lf 12470512451469814947858) (lf 9150422829054728552500) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7986896951) (lf 891817740586237988) (lf 7986896951) (lf 7986896951))) (node (node (lf 10805715085) (lf 878304191582781456) (lf 90163980304404) (lf 10805715085)) (node (lf 134702322573477) (lf 864776894657396764) (lf 134702322573477) (lf 134702322573477)) (node (lf 778319) (lf 1135009369000935482) (lf 778319) (lf 778319)) (node (lf 14020102025499227619436) (lf 909832140035276850) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 8043618171440365453450) (lf 819750800632234030) (lf 7748380198661611896868) (lf 8043618171440365453450)) (node (lf 1126004372998078634) (lf 1116978477548699676) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66528037642343) (lf 122604673818632) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326211) (lf 1098989367538212938) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3506497) (lf 7453286321284087955464) (lf 1597587)) (node (lf 100617059360903) (lf 1116998268757737507) (lf 120957420011558) (lf 100617059360903)) (node (lf 7181295691) (lf 7084360467899201519662) (lf 7181295691) (lf 7181295691)) (node (lf 7852679251) (lf 1098983321835044876) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 3260781) (lf 990883186882166796) (lf 13624500363)) (node (lf 1974465) (lf 1080943082922639376) (lf 945866977925742652) (lf 1974465)) (node (lf 65426781003847) (lf 8043708256622689763380) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077753) (lf 1099000915631702052) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 945853788618670227) (lf 783715955829489692) (lf 93462515236884) (lf 945853788618670227)) (node (lf 101717107957911) (lf 9150368772665060474908) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925349) (lf 105559559405632) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 1004418177973239864) (lf 1056879) (lf 1056879))) (node (node (lf 120956816408716) (lf 1080971124630487086) (lf 828752495416639524) (lf 120956816408716)) (node (lf 95509714830349899919687708) (lf 1135002771930857512) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 132506789404873) (lf 738665112055087112) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178773) (lf 134155183489119) (lf 3178773) (lf 3178773)))) (node (node (node (lf 90169349832837) (lf 3162443) (lf 945830694041911304) (lf 90169349832837)) (node (lf 57728185999397) (lf 1080977173353726030) (lf 828760195219259442) (lf 57728185999397)) (node (lf 7315480589) (lf 9150422825756193669166) (lf 7315480589) (lf 7315480589)) (node (lf 9224480056519836713138) (lf 12818284564) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 702640716170477700) (lf 3375481) (lf 7748461250260765179916) (lf 702640716170477700)) (node (lf 102816619585683) (lf 9150395787665754980368) (lf 909835983628353606) (lf 102816619585683)) (node (lf 1794139) (lf 9297996782744185028662) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 120959098208294) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10256777044238822162438) (lf 1135014318951071772) (lf 1044936275599491092) (lf 10256777044238822162438)) (node (lf 35737953558569) (lf 7379517370382741323804) (lf 35737953558569) (lf 35737953558569)) (node (lf 860261) (lf 927851480844189768) (lf 860261) (lf 860261)) (node (lf 2056383) (lf 122609640030268) (lf 2056383) (lf 2056383))) (node (node (lf 1564827) (lf 1080962877555081268) (lf 8560181053094384680996) (lf 1564827)) (node (lf 11806492703664705601568) (lf 1080963973643681832) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 909832137216704520) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 7748263089678137262088) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 9002956938666584981512) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 1080983770423492698) (lf 9002956961756329164850) (lf 15772016811)) (node (lf 16174882961) (lf 9150666020136072118318) (lf 16174882961) (lf 16174882961)) (node (lf 139104664576181) (lf 7248273428) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 990902978091761676) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 8855301925681393827856) (lf 9003056054142271029322) (lf 64324987412501)) (node (lf 9224371956933029675210) (lf 963870382258569270) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 945860936517435434) (lf 16980599019) (lf 16980599019))) (node (node (lf 1515657) (lf 13086916648) (lf 1098989367538040852) (lf 1515657)) (node (lf 136902151184565) (lf 864776896805077020) (lf 136902151184565) (lf 136902151184565)) (node (lf 7047274535) (lf 1117010363385823316) (lf 7047274535) (lf 7047274535)) (node (lf 8657969217) (lf 1044943978019749958) (lf 8657969217) (lf 8657969217))) (node (node (lf 12953329821) (lf 107214598307894) (lf 9003056033251550101540) (lf 12953329821)) (node (lf 12027664488512367419398) (lf 981890277923356712) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 7584211047) (lf 76972189450252) (lf 7584211047) (lf 7584211047)) (node (lf 3359023) (lf 74774038609928) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 990883186613731336) (lf 1106053)) (node (lf 10773348927598900822020) (lf 927847087293972544) (lf 891803990382575654) (lf 10773348927598900822020)) (node (lf 1477237857281687560) (lf 117654187327528) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1657395039200723052) (lf 909804096918732812) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 2885804043) (lf 3195235) (lf 6789140486433576091660) (lf 2885804043)) (node (lf 16040452263) (lf 9297861653864642740240) (lf 990907379091128376) (lf 16040452263)) (node (lf 133605361344659) (lf 864790090139303988) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 945860936114782244) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 107212048072720) (lf 120957285203988) (lf 1204243)) (node (lf 134152768102578) (lf 963856087935942684) (lf 134152768102578) (lf 134152768102578)) (node (lf 193522637217886) (lf 9298276008120105762874) (lf 193522637217886) (lf 193522637217886)) (node (lf 14020088513050675347516) (lf 120958225211442) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537050976269) (lf 864786796906020910) (lf 9002758795676143108132) (lf 33537050976269)) (node (lf 35738222026805) (lf 9298275991627431346204) (lf 35738222026805) (lf 35738222026805)) (node (lf 57731273269289) (lf 122606552866852) (lf 57731273269289) (lf 57731273269289)) (node (lf 3178761) (lf 1044950569250971730) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 801715507710803976) (lf 1409359877)) (node (lf 819750800901554310) (lf 1135014321366990912) (lf 801734196187250730) (lf 819750800901554310)) (node (lf 58829979639883) (lf 9150395804158429397038) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332435) (lf 90166329114644) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140957195) (lf 3375473) (lf 8560054939110678544396) (lf 1140957195)) (node (lf 1466419) (lf 7379481334988652527632) (lf 1098989367538040892) (lf 1466419)) (node (lf 12618104422856248672278) (lf 1080962874132299828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872496543863466164280) (lf 801731999512805414) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46732801187861) (lf 878304192388087836) (lf 97860561813524) (lf 46732801187861)) (node (lf 135802102669463) (lf 7084360458003596869660) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925351) (lf 963875879816708160) (lf 1925351) (lf 1925351)) (node (lf 1007711) (lf 105015709368376) (lf 1007711) (lf 1007711))) (node (node (lf 270351) (lf 1135014320159031342) (lf 8560118002699601379364) (lf 270351)) (node (lf 532543) (lf 900818886352863272) (lf 532543) (lf 532543)) (node (lf 136904835899593) (lf 1004393985495842824) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326229) (lf 1099005865245966440) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 1098953083654209544) (lf 2617319431)) (node (lf 10920940888539839889416) (lf 119859854393428) (lf 1044932977064640562) (lf 10920940888539839889416)) (node (lf 12322920488879339945998) (lf 864786792409727022) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727329415253) (lf 122608834625556) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3154255887) (lf 3473785) (lf 891789696731414540) (lf 3154255887)) (node (lf 8929061900174174208146) (lf 9150404794865009737744) (lf 1098999268645961798) (lf 8929061900174174208146)) (node (lf 12765696389844702937114) (lf 7896071254737473241142) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16712016057) (lf 1044926379995160614) (lf 16712016057) (lf 16712016057))) (node (node (lf 1761431) (lf 98966985670696) (lf 111055640952852) (lf 1761431)) (node (lf 66524816023605) (lf 7084387479601361141788) (lf 66524816023605) (lf 66524816023605)) (node (lf 7315693605) (lf 963880277863219272) (lf 7315693605) (lf 7315693605)) (node (lf 1958111) (lf 12818677820) (lf 1958111) (lf 1958111))) (node (node (lf 1826967) (lf 1135014320561684532) (lf 990902979702374436) (lf 1826967)) (node (lf 1153027620231119008) (lf 900822184887795752) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250155) (lf 945830694914506760) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 9002641686692668473352) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541129293829) (lf 3473751) (lf 1044909887589253128) (lf 22541129293829)) (node (lf 1400997) (lf 136352529055840) (lf 1044932977333436466) (lf 1400997)) (node (lf 16107815056) (lf 819754093865517108) (lf 16107815056) (lf 16107815056)) (node (lf 139104664461493) (lf 134153237331988) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10035172900632860393480) (lf 3539327) (lf 8560235083095773691916) (lf 10035172900632860393480)) (node (lf 31339638464533) (lf 79171280338960) (lf 1098999269451268178) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 7379562422871689527354) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 105014769844266) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 6442778659) (lf 127558113624084) (lf 3959660571)) (node (lf 1531963) (lf 900805693824106524) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 131948912312404) (lf 6912794663) (lf 6912794663)) (node (lf 17249050817) (lf 122608834936902) (lf 17249050817) (lf 17249050817))) (node (node (lf 1335331) (lf 1135014320695902262) (lf 7453250308979743342630) (lf 1335331)) (node (lf 118211393167559) (lf 1135012667535654952) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194347) (lf 1004392886252634124) (lf 16175194347) (lf 16175194347)) (node (lf 3522863) (lf 6567779555349635563528) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 765686707470549000) (lf 1597573)) (node (lf 1026919682161262724) (lf 963875884313002048) (lf 1098969576328626214) (lf 1026919682161262724)) (node (lf 15638012103) (lf 1117012562409111592) (lf 15638012103) (lf 15638012103)) (node (lf 1974511) (lf 120959097995276) (lf 1974511) (lf 1974511))) (node (node (lf 9597722763) (lf 3342691) (lf 990882087370522636) (lf 9597722763)) (node (lf 131403384938639) (lf 837748699420753936) (lf 1044956072177893432) (lf 131403384938639)) (node (lf 1089990970752647314) (lf 8855301945472603127860) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 120957285687332) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570224147) (lf 89619862126608) (lf 828753594659684372) (lf 5570224147)) (node (lf 31339772796967) (lf 1116978477548240924) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585337444088922144) (lf 900825485033406528) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1153060609606975708) (lf 1098983324385181746) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10478020867438799962124) (lf 107214061338670) (lf 801730897652367396) (lf 10478020867438799962124)) (node (lf 68723570860085) (lf 864786790262095912) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642281) (lf 122608834625599) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326217) (lf 1098993770618060882) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 7453313342881852227592) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 1080973874818842696) (lf 8560181056392919564330) (lf 8486322024707295297670)) (node (lf 129206509461643) (lf 819750795330633774) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846332147) (lf 122606686879764) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946296333) (lf 3482023) (lf 7748434228663000907788) (lf 1946296333)) (node (lf 92487031301390908245950482) (lf 8855220860888101011472) (lf 1098993765584617532) (lf 92487031301390908245950482)) (node (lf 14430134423) (lf 1116991671688233012) (lf 14430134423) (lf 14430134423)) (node (lf 16712130805) (lf 105014501015590) (lf 16712130805) (lf 16712130805))) (node (node (lf 10182981059645083369476) (lf 900827138327379996) (lf 1044932977064558612) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 7896017197248293535772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 8855419045659984740416) (lf 1990891) (lf 1990891)) (node (lf 2105595) (lf 1099000916973879352) (lf 2105595) (lf 2105595))) (node (node (lf 86441664369572614215221262) (lf 864790095440904244) (lf 945846087204700196) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 1080962874132037672) (lf 1581247) (lf 1581247)) (node (lf 1117020816129425608) (lf 828737104602660872) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473693) (lf 630578715964833800) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3490127) (lf 9002902895471056437256) (lf 10134560903)) (node (lf 32438747488267) (lf 138551552344148) (lf 8560181060790966075442) (lf 32438747488267)) (node (lf 13893197967) (lf 963865983540953134) (lf 13893197967) (lf 13893197967)) (node (lf 66528305913909) (lf 115461539381268) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956875) (lf 3219847) (lf 1044912086343712780) (lf 9731956875)) (node (lf 31339638579237) (lf 9150422809263519252496) (lf 990907380299087946) (lf 31339638579237)) (node (lf 121510733439131) (lf 900819986669961270) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615723) (lf 1098983323579875366) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642887) (lf 102265520603176) (lf 7248248852) (lf 14429642887)) (node (lf 11511308769138242388008) (lf 837755299040804892) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 16443580645) (lf 1135017065582428232) (lf 16443580645) (lf 16443580645)) (node (lf 8658067577) (lf 134148203995196) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830097) (lf 878307492667850806) (lf 990907377748951076) (lf 2214830097)) (node (lf 696393) (lf 102261024309288) (lf 696393) (lf 696393)) (node (lf 7584194667) (lf 1044940126038065160) (lf 7584194667) (lf 7584194667)) (node (lf 3227943) (lf 801715503818244104) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605864921497911300) (lf 3391835) (lf 747674506507747340) (lf 79791760605864921497911300)) (node (lf 11409850508) (lf 1135039058432458864) (lf 909828284765143096) (lf 11409850508)) (node (lf 50033618231379) (lf 7084387492795500675124) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498612) (lf 860280998322323492) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1224996691971768328) (lf 89619861667856) (lf 120955675181068) (lf 1224996691971768328)) (node (lf 64325524299813) (lf 963849491537641488) (lf 127558113656936) (lf 64325524299813)) (node (lf 138553297944732) (lf 9150449853951027707962) (lf 138553297944732) (lf 138553297944732)) (node (lf 9298289549712696230074) (lf 860288695843356722) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 131954482479144) (lf 1099005860212703252) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 9150512887853136592924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257831) (lf 1135039055815114836) (lf 15638257831) (lf 15638257831)) (node (lf 1157563659344281792) (lf 120959835824202) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 417827) (lf 927848738104918074) (lf 801731997163995174) (lf 417827)) (node (lf 127008023109831) (lf 109957605818408) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943823) (lf 860280996711710732) (lf 16040943823) (lf 16040943823)) (node (lf 3277107) (lf 7453223270889304653832) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 9002749773083725561864) (lf 90117)) (node (lf 1351717) (lf 107214866743354) (lf 801732000385220646) (lf 1351717)) (node (lf 8486466154191170060422) (lf 113256140750888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855513644349823500462) (lf 1004403881369075724) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13490004103) (lf 3408225) (lf 909804095509004300) (lf 13490004103)) (node (lf 11142328850567594852390) (lf 6420169578360718196752) (lf 1098979471933276216) (lf 11142328850567594852390)) (node (lf 63227757748243) (lf 8043618184630142189620) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147479) (lf 1004403882979688484) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 819744752043212816) (lf 747687700647411732) (lf 9731940489)) (node (lf 93091568025198314593222676) (lf 810733698323644444) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 794719) (lf 102261024522298) (lf 794719) (lf 794719)) (node (lf 70926889558125) (lf 891817741525762098) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627467) (lf 138551552344104) (lf 747687702123823140) (lf 12550627467)) (node (lf 138001260109979) (lf 1134992876326518812) (lf 138001260109979) (lf 138001260109979)) (node (lf 15503777959) (lf 1135024762163822678) (lf 15503777959) (lf 15503777959)) (node (lf 3260675) (lf 111063493083210) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3408193) (lf 765686710691774472) (lf 1204363)) (node (lf 56628540203047) (lf 105564055797824) (lf 945847188461338662) (lf 56628540203047)) (node (lf 15638012041) (lf 1135039055815114792) (lf 15638012041) (lf 15638012041)) (node (lf 1990771) (lf 1044957718492545036) (lf 1990771) (lf 1990771))) (node (node (lf 13624270987) (lf 3342697) (lf 7305658327697637818380) (lf 13624270987)) (node (lf 16174817455) (lf 963849490866176016) (lf 909835981346619452) (lf 16174817455)) (node (lf 7852433429) (lf 8855337974269622157364) (lf 7852433429) (lf 7852433429)) (node (lf 2039929) (lf 122606553235492) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 1134996725959720976) (lf 1044926379994693652) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 783712102706954268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942187) (lf 9150512907644345892928) (lf 942187) (lf 942187)) (node (lf 140754468896988) (lf 909828286174543928) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 87971467575436) (lf 95668451147822) (lf 8560090981101837107236) (lf 87971467575436)) (node (lf 68723570810909) (lf 95663954444328) (lf 68723570810909) (lf 68723570810909)) (node (lf 108807456308923179341512744) (lf 74773166194696) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457297) (lf 14765514860) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9002839845076273135624) (lf 9463472261)) (node (lf 57728185999399) (lf 981897981551394894) (lf 7748461271151486107698) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 7084387489496965791790) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 105015708942356) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940485) (lf 3277173) (lf 828739301277106188) (lf 9731940485)) (node (lf 133602945179827) (lf 810727103401459728) (lf 1099005860212703292) (lf 133602945179827)) (node (lf 2040023) (lf 7084387493895012302902) (lf 2040023) (lf 2040023)) (node (lf 17249018101) (lf 1004413778718703654) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838659603) (lf 107212853477404) (lf 909828284765110292) (lf 5838659603)) (node (lf 35737953558581) (lf 9297969746852769595420) (lf 35737953558581) (lf 35737953558581)) (node (lf 8929278100447367282850) (lf 9150666030031676768320) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056439) (lf 111057050353724) (lf 2056439) (lf 2056439))) (node (node (lf 1826977) (lf 981891933230809140) (lf 7453376408669798318116) (lf 1826977)) (node (lf 11806208975238779568160) (lf 900819985864507432) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742763) (lf 891817738707189768) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 630578718649188360) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 990907375869902856) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 1135024766928781398) (lf 990907378688475186) (lf 10994736881380117200906)) (node (lf 16174932169) (lf 1080959575597514798) (lf 16174932169) (lf 16174932169)) (node (lf 112434676557187076642734132) (lf 14967078932) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11745222791) (lf 3539325) (lf 891789699281633292) (lf 11745222791)) (node (lf 64325524299827) (lf 7896071233846752313360) (lf 120959835930698) (lf 64325524299827)) (node (lf 120410684874907) (lf 100062001266742) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255266907) (lf 122606955495466) (lf 8255266907) (lf 8255266907))) (node (node (lf 12416458889) (lf 109964249595944) (lf 120959835652116) (lf 12416458889)) (node (lf 136902151184567) (lf 7600923335263932383260) (lf 136902151184567) (lf 136902151184567)) (node (lf 7449944167) (lf 1117005965339394126) (lf 7449944167) (lf 7449944167)) (node (lf 8658034785) (lf 1004418178912763974) (lf 8658034785) (lf 8658034785))) (node (node (lf 6510092321) (lf 981884785264377910) (lf 120957285793828) (lf 6510092321)) (node (lf 47834058006599) (lf 927847081589604392) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788193594314408036) (lf 1098983321566609416) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244331) (lf 945830694041583624) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155655) (lf 3277113) (lf 7305658325498614562824) (lf 155655)) (node (lf 10773348927599102173218) (lf 1116999922454822970) (lf 8560118003799113007142) (lf 10773348927599102173218)) (node (lf 4899528713) (lf 131948912214056) (lf 4899528713) (lf 4899528713)) (node (lf 13577380161132323242088) (lf 891789698409218060) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 900799099506311300) (lf 3514795) (lf 76973061865484) (lf 900799099506311300)) (node (lf 11745452175) (lf 702640712344371216) (lf 990902981044551736) (lf 11745452175)) (node (lf 12470512453668838203410) (lf 9297996781644673400884) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7986798647) (lf 1004411579561197604) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187981) (lf 864770297587589136) (lf 891802890870751252) (lf 1187981)) (node (lf 134702591025317) (lf 900805692213231644) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827035) (lf 1116994970223116346) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419772) (lf 945860937054306354) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1286173) (lf 878301994572759086) (lf 990883188492779556) (lf 1286173)) (node (lf 1126004372998078618) (lf 1134992876326617116) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 62129454243881) (lf 105012488036360) (lf 62129454243881) (lf 62129454243881)) (node (lf 3350935) (lf 1099000918181838922) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7748434226463977652232) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 1116999922857476160) (lf 1098999266498478118) (lf 127005875364007)) (node (lf 7181393995) (lf 810743596075876398) (lf 7181393995) (lf 7181393995)) (node (lf 7852679219) (lf 1098955282677751820) (lf 7852679219) (lf 7852679219))) (node (node (lf 7453250302387237781643) (lf 3309933) (lf 8560036924712169029644) (lf 7453250302387237781643)) (node (lf 1974417) (lf 1116971880478474256) (lf 120959835652156) (lf 1974417)) (node (lf 47834326425623) (lf 927840485727911988) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259515496) (lf 860280998456541222) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 46731190509587) (lf 878297595318222876) (lf 909820588183601172) (lf 46731190509587)) (node (lf 135802102669491) (lf 9297942725255005323292) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990885) (lf 1080969471202066496) (lf 1990885) (lf 1990885)) (node (lf 1056863) (lf 120958627864632) (lf 1056863) (lf 1056863))) (node (node (lf 120957017759884) (lf 1116988376039227438) (lf 7305739405685070168100) (lf 120957017759884)) (node (lf 11658900734477227950108) (lf 819754091852234792) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 136904835915977) (lf 1004392885984198664) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227925) (lf 127556167499880) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3244363) (lf 120955406352392) (lf 1105927)) (node (lf 57727112224777) (lf 1117005970372755534) (lf 9002839868166017318962) (lf 57727112224777)) (node (lf 892941) (lf 9297996778346138517550) (lf 892941) (lf 892941)) (node (lf 2007157) (lf 14965768212) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 3408249) (lf 990893082486964236) (lf 1171471)) (node (lf 6863008549520194945170) (lf 9297969740255699828752) (lf 990907380030652486) (lf 6863008549520194945170)) (node (lf 12765696389844703002698) (lf 7379562420672666271798) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16712114361) (lf 120957419905062) (lf 16712114361) (lf 16712114361))) (node (node (lf 1237139) (lf 95660598951971) (lf 101162317971476) (lf 1237139)) (node (lf 66524816023607) (lf 819740899725983772) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258149) (lf 109957605916744) (lf 7047258149) (lf 7047258149)) (node (lf 2023663) (lf 14765514812) (lf 2023663) (lf 2023663))) (node (node (lf 1826971) (lf 1080971125033140276) (lf 891802893421166628) (lf 1826971)) (node (lf 11806492703664705568800) (lf 1116992771199516712) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943819) (lf 909801897895477256) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 990868892962357256) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3359063) (lf 1044956068956667912) (lf 1122313)) (node (lf 12550758539) (lf 1117012567442522202) (lf 1044956071775240242) (lf 12550758539)) (node (lf 16107815112) (lf 9298276001523035996206) (lf 16107815112) (lf 16107815112)) (node (lf 139104933028069) (lf 12818677780) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187857) (lf 3441023) (lf 8560199054298754662412) (lf 1187857)) (node (lf 33538930286629) (lf 9150449830861283524624) (lf 1098989367538319434) (lf 33538930286629)) (node (lf 8191345281055680184474) (lf 8855401025763917086774) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 1004418177033715754) (lf 16980599003) (lf 16980599003))) (node (node (lf 101165808402568) (lf 117660831105064) (lf 120960372588564) (lf 101165808402568)) (node (lf 16711622837) (lf 8855301932278463594524) (lf 16711622837) (lf 16711622837)) (node (lf 7449927751) (lf 119853210615892) (lf 7449927751) (lf 7449927751)) (node (lf 8657838145) (lf 1044943972181205062) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319057) (lf 1080963977066709046) (lf 1098968476817391652) (lf 1319057)) (node (lf 12027736546106405347334) (lf 105559559241768) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7584211023) (lf 122604941901836) (lf 7584211023) (lf 7584211023)) (node (lf 3440943) (lf 1098953083653881864) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 8560036922513145774088) (lf 1138821)) (node (lf 12148056197) (lf 927848738507571264) (lf 120957419618342) (lf 12148056197)) (node (lf 1646791) (lf 1080981565829988392) (lf 1646791) (lf 1646791)) (node (lf 1657395039200723048) (lf 945860934504169484) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 2885902347) (lf 3228003) (lf 738667308729532428) (lf 2885902347)) (node (lf 16040452239) (lf 783705503087001616) (lf 8560235107285029503032) (lf 16040452239)) (node (lf 1089990970954113218) (lf 7896071253637961613364) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 945846088077295652) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 963877532305375248) (lf 1044925280483049492) (lf 3422724115)) (node (lf 134152566751396) (lf 981870486713860124) (lf 134152566751396) (lf 134152566751396)) (node (lf 193520556818464) (lf 900825484228100160) (lf 193520556818464) (lf 193520556818464)) (node (lf 14020102025498824900668) (lf 1044940128856637490) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 85835946946058649289785356) (lf 878307492130979886) (lf 6789167521225479897124) (lf 85835946946058649289785356)) (node (lf 35738222026781) (lf 810743593928343592) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642341) (lf 105014367084580) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211529) (lf 115461539594322) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 9002812823478508863496) (lf 2483101701)) (node (lf 1035927981531652258) (lf 981894683016511560) (lf 9002812842170206535722) (lf 1035927981531652258)) (node (lf 12175328519692063694858) (lf 9297969756748374245422) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8255332403) (lf 122606552645652) (lf 8255332403) (lf 8255332403))) (node (node (lf 1946263563) (lf 3408241) (lf 9002776796880513089548) (lf 1946263563)) (node (lf 32439284441139) (lf 783705505637187600) (lf 120960372588604) (lf 32439284441139)) (node (lf 12618104422856248573974) (lf 1135006070466052148) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259417144) (lf 1004400584578973734) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10182836931262867980292) (lf 864776894657355804) (lf 891810587452260372) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 7379508363183486566428) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 8855401031261475225664) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 101162318291000) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 819754099167117364) (lf 828752498637864996) (lf 221207)) (node (lf 516155) (lf 98961684070440) (lf 516155) (lf 516155)) (node (lf 9150666052579048063176) (lf 860280996443275272) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293463) (lf 134153237332076) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 7453376393276635529224) (lf 4764803079)) (node (lf 10920940896786378440712) (lf 13087014996) (lf 97863783120946) (lf 10920940896786378440712)) (node (lf 12322920488879339913230) (lf 9150449847353957941294) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867109) (lf 111063492804628) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301739535) (lf 3506553) (lf 909804095509331980) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 7084387473004291375120) (lf 1044943972449714246) (lf 8929061901273685835922)) (node (lf 104576584825607806998102042) (lf 864791190456238134) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445854497302812360888) (lf 105014501408806) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282159251) (lf 107214463729704) (lf 115454224334868) (lf 12282159251)) (node (lf 66524279119913) (lf 7379535384781250838556) (lf 66524279119913) (lf 66524279119913)) (node (lf 958565) (lf 981894676372734024) (lf 958565) (lf 958565)) (node (lf 1958079) (lf 7248535612) (lf 1958079) (lf 1958079))) (node (node (lf 1564815) (lf 837769597188259894) (lf 8560199067492894195748) (lf 1564815)) (node (lf 1630403) (lf 102260219002920) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 1004418174752014344) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 738665108095533064) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40134926016521) (lf 3490135) (lf 9003056017858387312648) (lf 40134926016521)) (node (lf 1400973) (lf 138549404860512) (lf 9003056040948131495986) (lf 1400973)) (node (lf 131955221397648) (lf 819754094670823476) (lf 131955221397648) (lf 131955221397648)) (node (lf 1135043461982863588) (lf 134155384815636) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224988445433233416) (lf 107214597963811) (lf 945832894810177548) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 1080943082922999824) (lf 1044950569519480914) (lf 64325255864357)) (node (lf 139103053766813) (lf 864793388674187322) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250203) (lf 93465736896554) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 10939531304) (lf 14764834836) (lf 6107144219)) (node (lf 33539064487979) (lf 9150485866255372320796) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040927463) (lf 136347495694420) (lf 16040927463) (lf 16040927463)) (node (lf 17249018097) (lf 1098987173548294214) (lf 17249018097) (lf 17249018097))) (node (node (lf 303139) (lf 864793393975787578) (lf 8560054953404329705510) (lf 303139)) (node (lf 127007486189767) (lf 927851479636181032) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194343) (lf 860278797688422412) (lf 16175194343) (lf 16175194343)) (node (lf 3162419) (lf 6789140484234552836104) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3309885) (lf 7305676339897124077576) (lf 1138823)) (node (lf 1368103) (lf 963877535526600768) (lf 891803992932794406) (lf 1368103)) (node (lf 13490512009) (lf 131948912312360) (lf 13490512009) (lf 13490512009)) (node (lf 17248952553) (lf 120955675074572) (lf 17248952553) (lf 17248952553))) (node (node (lf 10403029131) (lf 3178857) (lf 8560027917512914272268) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 864770297587630096) (lf 120958627971128) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 9150449850652492824628) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 1044940127917113380) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422773267) (lf 107212048171024) (lf 91263491948564) (lf 3422773267)) (node (lf 30239992635415) (lf 1134992876326158364) (lf 30239992635415) (lf 30239992635415)) (node (lf 843877) (lf 8855337980866691924032) (lf 843877) (lf 843877)) (node (lf 140754468946164) (lf 1099000916571226162) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10478020865789331144716) (lf 963865988708352046) (lf 7305712384087305895972) (lf 10478020865789331144716)) (node (lf 68723570860061) (lf 900815587817930792) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129453998121) (lf 12818677855) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457291) (lf 1098993765584724050) (lf 3457291) (lf 3457291)))) (node (node (node (lf 106501) (lf 3162439) (lf 7748461248061741924360) (lf 106501)) (node (lf 31338833174565) (lf 1117002671837872200) (lf 7748542331546732412970) (lf 31338833174565)) (node (lf 1053962173398212802) (lf 819750796135940142) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662547) (lf 105014769303572) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720907) (lf 3506545) (lf 990889783952031756) (lf 86321394720907)) (node (lf 92487031319405306755432466) (lf 9150368766067990708240) (lf 127558113624124) (lf 92487031319405306755432466)) (node (lf 16577650887) (lf 1135006070466150452) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554745) (lf 122606687060006) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980840616371454885892) (lf 107212853379100) (lf 97863783038996) (lf 83418980840616371454885892)) (node (lf 9076653869361651925142) (lf 8043591149838238384156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925315) (lf 9150566950839874437184) (lf 1925315) (lf 1925315)) (node (lf 2105591) (lf 108864469516348) (lf 2105591) (lf 2105591))) (node (node (lf 1319067) (lf 878307492533633076) (lf 120957285400612) (lf 1319067)) (node (lf 1564859) (lf 1116991671687872552) (lf 1564859) (lf 1564859)) (node (lf 1117024664621465800) (lf 1004403881100640264) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3490077) (lf 6051162634893771505672) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 990902977823326216) (lf 11208302727)) (node (lf 58827831894059) (lf 981902377450422358) (lf 891810590002561074) (lf 58827831894059)) (node (lf 16040714439) (lf 95663954755630) (lf 16040714439) (lf 16040714439)) (node (lf 68727329169461) (lf 115455096930324) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956871) (lf 3391869) (lf 76973062193164) (lf 9731956871)) (node (lf 31339638579221) (lf 9297996761853464100880) (lf 8560235117180634153034) (lf 31339638579221)) (node (lf 138003542139083) (lf 900819987475267638) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 1099000915765919782) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 107214866432040) (lf 134148203708436) (lf 14429905047)) (node (lf 106115288719541) (lf 8855274910680699322396) (lf 106115288719541) (lf 106115288719541)) (node (lf 15638241445) (lf 9298276015816687157320) (lf 15638241445) (lf 15638241445)) (node (lf 8658067569) (lf 134155384815676) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346525) (lf 900827140072210486) (lf 8560235096289913225252) (lf 4362346525)) (node (lf 827477) (lf 1080966172666970152) (lf 827477) (lf 827477)) (node (lf 8389501035) (lf 1044909887320743944) (lf 8389501035) (lf 8389501035)) (node (lf 3326247) (lf 828737101985120264) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205152082650513412) (lf 3473755) (lf 765688905285664780) (lf 9740205152082650513412)) (node (lf 1433647) (lf 1135039060579942512) (lf 945857082320977976) (lf 1433647)) (node (lf 63227757764691) (lf 7379535397975390371892) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135041812513980596) (lf 860285396368900132) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 79724190736521) (lf 107212047712272) (lf 1098999264753647628) (lf 79724190736521)) (node (lf 64325524299797) (lf 981863890047156240) (lf 1099005867192123496) (lf 64325524299797)) (node (lf 138553297944732) (lf 9298023806540972556346) (lf 138553297944732) (lf 138553297944732)) (node (lf 2072701) (lf 1004403883919212594) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 136347495235619) (lf 134148204101652) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 981870486714220572) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911047) (lf 1135043453861691476) (lf 16040911047) (lf 16040911047)) (node (lf 3162371) (lf 122610312101962) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 107214866645050) (lf 7453286337776762372134) (lf 1351843)) (node (lf 118211393151111) (lf 1080973869248479272) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943791) (lf 1004396184787566604) (lf 16040943791) (lf 16040943791)) (node (lf 3309875) (lf 7748371176069194350600) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3473719) (lf 6272640657369000624136) (lf 155653)) (node (lf 29139809902597) (lf 1080966176089964602) (lf 9002812839971183280166) (lf 29139809902597)) (node (lf 8486466157489704943750) (lf 1117005965339246632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 105012756185100) (lf 1974385) (lf 1974385))) (node (node (lf 9731907717) (lf 3440993) (lf 945832893064839180) (lf 9731907717)) (node (lf 11142328850567594852366) (lf 6641530507245635469328) (lf 8560181064089500958776) (lf 11142328850567594852366)) (node (lf 12470512453668972429395) (lf 837768493180338228) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8121147447) (lf 105014366797860) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 878301992559493136) (lf 801730896981164052) (lf 9731940489)) (node (lf 101716973740197) (lf 819740897712603164) (lf 101716973740197) (lf 101716973740197)) (node (lf 778331) (lf 1080966172667183162) (lf 778331) (lf 778331)) (node (lf 70926889558077) (lf 891810589130145842) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698111115) (lf 810743601377476654) (lf 7305658340891777351716) (lf 14698111115)) (node (lf 138001260044443) (lf 963856088607408156) (lf 138001260044443) (lf 138001260044443)) (node (lf 9076870068535266164902) (lf 1117024657037197408) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3285391) (lf 111057922941002) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3440961) (lf 801715504489578504) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 107215269396544) (lf 9002956955159259398182) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1135043453861691432) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 105012756578316) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476885643) (lf 3178861) (lf 7453232280287582666764) (lf 11476885643)) (node (lf 16174669969) (lf 981863889644093456) (lf 1044943972181000252) (lf 16174669969)) (node (lf 1531287650685304852) (lf 9150485879449511854132) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 66528440393833) (lf 1098983323445657636) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161240211) (lf 89620666974236) (lf 91266713174036) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 783712103512260636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 13060808272824844976162) (lf 963875879145603136) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 1056891) (lf 945860937456959544) (lf 1056891) (lf 1056891))) (node (node (lf 120957017759898) (lf 107214061436974) (lf 801730900873592868) (lf 120957017759898)) (node (lf 11658630518499585720348) (lf 1080959575597105192) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 108807751456828358694338600) (lf 122604673466376) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490065) (lf 14764834911) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 891787497708158984) (lf 11074084997)) (node (lf 57727112241161) (lf 113260637192270) (lf 990893085037101106) (lf 57727112241161)) (node (lf 893003) (lf 837765193840148526) (lf 893003) (lf 893003)) (node (lf 16846315699) (lf 101161445556244) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537279629) (lf 3309941) (lf 7305739392490930634764) (lf 10537279629)) (node (lf 102816485367955) (lf 810727104206766096) (lf 134148204101692) (lf 102816485367955)) (node (lf 2040009) (lf 837769591886659638) (lf 2040009) (lf 2040009)) (node (lf 141303956283577) (lf 945860936248999974) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3691175943) (lf 1080971123422527516) (lf 945857082320945172) (lf 3691175943)) (node (lf 31339772813353) (lf 6863008536317934354460) (lf 31339772813353) (lf 31339772813353)) (node (lf 7315726437) (lf 9298239982621621616704) (lf 7315726437) (lf 7315726437)) (node (lf 2056431) (lf 122609103093820) (lf 2056431) (lf 2056431))) (node (node (lf 1269911) (lf 98966986031156) (lf 7748524313849688014884) (lf 1269911)) (node (lf 11806492703664705601592) (lf 100061195714600) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449960491) (lf 891787499385962504) (lf 7449960491) (lf 7449960491)) (node (lf 3490079) (lf 7305541231908302716936) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3293523) (lf 8560235080896750436360) (lf 13355901063)) (node (lf 12550791339) (lf 119857706958938) (lf 8560235103986494619698) (lf 12550791339)) (node (lf 13893181585) (lf 1116988373153349678) (lf 13893181585) (lf 13893181585)) (node (lf 139104933028083) (lf 127556167467028) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706439) (lf 3359103) (lf 9002902897670079692812) (lf 13892706439)) (node (lf 29140480991253) (lf 8043645186436697161744) (lf 1098999268914397258) (lf 29140480991253)) (node (lf 138003407855771) (lf 1080963973643927606) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 891817740988891178) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319049) (lf 113262784528424) (lf 1044946171204288532) (lf 1319049)) (node (lf 16711622839) (lf 864776895999770652) (lf 16711622839) (lf 16711622839)) (node (lf 7986815079) (lf 117654187327572) (lf 7986815079) (lf 7986815079)) (node (lf 8658034753) (lf 120959567388742) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319069) (lf 981891933365026870) (lf 1098999266364260388) (lf 1319069)) (node (lf 56630687899719) (lf 105558753935400) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 1099000913752653832) (lf 1957999) (lf 1957999)) (node (lf 3309867) (lf 120955406024712) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3326265) (lf 7453232278088559411208) (lf 155659)) (node (lf 10773348921001831055364) (lf 1135014320964337722) (lf 828753598149492774) (lf 10773348921001831055364)) (node (lf 57729259986953) (lf 136347495596072) (lf 57729259986953) (lf 57729259986953)) (node (lf 13577380161132323242088) (lf 1004411577950584844) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1138699) (lf 3539297) (lf 1098955282677137420) (lf 1138699)) (node (lf 16040452267) (lf 702640713149677584) (lf 8560199078488010473528) (lf 16040452267)) (node (lf 12470512453668972421138) (lf 7379562419573154644020) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7986667575) (lf 909832139095752740) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187977) (lf 864780748316999696) (lf 909817289648668692) (lf 1187977)) (node (lf 101167217918116) (lf 927827290380107804) (lf 101167217918116) (lf 101167217918116)) (node (lf 1827031) (lf 1135009369001033786) (lf 1827031) (lf 1827031)) (node (lf 14020102025499227619388) (lf 1004418177570586674) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 33537051025429) (lf 837765199141748782) (lf 8560036937906308562980) (lf 33537051025429)) (node (lf 1126004372998013082) (lf 9150666010240467468316) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66527500755017) (lf 105012756471820) (lf 66527500755017) (lf 66527500755017)) (node (lf 3482023) (lf 120960372695122) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3547567) (lf 990889783683596296) (lf 1089541)) (node (lf 127005338427527) (lf 1135012667535654947) (lf 1044926380263669798) (lf 127005338427527)) (node (lf 6107521035) (lf 810743596881182766) (lf 6107521035) (lf 6107521035)) (node (lf 7986896979) (lf 1099000914021089292) (lf 7986896979) (lf 7986896979))) (node (node (lf 1155085) (lf 3342701) (lf 747674511205515276) (lf 1155085)) (node (lf 16174817425) (lf 1134986279256391696) (lf 1044946171204288572) (lf 16174817425)) (node (lf 12618104422856248672326) (lf 9150512901047276126260) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 113643749955258445950943288) (lf 1004396186532397094) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46732801122323) (lf 878300893853155356) (lf 93465736462356) (lf 46732801122323)) (node (lf 101717107859607) (lf 6715425576528734748700) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876163) (lf 1116998268757901376) (lf 1876163) (lf 1876163)) (node (lf 1007735) (lf 1044940129259290680) (lf 1007735) (lf 1007735))) (node (node (lf 270363) (lf 1116999921649516590) (lf 7748461263454904713252) (lf 270363)) (node (lf 11658900736126696718364) (lf 837768490630152232) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 136905372803301) (lf 860278797419986952) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277077) (lf 127550597431391) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3342667) (lf 1044909887320457224) (lf 1006706695)) (node (lf 57728185999369) (lf 1135020368882270286) (lf 891810587452342322) (lf 57728185999369)) (node (lf 182526178574348) (lf 7379562416274619760686) (lf 182526178574348) (lf 182526178574348)) (node (lf 68727597867123) (lf 108864469516308) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1140973579) (lf 3424633) (lf 8560117989505461846028) (lf 1140973579)) (node (lf 8929061901273753084066) (lf 7084369458605781860368) (lf 1044956073117417542) (lf 8929061901273753084066)) (node (lf 12765570287405265141786) (lf 7600923349557583544374) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018089) (lf 122610311807014) (lf 17249018089) (lf 17249018089))) (node (node (lf 1237127) (lf 95668450738216) (lf 1098979471933243412) (lf 1237127)) (node (lf 66524279136297) (lf 9150404801462079504412) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852630117) (lf 1080973869248577608) (lf 7852630117) (lf 7852630117)) (node (lf 2023647) (lf 14764728380) (lf 2023647) (lf 2023647))) (node (node (lf 1237135) (lf 1116991674574110772) (lf 9002902910864219226148) (lf 1237135)) (node (lf 12953526433) (lf 1135007169977434152) (lf 12953526433) (lf 12953526433)) (node (lf 16040943787) (lf 1004413776705437704) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 8559919828922833928200) (lf 3227941) (lf 3227941)))) (node (node (node (lf 22541129293831) (lf 3408215) (lf 120955406745608) (lf 22541129293831)) (node (lf 15772115115) (lf 1135026965952036954) (lf 120958225317938) (lf 15772115115)) (node (lf 13826064528) (lf 6863008549512073887796) (lf 13826064528) (lf 13826064528)) (node (lf 139104933028021) (lf 7248535572) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9346855575561) (lf 3473791) (lf 9002920912068589207564) (lf 9346855575561)) (node (lf 33538930286613) (lf 9298023783451228373008) (lf 1044956073922723922) (lf 33538930286613)) (node (lf 9224371956933029675162) (lf 1116992771199860790) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 120959098241066) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 119857706909736) (lf 1044950569250865172) (lf 1269787)) (node (lf 16711688377) (lf 9150449837458353291292) (lf 16711688377) (lf 16711688377)) (node (lf 7449927719) (lf 1080983764853276756) (lf 7449927719) (lf 7449927719)) (node (lf 17249050873) (lf 108864469827654) (lf 17249050873) (lf 17249050873))) (node (node (lf 1581217) (lf 1080971125167358006) (lf 6567806593440074252326) (lf 1581217)) (node (lf 12027736550504451858438) (lf 1080969471201902632) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7584210991) (lf 860277698176778252) (lf 7584210991) (lf 7584210991)) (node (lf 3457327) (lf 6125057697579801018376) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 747672312182259720) (lf 1204357)) (node (lf 15369412773) (lf 105564055699520) (lf 1044926379994873894) (lf 15369412773)) (node (lf 15638012103) (lf 119853210615848) (lf 15638012103) (lf 15638012103)) (node (lf 1657395039200706664) (lf 945832893937762316) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5033517067) (lf 3260771) (lf 7453223273088327909388) (lf 5033517067)) (node (lf 96218744414351) (lf 810727101253877776) (lf 945857084065988664) (lf 96218744414351)) (node (lf 981902380672499858) (lf 8043645206227906461748) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 1004418176631062564) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 981874338628845584) (lf 1098968476816801812) (lf 5570207763)) (node (lf 134152768102564) (lf 85768349745180) (lf 134152768102564) (lf 134152768102564)) (node (lf 1585337444088922144) (lf 7896107289032050409536) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139105067245789) (lf 105015306715186) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10477894764999764770828) (lf 927848737299611694) (lf 8560054952304818077732) (lf 10477894764999764770828)) (node (lf 68723839311931) (lf 819750793317302312) (lf 68723839311931) (lf 68723839311931)) (node (lf 66527500738633) (lf 122606687084582) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260681) (lf 115455969452114) (lf 3260681) (lf 3260681)))) (node (node (node (lf 73733) (lf 3260741) (lf 828737102253850632) (lf 73733)) (node (lf 1035923583015338118) (lf 109957605818403) (lf 828755793951522858) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 6863008546213539004462) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 105014500835348) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559941) (lf 3441009) (lf 6789203536828359393292) (lf 15944059559941)) (node (lf 63225878470707) (lf 7895990169053459496976) (lf 1044950569250865212) (lf 63225878470707)) (node (lf 14430134471) (lf 963869282746941492) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710125199416) (lf 860288695038050342) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10182981046450943836164) (lf 864780749122306076) (lf 909824986230177812) (lf 10182981046450943836164)) (node (lf 135801968418967) (lf 7600869292068403839004) (lf 135801968418967) (lf 135801968418967)) (node (lf 1892547) (lf 9150548936441364922432) (lf 1892547) (lf 1892547)) (node (lf 909407) (lf 122607895412792) (lf 909407) (lf 909407))) (node (node (lf 221199) (lf 878301994975412276) (lf 9002839860469435924516) (lf 221199)) (node (lf 516151) (lf 963869282075574312) (lf 516151) (lf 516151)) (node (lf 1117024664621465828) (lf 860285394489851912) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391773) (lf 134148204101727) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3440975) (lf 990900778800037896) (lf 4765048839)) (node (lf 10920940896786378424328) (lf 131954482479188) (lf 1098976173398392882) (lf 10920940896786378424328)) (node (lf 13893198023) (lf 900815588623450158) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867093) (lf 111057050353684) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154239499) (lf 3539321) (lf 945832893065166860) (lf 3154239499)) (node (lf 1482805) (lf 837748701165731856) (lf 9003056051943247773766) (lf 1482805)) (node (lf 121510733439179) (lf 8855301946572114755638) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 91266713640998) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 100066497314856) (lf 14764441620) (lf 14429642899)) (node (lf 66524816023593) (lf 837755298235498524) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852564517) (lf 1080973869248675912) (lf 7852564517) (lf 7852564517)) (node (lf 9445859000902036996286) (lf 14966161468) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8191210140627507527822) (lf 878304194132918326) (lf 909817291930681380) (lf 8191210140627507527822)) (node (lf 1663171) (lf 963872580610506792) (lf 1663171) (lf 1663171)) (node (lf 1126030764498567338) (lf 120959097962504) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162407) (lf 747672307484491784) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061023700435124228) (lf 3539287) (lf 1098953083654602760) (lf 9740061023700435124228)) (node (lf 11476967565) (lf 138551552344160) (lf 1098976173398786098) (lf 11476967565)) (node (lf 16107765904) (lf 9150404814656219037748) (lf 16107765904) (lf 16107765904)) (node (lf 9298276040563618513076) (lf 860278799299035172) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224996691971784716) (lf 13086916643) (lf 9002956940865608237068) (lf 1224996691971784716)) (node (lf 64325255864341) (lf 1116971880478834704) (lf 9003056058540317540434) (lf 64325255864341)) (node (lf 16913244378) (lf 864793389479493690) (lf 16913244378) (lf 16913244378)) (node (lf 16846250171) (lf 1098983323848310826) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 13087014952) (lf 134155183489044) (lf 6107389979)) (node (lf 33539064422427) (lf 9298059818845317169180) (lf 33539064422427) (lf 33539064422427)) (node (lf 16577798375) (lf 138546787385428) (lf 16577798375) (lf 16577798375)) (node (lf 17249018049) (lf 1099000917913403462) (lf 17249018049) (lf 17249018049))) (node (node (lf 319523) (lf 878307492936286266) (lf 765703203366191142) (lf 319523)) (node (lf 113812943986823) (lf 109956800512040) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194319) (lf 747674510333100044) (lf 16175194319) (lf 16175194319)) (node (lf 3195187) (lf 738665109706276872) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204359) (lf 3326269) (lf 7453250292487068925960) (lf 1204359)) (node (lf 30239724216359) (lf 981890282822516800) (lf 909818391442309158) (lf 30239724216359)) (node (lf 1908937) (lf 136347495694376) (lf 1908937) (lf 1908937)) (node (lf 17248952553) (lf 122610311593996) (lf 17248952553) (lf 17248952553))) (node (node (lf 11476770955) (lf 3211625) (lf 738667311950757900) (lf 11476770955)) (node (lf 1581231) (lf 900799095143464976) (lf 1098999267706437688) (lf 1581231)) (node (lf 7852433491) (lf 9298023803242437673012) (lf 7852433491) (lf 7852433491)) (node (lf 16577781943) (lf 1044925280483532836) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 1080971122617221136) (lf 891803990382395412) (lf 5570453523)) (node (lf 65424633258023) (lf 6641611578635998052380) (lf 65424633258023) (lf 65424633258023)) (node (lf 942181) (lf 9150485886046581620800) (lf 942181) (lf 942181)) (node (lf 1153060609606975708) (lf 122607895019576) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10478020867438799912972) (lf 963877534318641198) (lf 7453286336677250744356) (lf 10478020867438799912972)) (node (lf 35738221977629) (lf 927837185984806952) (lf 35738221977629) (lf 35738221977629)) (node (lf 66527500509225) (lf 630578720997998600) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375377) (lf 1099000918718709842) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 990893082218528776) (lf 2483200005)) (node (lf 22542605918217) (lf 1135017070347386952) (lf 1044928579286925354) (lf 22542605918217)) (node (lf 981897982089117834) (lf 8855256906177794457646) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662515) (lf 105015306240020) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940491) (lf 3539313) (lf 8560090967907697573900) (lf 9731940491)) (node (lf 92487031319406406267060242) (lf 9297942718657935556624) (lf 14764834876) (lf 92487031319406406267060242)) (node (lf 14430036119) (lf 9150666023434607001652) (lf 14430036119) (lf 14430036119)) (node (lf 16712130793) (lf 1004411579695415334) (lf 16712130793) (lf 16712130793))) (node (node (lf 10182981059645553156100) (lf 963877533110681628) (lf 1098976173398310932) (lf 10182981059645553156100)) (node (lf 9076653869361651826838) (lf 810733701276532764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 1080969471202164800) (lf 1925283) (lf 1925283)) (node (lf 2105583) (lf 108858027065404) (lf 2105583) (lf 2105583))) (node (node (lf 1319063) (lf 900827139937992756) (lf 1044925280483246116) (lf 1319063)) (node (lf 1564855) (lf 1135006070465789992) (lf 1564855) (lf 1564855)) (node (lf 1117024664621449416) (lf 74771019038728) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522845) (lf 6124949611188743929864) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3162451) (lf 8560199052099731406856) (lf 13355786375)) (node (lf 10994520702000933650442) (lf 981902379597906006) (lf 9002902918560800620594) (lf 10994520702000933650442)) (node (lf 13893165199) (lf 1080959575597416494) (lf 13893165199) (lf 13893165199)) (node (lf 112434676557187077582389332) (lf 122609640030228) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892722831) (lf 3416479) (lf 1098955282677465100) (lf 13892722831)) (node (lf 64325255864371) (lf 7379562399781945344016) (lf 945866979670638666) (lf 64325255864371)) (node (lf 121510733373595) (lf 9150485880549023481910) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 860285396771553322) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416376969) (lf 105557411561507) (lf 120959567183892) (lf 12416376969)) (node (lf 12416639157) (lf 9150422815860589019164) (lf 12416639157) (lf 12416639157)) (node (lf 16443547813) (lf 113256140800078) (lf 16443547813) (lf 16443547813)) (node (lf 8658067553) (lf 909835982755938374) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830173) (lf 927841589735833654) (lf 945846088949710884) (lf 6509830173)) (node (lf 696325) (lf 1116994970222805032) (lf 696325) (lf 696325)) (node (lf 68727060930661) (lf 105012488142856) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424553) (lf 74770817384456) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740205152083120300038) (lf 3490139) (lf 801717702841499660) (lf 9740205152083120300038)) (node (lf 25841409253391) (lf 1135043456478969976) (lf 120958627577912) (lf 25841409253391)) (node (lf 47834460741651) (lf 7600896326860307644468) (lf 47834460741651) (lf 47834460741651)) (node (lf 1135043461982748852) (lf 1004400584444756004) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9731956877) (lf 783715955024183312) (lf 1044912086612508684) (lf 9731956877)) (node (lf 64324987297813) (lf 1116971880478933008) (lf 134155183489132) (lf 64324987297813)) (node (lf 138553297944732) (lf 900822186498523194) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727732084845) (lf 105015306321970) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698127515) (lf 136350381572136) (lf 6272640672762163413028) (lf 14698127515)) (node (lf 94905178124557991190806554) (lf 85768350105628) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16040911015) (lf 981902372954128470) (lf 16040911015) (lf 16040911015)) (node (lf 3187075) (lf 1044946177043005514) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 963877535123947578) (lf 7748434242956652068902) (lf 1368227)) (node (lf 8486466157489772093634) (lf 1117002666804314152) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911055) (lf 860285394758287372) (lf 16040911055) (lf 16040911055)) (node (lf 3326259) (lf 990882087102087176) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 6789149491433807593480) (lf 286725)) (node (lf 55528894308389) (lf 1080971125435793466) (lf 828753594928267302) (lf 55528894308389)) (node (lf 1646665) (lf 117653516222504) (lf 1646665) (lf 1646665)) (node (lf 62129856946281) (lf 122604942229516) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13490004101) (lf 3473761) (lf 120955674460172) (lf 13490004101)) (node (lf 11142328850567594819598) (lf 6862891436130552741904) (lf 891813888537444408) (lf 11142328850567594819598)) (node (lf 12470404365078758055954) (lf 8855274923874838855732) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7986896983) (lf 122606552842276) (lf 7986896983) (lf 7986896983))) (node (node (lf 10805715085) (lf 837759150552727568) (lf 828752495148040212) (lf 10805715085)) (node (lf 134702591025331) (lf 837755296490520604) (lf 134702591025331) (lf 134702591025331)) (node (lf 778327) (lf 1116994970223018042) (lf 778327) (lf 778327)) (node (lf 68727329366077) (lf 1004411580500721714) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698373275) (lf 878300895061114926) (lf 7453232293481722200100) (lf 14698373275)) (node (lf 855786745484361882) (lf 1080949679992864796) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1908841) (lf 1135043453861691488) (lf 1908841) (lf 1908841)) (node (lf 3293443) (lf 1098989372571549770) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3473729) (lf 7305712368694143107080) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1080971125838446656) (lf 1044956070969933862) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 6862999539014284247086) (lf 6107553867) (lf 6107553867)) (node (lf 8255348851) (lf 76973062479884) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624369291) (lf 3244397) (lf 7748380185467472363532) (lf 13624369291)) (node (lf 1581201) (lf 79171279978512) (lf 108858899480636) (lf 1581201)) (node (lf 1761367) (lf 9298059832039456702516) (lf 1761367) (lf 1761367)) (node (lf 70926621122665) (lf 1098968476817285156) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161436819) (lf 107212853018652) (lf 1098969576328445972) (lf 14161436819)) (node (lf 101717107957927) (lf 8855220867485170778140) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892581) (lf 981890277923520576) (lf 1892581) (lf 1892581)) (node (lf 1056887) (lf 945857083193573432) (lf 1056887) (lf 1056887))) (node (node (lf 990879889489084556) (lf 1080959579020197934) (lf 9002812838871671652388) (lf 990879889489084556)) (node (lf 11658900736126696767540) (lf 1116988373152940072) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 136905372803303) (lf 860277697908342792) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522833) (lf 14967079020) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 909801896486076424) (lf 11074117765)) (node (lf 31338833158153) (lf 113262784675918) (lf 8560118010396182773810) (lf 31338833158153)) (node (lf 614413) (lf 837765194645454894) (lf 614413) (lf 614413)) (node (lf 16309182643) (lf 122607894986772) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246853) (lf 3252619) (lf 7453313345080875483148) (lf 10537246853)) (node (lf 133603213615283) (lf 8855247882485865283600) (lf 8560199086184591867974) (lf 133603213615283)) (node (lf 16644751560) (lf 9150422830154240180278) (lf 16644751560) (lf 16644751560)) (node (lf 16712114409) (lf 1004418176765280294) (lf 16712114409) (lf 16712114409))) (node (node (lf 5838921751) (lf 1116999920441557020) (lf 120958627545108) (lf 5838921751)) (node (lf 66524279136309) (lf 7084369465202851627036) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852597349) (lf 9298276011418640646208) (lf 7852597349) (lf 7852597349)) (node (lf 2056415) (lf 115461539381308) (lf 2056415) (lf 2056415))) (node (node (lf 1269903) (lf 107214464090164) (lf 990900780679086116) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 100062001020968) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255266859) (lf 1004411577682149384) (lf 8255266859) (lf 8255266859)) (node (lf 3522847) (lf 7453115184498247565320) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3342675) (lf 945830695786921992) (lf 13356032135)) (node (lf 11745452171) (lf 119859854442586) (lf 945853785531105330) (lf 11745452171)) (node (lf 16174932113) (lf 1135002771931267118) (lf 16174932113) (lf 16174932113)) (node (lf 136905641320629) (lf 127550328922132) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13892968591) (lf 3383707) (lf 7748542315054057996300) (lf 13892968591)) (node (lf 64324987412517) (lf 864770299735310352) (lf 1044946171472969802) (lf 64324987412517)) (node (lf 138003407790235) (lf 1116992771199762486) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 909832139498405930) (lf 16980599027) (lf 16980599027))) (node (node (lf 1515681) (lf 5637472291) (lf 111057922768916) (lf 1515681)) (node (lf 12953526453) (lf 7896071240443822080028) (lf 12953526453) (lf 12953526453)) (node (lf 7047274567) (lf 1080981565829988436) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 122610312069190) (lf 8657969249) (lf 8657969249))) (node (node (lf 10805813393) (lf 100066497658934) (lf 1044925280752042020) (lf 10805813393)) (node (lf 12027736550504854519879) (lf 963875879145439272) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7584211051) (lf 105012755857420) (lf 7584211051) (lf 7584211051)) (node (lf 3326251) (lf 1044909887320129544) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 9518673074317735018500) (lf 3359035) (lf 7748380183268449107976) (lf 9518673074317735018500)) (node (lf 88255274414891845003001860) (lf 900827140743299136) (lf 9002839861568947552294) (lf 88255274414891845003001860)) (node (lf 7047028745) (lf 138546787287080) (lf 7047028745) (lf 7047028745)) (node (lf 1657386792662171752) (lf 909832137485139980) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2885787659) (lf 3162467) (lf 6125057699778824273932) (lf 2885787659)) (node (lf 11745419407) (lf 9150287701274697891856) (lf 909828287046959160) (lf 11745419407)) (node (lf 120410953375891) (lf 7600923348458071916596) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 909817291058266148) (lf 16712130803) (lf 16712130803))) (node (node (lf 1319057) (lf 878307490117713936) (lf 945846087204503572) (lf 1319057)) (node (lf 1098979476296319140) (lf 85767544438812) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827023) (lf 9298239979323086733370) (lf 1827023) (lf 1827023)) (node (lf 14020102025499227553852) (lf 120959098306610) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 33537319477269) (lf 878304193596047406) (lf 747687705345048612) (lf 33537319477269)) (node (lf 9224227823600260169882) (lf 9298239962830412316700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500754985) (lf 12818571284) (lf 66527500754985) (lf 66527500754985)) (node (lf 3383707) (lf 1044950575089516626) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3178821) (lf 8560090965708674318344) (lf 872488965)) (node (lf 127005875298439) (lf 1135012670153392192) (lf 9003056034351061729318) (lf 127005875298439)) (node (lf 7181262859) (lf 8855247898978539700270) (lf 7181262859) (lf 7181262859)) (node (lf 7986896947) (lf 105014366601236) (lf 7986896947) (lf 7986896947))) (node (node (lf 15944059559947) (lf 3285391) (lf 6789167508031340363788) (lf 15944059559947)) (node (lf 131954281660560) (lf 7084333429808762830864) (lf 111057922768956) (lf 131954281660560)) (node (lf 12617996332616565440534) (lf 98962489638964) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259515448) (lf 860285396503117862) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 46731190509573) (lf 878301993364799516) (lf 828760191729549332) (lf 46731190509573)) (node (lf 135802102669479) (lf 6862999529118679597084) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876131) (lf 1135012667535818816) (lf 1876131) (lf 1876131)) (node (lf 1007727) (lf 1044936275599810616) (lf 1007727) (lf 1007727))) (node (node (lf 270359) (lf 1135002774548742190) (lf 990893084097576996) (lf 270359)) (node (lf 1564735) (lf 864790088797028392) (lf 1564735) (lf 1564735)) (node (lf 132506789388489) (lf 747672311309844488) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293461) (lf 127558314983528) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1543577607) (lf 3391821) (lf 74774038937608) (lf 1543577607)) (node (lf 10920940896786378440740) (lf 117660831105108) (lf 945853783786094642) (lf 10920940896786378440740)) (node (lf 1695823) (lf 864786791604420654) (lf 1695823) (lf 1695823)) (node (lf 66528306159701) (lf 108858027065364) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1140973575) (lf 3449251) (lf 828739304498331660) (lf 1140973575)) (node (lf 8929043885775664726162) (lf 819734303461523472) (lf 120959567495238) (lf 8929043885775664726162)) (node (lf 12765696389844703002650) (lf 864791189650931766) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249018041) (lf 1044940128051331110) (lf 17249018041) (lf 17249018041))) (node (node (lf 1499287) (lf 107214061027368) (lf 108856349261844) (lf 1499287)) (node (lf 35737953542185) (lf 9297978754052024352796) (lf 35737953542185) (lf 35737953542185)) (node (lf 893029) (lf 1117002666804412488) (lf 893029) (lf 893029)) (node (lf 2023615) (lf 127556167467068) (lf 2023615) (lf 2023615))) (node (node (lf 1564823) (lf 1116999922052169780) (lf 7748542328248197529636) (lf 1564823)) (node (lf 17248559289) (lf 864793387331960872) (lf 17248559289) (lf 17248559289)) (node (lf 16846250187) (lf 945860934235734024) (lf 16846250187) (lf 16846250187)) (node (lf 3260709) (lf 630578721870413832) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133315338247) (lf 3424599) (lf 1098999264485212168) (lf 40133315338247)) (node (lf 8633913991695749628042) (lf 131954482479200) (lf 1098999267303784498) (lf 8633913991695749628042)) (node (lf 131955221397648) (lf 7084369478396991160372) (lf 131955221397648) (lf 131955221397648)) (node (lf 136905641205941) (lf 14966161428) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 18143082815497) (lf 3506559) (lf 990907376138338316) (lf 18143082815497)) (node (lf 64325524332597) (lf 900799096754339856) (lf 120960372801618) (lf 64325524332597)) (node (lf 9224371956933029609626) (lf 9298276005921082507318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 1044940128319766570) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378259) (lf 119859854393384) (lf 115455969345556) (lf 1946378259)) (node (lf 1116998273120780468) (lf 9298023790048298139676) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7986798631) (lf 1117012562409111636) (lf 7986798631) (lf 7986798631)) (node (lf 17249050865) (lf 108858899685446) (lf 17249050865) (lf 17249050865))) (node (node (lf 12953329809) (lf 1116992774085738550) (lf 6789167522324991524902) (lf 12953329809)) (node (lf 12027736550504854511622) (lf 1116998268757737512) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7449731119) (lf 738667311078342668) (lf 7449731119) (lf 7449731119)) (node (lf 3506479) (lf 6272631650169745866760) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3244349) (lf 9002758780282980319240) (lf 1335429)) (node (lf 15369281669) (lf 107215269298240) (lf 91266713354278) (lf 15369281669)) (node (lf 13490512009) (lf 1080983764853276712) (lf 13490512009) (lf 13490512009)) (node (lf 16175194345) (lf 1004418175020449804) (lf 16175194345) (lf 16175194345))) (node (node (lf 80396297311661228071944203) (lf 3309923) (lf 7748371178268217606156) (lf 80396297311661228071944203)) (node (lf 131403384971431) (lf 819734300642836496) (lf 9002956965054864048184) (lf 131403384971431)) (node (lf 1089988771729391762) (lf 864790090944610356) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 120959098191908) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422740499) (lf 981891930814890000) (lf 801731996492808212) (lf 3422740499)) (node (lf 1499191) (lf 1080949679992406044) (lf 1499191) (lf 1499191)) (node (lf 1585337444088922144) (lf 8043681241621995257920) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304224719069) (lf 122607492759602) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478020867438799962132) (lf 95668451049518) (lf 6789203550022498926628) (lf 10478020867438799962132)) (node (lf 33539064504349) (lf 837765192095219752) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642313) (lf 105014769737770) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293449) (lf 122609640243282) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 7305739390291907379208) (lf 1409392645)) (node (lf 1035927981061849222) (lf 109964249792584) (lf 828755797172748330) (lf 1035927981061849222)) (node (lf 120410416439435) (lf 7084369475098456277038) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 91265840758804) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140957189) (lf 3457393) (lf 7453286323483111211020) (lf 1140957189)) (node (lf 92484965266054652776169490) (lf 783705506442493968) (lf 115455969345596) (lf 92484965266054652776169490)) (node (lf 16577650899) (lf 1080962874132398132) (lf 16577650899) (lf 16577650899)) (node (lf 136905775554793) (lf 1004403883113906214) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10182981059645553156114) (lf 878307490923020316) (lf 945853783786012692) (lf 10182981059645553156114)) (node (lf 7010591510958326464662) (lf 810733700471226396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 981890278326222912) (lf 1892515) (lf 1892515)) (node (lf 115457138689183988937637950) (lf 1098983324787834936) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 188431) (lf 878304193998700596) (lf 909817289648865316) (lf 188431)) (node (lf 516143) (lf 98962489376808) (lf 516143) (lf 516143)) (node (lf 1080992019110461640) (lf 860288693024784392) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440925) (lf 134155384815724) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 891787500258377736) (lf 9597689991)) (node (lf 1400875) (lf 136352529055828) (lf 990900781618610226) (lf 1400875)) (node (lf 16040714443) (lf 900815589428756526) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867061) (lf 122609103093780) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301985295) (lf 3187075) (lf 120955674787852) (lf 5301985295)) (node (lf 33538930286643) (lf 8043618164838932889616) (lf 1098987168515063878) (lf 33538930286643)) (node (lf 138003542139091) (lf 9150449851752004452406) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615731) (lf 122606687453222) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159239) (lf 107214597963816) (lf 127550328635412) (lf 12282159239)) (node (lf 11511308765289750364200) (lf 8043618171436002656284) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 827429) (lf 1117002666804510792) (lf 827429) (lf 827429)) (node (lf 2105473) (lf 134153237332028) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 864791194952532022) (lf 9002920925262728740900) (lf 1318945)) (node (lf 1728707) (lf 981886979388424232) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 120955406639112) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211559) (lf 765686706262409224) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205138888510980100) (lf 3359067) (lf 738667307118788620) (lf 9740205138888510980100)) (node (lf 1351821) (lf 1117024662070427760) (lf 891813885987225656) (lf 1351821)) (node (lf 1728595) (lf 9297978767246163886132) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 1004393987374891044) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1224996691971784712) (lf 878287698908119056) (lf 1044956069225103372) (lf 1224996691971784712)) (node (lf 33538661720085) (lf 1134986279256752144) (lf 1098993765584830546) (lf 33538661720085)) (node (lf 14832844956) (lf 8855301948771138011194) (lf 14832844956) (lf 14832844956)) (node (lf 16846119099) (lf 1099000916034355242) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 131952334995496) (lf 127550597431316) (lf 10537361555)) (node (lf 67624059232299) (lf 927827291588378652) (lf 67624059232299) (lf 67624059232299)) (node (lf 15638257863) (lf 1117024657037197396) (lf 15638257863) (lf 15638257863)) (node (lf 17248952513) (lf 945866978798223434) (lf 17248952513) (lf 17248952513))) (node (node (lf 352291) (lf 900827140340645946) (lf 6789203551122010554406) (lf 352291)) (node (lf 118210990497927) (lf 963880277192015912) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194287) (lf 1004393985764278284) (lf 16175194287) (lf 16175194287)) (node (lf 3227955) (lf 7305649318299359805448) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 990885385637019656) (lf 1335431)) (node (lf 56628540153895) (lf 981891934036115520) (lf 990907377883168806) (lf 56628540153895)) (node (lf 1646729) (lf 138546787385384) (lf 1646729) (lf 1646729)) (node (lf 1974505) (lf 1044940126306500620) (lf 1974505) (lf 1974505))) (node (node (lf 13624254603) (lf 3228009) (lf 6789149493632830849036) (lf 13624254603)) (node (lf 1433745) (lf 927820693310341136) (lf 1044936275868319800) (lf 1433745)) (node (lf 5704933397) (lf 900818887158333492) (lf 5704933397) (lf 5704933397)) (node (lf 16577650871) (lf 105014367191076) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 1116982327450206224) (lf 909818389160312852) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 6862972507520915324956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 876647) (lf 9298059838636526469184) (lf 876647) (lf 876647)) (node (lf 140754468946140) (lf 1004411580903374904) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 121506572230797) (lf 981880387217866798) (lf 7748434241857140441124) (lf 121506572230797)) (node (lf 68723839311925) (lf 95663149137960) (lf 68723839311925) (lf 68723839311925)) (node (lf 108807751488355205487820872) (lf 1004379691844468744) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408145) (lf 127558114336872) (lf 3408145) (lf 3408145)))) (node (node (node (lf 172037) (lf 3227975) (lf 8560117987306438590472) (lf 172037)) (node (lf 57727112241189) (lf 113262784577614) (lf 1098971775352274986) (lf 57727112241189)) (node (lf 1053955576127045770) (lf 9150404811357684154414) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880275) (lf 97862910623764) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246859) (lf 3178869) (lf 801717706734059532) (lf 10537246859)) (node (lf 102816619602099) (lf 6862999522521609830416) (lf 134155183489084) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 9298239976024551850036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130745) (lf 909832139229970470) (lf 16712130745) (lf 16712130745))) (node (node (lf 1237015) (lf 981891931620196380) (lf 101159096746004) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8855247889082935050268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 1116998268757999680) (lf 1990851) (lf 1990851)) (node (lf 2105567) (lf 122608834625596) (lf 2105567) (lf 2105567))) (node (node (lf 1319055) (lf 107214463991860) (lf 90167201726500) (lf 1319055)) (node (lf 1564847) (lf 837769590141796392) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 105012487749640) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 6567671468958578475016) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3195219) (lf 909801898767892488) (lf 11208351879)) (node (lf 10994736881380318601250) (lf 117660831187030) (lf 7748542335944778924082) (lf 10994736881380318601250)) (node (lf 16040714383) (lf 1116988373153251374) (lf 16040714383) (lf 16040714383)) (node (lf 112434528969722038816768052) (lf 14765514772) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222795) (lf 3441021) (lf 7453376395475658784780) (lf 11745222795)) (node (lf 33538661834789) (lf 7600923328666862616592) (lf 9002956974950468698186) (lf 33538661834789)) (node (lf 138003542139035) (lf 9298059833138968330294) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255332443) (lf 860288695306485802) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237129) (lf 105564055535656) (lf 1044943972181000212) (lf 1237129)) (node (lf 136901614297269) (lf 9297996768450533867548) (lf 136901614297269) (lf 136901614297269)) (node (lf 134155989721252) (lf 963883576398102606) (lf 134155989721252) (lf 134155989721252)) (node (lf 8658067521) (lf 1004413780866187334) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346513) (lf 927848737836482614) (lf 9002956954059747770404) (lf 4362346513)) (node (lf 1459221260487163908) (lf 1135009369000722472) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7584194661) (lf 74774039224328) (lf 7584194661) (lf 7584194661)) (node (lf 3522857) (lf 891787497707831304) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9740205152083120300036) (lf 3318163) (lf 828739301008375820) (lf 9740205152083120300036)) (node (lf 61026049810471) (lf 1135043458626453624) (lf 1044936275599523896) (lf 61026049810471)) (node (lf 63228026200147) (lf 837768492375031860) (lf 63228026200147) (lf 63228026200147)) (node (lf 2023543) (lf 860288694903832612) (lf 2023543) (lf 2023543))) (node (node (lf 1187983) (lf 810737552788455440) (lf 9003056020057410568204) (lf 1187983)) (node (lf 93091568025198314593337380) (lf 1134986279256850448) (lf 1099005860212736104) (lf 93091568025198314593337380)) (node (lf 16913244316) (lf 9150485882748046737466) (lf 16913244316) (lf 16913244316)) (node (lf 68727732084797) (lf 122607492366386) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550627475) (lf 136352529055784) (lf 6567788577942053109796) (lf 12550627475)) (node (lf 102816351084699) (lf 1080949679992766492) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781959) (lf 1080981565830070358) (lf 16577781959) (lf 16577781959)) (node (lf 3195139) (lf 1044946171204460618) (lf 3195139) (lf 3195139))) (node (node (lf 1400995) (lf 981891933633462330) (lf 990889785696862246) (lf 1400995)) (node (lf 7896134315035445444742) (lf 1135017065582231592) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911023) (lf 1004400582834143244) (lf 16040911023) (lf 16040911023)) (node (lf 3424565) (lf 8560027915313891016712) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p35979 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f72a1cc80710e7222c4394803919e200aa1bc265070d50d60bd81a2a86708c411980110a4e0862a18c65f285f0f7ca16c837118950ae08993eea44b06448565121a2424892a14c7af1189509e2c085790da50a663aa829903a9509603385830809508e10086ed0dce0b4a06fc0e301be00aaa10c535004208d2a0fc3bd0d2a053c19d541d8a061dac28a541b83ca4f349f58083005550661c99410892f0f5c24b5121893a128c890541783b60e4c0b8819681b303640ea54158ec6141ca07847910ee21e447388dd110221b428a81af0961504e3b193fb03ba22340cb87bd905a1ef2a08c1e327c5503e0ba86e508f2133aa06c089281707ac0b554098dda0e2228cc5030a31501e28684c6a80b15e42dc54038be617c42a15401877a053c19b53ff8a061d8c28a86ab27fb2214466c8cf11994fee28181dd0a294fe606281a8a7eb249c4b0897527ea256a9fbc1db17a630249fac39327c54fce8258fe503223f2a9f8c5790b6943b6222844b21d94bc68ba849f25e14fbe01f813927db4e941ef44978c8e125a9f5c179017e068a9f4c76f0e354896893849f24494f9e739849f1f394f968ad849f2571125e0938496a1ab435424f9080a7c7140c3b5851526da0f22266c17308f21332515ca2b0726282a9f0c3d50ba6150a1c5c3bb07154f7e0dd81c502d51f9e40f87e6a7bb070c0e8816aa7b74f349ecc1e5038a06929ebd3cf27a54f560c1838ca7a7016c11b53d18a16143424953cf8b0215f43aa42b983f20ae29e6c1e502d5341e5c08d07072634b29e5c49f25654f26376838aa78f444424f91d8a6cb1dbc9b243d18ee20f429e2c3d7092d4f0e2b380530b4a228603d88a10f2f21fc3cb53c1829e0cf29dfc1fd0af208ca424c3b903da0f423f4c8490fd14ef606882868adf15bc317831d0a4a089c3c58898871b0eec1c653bb87761bb41c653b98eb2195c38653b78a9216929dac5ff0bf6150a87cc1f7011e098a874d0e9088a43e29d9c40f0a920f7a9d8c75b0e194ebe1dd86390c7a0e229d6c1f7012a098a41bc87f106d4eae08a803d05fa128499993a9a65a04e23d7c87f0f5d4e9e30e86170ea94e9641c87b1903e1ec29d1c5310a661be2449c5290a561be23c7c5830f1d1f8e0988196845b1d243a2822d05351f663b8871e8f4707843b385030bda0edc06883711102221c47388b90f7e1fa447287a3116e4e8414380f501ee184430982570ad20144047802f0b86151413187e50fc621fc463878711261f640078525044e050434481b90e6e05b436a838ca74317b41db80d1050922ce46d88dd11654e7e3af83c6a73b140c3b38516a68715340199342807315442e181f7011e00e413080070f914e6e3f987a8a7334e143b68754a72f0f4c287850d08094e5604a82608fe7235c3f95393824e126a191c3b506454dae1d8936aa723027c21e538f82fa05e421e538d91ce1fa29c5c5030a2e06549c4c883270f23743da53858dd21b9c2a1423583fa08d29c1c09f087d1e3e0fe878ea7030ee41e8537f8ab21b242da537d836a03d29bdc6eb09e61c7a9bcc17309a14dde2f68612a6eb17b410e8286a6e7027c220537189e61c829b7c50303c64dac28b936d905222264458888a6d7078c1e553698dca05d41bc536787761bd49b2c5f10ea94d8e28583bb0dee1d529b0c647024e0b3a0d5c6370a861a4433c41a9835206ec0d5535f85d2128c9aec11302754d6e2a5820ea6b315c402a83eca6af08f4106807911b31f2c3c9c8d90f254d5608280c8a6a7014c03d53518316132437d84fca69f07cc3e4882f1136083c1ef86590b494d363768754a697229c3e65349809601ea9a3c24b04194d163be882e807307cc01c8210a68707cc17c8210a68320cc453c8c7114d4cfe38386608f0b1e144618660a67b1a7c0ad833aa677043404553398036004c04553378c8a1bdc16853358942045409d53338aaa0bf410853318c520454245532f82764cb63e787ad915e1eb2360c6b70d821d52995c80111ce2322366c6eb09d91af635e86cd0ea94ca61ea85d3015210fa993c6f507114c962a186030c721d523f0c51f0b451f563f087d48e47143c30084608e431c8439c87228fb7053c1ae816a8f171e2c3ed484390fe210a424c8e7116120ee46b88488efb1df441d47e191ae226a003c8d70fc1000e00380030b860982991c15103a920363c5880c90c71e14431489d800220f62b383ea8f031e0444e47f98f0a1fe23fac78110791f5e3eb88d90fe94c8646c87d6a63f187c2db531d8ec21aba98dc8d70fa91fde3fb88c70fc54c6607c9317910e4c5645c87a282ab05540ac802aa627055c0a9802aa62305340a5802aa61f1bac0be84eca61b034407b478f80ce08da1e4c3b107911e362f687670a0a03440f085171102221c3c7878d10ee1e8c45b84d101ea1124308467d81420a2c13746778cfa14ac33b4bcba61a0d441a1834f17954c369868cd7068a2fba986c34706a62f02985c17902fa1102947c44708964a3a984c44708964aba86bd2bd0896435a106c1f304194c1e98493072616470416c9254a6134c2417782d705d6469a985c2dd05e64662983d30726134c2417182f9232d4c268da82df24954c1e8d4924105ce4a0a982c05f00c60752981d303260a00bc0199076a60b4c0c7e980391f714c0e0188037007a3eea980c1e3078d) (ReplayFast.packedGroup 6 0x1d52a5bc5ef050952d63c087caa8fb4c2c230538b8ba209ba660c0d10bda4e2a644c3a128f92d065648b410172076465c8c89197a0aa464d876b0a32221c15094b4991302e40ec8767275a4c64441888700d64e1c98a937d01ea034461894b71936525c475839319820d04644826527be4eeaa5bc1d901724eb4443931501ea034414e8c30a96b30c498a94b2a92307649ad839b292152ce06880f4a963221c45b931511024e3406885ed26ee236c12280f6a92f0e84a4b53238a1a4c8aa57c75f07921c3ca56c8af1045211e4238886a95721bc2595453a8a61842a54c1b52915529e10794a58fa620e2a51d3170a3152860e6816aa93f1b9421384d0a93b09a42ea549b868205aaa4cc0d708a5525e0ed93e281871bdc27840bd818602f401544ef89fe13baa4ac3e329271a340a384b2a92305c40ee8883270e02e40cc548f829e0ceaa34c5eb28d15236068948b879251c407a54898a12035c3c447bd8e1e1ef447147b983321ee407a548782ea1342a42c5ef1959520e2bc948180b608d2a07d40f0a3151fe2bc8234a8fb1d7c1e4547b82fa13baa3cc5830805185636d84d08c1f1854394860ea8ef076ca3ac769079151ce387872f0c2151c63d28828a8df1dac1e4546d808a0862a35c14f06dd51a60698450a8cf15642dc5465916e184aa31c1992712146245ec82b117951863bd882ea8bf01149d9545da756022aa2dc0cb01ed51660b986db28af11e426754558bd6184aa29c51928a3222445d544f90a21e72a26c2ab053e32f4618859b26ed512e2f78286a89315e49e9544781ee4de43095445833203e43dcd3150f7150de4318834a82b221443784b0a81f1c3c9ebc8af11054f0e9d6931701ed4f0641b87bea77b1f9c3e053b38ab608629d5c05700b207529cfc7870f7d4df69be8198a6334c649d65395837222429c5c0f50c224de63d388bca6df154ca1853658db6230a9afc0d301ed4d6e3ae8518a6af049c32382d08f470eec3d1534f8aa64d3a14cc3bf05314cce3419414a61b0ef49e0456f83ea15ba980c40d278523c60fe93d691df07749c548ed80664d5a266c505099914563b1851491d70ec49b748e9877650da473c505281d239601a93b291bb1ba49b248db876e4ef246bc3b1273d233e0f993aa918f17249ca48c38a0a4de245cc03d2665222e0f9935a90ff00fc9af42b783f20ada104c1f304110f2e1d883ca850b0edc142425f83ee097a131c1f704c509860fb826090fb077c9864325876a0c92113c1f5044d08960fa8224850f0edc1434281876e0a02190c3b506410c7e1da831e85070edc141420f83e6083a105c1f3041509760fb825c842307cc10842bd83f20af215dc1f9057520b61d89300878f0ec41e343c587620f121e1c3b10785134628284d088a3142422844cb8a0a132a3d9c82d0f6520ae416882a901320b440447f1905a1fc23efc82d0fbd1e9e41687a68373222c0dc47bb91161eea42cc88b10b1207e445887c8f4b222c3d2400f903e003a40ec81f10391f4e40f87d28f33207c3cc47fd903e1ff20a4c87f02911e1e43f878690cb21fc43240979172025a45bc8b9116d215e45c8856908f22e442347ed91721fb2434c8cf10d11ffe46787fe90df233c43748af91ba236a43cc8dd10f1213e46e884e9023237440847c791ce1f1a3c4c8e70f1121de473887690d7239c435485191ce2142407c8e7101d20064738800913322bc4614819915e2062405c8af1015212e463884a902f231c40b47c391ae1f0a3bdc8d70ef5217646b885c8e6f23b439b489791e21cda44ac8e90e6d22464778736911f23ac39b47c791ca1cda292c8950a491f1644885248f87223c29247c1913214923dfc8970a4906e63e281b88f6b1f0c0dc47b38f8e06e23cdc7c103711e263df81b882931ecc0a440978f36025a007c789001d1e1e3c3800e8f071e0c007477f8efe003a3bdc77b001d145e0ee85030a2e220c46e87b502e2065c46d86dd0e1a2204473880f05d20de21bec3b306f90de61d9837886f70ecc1bd44d38a0a134a267c505099d12b628384ac8963141c25844af8a0e12ba259c5070965114e28484528a23140c28845138a06144aa0ec1e3283950261dd94088d9b142c36643d187720f429e9c1fd27a54f860ff93e0a7930eec9e4544386ce21229d6c1e127394dae3b5936a845b17249d640e381c608b29c7c3d5271d4e461ea9390a727191c9c9537387aa4dca99bc201266d4da61d99368a7070f549c1532787764c9a987c4f3261d0a6e1df829a843307ec10c44618a1e1182274c50b09d1110e1ea8442887b0f5421e443b87aa10ea19cc3bd06710cf61de833c867f0ef419f449387ae124a1c7c3bb071d0e261dd8388870f0eec1c3423783fa08da119c1fd046508e60fe82388cfb07fc33e42cb84020b2a167c201059d126e1eb849a892b0f5c24a423183fa08c2201c3d3080512fe28684be866f0ef419b433b877a0cea169c20105a50b3610082cc85a30804168426f83fe09ba202c3d3080910061e9840087fb0f4c1fe43ff87a60ffa21fc3d5087d11061ea844089330f5c24c44f18a1613c2276c50b09d913ae28584ea89df142c277530b87aa4c2aa12c3d32849507e1b2941ea7a30f5c9e8536184024d8299ec3bd2679510608982b9273604eaa1fc03f07bd50f69f6813aa87714cc33a47dd919e)) (q (ReplayFast.packedGroup 6 0x52d42d155718b861f0aab7c7af027555b6298843eaad7236403d55698ed623aaab3c8d90419559628480d70371558e9e28f0aaabf0ef41df858300ce08e298fc3bd077e4efa71ac3bd077e10ec21e8531003608e216cc2d91c693b4e00d80c89d7f156498f4eaf88aa4ca273ac56707cd2d3e26a937285b3557c7578b4f1cea00f416c82d51da61f443d78ebf0265558602e8402aabf3abc76982d905aa2d3c73a803d275155761c983a11a113b4e5a78e75007a0b6416a855704213b269d482109d8b135427a4ebf83163b247698445093e3afc762955b89aa13daaacc63b0ce53abe08a81131d8a55547575557807a04e2aaac3bb077a54f6093864705a53b6645385e29d73135427e4eb5877e0ee4aa447f18fe2225a5a7c277169d3aae31581132a7a0d346f9c1392852197a5a7ce351be60b643a483bb0e8207040e482711da63ae40d18eab032255545a78eb506160c1476c871b1d5e1c1c1b98b5eaaab3ae476982d90e920eec3a083b916a20dcc75783091db21c6c3838b6e969f3ae416c874907761d045a78349160e0dcc1ca8eaf2aa62c6a5a7ceb905b21d241dd8741077a2d141b983951d5e2d3caa9c3090e35554631e82ccaa9f0e4c64550f986e6170c87c4bb5976a083aaa6cb31165e0e545a15547881a159c02983ecaa8b00f4996c139265a083a9dbc4090ace4edaaa1c4b50832327e2bb8402919f18d408e848885b30eec1de8c9f1cea0b6475782cd26c218f47628e35119e3b62767c211176b197c44c87ce85b3327c73a82d9176a3ae41de83b918de0eec63681c103920dcc1c98eab165a09cc0d14c9f976a0eec1de94151d5e327caa18c6d04e23ae41b98eaa993f50547578bb51db238d464f803f09463b3c315953d85721feca1cc7af027150561dd83bd059a0b2c2959301802a0862767d53d05d23aba6d6c62b0cbd327e1dd83bd0222044c1658eae976b50541a08c9f1cea551c35195450da205a42618e351d9e36b401e854b04964c045da868d028e5484a1c84b2a82b0ee4aa28eb5282a552c76c84a31c69552e5d983491921552630f82aea82b55141dc8eb5193e39d4aa38e350d8e130c7678249175e2ed45d98bb70d1a051c24f94152839327eaa381cf0382327c2ae8219008a1b2c0b54c9faa8e551476c8e35094655243688ecf02d213146d6840f193d5526aa381cf0e8207043a786d30ab60864022816aaa8f55141de83b9139a0dbc75a834b069a2eba16cd53d1d5e0ef41dc82d905ce3ad4aa08ed8aa8b54f475795431db20ba471a5543aa7a3abc1de83b91c6a0b6c75a95418d960dbaa9fc0450aba0862a9ec3bb077a0b34165852b0c7a005471a82191db20bf473a553b877a0efca9cc05b046154de2f68610aa6b0ecc36e87c6aa6754cc646839518f554ce1cc839f19e1522e3b481df29155296a52820c8c831914320470f8dba1c3aa98c03d041154be05c81d9033152e606b94b8a9c7078406994e30a3121c6069887110d6215c44084530e52548aa96c07b11b2083aa6cc1870dee13b2042c75d29b102060bc8177010a0204015552ba8e20f2aa94c1710dba0de2a93c76b2a4554960f08cc0aa47078428c55218d1a051c192551fa7ae1c4a3dec39b0f795476404888caa374c4c01582c1067554662f58610aa2f07740b99462aa2b165c60d55138d06543c469888910e614640d784b0a8ab1664a2a551182b612faa87c6830d5d4b8e0bb81a2a1d343a4223844b25c50486092812103a9543621085baaa170d9c0b555098db64ec2a83c3bb02f60752a82c17b0719216e0a3885aaa070dec408c811104551be0f1946eaa031b94a4354ff82f64f2265cc1730fc516f60ec875b017232e22ddc5bb0a4e16f2a60c75b03c253029bec1d90f4a1eec9be54f9817253e2a7ec1d929f71d9ca6054f983b24d6ca7bd31701e953d60bd8c9aa9e709941c654f190c6122a63acc7501e953be0288226a9db06cc1bd54eb83ba4d6aa74c6db0e1d539ea5887a2a9cb1d0c99b833aa9c71144a70c857110d537e19b869905a153761599368a9b70acc1bc54d98a324f5c38654d79012225aa07c75d281d53561eb83d509d552ae0bd81a490b71a341914855a95621523d9c7b310b5534e3dd88128f7b05c436e87bd0331534613180510fcb1e1c3f254cf830e0e2aa66c5290a7219e2a65c86f110953262ac8678a98b22dc30754858a324c5ca5941a783ca069aa26c8791105511e1e4941b83321eec4144cc181a603d265ed4a507bd32e62f08cc09777054425f49cd939a0aac5dd4cad8ab616e264dc26527752eee65c89cd1776078c1538c9a994b184445d88890a212eee65e8bbb197130c60bb817900552eeea0d8c9b0ece273428c88eb1102221c9c688b7053e30c45dd85ed289a4ddc1218ca5050e119406b8caca8370a9c4e64c75a62a1ed25a0c87910a52b262cd8073288d273e0bd93ba939b27345648cb903c20aa41508c9b177630c43b580d10a3223ac4408887271a4c5407b80730482329446d84632909273665c8cbd0ece2d04a6283bf053a2eec64d847108ea143c07389cf139a23ac1a0834918ea07940a781d502ee4f7c043941a8f1b05d4372878ca98f1cec3a1871ea98b30c465c8cbd0ece2b240f094c11775530e1378278a98352c49d654bf8ebe0e54a4554bd8d2e1d52a5dc427297317bc22846418c82) (q (ReplayFast.packedGroup 6 0x128408a93a8ab13014403a533f894218a499f409d87760efc04e4f258c3e11d2738c05100f51e1e354865e8907010416c823f2aaa0eec1de87871cb2379c241849d1ce218f416982cd002a007416a830711161f2c3c081cf2b5236820e7c1cf0382390e035816a8907010416c823f09063684028840f2b11120e02082d9047e0eec1de8043090639c431e82d3059a007416a888b0fa220dcad183de8907555472c86291c8605a42414e4380820b6411f888b0f9e226432f86a902d2390a3c3c04105b208fcaaa83bb077a566c44587d10f9e1ebc41b88990f0e128c47293551b9e05a409c8f2502221aa416986230cbd4d5608a81388f0f010416c823f11161f443d795550f0e3e667098115093e04e23c3c04105b208fc44587d1106e1ebc3c382732aaa0eec1de8ee91dea045424f863d02762394169818b1b66005401193548f0f010416c823f111655541dd83bd2b321e1c7cc8015003a18f416683071e4a56ac6e78051081e3a5aad5c7cb0f0256a616c85692b46168cad3c6052b4b041420f8474ab47101cad0c105011556663e887af05b215a41dd83bd022a127c09d818b2b320b4cacfc0150046567608580c8ab33188c31e9598ab37010416c8569047e0eec1de83bf05aa0bf416582cd0046188c29c863d04de3bd4106959985b207d43e487c30b863ecaacac6050216564e1df83b9055d56362069352aa6337e4abf8e0ea77b159c2d14f7391b254c27b4c63b2789120e17982fd1c850b6616c931f09053bbe29c826e9b931b1c2d94dc3822a1e1e1dd83bd2aaa0b4c31e8f9889070b646e48f691dde5634a9d955f03fa0ef41df94332b2e0b542418db71b6a370cac98da1269e378a241cf691dde56343c384829c9b210c3df4787aa76073c0e0816b2abe54ec6e181fd077e0ef4a1982d5046608c400e801b0096564c1b587871c9a4d3c7b9478783f200d41dd8531077e09bc2b095951c76392473883730c561e1c08e8e59277a394c22084d51cbd4ef62e493bd04591e1e1dd83bf04de38ec0fc82bb0ff6210c3c383eb012a113c21f8e52ab2b14cc1dd83b902264fbc24f84a31f323bd47ab93c506e6130467f8cf119fa558e3b288ea890700d4aaf953b1dde370c1dd83bf077a08cc2988231003609bc2b08533003a012cacb8f692b1a3c0c77c8edd2b2607dc71e8f1909460f7c417877d07d60fb422784a7087e3c242e480950f861dec24195629ed354ec1a0958a9b8710242078dc29ddf3eacac682711dde07dcaaf8f692a7637642058053077a0efc2e182310466565c00d85310ac23c4c2228f7d087e110422783eb0fea1f1431a8f8f09aa3e7aac6c5490aa63ec4ac6959383fa0ef41df830b28655636a9d958b839e07040b54dc99b9256162a485571d3537266e482d899cf0d246735581849a4d4aabac18b09fd54b626a8492a69f128ca15534980824d3c1074e3580a638d27b6c6a913993a5e01e82472a5938d6125952c9bab13144e64dc99baa372416a95931c6a3a6c1738f129c6b0b54ac98e351cf60ba47174e3585aa564caaf83bd077e0b9cac28f029c1352d42d04dc99baa557caca862b2b1a38d47448f6d1b92092c7044dc9aabe3db422295751b92170cabf8ee49c6b563474b8e9f1c6a4d229a7c7cb0f024eda71ac0410812159c31581f900a6092cac0958b0efa1f0c1ef83eb093a113c2148fa31f263e0c26a8e349d2f563420485670c5607e41dd83bd077e4d3ca9d8da700a608c4119801b0a6209bc73c85c3088a1efc74688431d2e10fa9a7c62b07760ef41df934f049608c4119953b2aea006c29885c304de36caacad5952b2e3c4aacad5952b2f0eec1de83bf2b3208c29a7c04103e610242b3820f269e1f443e588370f020f7c9db85a30c9e3b262ec87c29bab0eec1de83bf1baa3b24aca95972b33007416985330465565e1de83bf04615656aaf83bd077e3c0c73d95858462010402d8db504965612ac9c3bb077a0efcac8c2cd059614ccac7c01d04713b261dd83bd1d363ec478980412aaa18f416682d31f1e0b540888e65093e3b226eacdd52b1b3a6c7d5953b1bb2563470fc44b1c3d5636ac684451ef9027604e826eab1b557c7b4840b00a60104aaf8f69077a0efc119958d108a1f4c10882df1e9d5636298856127063a5e22783ea9bab3a5c6ea9349aa7637726eac4451b9255fc6ea85c3269137562228dc92aea18d46ea4dc9aa7637226eac3bd077e08c4119953b003614c46e7844109aa3752abac4452aea07e43e287f52abe0ef41df8231046654ec025801b0a62370c6e4843f0812113c41e5575aabe0ef41df85610ace08e402d8dc2a69354ec6d94e9783f2557c1dd83bd077e4d24125823104663a2474f804b003614c42998561081e09bc73c85c3088a3a3421f844f107a1fd474b87c4a693557caba8e891eda382620780412abe0efc1dc820d0fa21f2c3cb8781089638249a4860502160aba9a4c3bd077e168c2b09349047155d6ac38e9f088a3a342b381f92afe39e42e195750f7e188c74bc6351d220ef41df844b1d2e37b426a809f0932110400e8531047155d601a840d00a655d2ac1c0352b05562e01994a4ab1355ec4725587806656161069583881a55ae029956aab0300cc20680530f2201eaabfc3bb077e55f62e980a904dd55ee41c95798f3201eaabbd56b041955d63cb807aaae7) (ReplayFast.packedGroup 6 0x8741b9818d074a1d7c16c8223063a0c6c13e827f06e608b47298d8f03ea0eec1d785c30e02098c3e08e5f1122024c31a881f0372396426981df09aa2d5c0628ad6831b0eec1dc8dce813b01042ab82d504221f3445387cf10321f443cb87af0f921fcc00382d90776044c24f809d06e60adc11682bb0a46188c12f8263043a09f4049818d06d610bc5ef8b1f85aa0eec1dc8dcf026510be16c821d04420d0416a86fb0bc60eac1ec8605031e01eca5f95a51b15063621786cb031a19ca217c5291f463e0c5a78f92831b0d0416a86fb0756063c6cd94be813b01042ab82d504221f3445387c90efa09cc04e40d5883a16e204ec49f0aae0b647748eed0c761b2c04e86730df63bc406a85e307b211143028ee72b4a13546d99391092601442278455094e0fa477240d58b7e17045a78ee6813b14a45a78ef1088a3b9a04bc2d50aae010461a8cc50422044c16a82d903ea0ebc1de83bf07721f243e887af0276063c0c68b1f0726333c627831b056a088c11087c30ef616fc21780d5013a025c6cb87b4963f0b641dd83bd077e2c7a662c2d907760ef41df8cc4986b0b641dd83bd077e30d471d8cc586e62c7e6628c45043a2f4a0e7c3bb039e2c7c71e82df18fe0dcc6214b1f8aae01041dd83b905ee31fc648839304221f443d7813c839f0ef41dc8b1f1c7a128c78c81cf2a823be20e7ce3d09463c6417b855700820b6411d820f0fa21f343e58797114e1e0466181cf0df63c542e185e307b21814ad28e711b69073e1a082d90cee1a8c3638f130ad2073c2d095a71b69330e76e957f18db3c542228f08963f155c02082d907760ef41dc82df163e310c089849f0946330c18c823b18da31bc10783931b431f443d78132998736842228fb31e623e4c778863b0d96330c04e4da19b4255fc04e8f871e4214a429c8dc38d9619e26d0cef51dd23b7c7768ee70c762d3c3658cc38a5219e2624c6cb0ced310e71d8c35aafe394c2228e6a963f0b7c16c83bb077a0efc58f4c2790562352421c4831cf637b475288431c5e3a1417082d907760ef41df8e131cf22c7e1b98c27163e31b25a2c3bf184e2c7e10e8bac908738bc16a8e851cfe39ec0e081c9022600fc1898b1f031606941b581330f56210c40b86fb1d3e370c73c83730755210e7468e9f0a9e044c16c81f506e6170c42186730a52156474d85690ffa18d47488b4f1b411ff615d87fd0f81210e01f81130c4618ec15d8e910ff6127cab7481b9086206a58fc64b1d0a39fc3658eb505b20eec1de83bf06e630d458f8b45043a2c1a61ac37305b20eec1de83bf0772063c0c68cc3186a310c624831d1b4f1d943578d9391aa20ac1e54cc39cfe364c16c83bb077a0ee413e94bf1986331c3b2816907962efc6d38825048a233435a54bf85b20ebc18d821d037220a41dd83b9179e2f74a1cc76507953a9673d83411d0a0c3416b82d906320eec1de8c6d06e63ad2746ce79013a3a2629485390ce5370eabf8da09b6f0eec1de83b918da31bc1c98b2c9b4311147464c8b81a2077ca5f48ab812e1ed2241c3bb077a55542418da11b6e37b47488c8b05aa22ac752863d1c5e0b4c6e1849f002a0074717803f1d3e111474681390f5a20d41ef840702163a240458da69d13101c2058e89275311542364fb1873633ca75ace791c2755fc74684451d3d22ae2418db71d3e120caaa8db71d2236846f68c8b05aa22ac71783bb077a0b4c088801d1c264cfc7424e13807e127431488bf118a226442e883709120f7c25384071c263ad474f4e1385b207d42df85310a4a100c2b88e8891831dec3d448ab9d3e14e404e8e790a5614ccaaa8e91093a18a416a82d903ea170c70980051d0a1c1c33088ab117e230441b87c3114e0f7c2b885e3088a101c74486051d1a042c79bc45508dd384e29c809d1cf2170c29585332aaa3a4424e86291d0a1c1c70988aa9d6b18a475a4c8baaaa0eec1de82cb059a044431e8c8a91570b640fa88ab118a1efc2f1865d0ae215a430286a31d123a6c20a85b29d6b127c709c8650916132422293731d19322e7528e911c5e3a147098c8b1d3d384e3a487410e3536de6db94149917128c01f83bb07720bec383933f1916327446283932add36de6db8eb51b42555470982771bcd384e16a8e1304ee0454251803f1c0a4cfca1c88c49c2709dc7094db79b6e3cb61dd83bd0c7a0c241664eb584ee38926d0c553090636847528db784ee38a26d0c54f07760ef431e82cd06123a7a241c55709063684020955505b207d46db8eb51f1e5664aaa8f8f093e045402082d91f62378c7968f3704764cb29aac5330a5616e27ccc0150046032279bc3bb077a0b5417882cd0c7a3cda6e7c3a1179d36de75a8e649b4336840858de69b430b646d0823b01d60104aaa82f1041e1f443d787972b1236dc7cc9355093e040c6e753559b860b64020823b05e24cb26e1c1111b853e66aaa84a302064d546e74db785b2010411d82f1041e1f443d795551f31368602084832aaa36840858e131bce38046db8de31c5136de17e93a9041d368616c823d1b6e379c0818da09b6f0b64020955503ea36dc7098e011bc638a4accc2fd275222e26f1c3bb077a378a6dbc2d9047a36dc17e95989b6f040c6db4de38c7a0c1c1664db7877a0ee46db8de31bb21b24183836eab330b6411e80412aaa08440818dcf2753)))) (q (q (ReplayFast.packedGroup 6 0x5592026c07f00f60764027804d0f3612ca783c06b27b936662b185672b524e546cac2eb1e7d1e1e1ae82368dff092c10745638ace15a472b85630b23128c24f95bd1ecd158e72b85670ad2146c286850f0b22158ca12942b1d663cecadd8f628ac7395c01f851b0f0e159c2b485631ece16441ef882f0fe614842b08ebd0dfe50ac783863d060e0b3c00e82368dff0c5c1938f0702260ae22c8c5670ad216443c345638ace15a43c385630b23103c0b48dc68ac7395c01f8591272a159c2b487870aca158c28d85210ac250c41ef86a70b1e20e43cc86ff1d7a4e5c746804b00f6371a37fc03f07be20d444c866106822ed428685010a1e509437f888f100650ac7838321060a0c9c5d546ff8a1e1434a1286ff1e7d2ed6286850f1b3250946ca45918a3614842c8943107be163ca5345918a3614842c685911769570675e95bf80b62d12adece9f1ec556ee08a93eeab6f3c1ca128eb29ec714342878ec7284a3d8a3c3c78727b956d6124820e8f0f56d479d85671d1a3d8c3d9849f2b6e04542b48f1f0a3604e43d687af0f9e20d446287871ece0f7c2c8820f272a56e62ae830928d91e1e28d85210f0d56deadb803d272956de01f95a8ab6b07443a6833b0ace15a42b093dd1d1a4f4c75e4dc78a1a143c6e394251b6156ce79f850d0a1e509475d4f1f8a1a143c78f94251d6d37de286850f1bed56c698d8790ab5f08fc1258db0a72b143428793949cdf1e644224e579cae39baad6c327059932a6285850f085610a46544e579ca237ac2228e56ab57142c287809f0885395ea568e56a633078498c557183ee1514ab855a99ca209dc6f555a7823a18d43fe55658a1a143c2b485672ac9568e193823091db0144476559b823a0aeaa5fd4bf106156660c584f6ab2b15a4028824504494d1e2a59346ab1309c41c6557981d655be203846caacf152c10655659ee2509476b539b821a11b29cac5690ace398e73b94251d1539469cd8e629c73103c122807a8f67143428785690ace38e4a128e5081df1ecc22840ed81da03bc9ca4e8d8a1a143c74655558a92103c12585a4aa63034c0f09511a94603da7bac24b26a53d9e286850f1db650947ba4ecd8a1a143c2b485671d9a50947b354f18ece514aa5fc7810b3d52de2ab827ea95b142c2879390a9532334447547980aa15c41f54faf8c523c3c99a478390c61e0a7c0d3fd0d651e6e437879a9c47388c7c084451f5d519602e9396a88f0454a785429aaf21f023c2c78510694e6e056934d8386072c2858e90a65f14a410c4fb386c24e027c9c50b0a1e3e1e05485d308853d1e31e82d09e83142c27a4f3b8a1a142c7064f2182723c3ea1486609e1718f433d4f0981ae52da746c41b1d193c0e0ee8ee90a313be69d281349c47142c28793911c46112c7d74ef59dca0f2a776c767275a3ba6a2886129dcf1da41e24ee5a8ca209a76fd4ad0e193b76ab3807e9d6b20e43cc93529d4b128c24f8e2d1c2e3a7e31d93d09d23068c27b4e0d87ae4e4a6fbce0d284a37da746c05d07fd3a1605c81d90eb60e84a5494469cff1bdc0c3838c9cf7019ca3c4e798a06195428a8e71a7fa1aba72cc76f2699394e089862b05d204e471ed39b057538ee09093c49c5f01541124e138da216e26f6cded05ce0ba47e94ded9fb20bf47f84de78aee1002432c8650ff5373e37584e89b6f0bdc0c8932f042136ce2e984409b3752d41064d97851208d26c7c60508e936360b3816103a9362e27a817d09fd331627a84ff198705f42784c6d83ca068a621c1f310ce1f4c45c4c358ace103402983ea96af0bec99f8191118a1ebc99a4b45864e08da58fc6ed0e352b5e2b494ee90870c9c16744d390ce1ec409c442f8e861cec1d7c6710e350c6e34f9510856f006c21f427f8082084213ec26b03060e1a111c2b90fe61f22110c1db288d063608e86350915024e421848301263bf47248e050082155c172811304221f443d781391c92128c7ab849f1e8e18ec7a58f510082155c77e82e504221f243be82d9088a3d041ec84d52722124c22a84a726b23cea04bd5651121024e42184830382072404b8dfd1bce068c020855705be08443e487d10f9e1f343e987af114e063471287f3000e363404984452a61073e2228e24831b044c6db809d039e0dcc0c68df8839f0b641dd8b44831b0b640fa83bb077e0ee415a83931852088c11087c10ef616fc06ac08d04dd02760898132812f210c24180968127206408982d906e6170c04982b704be087458f409382260b641d783730b86097c13182bb074e0eac15b85e304fe09f4049862f0c661da40c7831b2729025e16c80410aae073c16a830d062608443e487d10f9a1df441b88a7012e38f4661809d093e3c2c787863b0d96063433986fb1e2a170c2f183d9088a181478495a5169e13546da853127220354028844f08aa3c4c41e8f02831b14a45a78c6c813b0f7c78a86cb0b861114784809f013a063433986fb2b2a178a0c6c5290ab210fc789845508123c0a04ec2d903ea188c29c87c3087e15c422a8f02812f01042ab82d504221f3445387cf10321f243f980070fa6025c04e8c4306e6063412f825d0a460c7600682ba831b0dcc73585c3031a098c00682b6831b0b64111831d063609f413f83731b1e07d41d785c304c61f040498633031a178c1d383ab0ed2076c9ca418d85b2) (ReplayFast.packedGroup 6 0x1f4c10782f712ce370416a8ca90861259e25480410a92158c2048e570c631e1c31844a9826a158c2048549095237c470195a90a361e1c01f8d9f0c633ad41ef44a99b22158c20485491ca200dc3c3811507be20e43d884a91d063c1c6dd953f05aa3c74280c191027512a62b184090a92394401b878707be20e43cc84a902d235ba254c563081201342a48e51006e1e1c1ef88310f0216942d188390f3220bc6c881150c96146c9a98d890c621d8428685010a1e300460385eb095252a4a87463190ba18c424586e312ce1f0a6c8c1350ac610242a48e9f0902385c72880370f0e0f7c4178839000e1f4c6c88f291ca2152474f8dc71d2a3d2417b827e9b8f0c2c6e382711e1a3e5c7a490f91dd5364672880370ac610242a4878707be20e43e987990f623784124824d1d2a36446e94de1806e4d4c6e98d991d2a3646a9f95b905aa3d24786819126b904d62b184090a923a7c09a8e570f0e00fc1ef88390fa6364413b8e9504923666178820e9b23158c09a8e57007e10242a4878707be20e43e984811d3e3ca46c882771d2a1bfc16a82e51b8e3c326c8cf2902d2374a09ace571b2209dc09a8563081215243c3803f07be20e43d88de11d46092c1248d991e6937862b184090a9200fc3c383df10721f4c2408ea3041e0bc41728eb51e6a3c5c6548de09b23395c16a8563081215243c395ba9ad3157473148ab8ec6545a09acd691cae00fc2b184090a921e1c1ef88390f6202b413b81351b3112ae1838dc6886310c473e82f71dfd10c617282e11d0d04d62b1804d007e10242a4878707be20bc3be805307da12ac61a88390f321ec442e8115090214049a993ef026a01dc12582d503b2034c6c88dc71cfa07e431a818d0ef61f0cab8843102e622aa6e3c747039618f419382cf059a00746e34d9982d209dc72b81151b56555c17b8dc09ad312046b48df30492093413b8d991b5537ce24082771d06092c6dd8d998086016c0818d989ad309dc2b184090a92143c6b48e57007e0f7c41c87990fa637cc085846d083e35ba6f9c20f1b630bdc1788f1c9adf4d4c6d54d698f0e395a240ce570ac61e1c6fb8549081237cc1ef88390f323a3476d8e8b0c464fbc16a84810d4619e42ae8e7705e23adc0b48db12b5e4d4a240cdf70a921e1c2b1840927de3a2c7468edb1be60f7c41887811c6a3b1c286850b276e3ab46b484811add3ab60e8874d0d963adc19e8345098a3362752d54b18e13a2e3c38563081237cc2a483df105e3a2c76184451dad3a363c38563081215246fb93ef05f63aea745c04d1f263ab4ab88ed69c6b38d4203850d0a160f5c9c98eb31bee1e1c2a48e9f1db60ba49f74e358f0e158c2a48df30812143428583d727263acc2638e9f27a21a8c76d862305d250c26fbc50d0a1604540898ec71c1a3aca6f9c03f008256a473b4ca98e8e072c02d8327168a08c42998ca90599371e1188ca985120e323c3c7871952371c17b8e9f093e3d226e3cca90f0e158c6e38e9f007a152c24f84091c6a374a6e3cca91d3e1e1c2a585630a1a127c0b48f2904924d243518dc3883e131a654c7870a96080c0f9804d0a1a142c28784a327ce3b6c1eb9393092a4f4478d81110046007429986230a720b942218f8b19520ae418b823699531fe4292831319511e1e6e1878709463aa23c3c50d0a16371c25193e71db612549e88015003a14cc29587870431371e0e8850d0e9a142c25193e71db60f5c9c993d127ba0cec29993d29b87127c74f8e9504ee3e5c2258ea48f3715741858dc28cbb00c49a945918e3613e22b1c5490f3637ccad485910ac6371c47288390f62103c3cd8df32b52197401893ef026a0b546fb8f6705f656ca6fbc79b1be656a42ae8219008e37dc0c895b29cc70c2c10c4df38a1a143c731479b9cae164432e85631b8e00cc125854b1be64cb232ec115022619747b186470f3537ce17b95b2976b0c9c1b745639d1a3cfc74685630a6237cc7458bb51bee56ac7af84451ee137ce7468ebd00b601140868d99883e022a6cad573041d2ed62b185330a96394432e82f7007a06443d9cda104211976286850b0222045424d8f628ac751942b1879b1e7619747b18f1f0f663a2cad495b91ece0bd43548629022a152401f849f1be51ece2b1879b0cba3c7ca328d950ac61e6c32e8f1f0492152ca328041041e1f2c3c087b31bee112c7b847b38ac61e6c32e8f1f0492152c026850f020a11c42368605080e168a2b1d4651d7a016c0e8874d056205a419d82368a370c2ca9f448980865682026c5610ad2159c2b1804d1b8e519424495a9272a1ecc28d879a8f6715842b48567009a371ca3284890cba366478f465da8ca5702244c5690ace01346e3856305aa158475e865d272a51b4a9f852b1ece0bd41748f1f09121e6a32ec2e505e21e6cadf8f1e8a370b7c79f44899d7a013e19382cf003a2d12026c5630ace15a40278f67009a56a49ca82f92b6501362b38569009e3d9c20780350ac62ed42b2851b0a42140428584a305d20f7c4178839106a21743d8879911321e6c79d8f63022a122409a848b031605cc026858f0cba1bec27d8ecc8f37143428795b6809f159c2b48f070f661b2c20780350ac60b545da85650a36148428f85011d3e19dc7b186fb093e04541ef882f107220cc42e87b10f32229c244848b026a05cc026858b0bc6)) (q (ReplayFast.packedGroup 6 0x33dab03d283227e0ba49204b5f87220e741cf8b5eac0b154476e56038a52180a674c68519d15806b008b3f0726321ab00c39d07222d6a29dc5350a7557fe2e5843eabfb102c96655fb813602640ea55f98022004c07455f7a8a256d2afac2bf27921ede0e2833a86030784a46419382e2196409883010f6e064aaf9c21d2a4157be1f195ef0a3157c62b985b6abdf5384a4c51c986ba4722ad5c3512b5557b629985390c0557862848f930dca5782a67c2c7299d055e19d833902ae08d229dc53b0c0557ae0fc95a68fc705c41cb87e2abd305ecaf3c2bf071557960fe82010671578e3a2873d0e35578643c8894abbf15cc2da4de18bfa3782aeec2c707154e5e3ac86550d5d4abe9cb92aeabb7196409880b921195766185871aabaf0d0cad547d78fae0aea8e4c2c3291d1c9e3728175099d1ad620591c88d631ad439386b0abab1a0c35955d382fa1262ae8c75d0a21573e1ca86dd0caa1c32ae6c0e903a9572e0ee8a88ab7f1d8c32c95beab93196432b8c0e9cdf39bc28955c7a78a13c25a0cf9316823e5aae2c4f1038a12fa229c0d7028e114aae1c65b1399570632b86551765114e1f1868d08a556fe7388510a8f713cca3d55bd8046007407454d7857e4cf20adc15b067d529e73b8e8b081a06729c4c1470961442e3b18c209cef39dc88594d723d139be9c48ca880f3014caa38e6f00f106760ce94a6a9af0ba417e91a290ab0ed434694d72a41114e42a8452ab770e8441655b7857e4f223c9c7930efd56d63b38510a21739dc8894e8b9d16442a9cdc7672736146276ec0331db94a3e09181d4a18f4a3c8678445218d56ce383929cab5f41c482e84491f9956ae1ce882cab4315c41f75573830e05fc24c556582b60cf276cd07108164b4a3e6ced90f99552e98b80f09c5f15c4717553ba5ce111c87e5529ab625652a19c1db0742235a6f6c6d1286506b636885ba833b080c6f68feb05ca40ca0cdc19b035a0672a8fc03d04190ebe3a2873d075d504e09894128a2f1d7428b5517869a33528eacbed06962f228e6c063046d466e94f840f2081442e8e6910b05d2466a84ed09d088e4752a85c763284952ee8e891e2a953019c11a47d58faa168aa53cded2005527e1e38c270d6552363428e78a0b341642049072a887019425e84028f6f1ffc3db4e8d9d1a45e2a19c6cb0abd46ae8d58ff2a86311147fc51ab881646aa423c8470a3150ae34286ae905b50749b6882ca84b3e0428c53d38d0a1aca8e8c44523a14f469fe8518a76f52a4359539b910e22dc3054297852e180a869c44521a54256225844521294e5e22390da9183230409d5395a5d6111c880539383ce068a9bac45727054d7602e8400a69318ac08982ba92cf044c4b3533f8a56149c1938b45003a0b4a996c17702513ebe2508fae9c773a7c71d4eab85ea3aaa987c2fb267d39e63ac8e7896af15345ab4e9785e23a5a955c1df2919145e1cc851691e354ec4784e638246398a6e3c1e11b8d1bfe2a586fe9b3300f46cc46318a9218c272cc3bb1cb143e60f6950a9f2f035ca5d4f9382ea527a7b8c1df29653d9e0f093e29ec707eca1945158a0614527afc3b726e93cd6019934695af091456b4f29873654a2644c1db1911231e0fb88c6917307cc45c482d8ed620b278fc77128853c5e285930e9e1b023c2e182609e0f13542204eeb8a920104ada4ed78ab21b1c21194049d9b15cc2ba87549d8f18f418386789b2f15e46cb4ec38d0a0c8a75ec2651cfd3aee28c94e108a53ade3b385e12a3e53aa084c023002a04240d080c89d6b05f42764eb380ca0ffa756c57b08013a8e03081d49d1b128c8b842258ad20892745ce8b05ce0b948b04e8ba2660bf492e4e779cee49cc17e91389cef0b9c17291789cc7072c0e48e358c820b42701c1fd07a6160c9c24dff888a4aaa6fdc5030a0e36026fbc39107262cf26f9c39107262ce2180c2b3060137c62e980a909e611026f0c5f90a85371e06894f7275936ee06985eb08a536de05384dd088136460f493809b1317ac7764d6f91ce51342894ca983ba0662603c7632a1d259e31582b88f0f0bf41748e7c8c631024a1f45018a1e042c23944ab860e0b3a254c50f273512062628678826b158c2a48409026a364424084ab049212a47438df11ca200dc0c88787022a0bb4a1e44a9849a158c20485492b521e1c01f811507be20e43d884a90c6254fcadc82d51dfe14046ff44ab8902364409a8563081215244b382032b521e1c01f811509560f7c41788390f6218c4adc8c068c6337043188d9e92cf12046c881351cae158c20485490f0e00fc08a83df10721ec43e98d991d0e37c4318c2ed0a0112ae01a85630812152431844a9822a0b6c9f7448192ce395c01f8563081215243c383df10721ec44178d91022a12a409a84810956301c12581691b8236dc6cf4c07822a00fc6038df11d0e10c42804c078fe601341388c071dfe3d5477186352ae1301e08a803f180218d417082bb02760dcc0c88dfa980337fc2258f1692cf364409a8563081215243a381cb1c06394401b8787022a0f7c41c87b112ce3a0c2ae8f1d032204ec16a82e104323bec00a863d2b120b424b3c1351c06394401b85490f0e30046c844a99b2204d42a484a90082259c7018e510f0e300608a8db71e39259e25480410406158c20485490902395c3c383df1072) (q (ReplayFast.packedGroup 6 0x2364a04940d27d604fc0558425126a03bc1d8d69f06920d5467640efa64a0ec461b8b8918ca342c6b18dfb03b603ba61bc765186e076c1e58c27104a16644668cea986f2e1c2cc961c926b5aa4670893503ba144c440885129120d3461b94b919993386a0e834906aa220467094d3187d5aa6ab4893503ba144c4428881119a522460386b10b3234caaecc10b2bb209e43a2873d0e360c1c38f81eb053e058405093c929fe5a5e0c384f6994b1d9c6525687ad2e59a6b43824b047a489a3a8c7450e7a1c6c33483af053e5a242be80630ea14c96b0e8d3f0b3234f22bec57d04651d463a987510e7a1d2caf2833b067a3784184857d264a09e206cc7450e7a0364b3481eb0e3657643369664acd3036410981fb054e042c3a2873d0bca1d2c0f584650e365764aa9866d02d6523c9ef9393053e09c409f838d231a02ac21296a92d36144cb34888110a25aacb5696af973252e45f156ada8220d2c30156ab980a52e45d356a997d62c546018bd917460ec40ed850901df035c0b880eeacd35a6c28995692c6722045cc94d317c5180e5df83931609036608587450e7a036438d871f04f219a433685cd053e59a40f580ff0c0658cab53cbe117fa0d2c5e156338ea61d2cb3e84c72c661364991566982160a7c13c85cd03fe036429d9669052e4a3e3a5930d021609e40ff80ff03d6012446c826b251d0366153810b0682036413c81ff2d4e59a423556a792c255a44ba40d982161d1439e83af0e3609e4334830703fe173414f853b2cd2150c14b857b03fe042c0f5816101b2036c13e93c902fe012401542978afa0a5ab52d41117f13f365f0956917f13ef67e682431f795a8e2258fc0a02b5a8c838824320295a8e12682412459554e3a2873d2aa55a865f69569183557663a2873d2bb14fd69fa922d23ce08f483853f5a7ea400411f9014a7eb092c9fa565da40e091493f46038af6116c3015475acba51d2b4fcd3f069a334ab4ecbeb178e0d2c60e569b83c607745844fc59f8a10247e652d5881e102c96a56998b3a166c6bb565d917a5972b4bd0111ffa08fc8355695a13608f4855520f848e08f4907569384824642b48cfbd047e3f32b47d09b048a423ab43d1e1048a462a46cd3112815082646c8208997b52dc2ab80411979461e8e98245230d4fd68c7824523cd45168a6849d228946c608a849f27dd46369fa897503c625827f6d18120263ffc7f682431fe5404e8c682490476404a8c6d687207d46068c0824d0482091c8c65181a416460412291b0a417092c11e920aad1b25fc4ab834b12c15a2e2a7854923cd5a262be8234ad0f08fc80352978946127c94b5069822604548154fe3a0d23f8c24e8feaa0d3128c24f9068ad0b127c8ef53f7961e4fdc5f25005a04208fc80256838c52198290ad215209a3fd411f9008a42b48548de82452305485611e824b24295a0633685b8acff1664613567d9776131ab3dc7450e7a1c6c1d786692805599e1c99666acf32f845fc8b0b28322f42b3bd1d5184147ce5f58b1507262f628cacbe1105a2fe28bed195048a092c8be5195a32a08f48f9567580a601448515633ac660c329b7c03f09464dbab39c6472c65569e0fb83732b4d59c65058a0313aa59be1a59568acdb19c42af56698e8a1cf438d83af2cd159ae3a2873d0e3d59a63348de08a77119429d4ee98ece3ba2772c7691dca51da49ac93516d22c845b595b529c252e2b33c171044159960b58151098d33ae3b28ceb0d5d4a3e3a2873d0e360c34334928e984f1d9461383caacc7048424a56618b2e184a8b5c49d22d5597e3b483ca99d31a0c674565d8ed21842b2dd5b528a3514430756598816438249ac9351bc22d8ab2bc66d0da55956b2a839507422d62b2acd0d07262e2ab29c2652a094a3e94782d2aca31d1439e871b075e19a49da564fac9e0e541d08b5cac9f2e441c98d10a9a72144a5c4cb9872e4da4a698cb8ac9b1d8c9e8d3d1180d592eb1f8aec908f0b3c29f9310815707140e680ab262102863a987510b9a09bc42380a103a959260f09648810b195404256498172518a613cc270d61591e57683a31581089e02a8226ac6f0e7cb1b563fac7e2a241cd8ad2ac8b178438756438cd20c4a5b7c39707322dba543c39d07222a1a93cd281088a49e2b13c7652c4d20163f68804ac83010c064563f872a0e84543563d984e543ab1dd13f24820b948d4563983c61462b1bc39919ed58d64578708aa97552c28c54258ec61a0ca125633824e12623dbc2bf0f6e0e2aad0c0552b413aee3ae8ebaac630784a85562fac5e0e7c1d08a84ac5f2a441ce8acaa64b1734992562d87f601a2b15c017004a03221fac3f500d13b4e0088ed2ab3718acacd55c58e8a1d2cae2562988124ef2737c1711cdd589e3ac8d40ac4b0e5c67c5623872e33c2a44ccd718a633e469183b502e25222b10c2bf04f94a3e3a98751023e4a3ab0fc26b01555876b0e929e81b31d4c3a8960d108e0362b0ec44b2199211e052960c8823211c208561b8a6e14f430143c78eca0f1ab0ccb6919ea0e6c6a05617872a2d4a38cc6790e3158562f092fcac27324c63c8c9511ce3242b08c63d059d5806b008c9919ee0e5c5b5560f8ec61d9469e549f8eca527a692c4b11a49036e06d806899d71a0c3428ceaac1b173413756038a4e580ab05c2e1249558266a28b6b0736) (ReplayFast.packedGroup 6 0x4cf2bb4c12109aa598cbac84b90a725da2bb7c2710535228645085a2aedb1154759576b8d72131abb4cdb703a9136e2e784db08815d9e22a96deaecb0e2cabe57638c7e1262bb0c0a308b210f22d9c5330a5616cabafc4db2d095d7630f85ba88031154200575b8c765d6626a8498aeaf061c24c575585ce0be417e9130aea75d4c17282f724a95d4e8ad82df2279572616a95c8aea3128c95f56c98d2a5b22ba7d47101e55d3615f941ea8ef0e4ca3b574b82e20e6c0cc48498eea2122ba4c1dd273a513426757478a5214e433d554d83222d46aa68b5f16de2d42ba2c09f2b3952f629c849890f71434a5e48578c820b4a0d8c4270dca05d47c984d110f606c442b8450ae870a3c11a5741942625941aa8a4a81e703cc0d880f8ad871d844128827119a22dcb6186b2ae7f07141c542218ebe05cc110573d884e134628c944d09a1540e1c9947702e2540ab9dc41308c15ce612082450d65577637895dc9d77034c2f78ebaae631bb43ec56458eb659120f7c77503de4e02141c5ed043a5cc414157378a4e14cc33d5451a8a24eb2b9ac1af01e95cce05680f4a9db53b41925731900a0c82b97c35526d55cb62f68eecae57135c2495297893e452a8a2d29722895ca6298853905a2055aae0d5c117795c9eb39831a84a7166412942b9823a0ae2b92c54b041533ae3a58ceb06795c8e0ff81fb04f15c86b85830eae3f153c2a4855325fd5c7629885290b695c6e29b852f0b695c6629885290b655ae60ff96b8ae2f0b0419b57059862068a7d3c5690b45114e2f784529ef707dc047877a9c3b3874285850f27223dec2228fa69c3b38742258fa6a4d30454250848b8c52122a89bd269227a127489b52698946127c934536da75a4db4b2f486d90f221b22ffc3bf0bfe1d52a31c1dd28c506160c29704addf010cb775715814610fab89c2731cfd5c3e0c380c3092e5c3ab88c1872e1f1bdc1c5484986da2122b86c49f1f295c2e29785410ce55c262ac8672ae0f0db41575705830200aa248c4910a855c0e0e684beae03071c27856ff8dd613c2061c18701855bf637786f30a8550de2a99436adf712d426a8f070a72124ab7cc289264917262848505012a172421956f78b861f3445c56f5896a3ddab79c4a305fa04daa1bc49d07be50dcb78c5050a0e18a424256ef813e00aa73ac5090a0e39d2b76d4372dd714142838115090d5ba602983e8857318d415c54cba73a532c25956e78e0e15342f14f0381ae3c0ab72c04500b6022a9e9c21d27a6093c3ef88d4adc719943358de0adc30ef434a87549b6702a46d956df80ce5b7a2d6c5ad0b4e150ab6ec6930da54c1698282388d6b5b7420786b4adbf160c20056dd9ffe10247fb56db8a6214a42dc4ecf8c820b322aac5551d9d2746b6d8a5914fe19644e856dbab86295c32b89beab871954ae1463f8c8618fc3aa46978d2e1d5432184bea6574cac9cb56d98af208da65cc2b319715b5e31c86370ea958f60ef87652c7a0f2ab6ac55d0cf55b4e9b986f50ba60e32b68c6db0e11512e06b944a91d71da447556cf8d221a3c2a156cd8eea0da46c8552b83be54aab65c36b0b755b261b2930caa5754ac07b4d938b565b22603c76306a2364c6034437886e1182b64c5b127091fa62cc876101a24ddc3f48f5ead8f105cb4f56c58ec2548c4428887119a22dc35596c38e66184a248c025088101fe24884f080fb01fc000807c9e1f154c43f862b1e1d2b262f680d115915b0632c8655194d5a2eb458bf4ad7b15fc3aa47198a5214e438c55c9ab925af2b5fc52704315acea9996b29cef166473b47198dd21c62746c93509463a32b5ec9cd181a196c61256bb8b2e2ee2b5cc1fd05355ade2cc927ead6b0e641cf8cf2ad67347c1c88d00acc31d84b304f038bde52e478182868fe314241db85ef0fe20a1ab58d52b01e936860a7816a841f00f46d0820ead5b077c61356ab8c76124ab54c5330b65211e100814b029e211ab53c1c703495a7e02e808aad1730342cb8c0aacff0d54b3f56858b9e10eab40c3671b2159562d485af2709589e0f683d0ac3716b42d39384aa8b3c24a5c8f0390b21fba09ac1351c4504f62ab849f022a551209bc13d000a04da6e4c7671e0515ce2b98dc8ac330e54583560f9b164e4c27f55d997a22c2c1c98be0aacb2c245f8839b179d2e3e1ca8b8eaaa75954b0c54d3894632f29eac59b0c1d4c3e2a6930e96af00dc5ab426b84d64f5214bc5cd052d533e2ab968aa9531d8cb1354998ec2583aa44c6f7299d51ee2f794988dff00cc37f51c98d324722a17c6eb28f54dd634f9564a64b160ca5452f58b964dd23fec1f90ff948263a2873d0ae6482438d528fa19a102486252098ce25a02774cee927393376b538cdd069a0d546654cdd99ba0d2468e4ead88b63ab28c5c2430492462a887d209253208fc8d74e5394c229a423c8a549bf70dcc7294d63814a0dfc091818899db16646b94ceb80b65a22670c0a709c606221d7c10d075d33365a5821d164530de6228c4f07262c8a49ad2f5093e45e23a8c7512d0a44523a8c49d0946443a331d2c3243208fc8e0453b8aa600fc251942f0cc50ebe30c80d881df0d2c5e240d98e8a1cf40f5871b0cda5764b32810b03d60a7caec83af0e8a1cf438d866d2bbe19a432580d9054e17943a584650a761304b0d8751261a4a3c109955304e2))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c3a1874508f94f062a486310ace4f02a4dc40700420064ab797a7037e073415480f10116526c9b557cb819603d2603c1e3180d5bfe1e983d52dfd5f263b193faaf8f4bb4495484787a60f5c3418846af8b3b7c64457c3857e0c32af7c5ef2bdd5f0615289a4af630d54bd7c2ad01e1244e1e983d70d061a14489544d81a60344a264a4187a60f5c4ef831b148124161e983d71209211e342884693170f4c1eb898b06362672497c3d307ae1a0c342892e812f17bc04b536585524d9252eca5d06362792b1ad635110557ce1a295f2ae970d3cab4422187420882b9fc02700320a9c0645733804e0064ace4a1f8c6a287ab7fc0dd08c1553e3b48612aa8b17ac2f6944d948e52544d2540f888e4ac29b2c39501e13a4605c8dc6995317b45244b5f884e4d92518c6db0ebe1c32408c8111e51289e0e587548aaf155c1054a258d2a0ce250fc11d0fef0dcc15d87f70459286e0bd8386891b141c282848c909b003c4268432942f0aa40784a13aa9e2d7a507c4210b6d27d615f8339066e1d0cb9f49f1a8425b224ecc557041926ee2f685eb149652544d6499389fe43a24c1c5e11305258642480f0844f15c411349378e861c6a429c76b0cfe1d0c355864b27d1211e4f8831b14c503c607883d9142d1e7e155846a8ca3079c013801929fe211ca8340f181e2283c2328a250a0603c43288a3125da264c1db83d507ae284c06b879f143e030c78b890f13ea24dc50b816d03760774289888111061e249c387e31376130450d814713b202243ed479f942628943288a3125da264c2138f971682214c42889f510f222043cf8937139e230e12b95448f3f230c39293fa88fb5c0c23040f1a5da0abc3288a3101e211f43cf8a132f4e071c0df8e91121f0f541eb96fe8f3f243c51281e125da264c3cf8961143d1e7e3288a3103c20f541eb80c31e2e1bac49b8a17017254944fa81710ca228c43cf9315270e221c3f18ca90a2a26ec515866d27d111f6bce80f1921e009c00c80c907aa1944518942f143e02b49768993144a07844b08a1301e2118c50740f1a5da264c0688a2503c2144c443931508fa03c24b0d7af1f2d1c3e0f080f48ca328943ae92ed13262584512875d25da264c328890f01a2078428c8887262a5ccc38789370df613d40f2974a8ca3194415585e1144d2586bce80ad12c24dbc48749618e1e031449b4651a89a289c387893725da264c32894d5143e503c44088511f2e284c23189608ca31bec32884c909e9503eae88a24a6df0344438c1e129ee1462328ca250eba21c41ea83d7143e030c4fa8a172f621464a078883073222bc38486550ca20f649b7849d22dd5ec6512944d144e0784487846907b2283aba5c70f126e05f40d1544d944a4bb44c985ed19494e6e085979c90e30f541eb86dd10e14b3e0ee875d28b2513428c470fa7361c3c9678467144d1c3e51281dd0eba4bb44c983d507ae284c28c8881110621449c388af1f2e52e450f80c313ea5d2c224870ea73728940ee875d03161bec013801907aa0f5c48780c921d2146427d888301864e1cbd889f4a59f28940ee875d03161bec976899307a60f541eb85ed0b7a17849ce890f2736220c23288af141e1c3c4fa80c309f6102496757bf8b36184a976c29f25d95ef6baa9752af675ecc0d157bb865e08dab4ac1ed06c20f42519c3d507ae27dc0618a32ad1f5a3c1259694922727a418d8a5e920b241418d8912af7306ec9c057b78ec61442bdad7b514e21d9c53b57b58ec21d8c53757b382f60b4a49ec1e907a124be497831b1279373e1ea83d71b9d5ec605c974aaf5f21444408512a5db0a84bd74961a5da283a23ec07312c1050e0a1847d09611c3e1cd870eaf5f525423857ad81724c62bd5c5e10c21525630097aa90e327d436d80c3143d0f8e1f1887129295eae1e983d501ce1182976c3d92e7945c6976849f22e15ea694c840f20795e9e1e983d50bea1182bd2c53f0a5a19cc1e983d7063600a40f281a925e206944e8817b05a65e8e13b8312af431d0cb3e54d582fa5352b9ec93b2e7a06a2bcec3d521d15cf6bcd817d14a205ec4fd81c702da294cbce8a172e7a042c488573d8ed6078c37297a12e7a28fabd0c3d307aa118430085f513321e3452a579d85522954bcd81c702162444529817b13f605f452883d307aa11c43c6979caf3f0f4c1ea80d101a65e7a391c0e70e45293e4f0831b149d5e7e51f979d8e462662bcdc1e503495e663218492af2f45cc93682e925f95e562f094f0a13b0794a835095a12a4272aa7c3a116a12d7e5a88b5f2a9d5e4e1ca8084af231b0c3bc578faf1e0be4ba9578faf1e44541719104af1f0b8417d91a689c31d542709762af1b452424f9292af1713ec874561f86c250020c1c1832c3d387e70f8faaaf130e54387578789ee43a27c1c44b088e3e0aae6d5fb2b9952962ab94a4af0b2fbc5ee8395184958265bf8d2b1ae256ec6bc4d0f8cde157a5c7d609171e2d6c1d08d0e971f0e4c5c757838c761262bc0c6650cd6150aa52c041294a0f7a67dc3a319f55dfe3b88b1eaefb444c17091a2aef718ac15d577995360d2c54b431d97d60d2c5e3426386e60c74131577784ca0a6aba4c1732e9131be1a68c6e9167078428a460d8e1222cc30651cd829e47329f6d3ed026d056e34f815aaeeb1354b39577383da3682bb8c30b0612) (ReplayFast.packedGroup 6 0x13a439c96808767140c47a86dd07660f4c1ea83d70bb61c1c22295d111024aa495188770f8e521c2b59151288e149243cd78927ae5072429ca530dba0f5411c88530bc229549b292b090a70f549754239888a58d4ae84029855a11f442992ed06e200a429f82d30caa14b4037867304720f54bd1842a847301bc429847d055a195429f852d0ce608e2215d0ed272908e6010853504720f5c9f29121073210aa429c89510a6535443c4853912a0f4c1eb831b08fa0ab432a875900de00a427f84e910a603c43c995cf14be237c466950f06aa25d2429c73910a5225623e82ad0caa14fc296806f0ce60f5444a92e5088a4bf244ac06f09e921e60d882ad08fa250c49d879325da24ac07882a9054e251449394c111ed214e0a7968106c25392423c9ad195226523c9c6dd03c65e4a23ec06f14ea01bc0d88949055a296423e8a6d2666298c27a97a488fb0ab43b1850300de06c44a48793108e0ecc23e8a4d0a2222043e385ef25da26c223ec06f036225241568a750ec6140c1ea83d719861e4c42383b3292a11f44d885111102131c3e384630bda29ea3c9c3d507ae1b543728cc314d91e261c983c8812f142404b447f9bfe4af20d8c18b004e00640d880c900de062c27f979c836301bc0c584ff273501be15681b108fe01bc15582a701e2076c1c983552822244c5378599293d01be0d8806f07ae3c5c1b882a7231911fe0d8806f07ae3c5c1568943124e1d8c4978511110a221c46688b708fe251423489390b3a5ec4359447f8b324ddcbe341b180de0f5c78b82ad0362250c49d88f70ec6078428c888d105611fa2cac79300f511fe497847f125a56fc1a9892688ff3c7c078972f124d06c623f80f1072606c4013806f00320f5c78b80c9055a165448d882d06aa23ea2cac3d70172435223fc1b1004e01bc00c83d71e2e0324487816d055a14fc2968f1f0cf211fc48d8901072e504a23fd2ed1e3e02e4aed89c7130e371c15489ca8857261c4da821d12a506c6037890f038e07140b682ad14a62444bcf876303ba592405c954b07260e5c03580f121f226fa0a4c3d507ae4b6424f916282330ab41e983d710f101be15681b100de299c3b182ab122e078428c888d1056285cb97896e80df26740d88a1702ea1b9428283b3055a078ca0e8881111a21dc41594871f2610ac44a949508ce5e9c23180cb0f1201bcb97896880df1b940ba941d110221dc2678119110e4c5444288cd055a0f4c1eb933308fe131cb3e831b2cde23cc4ed89051316214c2c6859510fa1efc0378148912b0ab451f9333112926760d88a17133a119c5238b412f81267648d899d08c628dca2682ad0eca0f4c1eb84c7063627a41a5952b00e625d24ceca4716820a844d2494788f24e2244ad66f148121e63418685149d06c60d882ad10f229545378a6926662984260847490f326ec4a394952f6a0ecc15689a10a0a1b944ce891314a6551439b8895116e21e4b3088e7146e130452f499d8dca1414a4a97b507660ab42888889145622442f6899908ea4ccc260899c94571a0c342898b0f1a24124d0ca671342245c505c5ed03c2371c22594f09377113c23841b19242251c14f81b1135b17ac2f789a883631424bda83b3055a06c45338a69134256d44408889271a25fc44882a701e250441bb8f0892ff0f4c1eb86830d0a29720d8c1b107660ab448995e0928f5ed41d982ad147e291c5248a430a064ccc3728a410a221a1444488910bda4bb44ca492187a60f5c23296ff0e9659f2156c2ad12fe282a156c2ad07aa0f5c061892109ea5f3a490c3d707aa030c5358a71055a29dcada888110a2251c49089cf0ca2292c7cb82651359194628796ff01ba0ebc328497f94e20ab453b95b5110221dc4dd97b5128e2484be8850307a60f541eb897f14fe50bc5358f930dca292c3e384650cfe59f24bfca71055a29dcada8887116e26ecbda97aa855b248423483d3128e0f5c1568a6b07aa5e8466142ad94e224842338a4b055a03c4a0e888110a23e5cb1849479242295c4a383d908d228ea4a3c947145629ac0b994f712fe29c40ee892114ae29dcbda939d11de22040988851139a0ebcb7f8a4b1f2e0a7c4d64a2ba9ee25fc4a3892114e20f541eb80c3121e05b473797b528c60a9c5154e6f941653dc538894703ba248473782ad145553de538894712420f541eb82a701e253dc27b80c32832282aa7bc0ad2f3925fe49084ff05565f3a490ca570a7e14b4013801907ae24844bf867329ee251c06484ff017243bc24e90faa9ef2484beb8a7103c2144c44388b725da26b44bf8a7f0eba54dc53b8a1712425f5c53881e10a2625fc53f875d110622bc1ea83d72f12282c061817b09ea5e6a4bfd2ed135a2484beb8a7103c2144c44388b7262a220442883d529ee02e44a3942f14d63e5c52597db01e21dac43e953714ee118c51d807312fd5f6e49097d714e207841548a77137653c2a7bc92125da26b40688a7103c253dc28957d792425f5c53b97db054226b2bedca7103c2144c443931501a25f6622580f489d30f541eb84f11b1613a2bebca710ece26ec0f08513110e4c54bea89ad292a292ca7184492a495f562258dc6afa70784a7357d1876e4bb44d657cf8a7e14b43398a7714ae0f5c53f85e125de127497e57cda0aa10248355631854a26b2ab7c59d069a58c223ec3d307aa)) (q (ReplayFast.packedGroup 6 0x5b2415296ff0bca514c309859b1306255c1a18953021a0362152c3d701e2006401081e3273a221c45b876903de0a9442397be87af07bc00c840707ad03c60f780270032101c07896c928420f5ea4a829f08e50f56346894687a707bc0108979069227b2152c021004e5084b6480f10ed6078c2618019129e25acaf7896483df009c010801905560a84a1096c901e21dacb1c888d1056526a078c02112ea0d244f4402192c2009a00cc0f1004e008400c83b30116258c51b8961004e0d041a78349137a276ca0f814f057e4f344fb9419127103c61d981ef0682009c4b189db03d60d240788775270107be0f780270d2a0d0429685350766258c51b941f2d920d3c0f19421137a0afc4fb82a50b6e0ab49f1839514790ece262802683df0d0401381ef01e10ab63b69656847306f49c04149881e48e208cd31710f901e634a833c80df19641a8963c80531b6436b87c4804f04640378029055a14fc29683d507ae009c339814909ea030c506865525be127c8b4402780de14b429f80270cf201e401482ad07a2280c4db8a170cb20ecc603868508f905261ea83d725b212749724027823201bc0a482d50df604641ea83d707a64aa496e83d507ae046422590e700de0f641ed80790c0a00a40138019047203240c583ab10321f3c45494b70bc6473c2e1827524750f4e03783d907b60b5437d811900f21814014802700320f5424f915122ce112c84182390192062c1d588190f9e22a4a5b85e3221a170c13a912a847301e401480c508d213dc2648a32823300a41ea83d70232030c50183d30ad627e41eb83d5018600a478b8931055a1d8c2888887262a01e415582390172242211cc2ab04710f4e156802907ae0f5408c80c314061d8c2888887262a220c457807900de0f4c2748a0d0e861b5432a87092cfa1124231846913f208e6a928908823301e408c846300de08e4191c3d9146d08e603c81192f4e071c2338027003208e427a979d2f36032211cc2ad0ec6144444288cd00f25e9c0e38463064608e41e8856b80f2118c1e9802907ae131c18d9671142d0c8ebd381cd0bea143c01482ad07a60f5c33f86831cb212fc4fe42398a5a14fc33c8f1f01e2192c156876300520f4c1eb86af06960d5411c89d50636131a11cd5b712ad046603c8029055a14fc29681190ec6144444288cd064627e4521823909ee13d450b86ed07a2192c33c95e913be0f76342834b0d5d0f463b78b1e84730ab43b1806f07a2293432a86db04710f4601489f900f21dbc376871e8647109c19189e5055a01e4b378a16864700a421389ff00f201bc15683d107ba13dc19184f487bb0ab43b18511110e4c5448b802913fe21e449f80b92a490f461e983d7063601e423484c686471bb44bf95e9142e0ecc4e1411994ce109c523407980de01e41eb83d50052281c06181190646394a08cc07902322984037832387b2130451c411980f229bcbda811900de00a450382ad0d060c8c2889513110a0d0443784b1027e0f649e6841f14710c8e34183d707aa030c53486550cb229ec4e586ed29fe57a415889ed028e251c43a886b10122204191941d0a2a0d0407881d707a1046603c8a6f00f20f5c1ea8029140e030c534894502e601bc156802700321d8c9fd84f71102214432889a91f2e292449080c9123a15ac05c849f11dd01e601483d507ae046403c84f7018624c450183dd131e1946a4a829f08e10f7615680290bda37242cc895a80f300a403c83dd292a19445018921131e5f5448446518ca60f74a4a852d0ca20abca7f86ed0ee224f4763871a87bb194c238810d07ba0f54a178029054e0a7c07888532ad2280c53389a5139e109c461485381e20ab41a083552d1a053c9e643dd948e0a9c07897412ad101e61ea8653285e01bc156885308e211ac075810d080e107403c8ca52cb617ac2cc896480f30f4c1ea83d7148e299c21392c925ba4b9c82f83dd08f2166403c4853855a1d84014949510a632943088a03134a22c44e78651271a095c9d0891a90a7525415695450bda596c2cc894e8ca701bc156853f0a5a0f5c33986530caa178497b849f22f5194e08c802907aa0f5c50680c309e9046603782ad0a7e14b43298673023200a4506885310f305ecbcd485387aa5ccc87446538ca60f548748027003209cc4e7959c8ca7194c1ea83d725b21114977465380de00a46e789ff07a60f5c23c89fd298e2eea2b5c3d507ae4b6422390ee88fb0f4c1eb89fd063627521d9c3512b7d046632a961480df0ab408c8a550ec201bc52c802913f60ecc23e94f5133111f65298511110221441eb83d50186294447a8f972fa628fc32889108767046452a806f14b20f5c1ea802913f6030c27b872121d2192c49d82ad2e7e03c40ed967f12d1046601489fb00de296437683d707aa030c29f852d0ede285c9f4871f0c9619e427b82ad0eca00a44fd86ed023257a452989e1283a0d2c73841b186aa55a2037c02913f60ab43ac86fb03620f5c1ea80c314a21b6c282811914a613d4b9e97c91102220c43b88af16be53a451f83a1292a03c44cc83b700de1f1a0d8c3d707aa030c52886fb0bc2295452984f521d25cf405680270032062c0b9946301920e84bd7406f8bda0aa452a4029805204640d8893b055a11f43ac853f0a5a01bc3398a5310a62744329864d076621e4078973d09ea) (q (ReplayFast.packedGroup 6 0x3e413d81fb03fe23f615788fb821609e247bc14f067d23d63b581e301f202b447a8395290a241a47ac0f9290a248a471c0f9015a03149b7890c91bf03e45008c8b1231234641488592971211e0ff81fb04f208040ff838702f6009400b959c8ceb423c0c89102871f0a9c1c74663856647e21c7c2a90a8214bc42488d111e65c6c33a838f130225f44a8865711be211a1c7c52f0a8219d410081fb071e198c53e8e7714f10e3e1c788fe8cc703e410081fb03fa5e3c33186572eaa238c4f7438f81f227241c789cc91e708040fe961e91c708748c1456f84b615ba46fc20103fe0e641d18959143624921c7c7e9136503e607c829f01f20e3c150847091af166430948d1840207ec1b38f1f2e41230e1ae820103fa5002454c951069226ca44ac1712c91224e069952a90db483494f823f236521ae0f194f090a7077cb2f4807a98a2342385d68f2d223eea33dc1cd05350e3e07386012d71065e43688e681f3065c15588fd13465c8c05688071322077c3b58519110e4c540cb81fb03fa55a407c894d0682187c8c04197840207ec33d81970f8a26341c7831313090e3e1c7880713220e4441689a2871f08040fd886a832f19ec4038991135e1c2c49481db0742214c4c28895105220843dd880f032e267c1c7898d1e5222a41748846832f201c4c881db112a208c45788290f7620944018893074207f40b986db14624ee40cb89ab05d25b24261898910b6266a454c807282e2642385c67b040207ec385886b868221ac449c807132207f41a8834313565b244c4470b935e269c4298985100e2644449898d072a3b9c2f08893131a1b744038991072a1da441188af0e16196c4cb48538cf608040fd83128cf7201c4c88853135e19ec1d083951252224c4c6467b934e214c33d89af0c96201c4c88769115224a4449898d0bc21b7438588e310563b9c10081fb06820c32454c853135e192c40389911186267c4548a309187201c4c889a710a626bc3258769071e263436e97c49153238c4158c888cf71504297867a912b201c4c8839f040207f446b8341068650044c44893840207fc50d485390a6201c1574853934e214c0fd852f03fa14dc4a6810d242a21e636385b490a7192c40389910ed208040fd81ff281226341c889850cda26ac186834106ba26244a686850b321ab446a882b26d6268a403c20103fa201cb0f8988900f21240f68807129a26ac429834d10ea269cb8d96b690eb1ddc9c0480786ce261440382a9134d201e403898d13560acc4a68853040218142cc971b24a1214e4298807131a1504100852f10ea21e44c282a9134e2534424836113565c6c4c48599056619e4939487986ce21d6403898d040207ec43a8985061e3c7c4d7839b12525b34b854875900e26341cb8399125224f44d74853840207ec3258853260e21ae187898490a7214c1b3898490a721244cb86591355201e10081ff100e0e1c0dd83890e720d9c9c04807840207fc50d89290a8214bc4c29409070e0e244d781bb0e720e8c9c088070cf6211e10081fb2ea6470240cd219238208f48284807930a195c1b689aa871f061c1c747c5840207fca0447138bf60a6a388c36d06ce19da384c7652a551bd638987250e211a463a1873b2f720e2a08cc1192a4d1a3e25a8e7a8ca700fc2a98eaa8ca317ac1d946498d721b0c3aa45ad893e4a4229fc5f719d511ce348858483a700fc08a8ef907bd037600c847301ba14cc2a0850f03a61dcc2fa96d70c7e190434786490a564e1410b96fd09e9085e0df96a681bb11cc2fa80e701ca0374070850f0986118c22e821706ca08c41b6836b06ca0d04365853f2ad232345f08add1a2a313466581e12be65474289453f9942352c5fc8cdb1aa2315c0a3821d0d1a57cc890880708ee21cc25844e9994255a46464217837e071c10b808b0086068a23ec75f1dbe0f1210bc77306ca08c41b6836b0682074c0e681bf038e1afc36586d10b0a11f427481a50d7e1d54b95821709e913a600c86bf03a606fc0e39399034609dc6f6421780321afc3aa93632dfa3b3c6f68129042e00aa23ec1fb0402529c4dc9569138911ce26185f50ee6039c1b280e5046203740e9850f09d2117422c861f08e61afc3aa858526ce1bc400c97872c5609dc6f6854288e717d43b981d30a1e11f427484730d9613dc3904535848a4622239c50f03a60d941b587730bea3b3c30f845909d2039c072823101c207340e38473112614d4b6b867a8a6b006427d836d06d60d040b49799025200ac29f85ad0a6a2cc46488c95193a4b3c64945ad995e2edc7468fe30ad70914890453f89f643a429f80472f1d14fe6ff97968a6b284c416452d80321bc437a85ac89df0e6c64e44e988b213a427786ef01ba071c23493c51f32264a277c45909d2071c27744eb83ba076c0ec8ae689d317d43b981d30a1e1bac23ec6bf0ea90e3e10081ff0dee0e3a239c0dd2c565c8a234c4f109d61bac27f43d787ae0e7c1ce8b8287af32cc1d08b3687a730245878be52b76303a1d9c7691de90c8e804840b24210a962058409209907be2a983de80430db449e40198032294c1d983228033006401040f1a62a03c200cc0192ad103c641383c281b340dc204903e804f102c207928480330f5c00c802713e20f4a00cc0f1003200840f1939d110e22dc3b481ef004e0f041eb82af2842) (ReplayFast.packedGroup 6 0x15dc034802a92131bac38d44539a42314466984531a611cf63a5873d0da5241e182933f0431240e2bc8a0e91ff4c047a348f9806201ea2bdc57b2d79035698d82250ef609ec06a4197832e0f5200cc0192f0123ce00c965091c70064b7748df80325bf20c2c0190309236600c97049187006461848b18032364a454c0192c35225e00c96ce90ab0064b71480980325952402c01911b11e9e00c967a81570064055468980323782040c0190101198e00c951a8ae700649da40bd803202f22b7c0192805150e00c9398835700640d5454180324e1229ec019262514be00c931082ab00640aa402b803200aa248c0190a85119e2cc96c287eb452411f9106878f45f48028fee871f427c11f90cc86ef0724513437583be0f2a190c1dd0fc50ace2f6954e85071a14ab7425b8782284a12cc1e326d9081e2ac8572804b00948094205808227620f8c3612ee506060a9971680ff060403f40df803209ec07c80de83270d1c0c941b983c2552a0d7c50710a904fe31d8e3a804b091c905402187222dba00fc0e507e9005e0dc8021027e009423389190552288c0ef80f901a225cc0fd81ff04f202b400f80f525561e7498a8729271a209c46d83c3043a187c00b413f871e00843b788df26f607ec0ff8279015a0aa40128467003e081409f9411121904fe0fd81ff004209e415481b9003e237c07c820103fa0784a08813f12be056c0d7821d13ad0096010801f11be0e3c0fd80250a7a07fc21f942f05560aa413c80ad03e208140dc801f01f22d04a088a10840b03e450e89150ed64aaa0f8c38f11be14f4012843f285e291453281b9168203e2010c8df03e200841c788df122224f40dc801f01f208040fe897706ce2724103820513d5081e479891080432444479838f11be244449e802112aa0db400f81fb03fa5c6c0b492148043237c1c789110ee2081c12c968101f20e3c46f825b12a21fa401089cc84b706e400f80f9040207f415994dd23f2204c10e8889275a25ca12cc8df071e24443b8937b127a06e400f80f9040207f44b68367043a198c4e042078372237c1c78911127a007c07c820103fa23e41b388f311fe240c102c21d0cc506e610081ff071e50241028907003e06e415489f312b2077c12c825b262a28244138355078d06e60ff8201071e5024b9180ad01f2081448380d1003e2814a4581b913e5081610081ff071e5024500820103fe0e3ca0482a713e6504400fc8df003e07c60629722803f03e410081fb03fe07c4141801f040a077c1c8827912a202b47b89315104e0c341a0836b07961d944be4205803e08144af413f944628646b78a14803f0a0c10288df01f207ec0ff801f027e275c10e8279144606be05680f901a2078407a88e30f3a1ca49c688da827f04fc0d7838f0a82080429781fd06ba053cb64833f0e8619e49f4413f840a007c09f80f903e208040fe8207043a50044eb4207840207f40ff91ef06e647da09fc20103f607f41a0940113ae0d1418689b8803f07c410081fd072204fc1a09401068208040fd830d1151005e1a0838f0ede237c07c8201003e07ec0fe80171fda022c9bd84632802278c5a089dc827f0a0c07c81fb03fe04fc9b588290f4a081a09fc28301f207ec0ff813f13ce087413c80ad1ee20c7e0ef879d262a4e3441388db0e520f2a09fc1af03e20e44141838f0ede237c9bd813f02ea299209fc20103fa056c2b781df01f203441db81fb03fe09e405689c518ea08040fe813f06ba0cda141c019040a07c41c781af0ede237c07c85410a5e14f429b890d072223fc9bd849111f20a0c10e88c312050a0e10081fd05060dcc901844523f50a0e0fe81ff23e211148fa41f1840a08040ff838f281207c4504890713e6096e1c7820103fe502412c9315104e256412d936b1401096e10081fd06820d2451289d283e308040ff838f2812241c10289f303be07c44ac8355079620a43d2825983fe03e40fd820784f202b47b84205855206ba0f8c38f040207fca048763140106be48881af037303e410081ff071e50244838a0512b223cc4e987e9109228220d7c38f11be24443b896811222245c0d78977037223cc4f541b981f208040fd81fd056608748bf82f7222d06be488838f11be24f448b80f9040207ec0fe8537035e23e44798903056608748bf82f9240a4dfc4849200835f03e446f838f12221dc49bd8917035e23cc4f1878d13cd06be07c80d1071e237c49e834105660a0c0d781b912da1e344b941b9856603e41db820103f607c40fe81ff043a3d7c75891ed22fe1fac3f7825b04b20dd41038205100606e4190814502821a2c344939e835f03e4068838f11be24f41a081af06ee08747af8805063d0dde424897c850703e42f683b70ec21a1414183770f4e225c0d788091d850dde07c85050fd225b2141c0f90dca0ddc141896c8f4f1a143b080f901a217b41db88970f8e1e9c45897d92a6d245e07c88ff139224444a888f313661fa4489c8491399244607c827b055d243e3f489cc92131664424891e920b20a43d28f70920307749ce48f5a7421fbc44493ac91bf07ec01281ff002e567413c48478bda53c22b7c5070a0a296a1bdc3790ade0dea1c7c901071e211c0fd81ff055609e446f88f514e5237e05688df11eb23d4a08438f871e07ec01281ff002e28bc13c959d14461d744714901871e)))) (q (q (ReplayFast.packedGroup 6 0x259a4b6c4a310fe4e940f7496ba2d645d231cc2fd29a518de339896b0c6e18e43a3496bad5219ca105c551041524a65e58bab139a0d2c5d7404d809a24a22bdc04d0af51926026864892d301347674965809a5732270c04d09c1258e026976292c3013484e46bd809a1af24afc04d1b19215e026885692b70134bb445ff809a17fa4acc04d2cc51a5e026869692ab013471a4907809a57ea31fc04d0c7d23fe02696d691e3013498248dd809a51723aac04d2dc11d360268ecc8e8f01349d3473f809a3962320c04d0c811b060269506824301340904591809a4eaa14cc04d0531158e02688dc8a8701349e7450f809a23c2285c04d0a8512a602686c0886301349b341d5809a1d520d3c04d03a903560be84f3034d0136026841f0952013203ac5330a5616da026c59100ea38746d2843101aa36ac026850b09ee062c28787d1296d143e02687af026d10c6251849f1bca3a7c6e940758862388c2b180d5009a143c4ad8e570e7e092c37f87d10f2e01ecabc80748e7f01342a4840f23623a5474f8f3b1d52072c73e4431883a10c228dc7cb0f024ef215dc635057514061448278888714ac2da44318c3e14020e5c55312bd070e2a993ee81ab03549ee413586aa593a06ac7470e7e03540238d690a35035606a8d9f088e3734218850b0a1e35a43cd80130a72110a06ac0d52b52388c02681c303961d34218830b1d3e04d470b81a31e9209140c88b028e9b103c2a4804d236116469a68e1c8a371c6c7a08e1c81ab09dc06a830b0861143620e85ba8863070c0e581a31c3a1d1c39f850b0b210b9e2a9840b12bd03562ad8e1d0e8e1cfc0e181cb0a1608640088015008e09c40d1838d01aa1b242c840d581aa51fc0e8c2a127e103560e181cb034638743a3873f0a1616440e8874d1e8e0cfc1b782a90b6a02562998678809b10c40b4804d012a37046d582f71b49025606a82e7026a388c28d8e5705ce013404a843105ee3d243659407080e1434202451b9c460b9c09a82450ac6013404a84311d2a395c01886cb280e101c03d850d8f32127c41c88e481ab0b9c026843101aa1b242ac850d1d8e39f2286c2e70ab210c436480d505aa258c76382f71c810b9e02682e71d523d6c17b8e7285cf01341738e8705fa392a202c03300a208f403d42e7809a0be417d8e32812b11dc74f82e6809b035404a804d1d3e3cec78d404d812a03540268f1b0aba035416a8219008e3002026c09505aa1d1c0e5850b0a1e09c41c6804d0ab608640098015008e0b447a385391c5a110c2238f8a809b1d1c0e58271071a025402695a9006e143471184051f3a3bdc6f293e7022a07dc047856328c22392286c4310a36112c7db404d812a10c4026851b04ee38b2026c747039609c41c680951c46013421882d5080a38b477b8de527ce011c47289071f6e20bc76d931b2ae20914a778623062e0b32202c2d50aba23fa04ad5a905f6258470382751dc607dc285850d12aa383420295a905f625847038f49022a18a47118547009a25643e089651b8200c42b1800f012a52b47a249658a1614344aa8e0d080a56a417d8f49094218a471182d528da149c9e094651e7d2586ad482fb08963d524acc5c31ea9255606a8eff05f63902202c2d50ab608640088405008e517c4ad895905f63d246e08e071e7e255408a84a10aa6014c1ef882f1ef609c4771495985aa156c10c80471ca237aa218c96108623ce478e82fb1c8d25264b58218886325644b080d51df618f416a874d03a2252409a821b067a0b343a381cb2b11035606a82e11cad035615881f912c20b543a381cb1c96044c1748f1d08620e2c7ad8e9f0a363d246e086350062259471181350a3637040288245009a1b2ca03879b080e14e47aa807b0f2255c406a8ee292cb3a7c2ae874d0d9208640088405083a59f24b0c96105b60b5c725496185aa25844b2855b043200544b48747039609c41c68f471dfe0bb4720496992d20bd41778e4a92d7004411a49699ce60bb47ad496592c256a417a82ed12ca04d47ad496592c256a417682f51eb62584ad482db05da0b5410d83411dfe1d340e8833d0e8e072c31e95890599258e33c863d1dfd25861a0895892bf0ba49a7495b807e00d46d2495992b236c472382eb1c9525667418e3305da3a1a202c50d0a1e15dc20249578af216da4aacdc108163cfa3c3c03f27d90b9e285850d05ce38343c38e5c92a70ba478749518b2e166c58c47b78f6e2dd24a7c35519cd253630f93f08c2317ac3b38610929307440e186c7280e108c0b54947869e30223c3cf9d05fa3a52173c7871ce638cc1738e408f0f1e1c78d82e51d51158e02880530ac51c7624c863b0dce1c724a2c33d067e0d7416847d78d1a216c34884b30c6a1f5c71749438492091cad747b7ac2e2d82348c68d271108e61ad86910f6e0cec39c8238927f19bc3338490927718ac2a687070b86198445f80070fe6098a49cce7f05a524c69b080c2925f1d7c955492d8eb61784a9b492b8ece184a48ac0d1122924a60328ea2924f02e49be4925830e1bdcaf34923830e1bdca6c8497071524860f293df0345247e2129500923b4704174919892370394015491982fa13ccbcd408583c20212136c26d085e124248bc1e5038a068c05d80c10a5d24560f093c280030004005813892230a84abe490d9c9a0faa29bc5370af2) (ReplayFast.packedGroup 6 0x2c5a71dc59b0b2e2fba71ac59916b938ce71982f705be44e2719d25105ca455a535c549297e0f7a4c3c1bd034514b63b9852c928b053c4a2493b85c624ea0e9c49f03a5236600b88d892db00fc4b643dd8eca0f7249cc63d1271245e00b89168ca7128c32948f3802e23ca4a9c4a312a50b1e37882c6930b17e44c344ab8c7a12aa377c14f130919163228a6a80ff1bbc03f4e2f802e12422a1c21b0a8538b62c081d490d70d349e94097876e025a0c9c397032517ae2f5886a9c471d84a2a4663abca198a3d3c0170f4d387617b82f92299382607481a6929f253c667834d1a592e2e1ae930c87c72a6c5e08be707c62f8a432cb8b1c120e7c1d08b3c831b063443282b89c3310ec21e85311c2f006c11a4e09992e0e8c5b44b8b971635041ce8cba9c0f34bc1d18b648c8f191cab993569bef323ca5c8c289bd74d042f14de5a5a2102c83740ef981a03bc5f24de1888a4a2a6e9c123034d0b1e16383889b9f3e8c2258e189b9b2c2c5ff83a117c12d1e5b6834d168d36c622590409b5736c46d54dc1979e2efc1a58bdc96b32d646e08c97072e33d26e0cdf7073a32125accb691bee2d626d8d56507420e4c5ef4dab963658645844da58e42242427b4d9f983e2c545f583a108fd33eeb1289cc89df13bc63c4021804233ea6c9c0931e96397c1dd954c9b1b55f4aee93e09a031edc1d08ce787263402665cbe1189a08746654cdb91524fa2654cca91f8e11147e74ca98896111c82f4c8b814a09ba63acb33191a0e846534c6f8242258a618c75d2c6a1462603d60f27f130062b781d490f721ec0ea4bcd8ede1bb49f4871f060e5a5c9e44bcb8ede1c7a5e1c6b513ba0bdc4d34bbb8bee15f25d5c0a708792dbe21882d296bf25fc11a4b1f8c760c4a2d7c5af092129fe26b84f494fb0d3c1aa89cc94f71bac0ea4a7994f2091c120918294f33fd411d900894eb29d453b91bd048e413253bc249049a3fd253ad27f2352092c81a43c58eca0f12539c7cd042124fe2f885f3127e1cf2538c21b0466150e16c854294df056c992831a94db46ec825824b257529ae1c1812305a51bde37b95c68fe3126418d40d781ae1fc2534d7b30625299e81e9299049646ba532ce091115298e0b486d294c30afc5034a5f97d630745ec8b1514bb1d94b334a5b813e136a52cc0412121295e01f907693e327c4696469b8d3616121c7c38f212129561dd81a692532f2c4944a53802e006438d4a5196322c141a58b08949f09143eac5690faa2b5a526d1871ff1292e29385330ce5292626e84f6948f014c0289210948b5a945f04a43ad0a5e2a520c44b21a528fe5d88be106862f0a51ecc1f28222fc251dd04f081e4b0251cd217209e09149604a3789ee242427f4697a502112c86144e5829e0ef434f831b0d2e075409281c5097e139424c4929925227341aa8c6e94672f345f8834b184928c64ec948e945f1d349bf4a2b97b21b7460f4a278ec21aca4fcc09f08c10676745840b033910c61dd81d5086227e2080c743144d03ee820840b250d020607d81010086020405d89d6944f17544ec4a258b0a1242511c63f278928760268402943323fc33c85270d41285e4bf8230942b563c1674a1389821a82508c9d903a9283e02f8236941b3f14207965886bf1a541af82ac8eab1db43aa4a09829a01a2503c35d291d28162a18236940707740ec8aa694030cbc0ea49ff894647924fec4a325f925ae4b584a325e127ee094802a891f123c27a49f98de2124243dc87b0d3612424fbc1e1010a1cb473c49f3ab6201ea4f8cb811ae656ec6bd49ef80321cf24e9c53113a527b68bb840f1fd127ae24f84a321e927a631f89e782424f124f2d08d093a42124f1c44722cd278684584452105277e251929c93bb27747f3840b22bd277620784091fbd276e8ae840b1fc9276634e86990921275e29781a68bff1db413d80f90d7617fc00c49d58b9e07524e9c5390d411b1635d86c503a9274635081d4939725a409449c98d7e1b3c0ea49a1934243624e3c0170a8226ca4e2c8570621270e22a938e938336fc2078f4e937f3b64207840920ad05264df8149203526fe204840b204120f641e9280937b102494349a7854a269a4ddc5850a8126e64d98743055926de2c097ba907b20f496049b588d213da4d9c66d13631db438d453d846e230c29e81a6935f1d0c39c86d2935b06840cf81a69357131435049a9858a00aa4d3d2a5081e41124d2c1e52645268e94182fd227d26862078fc2912f225c285416391fe12420aec16302ba241a4cfc16302ba069a267c15f02ca069a256c2f52381041e46181a681fb041c07e81a683672214440886f10ee12b4257872d0366133a4cec5ef29c5266e16a82ce93330dfc13c49978c820b3a4cac4e506ed0e161c2826e93231bac0c4452d877614b40ea498fa48a044c8a3417f82fe00aa4c6c1bf2941262e1de814f034d262673f9672923b5ef448e9108930f10d4379970108c126161ae93cc84730afc11c4983a3aa0d54a8b40df81be0a6a4c0c4130d1d25fe031805f034d25e60938647108520f68ac904f049a0d049538053081a23e43c887990efa20e4451883d2a8e129c227904f081a152431893bd0946127c30292c5256e18ec23893c50296502a47cc053049a103447c49778d96149c33c4975a80225ce9ba849692df154ca1f496785d2)) (q (ReplayFast.packedGroup 6 0x2e767c5844b20292a76236892f88aa431a2bfc407147a269c152857f2d3a4014b4d941117323aec5f148d1888a43aa41ec37509fe432a276c4b7098d0dd613b837511a213b43b782a905561c7ca63930d12520c347cc942289db0dd43b7958b11a21c7ca6386eb1f8237821bac277055602b430f82a91fda4f7c1ba8273054213b44978619131a234452e883d08c2269c6d58e7f2da520f61558455107a4dd4986869d1ff120f66cf8a3314a2401423f94f9074203445cc44ed8c3e0aa49ef8fed06ea09cc30c86210542562c46882ab0982118c2098f992106288c9868743071a13b46d593911bfe20f21bac3750c3e3fb4150861f055602b4154892f01b2234452e84551bc12976155846c925f2f846e68bff153a24bc5cd43758c3e3fb415488d1015a0aac15084632042367c212837491a3187c15593df11a2027c06480471fda0aac43a80ad09fe0a8413993bb14be48e4b4d8513110e4c54903941107b257642318b9d15562a0452e8a9891a32344ac5898d27be0aac7cc929b10ea11b42fa846109fe09dc94e87430e2a4c3418a8928a53b1dbc9f481d509765daa903cb9929662a6a468c61f240e21d49ef82ab11a24a74236845501b23f3294ec09f09b602b415582a108c64ca41c6919ba042297a468c2ab1f3221d49ef929b1f9a23448cd529b898213fc27b876f12121bac7b484f0a2631d8c35542dda5360bd416e9130a537456c16d9254a5334a0c4905297886a13da948c5410e354a362978068a517524c5f3528597c23734b524e4ba7c219047255283818e02fc91dc52f279948e65878c0d17a629745f2520da6ea131a905c9bf089628321fec3fd07fe0ade29882b6a40f09dc7f640d9804e0362901c497228947ee25b84e0a3e310ec87451ef8be21cfa8f6c459034d27be903903524fe46a42b48f35296a55522f8c0170be217cc4f751d5935e4fa28e0c4250e454636ad9929a8df30e0437c452d8ee6005c29689549f83172c9b9415982b23f024fcc09913f1234622288d09f830394b164c75ac5e591c5444b7596ea31d26d8ca9b15020e8455649df93be451a4cecdb11f812346946840f20710dd68c0899d154e30745d18c0317d652a44688374933b55a43ae8a9b173226745f14905920a0dd2810d56917de2a6c81088b2a30f190447f8310a303307cab48bf0a197432c225929aa2fb112c8a55175a18e118c994516ba7d22424b42513faa0a39fcb424a439cfe290c1c6512f85c60bec8974de19bc24a6a895c7430b09443600b84310e865412877d297252926a601a80411fe509ae13589a90711439e0e38068a1a7006c26d509d85424c92842c34b1729420eb4e8a51200a5a6c05c90578a26408698b8b9d8e1e54940688b9c8c7f241c06444938c7e124a7fcc2ab1da6100a6f5c54f1bd60f7a3c3c18b0f0d2ff67fc8be117620d445fe501b89ee288c234501384ee0c523e6c7cd04193b6eb278eda831300740c446f98ba21be25afc54316bd15feb6f857e86872f145f283431765402650c81d490eb07b443a5005aef22aaa7fcca7d1a3a0d4c6464fefac3a3e2c6d8844b048a48324cac995034d3f1e072947e9d671d34248457fa6ea0ff4759857f06793ef630080e705353e2e7c58fbd049a09048554fc58a9e46c27ddc1d50af61a820c4c01b031225fa19cc9d906713ede0ab93be9f6300d403b4fa38a92153c94f4f9d806a00fc7ed4f9783221e1a7c9c5cd0ba212a27c5d0cd1f82091484f4f87823e0b4a7adce7f2a0a13da7aac2a326493d3e2f68dc89e93483c8da4f4592fe51fa4d1c9a323513d0608f82d09a2339fc9b94d01872e0e8c6884ccb9a02332a77dcdab171e3bec2cc8eda9e7f2df469483931a050f2eb2f83cb2932361279dcc85072a32ea76dcedb19f20e6c6a34f39ac4205fc1c34e0787ae381c6484b7596ea347c1d18b609a3734742cc8d1a9df3545460e4b839df22e0c7d88d2e9e3b2ffc5f0839517a12dd61cf839d16e93c6e6a595691a253c3e67a83991a813c1ea9996b3194d3bfe16381889df736ac5c785992c9d3be6aae8b829b2b152c11f85691b2928962b9829b04d227645124ef79a0654046b54ef593e25824777c59907a5065e6698d371a62065c67a491daf1e2472771cbe52822302276fce3323793b6eb278b6c9db35c4427c4987838a261a0c2c18509e13b3e17b94b69d9b2f94ab48c0882031d2c0804ec38a4e50ea6e9c03f2879047e08f8dd29d6317cc2c24e71a12a0bc44f04e3b9c7639c24f0c9e113c7112c4f14eab8b9610ea754cbaf2ad22eda751cf070a725d6274fc4d909ed31be4ad8460932b26546374a558246047c52a82cc9947273474f8bb10b32328a74fc59d2d753a562e584409d1b1db43694a7b8ee229ea4ead5ed11fd172e2e589d49d1732bcab48c909d0f172c2e789c89d07135424a4e7d83ce50d26cdc54b1b3539de2b98cea8a17005c2854e739c02112c7984e3b8b3a38ec6a14e719c762fb2737c72f295d397e22a956d26b928461de8a109cbb061427b4e5986fe3bbc1694e578d3a52022dbc5310a5216da52bc03b14ad394e0bd8c8a9c97392cabe4e5188d61184726cdb32e2255f2725d7111f0d110e2998442981f2f4c5f28395181d391e5f28c0f07422c3a720c3a119e12e0e5aa8b83072a2d925c6cae12ad22bc20e0c1c1034525464a88b8d0b3a) (q (ReplayFast.packedGroup 6 0x9b63e2826c94a71db452943b187625a72531c76d14c547368e6816aa5cf179c2f487c28cf70b0c4ec833d0ae619ea972d14507c6090c89052df9a5a55a46b952d987c61d441258fe2a2b7104c3914123859e0b3409193ba9c3b020c46c4d859b0a55a46a149a3934612b68ad8e1d095a442270ec2ef05da44524d1c9a31c3a46d417d9106a5ab005c20f9298a557078456052a9882a1182951d1451d994a763008470a53752948d4528d83c2572a8adc2f105d60bcc8ad42dd85ba581a305c7610c15407e1aa834d1599403e08f82ca95b708fc8074a91ac9658fc56d839315213ce64938828832f065c6944df38f1e1c8c80f42c7858e3ce41178490954b2a9c5529333153132066408df319250a5614a8230929f253c5755059a0b20dba421c015108614cc5a25283814211824cac4b9096e265291cc3bb0595353e6a685991a9d1c260688708a45f005c7cc88e2a0bb102c8e350278812409a829d05308124172498c93105993406946802a97231cbca784b5d8b320f8a1cccd0117220e645ae520d81722c02903c0130431480e3b186aea3e32c6405c8aaa84bb0dcc12e51ed806a00fc7e951e9830e13e28eac0bf018e00aa8d1c3272b21466e4ea867898f731ec6468393166545fe652965b0bda45fa8c8c69117cd45fe6298599173145d61c88b06a2db3244679839716c941664ec88f69c1325fc1968e089d6b381c010864312d53906b9d847099cf071c0df81a286530ca41958eb506ee069a3dbc7b719ce4164720508387720eec01048078ec2166440386aca0b30dc41cd87b6a04341cc11e922e96a3092c11f901689df32f48de425b847e3f52010c4ef16a2096c010501fa64a08c42be805f08c113be12d84ef16a129a69718a689237038448d4b5387222d4a80ac11f10ad23de47b836e8d371e3cb4343f987f21a6a808cdb723d93fe627f8d8b18d93fc6262836e9e7701fc1654f0fa81e437277fd1a322fe09147f8447d872a11f275dcd0b1a7e0e4c5c4481b90360eaa75ac1a707063d02731c6eb2f31037e06f82ae9c97412c20792ba9bff29b4a5291ba943f418c816904b203e287c82d4ce799ce347a6cfc9ef055d343699b8eb49a135ad469783911a11338614d82ae9897312c664cf0f073e0e4468648bd917a597a625cf3b192d190e73f967307120e1c321957297bf16646ea4b81aea245525a6c5990c1d2d2e2cc9376968f55a46954a9dab2e2a72591c6ed12d12c7e458847495b310740d64a9d8466285c3228542951f04946704a8ba00647a4122919094ab02e407948bd917a183a528c0b92e9d28fe88982fb23d1126e77f849a843b312c5ef821d199128f652a82ce9457101c23a49ef9f7a1e3c3914989931254f21c0cb8116fe2d2c5918a8b0fd22c3a137d673163e1262054c0a9070209ba4f2c44708964b9a4c8cafd01722e224a7cad907262a3a49fc2bf14c21d0c1c4446d84360b640d0819f12fe11b22f8c5cf270511b60d0819f12c910c611985430dda086c16c82330462285c2a1801b003a26420c0c247049a478204bc1812d92025c30f84c510ea17c42368430926b005c94c468d975a2c0c1c98bae88db27947f64453975a2ebc5de8bb7072a5042218ca3f07b20d0a1f1c935094612748b64097855227bc21882ab002e4a6430f8181137236acb6482a1098613144a789a7012e115427f847e812f36ac51e83e318222f645e38aa71456114c6018ba3162a05c4346814703be1d7c04b44318556005c0c0861f098a0aa44dc89ef0ee6253c49f929927be294435c866f086213fc236847308aa11fc1ec8e4694a326bcac4831487c750441f14a43a5aa41624f7c61f1fda17c44f2d01504ee112c7c549bb84860934808494f802e4a6494245f18302187c43a84c50be20aac4a78fcd153a03624a7c61f1fde17c613b85f0925f480c18845f18c3e060435182a913de3fb4262801727be562c9418273125e17c48ea93bb0c92576438a97a8925f4a146d58e7f09f25ea237bd5c92b8227320c0c017253206022bfc9eb13c90dd629995c6830324bc30f857f03020aa4203876f06ea0aac00b846d0bea432c38f94c70e424c3449490e90ce21bda497c181080e483430f81810552101c1ba82ab08da24bc4c9894f141a269c0c889dc929f0aac2bf8181080e11b43b785f508aa253c2634993907a29424a7c4bb096a13dc375837709e124be49780d881df253c07749758dd613da0c0c57f0ede005c4c98875030233745fe9375261a1a74217976b25211bde22a89ba8d3339fca4493290ded06062bf876f08c621d44c98375148613dc3758909030224a4a00930d0d3225d43a586790aba09e499480c31cc613c20c0c61f0afe1dbc1ba899310ea118c52182a109ee242415587a70ce22d1c1de9401261a1a740c083091c9609e25a3cb9d2105290e38f86eb0dd247c20c0c18127be4a6a37bc1872e220b1437b48a180a215a44504993932621d42bf837505560a8486590c71f9a118c8ba84f709ba4eec8cd89a12ad22c5405c8aa693432c2405c8a9a9327187c1ba8fee907b2d1c1aa8349169915fe6cf8a43107a0a8415482ab080e0dd430f857f1b62264c4d080b9275228324d0cdab14a22c6c58489f5073e2c0a2bfc57f134e268422a93089487367c1548375250a13fc23190e92652435c6d593df1485367e41e861f06ea) (ReplayFast.packedGroup 6 0x23ac155846b0986042ca0593df2b16052c0ce81fb1382301c665c4f709fe1bac3b6871b10aa1922603c0bd03d6562c26182ab2416161c03a86c713ce1c844b58e471aa92706bb6845b21d24f4c80d419d821a02f4a05958b27be07ac14f80ff11d60aac261810b1382482c2c380750d8e0c5451e819d176e2ee45c98f4f16052706a21976d0a6643a44f389b492a32edc5d7868d282123ae08680bd03d65992323c6471e350d16752834f068a333a323ccd90692344a2e8c24127e6333207ecf3f2ad245b205ec0bd06da0dac36583650d9e1afc368816905560a7c08580ff08d603f4323895f0ba225443a284570e3623aa4a8c6cf0d7e11844e480a72755174622d84550ba1191e3a494150e36420c4e08cca8ba30ddc1c2d0e902b3137c27b40fd855602f4235816901fe042c14f836d06d61b2c1b286cf0d7e1b440b0834103d609e407e8159034e1d4cabf846082b309e40e49377014a24743a2857d1d521c6c27f968681fb0aac23581eb08b602940d387490e36583c60340a5814a0ddc2e88384817b042c05e829f054e005c3cf82ab04f207ac0b484c70c8e16ec0b0834101fe262c0d3836f0e821d4c1dd87491bc655fc16a8e5114e203f425a81591f1e11a46ec8e9b1cca04f427b96688c8f0a9c14f82ab017a07ac263801708d61e7c13c815b060e393432388eb9b1643a2323ce4d0556131c0e383af1ca212ec99890e882b709e405281c706de0254323815b1c9a4c9411a846106360074b06863b2ead1e7e1858d690f36157404a80110a7218f411a90588c8f07249ae45979c76346c77c40fd855616ec2cb9340817b02f40b08647015a09dc04980fc8c8f0a9c05e82ab0b7603fc4af87410e921c6cb078f4a817b02f413b82a7055616ec1a084c708d61e7c182864706de0c6c22a88eb14811e7e0b480bd04ee0aac2358271054e0d0447d89511b161e7c4ccc643151e43a24a8c34102d202f413b82a7055611ac47d82710b765024390815909ee37ec26c83e291f70aac2dd939b26c923ae4688ca31a3625447e645979a363f349e78e3b11d6165a3cfc2ab0b761e7c1f18dfa8f3f353c77d91e912d5056668d936c817b0a7c0e381eb03923a7c08f80bd06ba396447d40bd8f3e3a7c1538bb5038e07ac0e4811f040205a42638159017a266416885392163322c13c4e9f82160aac0b4829f054e131c18985bb06820dbc0ad932506364e8c8588e9f26cd4e8e2dd8d1b19465e3c9d152278392071c9135221a246127c9104d4fad165a646a753ddae4e4cf29ebc09504694f4e3b684fea6631c5c38a837689a7134c99852278242489a9e7cc1b28222fb22d6c5ad228d4f0e0778ecc91e30c54807830f260e4f0a1bac16b27be23c40a58374a793029c21f48f184360b646d093df11e1299e36385ba8303060453353c392523aa2273c4e70881211e2f08846a7834dd4b6484c6a76b24a4865522793ce57b451149bb937641ac1209226812b149c04a53ab89ce3a529d4c1eb281a36849ef831102964eec16949d589fe53624e8c67713aa19e438a85272c06274272ec4130092036c72e534f87c63f8c2b5934f22414e9e0c38db2a74b4ca4874437f823e0dfc42b4a01852228029d1cea9294e46529cdc45514814d9615589a726ca346c8ca539985d24b0a76fcedf09dd4e5698693898e764e029c2c2f719794dfeb118b60a6ef0dfc8074f6da86240026aacd5528222c245cc8f4f17d9392617a8f6c99970b641dd8ccb1c914dbe719977d1dbd4abe26e8baaa4274aec82582452425290652092aea163283484490ff039642f23c2c5530f0937ee6fd844b216243fc49d90bc9bf748f487e917725fe49c401b8dfaa6db3f348f995691c7543de87b936788964be2468d53b13ca23429b2d0d908964b029aec11f13323d1a9a6c707137d439e9a6910e9dcb25840d281c902ee3d041ae82d29b0b3264ab48cb69aab2c545d18beb1dca306a68dcd552ad2346a4a8ce3b073a25422cbcc1d17d6306c1e285972d85346e71d8d1a9aab35548738d849aab16742cc8d549df355a477c534faa5201f27cfc1a7023e39627a5c3bb1e963bec7cf534da3c208ec9135341a55a4b0422490d89dcb17b477250e78b36355a4e9c1792616274c74a4129839a04a448d44f186561cfa0c2c4f121ce061299bcbaf28222eda991c4e3087944ae38d912b2521415e0f09056a143428486c4efd8626396413c4e499eae3bf40e58e48a62722e49a596e6a62311145265309a2ee112c8445125a24a112c83c5163888a458a91cc6552c79265e91c8996a60b446c17491f8a22f0b8c17d9116a60313d46c58cc5096a571a978cac12ad22b12977d1db0a6b14d47fd50a19f86091485052ab813203a22b5cfe30ad60f8a6afc5030a0e14246af49fb898a19da117c22f0cc50e1e46189fa84fb4aac64b417f870e09f40bf4e2d846615f49d18e2c86fb05c41be52ed83aa161446f522f9ff206a288fcfdd22ae092c8844ee3a23e08f47f04181830241ac1248ffc981f303c7714bad975a2ef41ca8baea27f3b4c9174e5fa65244fa72cc0a51cb117f620b8e5e852b017c14a43f98bfa0fe2054c5d3015139f630f8ad894f70ee453d47d7818a39f20a3c1470fad0dee396837a9b271d9ca734c078772364a29ec1fd0a7928660628c068f8b1cec50c47b983b21ee231bc5590c6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xca61948a3c809f14ac293804e93870114b4f49c1810211d24b9c17328ad250e7a082d100461be2213c42728d124be3ad85e12a31245e48b87672215245e60d876118392406b5f823491f710542dd48f1916226c2476c04114ad204660f8bd9162a20164088c88839f3e0c0e78e0e8fe3112c22290de8f3f2edc54a806b0fe22e4c068879e8fe30a8451547bfa62e03ca3cfc1e101ee1e5698a88870a2510062bb841508010cae0ea832b12d118de019957688d7297423542b98d8e107431b421f8c6a0ae410f87be8ea7187c286472d92e62622174c2e92691022e00a801d01151be602b80e88253071c09443f987f2237a34cc32f046512fe3c78df323f612fa2e8c1d9017206522cbd28b178115ee22590a0897312e45ec8c0317462d0460a44b9aad22f3c5cc8be316822fa2234d04f0887111482344039952092c84a4375a0a2103c9614337a1e6111c96e42978eda578c59189b082b7149c2958a1481ff12e44f340c18c821be40ea40bb8896413a050cfbf089640c2044c6c701fd020604081c90112031463640818142022414b80bb0182005c0408804814302840ad82ab03590a5e08682ab0142056c2dd80890da224820f5ccb10bc232ca0adc41d014103fe22194c88143043408581eb0112339c07f84c318da05f44ac892101421b2c36786bf06d60d941a093eb054e0aac2358e951be60dd4745856b1d5103fe05081eb2cca02246738c6d035203fc050829f02b6022491783af098e005c15589c1060e4cc413c84bb1ca1056e044829f03d64b8c63680ff0dde3bf40448ce7014203fc0d4922f075e0aac235834106ce056c26381eb060a09c410988fb11b237ec1fd8c6f07c5056e68d85971f9903fe15380a106de0224155846b098e31b400b81eb053e03fc4e0815a81ff022463684c701fe0aac1ba8ca311a103fe0be81772616270c29c87f081431314050808903d6245c0b540db853e42c2050c10b01b61304201808903d650d4377829f03524b8c13c891718da286472c8c8b01420c4cb218531052d036e201804901fe0224260834103d60aac3eb82a7053e0dbc0a7898b02fa104c4ac827911b2322c06d85290a720c9c33c891d066d100e07f81fb011213042328407031607ac07582a7053e06a463692e327d64abc0be879f12b2100c16a82130056012c21589e1195200c403b87950f5a128c09b440386820aac19b83758856290417d89e0866f27347548e8b16ba36120acc72d0d5903f619b8e57291d02f62bd8402815731ec9bf839d16a5022605580890216373a044c0bd011202acac580bd09fe13dc055874f083a1d4c16c821b082616143a081c9077a0efc1dc84c50112101c075836f002e24244e086710126561405682791b1a42544768ca88157042c07e80ab017a11944ed40fd817a107407e80ab011205647f684f709fe1bac0f5829f08ca130413c932906e9060e4a1909482b302ac05e846504f24ca405580ff017a13dc07e82a7002e1304262808903d636849ef8049100a11a40c1813f11e102ae05580bd011207ac14f841d01fa36849ef8a17173a3fba055c0bd01fa0a9c262808903d6056413885d1042602f404481eb053e119407e82a7002e1314155940b1b424f7c05584252196264cb3b83b12b6a2204446885110565abca3b9411074237049dd8a328ba336849da41598ba2084c13880bd011203f400b80ff0982119427b869909fe07ac14f841d054e1314155940b1b424f7c0558a17278610944ad892f0c9605644c996771b820ec448094192c6505664e891f32d3655a40ac49d1a502112c86a492f817a131407e82a703d602246d093c30982101c15580eb125e44849a793a907c63f8cb3b83b103ea15a42f6862300fa32943c8971f1d91174605e808903d60a7c23280fd054e130426282ab01fe13fc6d085d10e2e27422e8c9290ba2431c4ad914482b32f9cb268bee81fb0aac1a080bd098213140f5841d08ca0a7c153810b01fe257c00b80fd02b227044edd3a504f105663908779244e25ac77a90f681fb005c07f895f02160a7c05e846508260aac0b084c5011207ac27b84ff09b203f44e08717009209e472e8159086103f607f895f017a13dc0c384d909ba042c153829f08ca10740b081eb01fa0d744ed83131f3e09e24edc29f054e02f427b84dd09b2061c07e82ab06821314138830514821a846838f3f1d9a37ec2cc8b468d4310ac25189e081fb0aac1a080bd098a29045ac80fd2c0255a4ada857f22fe220422488510856278417d8df6852f1a849984159a65213dc0ac8185052e0cbc99849c1854e0a7c3cf48eba7fa289a2e8cc0917ca2c3c5e295d71765067618c8bbe817b02f4155810d11d611ac00b819d09ee13fc375876d0e361ae442a958b03a9067605e810d03d63684155829f054e23ac0ce80bd0ba2130c07f810b021a07ac32389c100ea1b1cac589e712d5270605e829f002e06044e08f630462084c00d8804938326ec86545d197f22f845858b9b17f629141ce85ed1b9237345d885871371067608680bd03d636840ce432388ae0dda0cec19d002e07ac05e810d053e03fc47582ab08d6042ca05958b1996562c9ef8a17029611ac26190cb1382301c03a86c713ce25ac2e88de513b60c8c854922916ae487a603c9bb2f51139e2308377814e139c1bb419d817a043414f82a701fe) (ReplayFast.packedGroup 6 0x5c135474f8ede45aa265c74f0f890bd636d84ca83870bd40e14d85836a59226aac06b253106e605681b89a9f078407a8763294533664d38a44926f24dc5f88bbd073a2c6a665c6cb123925de299897686d30da4157449989321d8c3b28d188933355c3b58d1c82432d3c26a85392ec21264084812093eb45ec4fa844b088a42348b495a51fd6330c8b08ccb22f210744e04ccb84ee2e7488a4cc38826329622a846a96a7130c73d49f593ea330c88a49f5a2f6153c6528b531fd6181410287cb0c3e1e048bc962913ea42748b04ca5999645ec5a98feb0496329488a4b5396a633648b04d1b80865b1a5a9c417055633648b08b53211a3386021969e99b3330c88a8041194645e42a5860519b2366cb144cd9994645e46619115049205a48a64ccd813e005c021913f0a5e26b2665c61f22f12d761258b5c998745ec652c27708964232651c4210a6d2d4e225917a93eb449c2a5840f16a5030e9b0893101863cea35bd5c5198611843a1970287f30fe443d406384360b64769805f00c626b219dc1cd0676283a2fdc5fb0d6d0b1e99382c713e932561aa834919dd322639d87430e9606aa63dc081055d31e68c6927c98df3c5c69b4c079e0e3234a088ca097f702042374bb182f60eec46e804328692b6656c8bb0968f13140bd83bb010211d42358b4701ba257a5d6d737284d2d1e0f2817b03460eec2628081002e4fac063852f11ba4f324ecc2b1283d19d633a91828653190419449d1834e0e344e881d4885f10bc4ec49578c3e156c4ab4b1f8012012c130827b04692b661ec8bb28d331d0c39d85430d31286e54a8bb71772371c5c949c788f206cca0e49b9938e26e21a1c66d068626e24e3c0170cda336a4e2c6e92985083e005820e92df128c4b7480b848e0bc409e47cf8b76501404b4401847636620bfc17f240a271c8d38401047608fc9258e7d24e5100693a840102162712200c40115b24302200c80b0022004c00a80432066100450d92608803271c8d3804124ea15443e787d1106e10041ef91371d4649ba200c40f081649cc200925c9437111493a480ba4ea202c222926093af113c237480ba4ea09cc4e391a7008215443e787d1106e3c6404f80c9143649bc0d0880b080e0f7c89b84d52ec2256a405d255013e271c26d891d062611d49f482a917591f3e4e38205234d0d6602d848882ff2d1c13d8289246605fc93982a124ea170c4eb9033163e16ec3519255138e469c019913d123a3b3c3e487d10f9e001c3d7880b0da2098412f924b001a091c1ac839302652c7e93a89d72066271c8d380330aa22c7c00387c9123a084258fc40702fe49cc5a3927513ae40cc14492330b8609ec1308009163d275e5a3817f24e60a84a248421283e16ea0bfc9c7234e05fc819824b0a962d1c144923304f63cd43e49275000e170c1308009081e18da3cfc4132ecd05fe0bf9274861f1e7c5d8417f968e0a7402d828924660a3c13d81fd138e469c78c8169249609245fd844b21824954187930702fe1a3405f81e51186275a5fdc9c7234e010c860913d05e200e228dc54b04963cd4206851a968f4c9492e8b4724e6271c8d38b9d206607f4a4085272a7214c40b48a30978b152c28d951e973b152c125958696bb014c31b4b47a4ea51fc0259483206615e4119941f0c3e16ec2038b1f938e469c2a8913d1d2e39f49254ad9889649d2517c0452675271e93a8277138b112c86049b389aa36ca20cc55b0aee10647094937926e0e8c1d08bae926f2c0c1cf8b088eef1cec3bb88f691f715643638b572e11206e86e90b31fa243fc86090e506e6206c61a41ab83aa1924a6681aa91e3025c23a48b1ae9e214a44bc4710ac610fa3ebd12f2c164532373ce4108e91ade374949c8b6b2f3cab48bd8868b15ccb0640db83ca2562062c61f01b603141a295930b6a005c35b876d08ea11c4458885503a916d630f80db018a031c1a295930ab202fc00b971d0b76577c2da93f116ae4f642108b47034a06fc0f4867d84e633822d5c73b126d0d1606d87210c3e0314063819f0342005c05f852f0a1a26c41a1874911ba1b440b54343802e23c206dc08101b6156c30f85592bc616ac47d8343068916c60f280871c3916ae06d85b10a6f187c4e04345a6e209e46d9893d055e1c8c23843438c3e564c13c971d145e4dc46d9847108c21c8c33e977f055d079e1a283428393325c63c827d192a35bc64940db8392187c0e086e701b6043413c81e70d9216aa0f3c017112d036e0e480490dce1db40e0898719ce005c13c89b303ce4e4c3eb93eb25c6036c29b8f93252126ce373861f1366072413c86e7038216aa4d9c0170d92225e58f89b08b57187c00b893d055e09a414688970b5611d2373c98719ce03540e4861f002e16d49f895df0aee09e4a868db30092118403488c3272611c20e4c61f035207040e4810d28be2e6caf1950d0eda271c4d98b5d0e861bb4373808b2d9625144e241c9930e187c56c93cc838307240e049c78af2271a5cdc7170e2a19b43a685b481bf09c406f4b5d802e22c44d94b578e2e1c5447f8eb2945f06a438b8715145d2d4e028823d0c6d2d1e0e381770a6d2c8e7048a1694bb107c46e47cd8aa21f320b1c0950aba058a52bd16322e528f622291349433010c08288dc9397124c4e549e78d963b1a4edd10f2316439a4e8c3352029)) (q (ReplayFast.packedGroup 6 0x42cc87f90e506e6170c2b387fd2bd6188c87a84d52a5a5d6427b84f5096e008c0c586fb112e113c40d41cb84ee0c2c21540b3889643ea046c08d061605a473e8375258a153c7ab80ed0916044c16a844b088a437495f92b1008e027c08580c9031604849f28dd2811b0234225808d0236122c0b480ed05aa02cc4b681cb147502ce056862b022607e40c580b314820b9c66186fb254e102c08b42e7a57a00c46618eb909f64a9c95b84c900a61e0c934408d811a09dc86d41cb88161064953408d83960ba40c5848b01da046c018811306160b541f286d10a761fcc4b383170062044c0fc82e7011a0aac28643e58f5204e45c08a370da2186c28642e785ce4342046c04701923b4c04696d9148e1dea0e5c48b01da046c0b483e50396103c253ccc309d90f964d381ca85d30ba42e1854d091618ac076811b03f20b54251887f12da1ea43d78407081e102c3e188c50ac236b43518cad09da330c95242e9891618ac076811b00620b541a084a312da510420583b5088a0ba47708f431d5e3cf2174c54d0c5600c40fc84a312a621fc4b694410e061bf43d487ad0f5e103c2ed87f30a4a2314174868b1b5a4edc359856d1192200440794ec823705a431285470236112c13a8fc2823718942a381692032170c2e2830b20a203b4245904b0aa60c1422584451f86411c023809f0c8e4124ace9051094618ac6df81f9031606840cf811b10fe1ea442e87c3119e158425383e5143a4112323c1690a8e412c6df81208a8f1894076848b02d20c2c2a382d50a9a1c1c01f84a31bc51896245816901da0c2c83a904f0c8e408c312887f0f5241b442e8275195236cc4d984c924d2419a323c30b02d241d407684a30916413c16a8373006e0ba47e787fb008e1ebc43f818b0fee5d1482f45c5891605a4076830b080e171483a904f0c8e408c1b982e90ff620dc4b7464782d21714827840701da0c141858e130c4b064413a8fce8b8b0c2c0b485c520a2122c20381cb01d91716203848b01da0b542e2862b0e0e045e01f84a3022d17160b4830b0a8f09dc2258fd08a77156c2bb84150b71122e73e8305061605a407682d50f0a14ec938903102fe151c25188e5105e217441c87b1106a226424592670efa103c018864727de04449e28623022e1bec3c384fe891700c408a848b266a4d44b41453b860a0c2c2e2878502d203b416a853b205e00c40408625089642f2312cf1302fe1c1c2a6804709da027c064818b02423ebc932453b860a0c2c2e2878502d203b416a853b0142042c023803f1b6a05fc383854d088a40a404f80c9031604847d7902a8a7702042e28305061605fc07684a300620b54207854d07be20c43c087070cc2148441988a7105e1df429d86a70c4a189c291864d0b325b9a326c5a30c0a181c23a84710826113c61a8f051e021f1c440851118111716182830b02fe05a4076834124a64944812840f0b8a197c32685690ace163c8fc924d0f1e104c1ad91948c9b1934251840f0062494c2a683df105e55c413892308cbf0b54251840f006215341ef88351132197c29085e114d517160768169060a4094018830b02fe494c2a6925105aa128c330840f07be188c314882f249e1df42e28413249a551c25393c502224fba3c2c30524da112c13b90ba8d4b3a0c01196fa8c8f129c25a954724b5171e3f982e889a7045426945c597ea0d9c1ae86468b3f15fc0c883a789464f921d2d76f055d07a60f481a284c701cc7f1425d83b650e209dc17709c652f49854037832200dc089862b06e638f409d411ba0a225b481241178f0a07ba076c2771276422c040827102d239f449d89ed1fd20c2c8bb830505aa27d40178e6b01da07bc24e89e322e645bc26a84f72ec207944ad40ed93ea151c896808f22b244ec1b98e6d1cd220bc41c8831000e1fcc13187990f020974bbd851f0b8e171413d800b022e046c1d282af0c0a167c7d886a70d4a03b21d2d159227644b41b989f5105e1fccacd916f000e08b48b38839103a0f041d283a703161bec75c917296b72c1c71a8b5a9277112c182827720fa390418589f51c761c1c16a827120f6170c49d837304c615fc40a908707561354acc4e4184ee2782131c0070fe618ac1314e3b84ee387622590808cc31984a1688e49c273fa4818896d20e9383e1968a168307060c8634e09934e290c17d89dc850f17b414348d78ec2235a0acc72502b11c7e2a0871e9bf70c9c2554df7846e379608580629bc7044c3158f2089db11142764c4389e659ca3fbc2fb022618ac3fb44ed89da279487544eda5c2459401f84ed03164ab413b91d31d9e0bdc3e487d10efa1ebcb79813702664ba41ec849f0016044496d97830c763da4a1784d72602129c26092c707d2113c23544eda5c202048b2854f1f32310c04084ed25d218e4203847509fe13dc37593e889db02047be84ff0e2e1c549568ecf05ee1f443d784ed23624b6c31d93c5096e13040ea8dd98c3211d2276cf7d080e0f6423584752aae17d408a864903aa13b496d4c4384ee474a265cc4324d10d163a584ca83ff07fc1a24dcf898a27026cdc5492c5110de0a5932c80bf017cba140e181c210da6ccc0a72645300600b821b05b21dbc6004d9383c602049464147828e54826c6c1e11b2519ee100867a8937049424d43cba6d60f2a512c01714491f168fd8a2284d7) (q (ReplayFast.packedGroup 6 0x3b629490f71b6e2342059c99f083e28bc02b804b02ca043402296c7094e09dc10c82d504e226644d290f7261211ac01f8dd908c236dc2df80b303ea03b487890fd21c2045424f854f0ae204e43d487af0fe61f0c10f8629217a56e487f40ed807e112c96092f3247a064407640b3816642aa4d2c243134a44924ccc9ad035226624d6c46b0e0a13ea4d2c5490166429c8518995881246c2059c03f089602cc8fa922303ee03b6047849f01d925fe4ca897e933f05a44b381030086107c253933902be071cb20883513b5265611d8249245925b6154847492d325b411d82492155026604c809b8136133a4b3c96912ce25b4225897fa3ce090c8c7496da136090c847496990da112c1c7496784760924855844b2459057683c9077047e422201bc03702b9259601b8e0e824300dc0904963806e267a4afc0371f0d256e01b89d092b300dc64443f9806e0fe24aac0371999254e01b89ca82c700dc0b141ab806e06aa06dc03701b5250e01b8b56927700dc50c4907806e2c8a47dc03711f523fe01b8b9a91c700dc4a142b9806e0ae214bc037052d0cae01b832a817b00dc05e4329806e0ca225fc037097d237601b919a91b300dc804437f806e0dfa07fc03701fd030601b80c0919f00dc50048c9806e403a462c03713a5230601b92ec913300dc7164897806e265231fc0370c7d1f1601b87c490f700dc808452d806e14b2249c0370925215e01b8fc0906b00dc4d64833806e461a418c03716bd206e01b8fba902f00dc5114815806e3d020c4c0370311200601b8e94823f00dc08f47fd806e3a1a2e5c0370b95142e01b850a8ff700dc75547f7806e21ea267c037099d1ef601b8a048d8b00dc36247ad806e27223d5c037142d1e1e01b89a48f0b00dc4bf453d806e14f2026c0370099192601b86488ef700dc4b4474d806e2592270c03709c11d2601b89628e8f00dc4af4741806e215a382c03712b51c0e01b89588dfb00dc4aa46bd806e241a353c03711fd1a9601b88dc8d1700dc3a64661806e1d1a09fc037027d190601b86408b2300dc2c84563806e158a254c0370951075601b81d4834f00dc0d3465f806e27a2326c0370ede1bac3a642219ada35e4695822116fd191e9aa97088c4b0ac432583128247048ca04462394864d344d342c784ea084c10a808d03f60afc163422f8b0208ba2e3c2e105c627d22e2c0370d7915b601b815d2c81153633486710921041e01b81e5020d151e325977e8a770d0404b43fd88aa0ff227dcdd908c1129e01b808102ca2972245d57d2505120e0f288d888b718ec3cd404f811a013c10c43138626023418843bb811a51b202ac3bb0a6200dc2418fdd00aa016c8ac8017088a112c8aa91512102010c04f88e3270614bc0849010877700dc2418fdd00aa016c0409159002e017c2229151089645548408043013e238c89f81090a79015602a8e3b22b1015601b911b22b2442422d83bb229e01542b883bf22ae08fc2259081088a09cc8aa915122520814a5287c90efa55c409083ed08f6454a22dc45b077e455a22dc40908b5120e8ac8e1d090609dc8844483877e455c101806b223e3cd4ac1845b8776453a1dfc081077b187c20e8474877745642228cc322a10b5e17582d705da441205ac0b5015e4e7a1dccd2f0bc234aa18cc4ed23cd0b666888278839f17dc94e41c1896a330c18589af1d1a33120cec6852405024e1cb8ad2806f116c01b809304ee387a049cfab0896024a01bc1c108b60eec1df8037039e024a01bc3bd07723cb40ce80372a8106761388277063209c413b8e7308963d447788f1506e60b641dd83bd0486067218cc2d907760ef47028dfd1bf2380418c837304862efa0e7c0ad039e09e210ec63d01160b4a0e0c1c10906024c3a087490e360b641dd83bd077e09dc1388e051bfa38947148df90e0e0dcc10e41cfaafa073a0e0c0ad08b61d043a4871b05b20eec1dc848b08963eac7a881691e62090c0e0448b88b6112c05687410e921c6c16c83bb07723eac6ee8f51048a07060e08daa874b02041d2445b877e0ee4040954887eb4c7c7a2430b8826330c235845b08ba0c2cbb584c71cf60f943658dcf012e01742678a2f1f06024a185ccc3096a104c235845b09760f944da845d0102130c23a81e5134a262c1dc955f07ea025c63680ad01260c2c1b743f58102338463643e5a662362a1bac74b08d6116cb3e43058e2a1c5c2a142e98af23eda173c4b51ed107e61fa9118831f1dc41e682890861046e5838b1316224ccc58a4117902e1eaa076c115118102ce9129216811b39f401bc277091602cc04680ed023605a418582d52e3e045c0c781910226128c6e98037137e103c4f28eaf2479063e3158031022643f4251840f1ba60f7c173818f105e1c143de85c6822f02340598707091605a407682d505d207e4383862b022e129c50642e9811a02cc383848b0c56046c07682d505cf103c08b41f98322254a0e5c4b50d4902ce04680ed0236122c089830b05aa02cc13b81cb1cfa4bfc88081912e3e10ac2078dd3093e4bf4aad92f6839702cc1858277035203b404691010322046c018848b02260b5473e92ff2e3e103c6e9849f25ee09c491f83730856330c26a92d709ea014c37d8f7b102a0eaa059c277060a072c1388081011a03b4245811302d20c2c16a8e7d2e3e02cc661844b1c52) (ReplayFast.packedGroup 6 0x3dbcb8687830aa6014c7d684211bbd218e30685030a122ddc231872a8e6312dc0ea472b96e20f645be460d8352218c306872b09e61cc2433c62103a91cd62048fac8e6310640f78503088e112c7c28e6d08aa13547b7970d1a96102415c8fac8e5714142818d5307b235aa306c863083207bc28285070a0618346be844b108239b422b84f50e2a1c5c6b581d5096e5c32306c84109e6218c23184070832115426a844b03de192c39a87310e56140c7368f6f2e1a154c6b8860d1ae9218e20c85090a0a140c6b0884108961a2c26a8d5d2e1a39b2430c5071afa13041ec8d5290831064223844b1f091cb628385031aa2141c28183d91ac91a2e20c844b1f4918d62ac861b095218c634585b884eb39d413a8dda883310646f444cb8aee105475f81ee891b18d408e848c8833386c20c849f1c2a07bc31d8e27088a3844bad84d52a5a008c27a84b70e2e200220cc03f0832367424e8e0b0996389a2e4c4090aa7276c31844cb8a9e111470884cb080e10841ef89db1c41132e282850308d635ac22c84dd099d106620c8e0b093b0c2c0f744198a06102c4da877d105e18c46a5841d1c4109d628485072dd107be13a81ef099627944d9849d1f4a386c7c682771d32154c3e4877d136a111420c8f648aa74d0c7a64275899607bc4d98e6104ea218442e8f652de23e947c6844508330ff47bc4275899607bc01a89b30aa601ac43387c9105e23941ef8407081622e474c8f651f4a3e84222895708323de404b8f3683df132c4d989d10b92132c6eb8e6109963e9443389b30a0a00fc2228f79013e44fc2fe818b1eca07bc7d0842106b23b2c4f6884510821ec43e9886310fe22e49348f111d323e342ad827507761cb245fc2771d39172626585c890cf132c4f2810b1c35218620589b5268a25ba2e4c9e51c35132e50b89e31446172404f8cc309b6132c6d1840b1c9d132e97a8407136614142518a0110c210242058ddb1ba2171493484cb10be36a43fa855b13da50146d74861998626cc2828f6f143a49a442e88bf261e3cf22e4ca171446278c4d985050b9211146e58e550816128c7ae88611eee132c13b8e8e90c3141c28184b51ac9172651189e3080e11ac7368f851bbe102c2078f6f1f5a11742bb9443106a042c4d985051da6550c7ca926910ce21843e9884b1172172475082751de5288e4f18407008604140af81650ca618fa4f1c9b30a06278c20f89551a96128c51d49e39366141c2818a19286e288c50e8413198635444f184b5148f11147ca4a2393662864a1b8a23148e048472d4a47894625bc5008a47105d288e4d98a191476128c5114a478efa26d46e84a3b9cda111472a4a239366140c0f78d4b083a13b47d64a1d9366393c7b08f6f094628042228f5c943300d401f8da292ab04144aa845908d5285e4f28de913ca389c01f89b30946111470885051986382c0f78e21083a280470a9269286e217c265840b0fea37bc6ce89ed021a5b946fa4a0d820644fa4f2c44b13c9281608696e49403141428184d51ad527b628485072b4127a62638747135d27964f28f6f088e330c7c249e593ca27b47d689e90816377c0868f2493d300ec4d989e5088e50dc7c28f951f4a141428189e893db00ec4d989e50a0a140c2048447286e3e147ca8fa513d313546a949e5889610747d68413136600ec2258f6f03de128c73649e38a0e140ca1b96f51aa10ff620984b507f907be20481ef13b74d1473a49d393a636a41268e9c93a709241238dda93a3128c73049cb881239d24d9c9b31f691e0eb7581150f05272622c84ce936726cc753844b04ee38aa4dac5090a0e014c20583e8936726cc2258e2a936711147c48fa902423d644fa8f9b1d9e127c3e4885d2dd5098e5ba8c7504c6381a4a1d6db26aa005cb848559299248244a149ad853a3d8a4d2cca9049a234243cc55910f1267e22591b2933303744c6438f84ee18641c749959a12324463f8395196525a61398e5303451fee83791e5173a4b423d9c03d0f651ea60ef96b08ca7010c0cf86a48b0b005c22e805d020d013602683fe81272a240498ac087cb16141f2836d189e0d04ab48c5a87cb194c62a858501022acc07c8b9f00e6316c0f087a9189e55a4a0e941106920d3c4438c3918564c540a796c90d2a298407980f7188a30dc05680cb072a4a640d484cf18c2520c5318ceb07c91ea642485848ca713142c2c585189e0aa4329458598b655a41a086530b0a21d462746538ca631ea2c2c58518bd09b68e4893f04da2982329cc5b18be31745cf859901022acc0f086530f5230ac1a99425098231623d4cc5d1e3e318462f8b9f0b320204559871f8bc25142329cc5518be02045598c5b0ec6548c4439315116e194c62e8b9f00e64f5422580f28ca7316c0408ab318be1d8ca91888d10560aa4627972f173d16161aa8b9e8ae3075437587fa89f71e143de438f8e820c321bcd4c70b0a1c7a10fc17106f107d637f80332ad504e65f79569183903b64b4838e816705a44cf804504ee02cc86590c72c3a043420f8a2f094e5b1c0b280571b6e1c14294821905aa3e8c076917d20fd03b6076844b218a265486440eda52a265494340b3933e09dc0228169021a107c51784a72d8e4ce40b28057016614a4295855d01da090c892813921d2110427194d92782257c8ff8653245504e62358db709f5)))) (q (q (ReplayFast.packedGroup 6 0x13ee1998581046e0cf600e8740866b0cf431e820103fe15bc3b780190e2a0684763867903aa13ec19a82c1066620d435e809700ae010c01544fb8342067c3b784fb012e194c139895b054202fc23186f883ff006431e85030e2e1c547638679126a24f418495a503ca4fac1008ce7286a09e44af81ff055e09a45084503867a06a21fdd31727590cf600c863d067a19e21fbcac5120a30b219ec63d060e0cf21f7c3fb07ee11aa07cc0170add038e13d80f90ae500665a3876d0cca19ac336801901c606a438a801718da24840bc953f035607fc13c40e3818a07bc6e740198d921aec3b6937b002e020428180c7017e07bc139852f10025c1c2fd85ff00321c5407183ee8a07020435d80170cca19ac3b685052e0e15bc28145058d761db400b86650cd615cc281c1d50e2a06a219ec1e5298e4f6410b94ab27b61af44af80430cc6016c19e44cb822a1eca002c0052a691276002888e891b00143da4487800a1cda242c0051121119600287c688671a140ef8da6883352ec52b82f708fd105e02d87db04650fbe10b810685330144abd4275853220c2102c14f020d07be365866b0ee60aac00b86650ade07bc13b82a90e2a1bb433684c5040a025c84e82b927b602ac5e18274857329d466c427583021a32102c01700865b1c244805b06f107be33580170cca15bc324415592d63a2a026c1e509860132002c00509960552002c00502aa07bc363841d12863d920aac00505723dac10284191eca393c0aa8f61024209d215cc49d1f420ae424e8413040a1424207824b07de3de42228fa487df11545f942b9857208142328e9d1d26055471842b985720814232850707de3a747408413096a103c1268bf687df081403582b9082e141c209849d096a0fbc7d04417930200921f7c40f17ed0ae624e82b91f410fa622e8746857307bc24e86cb040a0ae47c681551cc10ae620984b5098d081610280051b8a12746eb4205800a081420c8f6507ce09d67ae84451edd081604c841882ab127cb7688e48193041400b8417008614bcb20858508d502660828d1a800b07bc0aa8407000a0fa42ac86c70572102c13a8dd7083207bc021810501320814064427583de18ec23587150e2e131c00b827487d3055439a815507d2102427643e9800a055420383e907de10242058dda87df02040f7841925ea08147cc87c50c3611d21f4c41903de0014082913f040a10940aa840907dd00160aa8005083207bc204840b1f2237440828f95088a3ddc102913e87cf107c4aa4155800a05541f38a471eed0f9e002815508320f9c6e8841f12aa3e321f3c00502aa106413b8e93008226d4422879926a6092c1238f911cfa3c9a1bac6c70ea509d6344873082ab07bc20c82750086041404c80c902aa081606282b882ab121413a8419083e05542328e9d0a12141428382050f921df441d83e907ce002428f843307dd09d6242851d05aa0dd42438275108a1f4c290448786ea10742818bf886eb07bc1ba84850a3a0b5424395590a0a140c246841d1d7e14343268d52891b147416a848503de09d442287d3091a3cbc22d94b71d39121e20c81ef0d961b1c7978275108a1f4c24385218832155c45f451d890a0dd40f7863b0cf21b2c3638f2f04ea376c42280350f324d4c246c419090f09dc4e9448586ea07bc31d85870a92159c4e5877d11361214243867908ca1a8c36585a513a63a04aaa8db8890f121c24682d5139621143e984190dfe3a640908e8f088a3a82246c9cb108a1e640f7845b090a2864243848d2b023912246c9cb108a1e6420c88f91e56048479184451e65121e20c8dd70242372c2228dde890b10644e5877d1136161c082841f02aa363c6cd446584ee10621f7c41907de3dfa1bac37503de156420c8fad09da0fbe0908fa086eb07bc2ae89cb108a1f4c1ba8ea11ea63b3c7364375939621143e981ef0aba11141ba8e8f1e863b3c72a4375939621143cc81ef0aba14a420c812126e64e0c74c84e308b201042678f751bad05561ac80b2801b15441084005800a127c23b800d091a217c3fa860c801b0f8420c800d081626d442287d306ea38fc730820102aa011c79a8e3082ab102c1f0841907de11942428155098211aa242c5050a0613046a9446588325d1451d4155930a068435b887b013e05521f7c4190a0a141c281872d1abe35f423184651afe39b451d85e1013e360c78b80c886eb07bc28285031cce38fc730841d05721564363820108d61c5438b83750e5a354c4c287f6801b368c20c8e61083e255451d4005800a20bc3be885d2dd61832002c5090a0a141c2e496eb090e121400680050016148c28e852107be0fbc203840b107e212c2198da3083239544aa8e608b93217c3fa85c90c1b272c4f681ef0c1a399c76b8e368c1b27b44da8daf0c1a376c20482748c1b1a2c0f745c990be1fd44f689b503de17243068ddb1b5e1a2e2ac841d0d8e5012306c5c910be1fd44f68419083e18341ac8ed08c1b107c4f6841906b23b542228ec112aa07bc4da89ed1bae3b5c76544198c1a1064282850310c118362828503083235aa2a9c0811bb1106620c85530172112c34585030102210473684d52e1a2bc22a9c60d0a12140c5bb8553151a119439545538832140c306844b0a122ddc4a08507170a1a2c01d80eb0162218c23a8841080e0fc426a8e6d1f2a) (ReplayFast.packedGroup 6 0x2041578bef184204e461285e1282217acbc28c0502f6099475e860d13de5b4c636463185562aac0f08139184a4d6c443931505522fbc31a897d05422e9c6aa887c827302045558139174e034431888870c8e4c5460c870f015a0352318d3ad283a18c4610464781022aac09c8ba701a207844bd8887262a03dc035864717de0aa461087a30f1a2f72323c97d2ad20d0494c413981022aac0f0897d053a0a84a7a8bef0272245c5ee941d068222044438877262a4a6448c806b183254c407b8c0501961804a8084250dcd18d61a082a92ad22fba318c2a917dd18a66128b19010230845f78e851555186e32590128c1b05ec15f88e88c17128425845ff8ec22d2a2fbd4ff055607fc1e845af81c65a22175c2f105d601522d4c5a90b5d17262fb85f30bea385caff45c58bee17d4ade45b78d8e5c222d9c7330c15169e0b894da8b4b4ca42e9887a8a13142453345858d861c5caac42db80aa58ec17882db2331160e040896c8ae701742b9457790b212122aac6c71d7e191cbc1864d0b75153e1828a4a891b12343f6828485e7080c53c834114ea1a2c1238203068229d482882f320a2010402a84a3209e107430f975d0b6e1a8c2aa844b088a18a48258fc3208e2d3c824452d853a530a291c60f26f22952161c2c3062513866c984eb16d112fe20389c085df0bbc17689f4897b00b431f9302892713b48bb4473808247b2237d1dd0896425a210c5c50c61102601e8f7300f50ffe27692f8824b0494ae943e9879e1de21edcda71a790ef64fa87b315150e3e17b82f913e90436802901f02190cfe04693b28313062411b42c98f5605f444c42b984d20aba0fcc4c3278904365558aeb06922b42082d14b020a3f6c7ce810d2292103c15c88390fa64d1c883844b04ee41fa086c44b20fe042c1de4105a28e112c83f8105021a4524210895506b2187c139975d08de2124b648d9e821b112c83f8587020a107c13b81f881bf0434022855b0c3e108448195f12a1a022c42480de83f3452402196c706b2450420481f8840f13044d541f9a296441c0fc820729490ae62a783df040f0ae44fa83db089611141ec907f2286451c04f84db25ea0c2c1f391411fb6005c103914904ee2d748834207883a18d410342b98c9645144ef844b088a41fc090914284c7098c2d58e8c84c7005c66d422f8e2a1c5c0ea41e78eca034c3d44155a3ee08fc9234153892a3834249801d02a65a2419f4149abee24aa064c2772429019e35a87b313b901663df88b2809b131423580590d7e1864026877300ce215c0f3406780ce09dc30f855f009a186402c86bf055205a40aa84c504e60a840648773002e4d8c46091a30c0a247460389bf148627744d386b50292170c98941e781ba11820aac4c500ce01641a082a904ee09cc30c861f054203240268773002e181437d89b10dd616ac0b4885708d6533c2af8461225603941188327123a13a44df8a4313ba1ad4b7b814881334b6474540678d96016615482770c32032402687730556055423189f90132025c244808b2c82015c02c84c32d92019c40b8835132e1ae44b5930702af079c745415582aa055a0f7c6bf0ee61ff41bb81bf88b21d1a064c36b0192055e04b84c5013103260648155883e11aa064c27704e6186430f836b009a1dcc155846313f20264687809708e65904045910d2d920e3a05ec4610e463f1a04cc61f0c420a8404c86d3135e1a54538409985561864310804d0c3e0a840f7846b0132032434a80bc819309dc1398621046608c46f98531003a0b641c740bd8c3e0aac30c8621009a0a840f7846b013219bc4fc82770552005cbe180bd08c2071c0df893b133102f60ea852309b608bc02180c7057206046d54099975a5d1c02f8233046a118434a8157003a018c769937309c23432033c61f0c421b4c0f7861903aa013404b930d008609dc24484a700ae1914186974709ce11aa032c7650f51018616491d4809b0aac00b8061002a008c00e8f9911860324209909d012e0fa4026406180ca1dcc03084131d5a02640338277017a12fc36581d502aa28dc235819f034211744f484bd034d055625f836d00ca01842098ead0ee602f4155809900ce12fc365872103aa05541a084c307fe205c22e896b1d9a05842bb8263242905563658341002e09dc2c18f55168a1a3c6f6854111be13d448e8154897f104c04c8b53012d019e3b980bd0b4e379c368852d193e510c04b933d097d019604c836b213a025a030c05d00ce025c1b582ab0ee60194030805d1da60aa42bbc835279a2d1c20986cb0986330c6ec8721102e11fe4b5899508fd15be00b856f16dd15d630c81d4817b1d0c34980bc8ae7015c230452383aa237c4004521947a44ea28fc0c700911476461874c8a1b11ac4c284f68a13108c15586c71d7e022c32385750aee1934bc1967c840f1b1c10397190b6623ea283c66b0cca15cc3aa450597722e4c5818e910a07020454a44bb8d1a0cd45848397179d0cd61ce917485a7133c02442cd8976206a149c543046907fe31e81ff0ce20b4c16682d102ee00740118527003207944c581a500be1c5c38a8fb3052624d49ba8dc285270cac14982af0bea03a2169c17b139e09cc63641ff866a339c4c38961003218f40ff876f066a06a4100856f0e2a075476384fb0a060b4c49a841f2781140e00a801d0905)) (q (ReplayFast.packedGroup 6 0x44421447d8dba11f228fc06b00b11476a518a54828f216c348811d028d127642d951d0a290b1e1d182c6864b093412283248847170c6f542dd88460b72220d021151503a623180e8884304c40824337905651da177c8db29a20a12163c75d1b0a53e2133c5630dda1cfc2f98a5284ab28cc58283a1178105b638a84f8822f099c35e8278819337042da40c186ba0b1cbe1408397d6030469f807503ca020400b80c7017e14bc08b82a118a2186430f862102da118c6908083098205ac6988d290d06095400e8817019205ec0be8cf5168234da064c3410bde0edc13b82730f0a03249fa82ef1a8252a49cb8701119a1272177d3bb18de2d0467a4255802e1472041c081002e14bc04186f9020d05b668c83d91a5104ee1ae8662822f01d40408017017e031c29781e5055e09cc5158d1908e2039c7de8961020e069c114817d0982065a060c081098a11d40268075822e325c5f58c6d02fa34dc0b6808115ce079469482ef1a8201d432580c1068202341ae836b060e334c69f8a4b1d1204ec34294a928ce3464039859d272e234c46588d5103e22bc3ef86152da209e44b4828904aa11240b496908183261c9e685b1018234fc6368987022e325c9e68075039a05f40f292e32f0634a45f58d19098e1674bc683b127825dc49ee96f904f103066368987022e325c9e6807505de05f40f29435002e130c35c866f0cce1b0c0cb941f1cee0c24060827880eb34a44c38ce7022e325c5f58c6d02fa0794a1a83132ce60cdc9e68315008a120c041805b27824b944af864500ea185c30e855b08410cde6368117192e0bbc6a08d2917d60794a1a808d06ba0dac5348d3f0a6614ac32a81691a7e05f40408ae7032e130468c85b900e6167483942ef9a52045c64b8beb03520bbc1898c43018a0cdc0b4808d25b10cde06281a90626310c00b9299062a4b94109805b09050bbe694808103fe04ec1ec8d188277339c08b8c9718da05e40be81e5286a13040cb835d0dde281ca0080870106160429e411798da05f40f292e303520204573818b05aa1104694851f0df602dc09d978303fe0064a668db7022e1484225849f066d04ee63681e5286a34a428f852d018a0b5497182ef0b8e04ec8a28169226e0b2c193856b17d504ee09d86a08a5b06a416a80550a5a128c787813b27c914b600c94cd1b6e290228fcc6d02fa079497194351a52350432d8cc905aa34dc67a851f0986065c6988495283e11e47a392b88a3f34a46a0865b05aa1b9469f86772772238440f872708ee4f92220cc6d03ca0204694817d25c650d42208d411992196c86a978321b91106694817902fa4b8c220813b2f061a82220c2d50afe07fc00c851f299a110228fd0d513c20b8485f8445216d117e43987a5096206dcb9a41b9819606e467343bda8660e84a0d43adac6e1aea0f5cfcb089641b20f4ca4b046d01fe9fe851480d31efc289402d9092160c39a806906ce01fc26083610aba09dc0c583c11ad200b44fd86fb0ee207a4346840713ce0aa4044845b03d6045e4f08a4102260b840998117075907ae29088d10a92074c19b844524bd01fe39a80690b06212403f8361079e09dc0f484c10d1901fe03482a9010209dc0d481e919ce05f437395e309e901a639a836106ce160c15488490316020400b81690982058420e851f299e01fc4e68069038e339c23880ad1236116422f80e7022237cc3968a1b13f64fd40f5852d0caa0ef2296cc77159630cc3f48cbe80d31cd40b485830a3e104c0b0836106ce07949f582a90102005c36081a7020e05dc0be80690a5a11c414e8df30e564dca296c2790a5a0a24395407f8e6a05a42c1851f082605841b0836703ca005c03f8737020e2474034829d12ee08ca03fc2a9010211c439a81690b06147c0b084c106c20d9c00b81c7042e339c48d845908be1cb44fd84f5123a01fc498472d8ee21cb413989cf12a51cde36088c88e6b4b542c142e38e6a27d402a82e322711cd639a925105f605fa39ac2e127311cb63b8937a8e5714c4119836127125ca2369c08108e11b46a6f930c8d931fec97d46bb99320e54643462983c6078457545cb8c7607e22d3c52b0c5109b61368a608adb0e5c2d344fb8e7613ea081c1030ad914260e2896488470bbc3eb437f838e0dfa1bbc5cb06ed0736211850881ff073407f45c58556171235bc8351dc91a7600b912a8d1f392c6ff420f80da083a0b1c1fb02c5139e0e384e68d1b05f446243cb87820f2a217c017085d19364bf886c8647172c19140fd829e03f21bfc1bb06fd06f644b865e81ff06f407f4647973e2f946048119154118a629c863d146117aeab08e7b012d134e25084d2827304e460e42a78bc239bca3a41398c9a0a9c09c829d054218a2153c139163217ac48b82a701022aac3238bef0c9a326c0dd81c527f655a44438341262a390c52a464d8c8e17ac63d464781022aac2f58c2102722c6414e8e91174d18d613695f48c63513ca9242a782722c645ee85eb1842020455593ad111a20ac1538bef072651ba153c139163207746068bdd0bd630840408aab275a220c9c387e3054d17ae1548bef283a221c98a82a917de0aac555813905422e9c8f88f7084db1a7413642a79e3e273209cc139184a18c461085eb054e0a745558ba70c1b078442345eb827230945f785eb139a0e7ca0845eb8c62) (q (ReplayFast.packedGroup 6 0x444251809d01d605fc7b487d30f32127c00581832f06135c0cd80630d961b0c324933d052229c2031c63b2f06135c1738f69096e06e40d184d900c619dc52584ff140e283c3c3406389e6018c33884c11665018e38b81d5060a07f433c84910b5e0ebc2e6806304f106e61ab85b683371574bc184d71ed218ec2c284b703aa07e431d855d01f207ec3449559095619e20c1c03f205a498c31d8f692f060b9c25b9257081601ec0c191a10aba1e6c922824111f247fc93582e90d8e07420c1c6ff080a49ac8ff85b70ab21b1c9f886eb180103ae01f87b1026604440058137093e20743e98799068e0b2c075818303361bec6fd81b908360ea4123441b8c7a157418485cb0cf106e695981b906123d1c1b883aa875318f47b49783096e1bac20d818106af1b1c2ac8c0127e1091e2ab8ffd23b201ec173905c833718f424f85b7033608040dc818105ce0692100c3071891060e07582cb068e00fc3d881330222002c09b849f0fa61e640c182010ab25a1c2ab81a505ce4762100c03f0f6204cc08883470fa604dc24f82cb01d6060c4f381b905ce002c3cc824704020692123c181040314b42aa41b9a0c64f1c2d682470aad060e31e82010aba0c243cd961112b24c32075c3470c7a080401f87b102660444075855d0612066c33c961104321c54324850700225a24b6440eb868e18f401f87b1026604440758f692f0612dc26b8357030602242db85591801060e3cc87d30f6204dc24f803f0266002c0888347059603ac0dc83572f06135c7b484b705ce18f410081a503064d5c1d486710e2e0c142a68c0103aa17e4255c3af08e10ea6193818314ea4d5c31e80ff05ce0ea429690f90f6e52dc35a43a981fe4f320c1c3272eb65e0c31e82bf030607e433b418389b24eec139818286af1e643e987b1026e127c01f8133001604441a382cb01d606e41738f69103a14549ba81a506820c1c62492151e8e1bec6218371075255a459e41b9af06135c17384ab127206e428a8fed034906e6144857d046619242a741a58aae1ad40d240eb85960d1c01f87b1026604440058137093e1f4c3cc880d0f160d5c25581b9296e1e3c31e803f1ff646b48e2840b11f201dc8ed80eb011216dc36393bf03fe0a8c4c941b98a2a3fb42ab81b903490d5e18b83570a2a52dc7fd918915ae476a28ac0890ab2279c04b4357862e18f419983270b8a3fec8d6851500f60d5c203840f0d46250c8ed4515849a14548ed45c58aae171481d8eeb0a2a41922e2c6ff048e4a4c28ac0890b6e1c54330441b860e25e2165c7d3296e0d1cadc803f0f6204cc08882cb2f0614548f1844b23a24264271841a8a2b1ec401f813302220d1c1658f69096e5e0c26b852d094b0204237c4751bb2219a165c3472b721ec409b849f0fa652dc8ec95b90595106e02184a6868f1f4c3d88137068e127c25194b713fe477cbba91d7088a47aa1a3c7b1026e127c251834704ee27ac22592f6868f1ec409b827709460d1c880844709464bacbba89fc868f112c87d977521d90b2e8ee844508de0f9c8e741b99ff6103c8ed41a5807e01ec7fe8ffb2eb63db20d1c1a3204e40ba0d1c40b081e49620cdc55d06123c2a0a8c3cd06510306165877a810b302c0a88b171836066c60b8081155207840f281a317da069461186db037204e428a8793010a19544428bdb073e2334a1a8bb907ba03045e441b982a22c5c5a38bdb0336305c0408aa9183607846058d6f0986304a0d2c1a317da066c60b80811552054458b8c1b03c2302c15780c529ea2f6c0d281390eda0064ab48d6f06825b7460941a582a22c5c04081a3055e53d45ed8c0b1836066c60b86a326665a8460983412cee4f7449a841b08e9068e0a8802d162d066e0a88b17033600b45f6419b81022aa40a88b17183607840f2819b184605f49ad8887262a068c056875d002e3dc45d28ebd27d6031c5ed852f072a069c41681b9068201ac9e6419b82fa13cc0d241519816020455481d9033604e40a88bdb183614544419387064252442e28bb882a3066c09c8c0b0c2a2ee432c813102a2304c0408aa903b2062c60d89170a2a56ac9e8888517da0d1c4348bc9094a5a5423b847913aa305a30ac1511826302c0c586151846306c9678c1709fe248a30acf1f033609b4b3b96a08b8b308c78f941917d9066e4248c1b17da066c2e28bb906d6020455481d9181605446098c1b0a262214437818b2e9a2f241ea8691182e11dc4ea85f3868611d22e2cc1b109217ca0a8c081155207646058c1b02a2308c2e28bb9098604e448b85150cb256ac4428bed119a1dc40f6969527022f241a0942a8be72fb41ce94108b8b05446118f1f17da306c0408aa903b25074446882b09861714b3b83ca8b8b05446118c1b1e3e2fb4136819ba8322f6a0a8cc1b03362ee4a75888d105605441a0836728662fb20a8cc1b01022aa40cd81d929d652445ed8887262a2ee40a88c0b29ae2f242618139291a59dc14e8ba501a203dc03590f88337306c0cd84c30271066e60581310746020455481d90a2a220c9c380b9033516e6132893e8b6335cc1aa8c088b4f2bd45708355154115fea0888108113156404488ff0afd0b2e16585c51191160e0688d4e80ff01fc35840fd81fa54e22c0ca7f0e6115fe3638a4b10f114f628082ae8a5b130424b45218b4e1202027c08d009e) (ReplayFast.packedGroup 6 0x14943fc812d047e092c46d81fd18ae594c5b8412d86060bfc09682bc83b7076c3c44125876e1232084c2ab19ba0d045fe814f024a131c99e93750d3e535c08486ef0a7e28141ac833f06aa291478e81ff06290cfe5fe84850682355ca08839503520c541178d5a8213049466e8bfd0682131ca6b8485067e0e4c0848355148912165e8835519fd0cfe585835516e504961558add1a32078424c8d1d024a1464443931511064e1c442886f1a2a33745fe8be103862d84377806b01ee0c6e068833e83871a0c0f080b914aa03d412681b5036e4ffc2e884b1022a12840e1412599ba2ff424c8d1905562b740f083410a32221c98a8485063604945b080b9054203d40688c4c824b47240f286ef024a01aca2d898a890b42749ba433f85423132194d7cd05b7103cafe40238d9a008c3e242d78a96299214bc2db05ae041417b82e1232d068e34284848183068c1548169068203047548e7d0ad503061e88e7d074e448415481691fc618141f1971f0ad60cfc2b483290b421dcc44d88a326361f4c56b8f35062e1d4414b827702ce24dca1a80c087a312741d341a3874e0aa40d1849d0922273419f8e7d07c50cfe0b486a306520a844b585870ad64b6434c909d04ee59f42318ff90e9e1a82194c2a906823aa409c82a906de0c5c0b381691fc60d0415586050cb227d4253817f064e44841d382f70ea209dc19483e32e3e1f542038e09198604da194c277067e187430b80150c820ca41688ce707a224da253c5c727c912461b28490893b171c89b44918552068c0b482a106824efc7b192d9123a3aa20d1c2a1176a1dcc0b381a2874f0e9c02a4471a55e1d1a20dc73b096e205a13ac70704e908ee11d901683f3022c0fc4415abb2326c6e6440d8caa5422205cb91186110164ca94351c0d100e21d843d0a52481a200c5e11a8d0fd61228ca887bb25ac5c142bb8806234208ec5450fc21f32047c11d0575014e0298113011d0cf6193833d16890ebe19383cd079e2a721d4c3c5104a23341ee408f811e1f947864357a8d253849d64347a542410c8da851b25110d0e857844b246d0cee203853683eb10340fa42fdad263d22174c2e905fa27d417c8fd285fb0bdc17d900285d3015440c82fd1fe90b9e2e9871285b3267c84842cb81ce4aa214fcfd91fae0dcc02a428390122f2a13ac55114e5043e6c095691a69042e38b86768213355c68e8cff28322dca05ed4c70ac5017e2ad805f062a017c05e933f0625017e73e852b017a15e402f87210ab6042c1688815003a365c08482788217156c2d580c505d20a7c1448279291e3b4cb6c40bd8af21bb42948a5307a216ec39095e32efe156c0628415017a14f414f810f2d2e0fd205ec55b0a52042c139847105b202f2131c8350e41091e00b88a909510906158941f19c50886a588bb283f707ec4248d7703f607445bf808115e60a7405c83e501a2353c6b841fd83b229441e141fb9a5635c404281fb2e9632c20fdc2411ace07ec6bb808504420d340fe8d790eb2020457981d116fe07646b893d1093a5824a48864b05620d9c6828ed918f1090611081fb1aee02140408af31ae20a0c2608d4c8443339411082391a0a07f46bc81d116fe020457994911ae1088667281fb1aee07f46bc875903a22dfc69582412cce08844928d04848307445bf808101722bca0fec1fb1e3e34ac6bb808506aa09020fdcd7103a22dfc0fd8d4d109234aca08956907420d041a18d7883f707445bf8d7101022bcc04281d900e6295498a88870a324d6c3b58d791e3e34aa0e8c08115e600b469581df03f635e43af8d710a32223441581d126d507ee0fe808102aa35c41318d772ad20d041a881fb196107f60f28d7103fa35e40168d2b2822091c68289cf04e650d20fec26303fa13146bb41fd81022bcc6b881e10eba1464446882b03f9098e0168d2a848f0e4c5bf81d1048355a46b841fdae5e02120fdc0811e3e34ac0fd85f31aee558c6b841fb83a22dfc1a0808506aa0d246bb8ce501025d34a0f8d05056220142f98d7883a300b4695808107820abc00b8341010a0d541a48d7719ca4a6426296c9140a0d6428041cd81022b820dcc7250e5e184a0d2c6cf07d1068e1938a9c83372154af14183a75a221c98a81e126be09346c4415588ea04ce00c872108d60064026813306820aa49f486e902d207944c3836b10f604de65489e10856290417d84e925e201cc75441338032098a07fc2651f7903aeab48b148113071ca3e4063976e2a542c18b928017002c3d88137094600fc04e80eb02fe04cc088849f0fa607340448063039a5e0c07f975b09b2055402284a682ab533c0c1855702d205542008eeb2401060e8ce8445234903fe936844b016642ec2ab8277234102260e68111011218ec7b4978301fe12dc0c1819b234249ac7758169131d066e26b84d902ca05a426782750676149c2c2418389822812044c1cd00c7499c932808900c6467a044ceeb02d2490a031c277089642e2005c7b1026e128c01f809d01d605fc09981110016127c3e987990306018c81580890d16499437f919f04ee42e42259266811340ac8fe8e3924ca1b1c20e894280c71e643e9803f0f62027409b849f0266002c08880eb094605fc0c1863b1ed2066c17384b700c6068c04485b70aaa158c00b85a883470694a5b8efe80c71ec409b803f0266))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac072891b08ba044405995a3046224740338060817b022caf1876f0556118c209846d0167157c34e408b979602f43759373020602cc02e808b1bc102ce0a9841f05563b4c0968153082609dc150810317961bac05e93730df6025c11a8561080e18140c094bb07fe02cc0774153acd60aac769810317961bac05e9373091211ac04b909d131a1182096c1030e422f2c00b82830ab222a424487ce82071c840a98671055604b47cc8bcb0dd61dbc38e830705aa59ac30f827305520a840818ed304ee01341a080bd26e6005c50f835d04620de4b3484131d9a0f640ab4153acd61c84155812d05423b4c7cc804d17961bb43b786a7298e01bc9eb8944825b59ac390861f04ee01345e586eb017a4dcca63876f0556062c0ff82a10552533c0ba806f11ee5e6c84e84e502a6106409641758e420b5430f966b04ee533c10b82ab03fe062c5e586eb017a4dcc3b781e5037a04b6a5d8a5709961ecc089926281df18142a585a311461f4ca8f8f351fd102ce27685450b46226c451889f0efa1f4c453951f041a3cd42f18fdf1fc210a444e406f85520dba030c061068201bc040813305522f8456e8d1916c21384084941f0a26220444384c310ee4c546898d15092e03bc12680b31a3e5244a2c8cf113aa345a059c6950c3e0d7c055807880c301bc040812d05522b7468c80b302660d9424c80611a3e1dbc2fb937b054233c468b8c4d02ea1b9406884d1088e21c2030c12d055201bc099835d191a0d9468e81e5029e020456e8d19002e1bec32b8d130cee27dc2e3953308d605fca1a896101ca0182096c2a900de020468c84e10f2a01bc5b080811a322b7405c831b0e1d03be0408a5515b902ae13380aa80df07e41b280ef06ba32846a580ef00de02045778d5703f20d045b8825d10521e9415688250ffe0e745fc865902620c0c12596ac80df07e41a080ef01020d941ae8d5719422bbc0ef94391052208440f880f08d617d40968d590ede17dc67e83911a9601bc6a8869f03aa1bac6a993690e4e0ac423b82a114dd04b61b28d5701022bbc37d812d1a9507e609983c105461a8c0848765043a03bc040930d291e2bbc10d82b103be50e4410938d101e2dc41608d49289607e2160c1df0bea02e43d481b5077a35643b7873f03aa33f436a8393043d0ab652a8b70854704cc10e80ef291e0ac46ab8bf916e20a8c650834f16e210846a542a3ae9a33f440289b91ab1087634a81ab8d3e131a099c14f035503beab480ef078202041a081090266187c34a82ad23de02aca0841ab80ba4f32077c0ef07820424ab440efaad201340d59497078203bc94282a3069e507c59982bf043903be1a080ef12410a8e1e0928506922d220fcc2a118ad06ae0fc8bff078206ac1a0834f069211f46538cdf2e9a1bbc6ac821d8f6e50420fcc3c1021206aeab48d5882f7152c2a291be82cb53349f440b383c23462045c34127b501e6960844b21b201e402a92bb1986022c0b280b3258505960b2927f00f2015495d8121256a127c661808b07ce027c26d8277237a09cc7ad84ef1dbe529416a863d2b5a48520b2d2c100aa112c27690d9257609dc8de812107ce4ad4405904c82bf101cbb389a6816702cc31c91bc816709dc86c408b880e25544d3407989da4b0202ec1e500ba05ec2c8841f091250d202ec87502be107c23585f508fa0aac04580790c42187c37e940100ba12245178967052e2b6202ec0ef0bea079403c801700ba15cc2c8808906461a3405985290b9e12dc0d592a282bf107c15580ef06b2431c99c90cb09b6016c31082a1052503be04380ef083e07941558bb081df079403c82ab01de0a8407e94810a660b444718463011503be077807905560a8c494814f0da2107c04540ef83ca01e415580ef029e5004368808b023e118cade40ef855224a2043c41f08f901e603c808703ca281415582a106b22ec4a40827918da14c4645408780f2016c00b82a1290254e4293853114620b0404391d5090501e620f861f008a0aac0f28bb1062a0c349e082ab0439011616b8a0500f256e4a0080452676015c15589c3054209dc154816500d6188430c80b3027203bc08683b10ec6078419f40ef8552055c0de80ee82af04247e640ef9d9a4a3c22590ee80f30aac4e1827705522814077946d0a5601e49e082ab011624a416782dd139a0c3c274859d251e112c94f40798556022c0af877300f21cf40fc899705ba0c3c972815681df0b5c10a8311008a059415586a51386022c13b8271140a123432293e901de3ac43108619106615ba077c2ab01160aa40b2873b0e961d04a1a8e7f0e9213f44b580ef01663b32246ca0527811216b3e848f098d11f630f82d78ee601341558dd908d601ac15482a101160b5c87484590986133c40b83230e861a5435c850f12d602cc32342d785563764235815f0986059416b89c908d6116422a870510f614340aa8d8a85af013435186050ae623448638a2f11da4254738824905ae15842b485670bd61c8ca40921b0896428a1cfc9df1ed216b21cad3cb00a903c60ef80f0867f1464443931501ee03448428b9885ff2a6ca088aa6857b042c0b1d4cd02c507f605c8cc082b3142405281a6825b0d74b6081df068250e441188af10424e3441288cd0ffe0c5c51a8bf919420e7c9dc86f508fa1b5439781590db21b5c2a28cfd0b1e) (ReplayFast.packedGroup 6 0xbf2022c0df02d201144e04009801202ec7e14009a09e09cc13b8ff501160efc004840700aa18e4828904b00ce40d4222904725ea027c26d81211eb6412424f8cbd294a0b5417292150216025419e90248013020423a8037001213fc82540098552413c13b83bf00ea0b540048445208e11ac22a8cd880eb02fc06380172476413c04583bf00de018403a846b08aa110a045c27700aa3fd4045804d0d964144047c4bf0c71022e04582771fe9022e81a83bf00ce412a020c08113ae51e201cc2e500a900267fa8a75242a0024045827b0512406482780391f8601e42a58041296e11143e89047106e057c82583df00aa127c09090488117413c040869901163f0c22490470122188430c81d5011e09e2048c06904f1022e040808b06ce0aba045c699209e188430c81d5088a412c52d904680eb0a948224009801201e47fa823f242a29dc0458075196e30bc0408ac701a2078407b879d262a4e3444388db0e52146203ad2151fea01e453b8a750012022c34c82a900ea30a4ab48c2c80eb3fd415486190c42075411f8a77010201d45608091009a27341e28829111250745624091a09e3f0c13c8449208e023e0548e4c80eb034404780f310fa03dc05681d903c201d4598408f81a21e7418f938d0502512c12b8c8f04f2118c0268c8d0b3a2732045d04f04f60a2480c803905420204563829d01e603c464c400994ea413c03c8ff5047e152c90a8a77010218142cd86070c12162c2cc808f2032022c04d827b052200244e680a50166024400640b3a09e1824303854b1b7a119436a86c520a2189c00640a581021e7441080f31dce0a7456040918c5e18b481289792091002653a807914ee48547fa854b047e18142cd904f0c0e18242c58599013609ec040808f20320024048800d8b8607cc3e187c10f921f9c001800c812302940489024814b0c1c02a863920a1024631586cb20a1002613d80810c0a023c04590191b7a0d9c0048317064e409404880a50c6618bc23240a580aa00f4089822304210246040879d104203cc7738aea8013413c2e181f31b7a1e3c82280a50f92001c3be87c304c2097c463800901221b841f683eb0d0e15dc22840a5814a413a04dc081209e3fd404790190b8607cc99288fd208a0ebc1e7902512260da41ad823114e2012c36a809b0f920296006803d00a9026e3be87c307da0fac31781af01ae30fa047c28900d21a6415789cd079a1dd41b187ab0afa0292045c0ad040609e2034c2890d320abc1ad83cd079e0a542be815880cf0bcc02a803d05e201e444587d1106e152c101808100ce0c2c4d383df093e4124090846880cf01e402a834120a20c544b78e49080e269c03386930381019e4d38e7b11e1018e117857121d100de30f806700c6118c150803705563b4cb2092ab0135019e13b94cf00c6118c150803701161bec15586051da64aac033827300d2025c9fa83c70b86178c45687d3011e0b5413f84712621023e3028277299e019c03493f50df61dbc01b82ab00c609cc1e385c30bc622b43e992150116186420980b3012e08bc026846300de5334198938302ce12f498884ed042208fc12582f71fa901a63b782a1006e0aac769808b12ea0a4a033d4cf00ce023c0318041041a1f443cb82a108c6013409c80370826101c0568069092613b4838865d25a5019e026813900c6118c1508037011602b499492af27760aa40338a5e811f533c05682a100c6118c0268139006e101c18c8069855618140338c03162a2a9c5d1897101a617bc50180f50f421e74401938d10a2512c784947b08a2086c7d385690852025c44d87c30682001c3be931b045a4d6411382b510b5019e15590572f6e2a7c549888105524e3454d944b2ad2086c29d4063806e0aac7698037011613dc03182ab0ede01346ec846b006e3e64150808b002e1bac484846f052619c4263830b083614341fc40638ede013415584890542018c375846f0526025c0d5806e80c70aac154804d00ce0a8401b80ad011e018c04984e1017a0d4c5f58069153502f669f806915d5024e1a783510271018e4e6809306aa018a047c2ab0552013403382a1006e02b404789cd012655a43b283f68127138464b80691581023e15582a9009a376403382a1006e02b404784e1017a031454d8ae515ce2bac2ce88ab2a16024c33f873e818b0aac056803700ce013415482a1011e02f427082771bb201a46288beb1a6e34fc068807302e616743dc903f1ffe2d6403784f11c6501a603481390b062e62034c07300d102f65b68b0916d22a240398058811f55a40478b15164a2a345c480730e11023eab484eb073a0f0c41487bb26fa06640b98afa80cf00dc1558ed309121dbc150803701161bec155860500c201341188f991bb209dc13982a919ba3f349fa83c7012e48542e1806f05aa2f343a094cf09ee178c45288ad0fe61f4c13f8eff26220dcc04784d525dd00de045819f03420aac033865300ba164401b82a101d2258a033c08b0342067c3b782a100ce1c5441882ab03fe031c05f8935002e0aa4062852f106a0d0413b94cf04e64dec2fb818b0df6181430c9761045e02f409484b9242a4fd41e385c30bc622b43e9881d01de4c4417b82df147903be13f83ab06e63bfa05ec4b72d55019e04580c7017e24d400b80c50a5e20d413b94cf0542062c3b795e3017a)) (q (ReplayFast.packedGroup 6 0x349c151936913b2333a120cd6b1a062d64a6e824126d10abe1c8839d16a90a8e2b694dd16f50a36a0e888d105619b400c876b282255a4151828c802f504400c9569002e0a8e1a78334802f005c00c866d03c60f04a0884c319022cbc6b78b3b0dd60a66332866b0c92064626282af01f22fea00bc3c10cda504400c84c31902507444088772832005c36a86eb12e6320a00bc0190cda504414c9419283a221c98a82a30322549463e80170c910a8e14c876b017206d214cc0e928320a8a146cb3703b631fa13ad20d04cd07f60ec81fc83eb0854b3641cf8c020b2a0d6c74b09f5067e122829882cb473404b415f8cf60ce2081c7730eed029612581f480cb0d740f2819f062601942fb80370ede1e9c971874080cb04cc189852d06d60d74046816506820194052808325b204e45e0823b06022fc2052c16500ca029409983130a5a13041b5808d068255a496c8139182248e460f40a582660c4c15884c106d60d741a0956902be0664052810319d24cac42d4065833e0584189836b06ba02341a081e50c42186496f82f30c8252a453486b7015a032c03288710105067e189836b06ba023463d819f19ce31b413c81a9051a0dfc1f48df106b5067e63d831302c20dac0f2819f04c61adc3bc81cf0c81067e07386d282f3197c1d5881682cb10740b24177809618da0b2c0e50359055e1ae81e50a121eac16481c712c104ce4e080e585520794072836b02aa01346368ce702fa05a426187030d960d0406081651e35026648e809908a503960bb80c708d604cc0cf81e501ca0dcc3a3831f02220d7407387ab006e17d404682d505520d040c5845d08b209cc310861f02ae0c1c21b8581098d055ea6784730c0a055c9fa9215078e170c98887b304ea27d20abc1570c4646020bbcc6d02f20394046898719ce0794a1a846b0bea0d7413c82a12716394c24584a50a7218841664165868203041798ecd080a01cc00440e5855251ac072846b02ca04cc22e883482cb05a4072846b02660aa41a0830b08aa04da072c2a906de11ac2fa813301ca31b4673808908c2173c0b28d8a81cb053c2358133106a03941bc8133006e131c34f8484826706a4bcd817707f604cc30f837905420ed41e2805b264a0ca21e2d79b042e0fec1b281a908d605dc2fa8379078a0fbc23043c5af36085c0d480c708d605dc0bc845507890fee0d4804d05420aa41b7979b02ee06a41bc846b07f60fbe1f784c687f7154c0d4979b02ee0de40638179042e07940448531082e0f160b483c487ef18842ba43b5809a0202091d3af0245068e1da81a2877b0fec387420d85ae364c10683bc87b7212463d43a9845631ea1c4c497062506d647781b510e10dde10d8fbc85db0d2c1d440e381c631ea099c35d026504761258f35296a04720cdc4f526e6066c27b429f853e0ddc8d782ed23750dde17b82f124f90a7e88882eb0209065e1488c7a821f3c7c01b827318f60ffc3388669006e3c7c63d80e302c20a3c3a3835b021e20d4524410f8ce219a401b866d07ee3c7c63d80e3051e131c0b4837506ba1e3c1ad8167027e1d1c10d8273060e0e24203808d299e0b5432580ad0682531c1bb8757032e05f408781d0841b077c05f410f94da043c79f8ebb22e21064674859905ae0f6a087cd932ad214444428803119a0834087952119ad0836b26819d19a1074609c8a5f1b2655a4b268be6832f1e3c23994cf06824dcc29882370312012c0cb85b51d9a4f1c31b820d053d065e0c58197083207420cbc41905e64b7c233859910a65b140cb4419a78e45c4125841920d21eca20dc8cf0f7910667f28b5d22b90836a6793c722e2127c10690632b064b2a1ffcfbd0da50e26376827307110fe6125823d24410fde01b84c11381066e00c94cc810301840374017802e066a034c08100d10bfe04082fe870f005c1c34137810204da1f6c0810b4d0556040815487d7020431443e7802e15321e2c0171a010efe00b8520877b020427043ab810256f215cc08105710e0604092aa83ff02040ff4379802e4752102c01704090dce0408652820f005c08341cf8102073a1b4c0810cf9072604081c886bf0204483435b81021b9a0c2c017030909f6040827c8673005c19c433f802e230219ec081129d0cc6040863e86470204552431f802e246a18dc08113210c660408380861f02044d0410d81020432181c0811b610bf60408a9085e702045c642e581024ce2080c01702010b5e04084ea859f020454342c1810257e215ac0811da50abe00b8688855b005c2a042ab8102242a152c08115850a8e0408abe852b0204560428381022b12015c01700550a060408aa284cf0204549426181022a5a12fc081150108ee0408a9a844f0204569422381022a6210ec081150507e60408abc83ab020455741c181022ada0d7c081153d06ae0408ade8333020457e417581022ac20afc08115f105660408aa082a7020457b412d81022b52094c08115d1044e0408ac682170204553410381022b3a078c081156903be0408aba81d3020454240df81022ab206bc081159903160408a88817f020454640bd81022ae205dc08115c502ce0408ae68153020457540a581022bfa04fc08115d9026e0408ae4812b5c4c3db409180f20934004408b9b5615fa02fc37500bd01d6525823480cf3fb41ba8067208608ec8014067a41e) (q (ReplayFast.packedGroup 6 0x14b41898f69027e007415083808003101c013804706ba023416a80370c0a104c0008033009640047fb8fd30a8a4ef44518ffd2aea002a025c413080e18142a5804b007a365444587cb0f024ef42d19055201615846fb404b8a9618147ef8fe9277a52d410540338002009c023808d05aa00dc7f38fff20e204f4276906b1d8a4192000c413080e009c023808d05aa00dc000803323ce444ca6791b109da476c76291e080670b5401b8033009608249a9404ba2be4b4c2a884092c0a083c0c584ff259900062098027008e0dac09c840701320d7416a82a90682181406c80330a9602944458d950fa21f2c3d787970f0201ec03e85a3009615842b2823724364474000820f023a0b5c1d08e7917d503660138047011a11cc2318413080e009c023835d011a181406c91cb0a8a22848c280fb0a624e0c22291c281f708dc6f291c681b31814ac687991146533c9de4099808e0b54013808d001201e43028099080e05ec02a803101b2228420980fb01b7188406d40fba42202948c140db804e011c01b82a106ba055c15a823081b302642318407004e011c046807902f60154004835d05aa48541258bbb0c42059c26091b123720a840bc4099804e011c1ae808d01ca0ad404c81552429026601380e505520d0401b8fcd09fe392a03ac69b06510136004824b00f1011e0138099009a01d41548037008e0ed427f84c70652392c25a896b1c0d011e013816702c202641988047009a01d41548037082613fc36486f714da09cc75a4099804e058403a82a9006e039423184c101b202643a38835271e05f406d847e813300dc013816101ca118c15484c101b2059c35e80750682085c07d8ec52bfe17c413b86210656026207dc02701ca00dc10b84f502c20aa4026836f02ce1af403a81c70826118c13b86190c4209cc2af8101067e0a3c1af40d992c2397c10b970f09e901d601b804d0ced009e026861f004e0aa413b82a1006e025c0c88075095a0c541318937266d01d60c882b500e9009e04b909d04ee0a84139803701b23794a3f8235149618141a381050946009a06cc097213a09dc1508273006e378430f80d901f6292c74482332706118c03040fb93be009e239808f0c0a268c07d8027236a46ac8c991a90e0e108a013ccbd0c3e009a07dd1b301f632f2157d0df088a438a041c08316d10a36b0e929f141a13b2076c2d50519010675e8c7a80774a3c01d82af218d00ee01d9091219a1524076909f2ace15a43e487cb0efa1e0486385a3194a181402090c4855f4244bb390c5219a270430280610c42146c865808f05ca136c287403b8076296214cc9bd253d0a56651808e84fb107c022408fa0825a8c13b899d020a023c81e8ff304fa410c31c8445080e40e4bb3853701b109f67f98375088a40e4090903b093e1e7c06c93850011023e7f9827d06ea410c04b808f020909f68038097207e09dc7f989a91fda559c3e4877d13821b4c2038413089e51e481b41eb83d60934865426389fe06020e1c447259105be6db887b2e2a069a0aac2a1046103e607f8c7a815703440b8816f05dd021e051896280b7016c22780870da5016e6478155010e326464b827d015630a42f6979500b502ae05580f9166102ae00c8c97010e326414a8c9d29d6220c42785e10172113421280ab0e4505560aa8087138105560aa81c30982324a0e1c0f9166227342038baf010e326414a8c97275a221c98a8883270e221443781c2848f16640e44155852a03e459881d9139a021c64c8155192e0726776939d0e6623aa0aac087193216645d7408781f22cc464b8087193a1d740e48c8d02aa53aa043cc9701f22cc41238c8d010e0722123cc97052a00644e688b302ab221c98a829502aa29520e4c0f916620a542318c8f0172034c43840f9992e03e4646827d052a131426089cd192632443b186830a3222144408887119a21dc98a81c9068205849cb950f193a192c12380ad2f96098a123c1e501aa50d4b0941c981f232340e48241883e24820e4c0ad01f2323426289cd192e0a5428f819183ca05ac0a6814b06f103e614a80f902ab01cc5d740f981f212fc14a80d1054230a207ccc97010e09f4a88829481570a5405c80ab191a0f8464b8c99052a09f407c8c8f07e2324c0718dd481f318c46dd40e38d06532c0db83bc815732645d7859b192e0a5464c83e10ece09f45d780730821021e3b1875d139a016e00c8c9c804711ac3b78037083e025c9ef94cd00b643a421f843b0b92008a02dc929077e157420f871527be24a43b78037012e0dd430c806306660e2c14b827912a20a84abe89a48033131400b876d02aa369200bcdcf0cca19ac07c8649002e1b2c123866d00320aa426280971c061ae401b80e3065202ac86b40178d96021c424841f008a006433681910c921bac376866b0d72142c36580e304821db42618e6300b65b243bd82970392005c5ac839480b7011402d83590752140411840e390921994335829901f2038a14cc7150c91090612082988547363428c41918cca19ac0c842418cda090465788490cda09046488019166e1bb463f83931ece0a92120c6ed109219b400c8241051b0abc8b64241909200641208813051a07344938b64851b212400c8241101e2084106946f128e0f0a120c6eb0dda2124336801904821bac37686d50cda0064146916d19e6) (ReplayFast.packedGroup 6 0x1a9c262854f0552011c27b84ff00861bac0118207085e17541508271046a533c0bb909480970044000804a807b0044000803d0097187c468403d8022011404b803308d637cc20780608067011400880011951009e85284452159004630f801108c6009c02e804b05520044310846300c200f40138097000201d401990ca80eb0044231803d004e0004084892100324a1427f807480bb11540084057861e0bfca0880b9162900f6008803d0bea07ba01ec01108b2015c0008747007a09e202bc61f0022118c0138455011a0204025c001241500460009329002209e200dd1b923620152009c03b061e02e407540118022023402582a100ae10fc009801b1201015e29885291291012e008808d0542012c05182c1265e10fa025c0110552012c04684032652015caff843f0a5214e43798219002a1eb43a3817d1b3213740c382d1020614e4294846b09021c644b58eb5181e187c90940578022029c3a3404b877614a421f93c9010d0046008843d1756028c26780110542386404b4011808a4ca41508e7f0552109404b821b126a11ac262820d002204e402e8a5f0a26415c3b1888d04be08ec111882b03b5004615493291cfe187c0228011012e0a8402589350b9211ac2628621080e0c5c10d8425012201d426a805680eb00040f590f680af132403a816306120b5402b4075921228dc1ee405780ae0174048807501720cf41aa81d51e0606aa03ac0751e062c841aa8b2880eb2ddc5b181b116f1017613a8f03161a02e40d7405780ae01741268a5f20ae099c78181ae80bb00040508fc91f72127c0c64057800242248788fc521f9012e11982b704610046022861f00024ca41508e7f012e1a5cb0e90cb06864274310975f09aa0fdc14981ad0022006c21f85bf0a52086416a80011f46015c22590c52192012c85a4057a50e4a54924804b8ace569a023c1e502c9011620f8026807708ecab4810a80670a8453890d30461009e000860500d60b94022803302d2009c08290c721960b6414a85fd09b60a3401d844b250e0a645e280610c9a18842874027855205a4235847d00660114013804b17d60a84310861f008d012e03582a10c42187c023830f0476016409c40478bea00044b3932501fa54e4a4083330a62139c4e4909504922342013c06b006605a423e8109008e0b9402280270022024c02583550ed6083428c888d1056221c98a82a100ae043412f81db04465f0c281405782322954580404b939a04e4000804b2f860a8430f953912cd012e09c800100961dbc19d896705422714149404bac9e5042023c16908fa00cc02280470762024c0258355176e5f0c8f9404b939a5f0c75d404782d211f41d8809300660834022806b008e27345c4819906365f0c68581712889011e10683550eca0bfc58a8f390791010e11784fe806f033c07b4027a67611ac0138057006e00f42674037808a00da01ed3a7122100de0008278804f17d42b940018002010c01382e52b3a0004013803381ca0172013c41f0003187c000401d88360a6a005c605149e486c28d918e800f4c44276824b047e00ca000c0270002039401b8007001605840b3846b09fa10d40b7400b800e002c013800101ca0264023835d011a0aa41a082b5006e09cc1508231003a39fc04a8dab00e60bf200ed39108aa0b6cb348fcc801700dc01382a9008e02341ae80990002039415a800b003a00f404a84fc807b0554b43401d804e011c046800101ca0d7401b84ff00e9002e01b80270552011c0468099000203940038dcd0016329435a400b813200dc01382a9008e0b54046835d0002039415a800700160d041b5807b0e0e04e43ac83031b9a533c05681f304fe1f4c2ed80f30f42233400e84ff20d500762c687c10d021aba005d0011fd200f409e8dcd20ce0ff44df4007804e011c04694cf0002039404c82d5055200dc00e804b00fa37346d5800b06e209fc3e48007013a417c116827320450276383844520a6416c185906080fb00740138047011a000407282b506ba00f4a1884ed047e11140aa900c809700740138047011a000407282b501320d741b582a9068200dc03d803d286200dc01383410552011c046836b01320004072801d00f6533c16a827f2696012a03dc13906062c6c5f88a5528e20972025c0270002039415a804706ba0234302803d0bc6170c2e08273203900f60aa93f4803b009c15480990002039400e8037007a092c2078dcc807b009c154804701320004072801d06820dac1ae803d006e13fc97c403d806e13b412581390606012c383803d161210cc582403d83b200f2025c037230100f63ac870707422f0434286af11a622249ad8bea803b009c00080e5056a011c1ae808d02aa002c98893f48017009c00080e50132011c04682a9006e36ac1398e7f09fa52ea000c027008e0d741b5808d055200dc2318001001600746c584ff0e8e01945258e89141e4e0c9fa9311049613b2005c00b20d6009c154804700163f9c0468fff007a41c42a882d504221f443d7804b006e13fa025c08d1ffe00f416a818b00ca0274183902e801700042318027008e0d741b5808d055200dc005823f003a362c27f874700ca292c7448a0f27064fd4019c445201900760008027008e023406d96868017009c023808d200215140138047011a3f4c231840705aa059c26091b11ff6)))) (q (q (ReplayFast.packedGroup 6 0x11c00c80cb94fa2eda039c01910ca2d1c6254047814a0a0c5db806300e6011c0d0805b03be2f7c45e4047819602941418bb700e609c40d0805b012e214c41288270fba22dc07f89cd0032011a07fc0cb040602945db85991c46093c1bb8caa81972edc06581a100e5032e0318413050602945db805b10a620a43d28821271a209c45b81a5185a209440187dd0ed203fc45888932a5602b465580cb0e46295459e81ab0436066c12989cc835705bc6368db7035103fe14180a5176e016c42988290f4a20849c68827116e069461688251006077c0c681ab076619442f28cab01ce06bc10d80ff021a05bc0448c6c835f029402d8283176e214c41288030336119c4e6419b833601ca0d5c073014a166412289cd03370d94261819b18e506962f6887d0566091446d40ff967a016c0528bb71f7a03fc12b8c8516b2540c90a8587037106860528283053a0db41b081a5185901ce0528283031a023c0d08c2d0bda01cc02d81df10a60ecc410938d11b609145db4073834230b40c6808f014a0a0c5db8073194207c426281a5921e31ca0d0c29d031a023c052828300b6214c5db807308ce3754650419baa4232d20ccc29d1859063620f8062825f212402d40af883e023a028d59500a227ca055c90d096500be138803c800b029c69f8767025e351c0c68b6d29d62204441880f115e001467c8edb0a2e1b7410f89cd0c4a1c32002cebd0152029c69f876707d628a462982a3014e314c2f6812f1a8e02a469f818d16da53ac440938d122a28a46e3802f015e221c45b87672a6e034414285c301561774143805129fa203c67c8edb06f600120c6c17d18da029c0978d471a7e0fac9ce8887116e24b46298d2d031a348c441884f080202b41ec844d1a3a065e212915a831b029c0978d3f07d64e7444388b708021842097cd3f0152029c097891916da3a44629818d0323061c64d418d814e1d9c0548cf919f62252097c12f12322db2097c0a71a7e34b416a80a91d22314c75e8cf91a7e02a405c80a707d64e740b8876711de04bc0958887116e4c54442886f099228a407a931903fa06dc06680cf0efe1fd40c685df07b246c468e81970c2630d42578190832f22144378733096206462608d34831b4e74441884f29e2179c426844c82f319dcae192fc80bb039c04b40218d460064010884900b905de9e39171049216b20b7c2690e2505965f58c112c7a042a020cced026d0006000804082c700040cb415780020ea2034c00100d105560009790827b00040d24137800207ea042c001010904a600083ac823f000415c411d8002141208cc0010771044e0008b5a822300041d2410d80020da2084c0011b9d040e00089168203000446e40fd80020c6207dc001079503e60008efa81ef00045c740f380025802075c00129310396000898281c3000459f40dd800230ba06dc0011afd03660008b8681a7000409440c98002044a060c00116d502f60008cd4814f00046a140a5800232da051c0011a7902860008cf6813b000469c4099800231a204ac0010179021e0008cbe80fb0004631407b80022c9a02bc001187900ae0008d32802f00046a24013800201f403d822f13821b4c22a8087012a107c04c8935010213dc07096270002270420f89350c96019c369845908aa101c00b80f906d24c0c26082d3141200ac0888057085e03240098001010a04e44c9810d076202e4a0c8059077a2574b3a80cd0b29015e4a884bb00aa1a5c02b82f1212502660008087037e1b4a009c01303a1025e0008c7a812b0004369807d04e23ef403d8717002e058c78f8c7a810f000404381bb038a169403d87170da636dc03e845905ce09e400b8163010202346c88c7a810f00046db81c50da6116441a808080fb000438b87150a8601f403d86a7045e005c04381ff13820254186832f1425025604682770481021e03e87170e2a150c1f3808180024a5c369407d80021c5c03e937b0da6116400b807b02c653346db87150a8608bc33f864b010209ccacf82b51eb61bf44db8237052e262c4e6962703ae016c6d3835512a1020638b801700f6058ca668db70e2a150c353822f04f21404bb28333142901f600b94cd1b6e066c63684f680f7000422b86d280eb5dfc3b883610ef501be00083da80c700044e04061855a1754717405d87322732025c1a1023d011e0008cbb0bc232da01fc0010da500f62ae93af0ce600642ae803d0612502201ed3af0cf100ee09c8323050100ce5458b510881008e22584472439004601d80111806079c5f540118ec655a443880d317c5002e353816300325b52000c02300020234154800a80030004008803d0826008c0b48ca90c3e234430290950a361fc40e182ae80170a84000801121d2008c01e841308c6101c0b48ca90c32188430f88d10066181403783171ff2278437d803f008e018c0b18699212a533c08e800a808f0044000802313c2188401e84630c32059c15084c102f229041a0842b01820bec745403d807a0aa4000801121d2008c0b48033011a186415e8341026d00f60088001004605a4654861f11a20d0415d82a9081e3f32019c4c500461afc008800108d60fdc07280dd070a1d1a011c0110002431c00880330096093401e8001004610ac3548045898a04e2011c6190c42004402280330096093400090e9012e161c01e8463080e) (q (ReplayFast.packedGroup 6 0x44c2001c00f0002005c0e697b7110e22dc2ff81d5110a233404380d711064e1c440880f0fba0aac2cc8063080e24640c8820d018a089c190802106ba3ba4b2d81b901961ccc2f385df2262192c32785ab25ce1f04a47930d0f221f9c158821b04560df40068003163e01dc128400f83c2005c000859900c64e74a288eed110a221c2ef85e10bb21ccc2f4886f262a01b402f80b7017202c405096c5013a2d94499864f09821f045b38143001d027620f809c8143078400b82470001017e00080170b3207840e4801700024c64035806300be02761a0893480bf1664b62835306824c64038876710e2033477685e90e66514404e81b500be0464516864f02564e7a04ec5991dda17a46c481e1080e24cc5b2864f098224340718b6680bf192c43881b7036a03fc03f8721098214b427b84c904ee134c2cf8d24808f017c4a6402b83c2147200bc151008e030405180d303c2005c04b94f51232027200bc0a700561a0c02380c1026e028c06981e100c6005c73c81e50682039420f8da0808f000403180a3014e03ac0a8804701ca05e4023834100561a0c09b812f0042034c4598883270e221443781e1049a4ffc32a80170c6a0282023c02b0d0604dc097802101a622cc4419387110a2334401886f03c25934023801702f25ce4a9080bd04da02860508171014a17440db860a82f3034c4598887262a29520a8c4c100c504be06981e106a61964b2684c1005504567c097c881ab4ccc11340cf8bc2148a022d777012d00065f580011612021411d93ad110e22dc4408851008a2f8c1ab8425019e24bc5f840cf84760214a17842717d1011602283e100022c24042823b275a220443b80cf012e53d43918bcf084a540448c8be8808b0004584808504764eb4440887710a2018c6dd8be3019e025ca7a8bcf008a03545f4891f22b5011611d81e100c6011404280ad01c6060a067c0011612021411d93ad110e22dc441884f00c62fc42f0892d173248bc056819708990006042823b275a221c98a800103fa2f8a000c12f179e05c4042823b275a220c9c385d11d222e640c5830f019e2fa40008397097636ac427888510de018c2038115084a10d422685df02a22f048d884c1232105460a880e7008a1a8c22a875303ea38bc1158a2482a319a4161411580c617ec39181cf07c20fc41f981f50b2e0f9c1618e2e819f25740428063080e08ec0978bcf275a220443b95010e4e05c44419387008a1d84bd680a50ba210b401880cf022904be042823b275a221c45b8883270e018c20380450ec225740a88e7f17d2032c0b997ad014a174401880cf019a04bcba48115822a1652097c0310dbe1b8c0dc859328510006042823b025e2f3c0008be9275a220c9c38179161205cca974179810a08ec9d68883115e04bc5e7800117d2025c02294f517e210345f2412f810a01143b0823b025e2254584412f80c64b5411d81e1010a4e744408883115e59145f8805510ee22144668063008a0d040bc8021025e59340c1c4c117cd05e61a0804512320d745f28be917821c9c250819c82a3095c11d808504ca23d45cc412f808a19645f24045808a018a094c36b0041027604e8137005635bc050411d879e054201bd595006e089207fc2dd01c103a6186829700410386189802081bb1d441c783a680ff268c18a802080e7249c45d88e128e5016ea758883115e220440786dd0736145c79493b10c4a008202cc1fd26f2388a023c683272d008601082a500b2025c010807300b621244e680472c4e0d8463887e91765011e02380211965016e02c802107c9011e02c802107ca00b403f80d100e617b402381e10ece2c0c564805b16661fbc45d88db1ebe235c309824504862cb44e68363015d01fe02381e100e600843b3822129d5016e023888929d6008459b4059804201cc02393ad111a20ac14e805b10a6016453e8bb280b3011c14e805b1ece0164010807f168e0f5a03fc021132901660108bb3053a008402d8e8b003229f2010c0dd00e6011c070805b03c64e74446882b02122734010972f172500860238109139a0084070805b2ad206c41a089290a0624d4035827d083e01649e080ad0a01008603f80e100b6011c03980e91ece037458e81e3273a2234415885301fe00645a1888110ee008475e8b3b09862c0c59c8183138e11e459a83e123820bd207fca7d1605038606e807f005a0a7458e40dd84f6025c03f80dd005a03a206ec073008e1d9c0f093ad296200b4581407f80fe04244e6406d80da00da065c5890bd23722064c425099901fe023807f00b655a403f80c90d46016c53e83410316011c039809712522544281814f19365eb40dd8e4280ff032406580c90ee2011c0ee818b00e60a746d2811d0c96166403f40c981ba0384064805a81c355a402340dd81921a8c02d8a7d008e01cc5de865507423ada064c18b008e13fc0ee8073273a221c45b829d01922ef42ff8c3281931a8c03985e102f1021e342834d0b32289a039c047010e27343b1807300b6032401680e1053a037406880a5817221c2043c12f00e701cc4e68047283a2234415972f010901ce02394110782006404383a102522d1c070404780e6011c65d407380e600b459e80a5050616f40cc404780e6011c065c3412c4d01ce023805b01fe01cc06540ff81fe016c14181df014a0a9c65d40ff80b6) (ReplayFast.packedGroup 6 0xd040ac825918110096037806b05aa01540c6803b008601c4012828f002e26240c68025040632f40bb82791bca08dc182805f00960de202fc4fd2b3e24e2021c03b00d6192c02a829d0002063410193df126a533c00b804300be1304262813900fa022c16294f31d7a326c0b6839f06960952045c0010c0659bc8f9407d831a00241768edd1ece2f1a02fc001082a5a92021c29d17ea13149e1403b80d601540c68203007600941488333126a010c0c0403b857e01ac31e8055053a0004158818d010a4f7c49a93f7002e59e429684c1098a04e403d88f303ea01f42d68395298e1b3402f8b8b0076046c9d6822b05120e4c440806117aa2f5c43b80c880fb23cc11780130bf610ba03dc08b000101ae101831480cf44841f195951fc50156033806b00aa025c03d837500f901ee101806700d6015403d8021031a026417b8095006d026604b818d04064854014407d84060d8404e405580ce025c1d7806b00420634101807d06ea0e3c00b8055294a18e440c407d80ce025c1d7806b00420634101801700fa0bdca5280958142092c12d407d831a080c90a94a480f700844bc832702b6037476380191e1501ae0338367012d019e035818d040601fc04b864b27be07b43d58067005101be0c6802105d6023c08282f700f2103c1018a752536127c5ce927b053e49e40e5927680d706340f88096804f0d047e640238046009a02bc29d000500de04b8029805a000c0428029006e015c12f860d1635015e01480370006077404285ed00ae5e5406f40579d22021201bc0030216021460f802d0b7a2c52014c02d00061dc400c96271e3e04e41a08361004200a45e3810b162a076401b8c150dd624243ec8c090026030cb8880b903262f6201bc0190272040c6048173021607640688bc70d0a25c401080850bda0edc32c813119722f64bbf812304ae4e8409287eb0fde1fb40a08145119a1eec24386ad032a1b7c37185930b1202d2014d62706c20d0400c810302721dc400180850bda00b41db802904be09840ee8685006e221444088cd08ca1b5438d864b263900de9ce80848053000c5058084800700a404b8003006e015c037809901de178438f81e10816192c0168b29058e5eb405c8021049a0d9c80990ce80af025c424800318c900de0018057006e01bc6324057800603bc00c81f8806f000c04b80371e3e589c010836d00ae00b45944057800602643b380b9036a04c41f240378006025c4248c6a80571b2c4fa400380ae000c2cc80370e3e00ac3b0806b012e00b403d8b2b1b921ccc0f88c41069a045203dc0970006015c2cc803703c2029a01bc017012e05d401680aa8007070404b8037012e00ac035805700f607c405c818b0b3230ec342807d0042000c04a8397188e5cc4bbf864b06ea004c2768806812b1dc403c83751b49000e0c58c67013e000a03ec097005601ac0f88c3b0d0a015c78f836718ce1784403861b219d01ee0c58057012e0d4c1a680211e3e319c61d80030472028a02bc07d012a025c016807b005601ac3b181e1014a14640db8885100607c402b8685069a0c9408a402b812e02a404a807d0ec600ac016807a815316643b08063012e00b405481c1164a033c52a8c670f421e743d28f1f2c4e233440788bb00420d041b08613037230ec399856d0d5a151c62340a9812e00b405480ab843a07749ce8887116e183c2f081f92c4e0d04a1284c101e102a604b802d03c25eb438f8b2b014f589c1a081c88147311c1cd8b248143444c891823d1fcd027e63383a316490276010891d26c2037202dd62703e209f402d948110923b0c03f405b83da4e5201bc02d164900a65d1809707ca00b4580826703c202143b3894b0a32221c444931503da027416a88491e3e04e45d480cb00b619542058b972d8a17742eb860704722e540d187010db61b5c0148ba10f864c8473f81870f9200dc13887ab2e4a460a04ec267010a1d9c0168b01004204c413a81b4813704dc6ba972d02a5021e1f28d73008221ac67140838272000404995691d9a19640b2407785222362039c4dd1ac501c613882891fd901b68e48213042a04ec717843900c1017e000835100420d0418e95f523e501661c78a3e808f3b6c2dc80472ad220f41a483a119dd011e5c483a11b0d005e2038062801f099407b400d84e600167de803e80071d6c2f080728003042400180b30002076404140018006020c0018017000234fc6948a210166018c20381511a621a0c002844f001a235c5a685e70bd2003c46988730f4a01b42ef80b908be03d423d81b70155003e0018001002e34fc69481511a621a0c0758599010e57543558cd306820d4c3258655004235042d58389261a011c1f1400d8d0603ac2cc80b3116a22ec46687bb0f4a207c04395d50d56334c1a083530caa00846a0863519ea05c447380b914aa174422f807109a5001605980591a41000e00b876700c60004001800501520fac6968d3b275a2204a58887718a600340a784c11a6a239c23c8cf903660f840078d2301ce1c8c4b08425099a2db2007d3ad11022144213400d802e018c0018d2d0152001469d93ad110a21bc66b84c107aa34d2001c01700c600042cc800f039a5edc4428887119a22dc2ff81d5001a027c001809b0292021c06b85990ece1ccc35983530982008405d85b901a9003632a85e10b66))) (q (ReplayFast.packedGroup 6 0x2e22005c005083e023c082803109820b54005827704e2025c13d8001126a104cab4800d001e192c01783090022430c91a928124ee49040fb805280230004ab4820d01f620944668ebb01d6543c06d846723e5003e07f852d2289003600080671811002e0038005080e533c08280e9236214b48d6400981260002002c0630007107c002802d00050016002800d00060b540048277001631240ff81e502c21af4260803f1232007cb5580c7070d002e26284c1003a020a004c0c700110016006800b0982000c636817d03ca4b8c24a84c50352020c0028341000255a416a8163009e0af417183d10081002e0b08003001a0b540248009007e007c02e81068013025c7f8828f04520812001c009000609dc00682d500220d84007801300660054b08801c8013000c13b800d0022101c1a084c1098a0024325820d0002025c07d827b10520064444839d283a02fc5c4963d17090026006800305aa09dc23994cf0022101c48e852d01ba00240768e070dda1c841398f5a8013001c0048078800700d401583cf0022003416a84c50066000c2ae800b053a040422b80228007003401584c500660d8416a8011004a14b42b5829d000603f401383a3006e578c03a4037826e026c2cc8d7a806b00ac0248013801a0b54008816106c2003c296803504025544b988413002500d600e8032801f003c019c29d006d00ae008802b000b09c400280968057004426084c500560032009c0130e2a061427b402b8056020a004c0092306067c1ef402391a20fd401140278af628e2012c2e3004a171c0bf82fb222e09147ec4025801209149829218803b001c90a805905d200cc12282fb2205003e003921526de3bfc170800e803348540048035004d005e04b8265071a1d140224011801a0b540088017004a006401c891c80330f3c0b386cb0cee1c541b086cb0862130403b401782ce0b540b180971fe20a3c1448327065e0cb411481a7002e00ec00c801c80770b5448e8277012e08341a080012ad203ec414881f003a50245ac8a41084a137454783d11ded007609e84f909be007200bc22f13f5004600b800d05aa004401cc3611359005e008804f04e20034084800105aa0d0400b845b007a00e41678b5904b203ca01cc001072a019c766401785aa1c841718eb5170227c477781368023003416a8011004a2474365800d05aa0044012891d0982005a012c3af051e0a4408e401786c20f341a2871112ee063c091966b14f60622008c00d05aa3fc41938ccb000e003416a8ff1064e025c144828f000213040b3891d26de19dc09f9409278e1a3c1c8839d02250036010816906ce0032007cfd3048a440a006c02106d6003c0998021001a0dac1a080110c9600040258138802300841b58065001f003c0068021011a0d041ae80170272025c01280ad04e63ef4008402584f609e498182650116009a007c007001a0084046834100d2058c000809706ba0dac0b08167051e005c3a3850100761af40078065106a043c0aa81bd278d003e7e6813904f60004260804d041a03ec04588252ad20dc443788031822051c5e3400d80c6025c028800d0042003c0468279035200e4917400f80a2025c006800700420234028921527ea13041b5801702ce025c1a082790e1609941458747001e0094325813f00aa151429a805f048a46c47e9405f800e19d40e9910280ab08340008c272ad23aea012c00727ea0c4c39080730049003e106800101f20bf4aa9964f0392003a028c16102ce025c010808d022e13041b5801706ba086c034878f051e0a44280874700a20194087806e80a3001c010808d00020d04106806701f620943ee824f009a01440878313092e4b62028c00701f213fc32193c6809b001c01091bf0036111424d84e3236d006e003807902f6006a01cc0071be24252013c00700f200240289182804b11245264007800e009410180e8800f00e409480390042009c012801700aa0134035818d04064fd465e80072d0e017c090849f07f22b6c832404d8ea6013202ac203007200840348279004a01541898021021e00b41ae809702c61e3c147874700df3a24044803e80ab080c01c802100d209e415a8055021e0d740f4406b86ea0c4a02ac021004a0c4a026c18d040600ae01593f480730134013c025004e0dd402a80e0804f00e40108367002e009c010836700020dac09c8341004a0c4c325804b898255a40b24039804a012c01c8e33173a018c209924d05ee44ca02ac0252f79013601297bd00960dd41258e3280730b7c01c404b804a063400482f705be3f62012c02506ea39f4101807e80872e2c217807a8057112c3854025808600840128055053a012c0358bb5009a0be417b802a809b0634026406b8086012c010818d0406485417b805f831a080c04a404b80aa0a740218021004a0d04101804b06de4d847f880190d96037409983d28097009402a829d008600841a08365002e3f3426080828087015414e8001031a080c01294cf05aa09fc3e4931b060e0d04021804b06d6019402f92d900cf04dc10680fb08ce4b7a02fc12704de3af4a9e404b831a080c01282d5060e0c9c9fa8033002e112c2228cbd0946057477192d902425a1a021c055053a00041b5801706ba00ec09c8307031a01941a0827b1f9a14b4033896b074e01a4147808b0e8e0e0c7ad403b810a) (q (ReplayFast.packedGroup 4 0x46c42259294800b000400181ed27021ce402b801d1b424f7c0078fed000a00340a68271002209dc7c5875700162124009852d25ca5c7c09b8015000e00dc00f81dd29f602441cd812c803f101c05781051f2e5972000c4c50001007613d802880370b5413d805a800f09ec003808680330b54464401785aa27ea00ac27b01f9004e1888020802309ac010400f84f61eaa006d0f90041002e78f802080130854010400584260082000c00b000200240104001800a107c0078097131a000410a8271126a002c9ef8011022205bc00b815f07625044479800c8023107c00293df001e025c10a827704e224d40058291002216e41148157239238bc009800d239208540308e2f007e0204a63806c8027435c0408a408023025c000899307625044a0c8011193637041aa8349198d00460008993074228cc1aa8046801f001c04b8005083e002c0048021131a000449a840727be03a403f852d0036003c64d88f3002204340d6822f278e16c409b83ed1a0e4eb41aa888d161e0cdc5e94011883e00149ef8097001624d4004840701d214b400d800f19360ac401082790a0201c408f81390086022a007c0090042000400697c313260e8464a8a32801b000409a8daa8017002c0108005083e24d426081050002083407d95690106003409880d908ce) (ReplayFast.packedGroup 2 0x31841d000200b420f80050002015c001801b03da4f7c4c69627003a05ac00b800f029603fc7f6899b003209c4378838c800b107c0008057000621240f693df0016368400e800f1fda09dc0048f8b000a556400384ff1375001e20381051f46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35979 : (runProg 6 (evenMask 217) (s35979,get4 s35979 0) p35979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6413 := (m.poolC false [24, 34] [30] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h46 h74 h76 h84 h86 h88 h94 h102 h104 h106 h108 h112 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s35979 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z6762 u118 118),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4498 u112 112),Z7329,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1814,(R (R Z5285 u84 84) u106 106),Z1814,Z1814⟩,⟨(R u127 Z2852 127),Z6054,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z172 76),Z3758,(R (R Z6890 u74 74) u94 94),(R u76 Z172 76)⟩,⟨(R Z1150 u24 24),(R Z4751 u84 84),(R (R Z7641 u94 94) u118 118),(R Z1150 u24 24)⟩,⟨Z2095,Z5526,Z2095,Z2095⟩,⟨(R u63 Z3019 63),Z6187,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z390,Z3996,(R Z7036 u118 118),Z390⟩,⟨Z1311,(R Z5058 u84 84),Z1311,Z1311⟩,⟨Z2401,Z5671,Z2401,Z2401⟩,⟨Z3186,Z6413,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z657 79),(R Z4250 u84 84),Z7176,(R u79 Z657 79)⟩,⟨Z1491,(R Z5176 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2635 113),(R Z5858 u112 112),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3320,Z6620,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,Z6790,(R u65 Z27 65)⟩,⟨Z934,(R Z4537 u112 112),Z7385,Z934⟩,⟨(R u104 Z1863 104),(R Z5310 u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6091,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R Z6921 u94 94),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4777 u84 84) u106 106),Z7686,(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2146,(R Z5547 u112 112),Z2146,Z2146⟩,⟨Z3068,(R Z6227 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z447 65),Z4044,(R Z7062 u74 74),(R u65 Z447 65)⟩,⟨Z1363,Z5091,Z1363,Z1363⟩,⟨(R u49 Z2515 49),(R Z5728 u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R (R Z3228 u94 94) u118 118),Z6462,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z712,Z4352,(R Z7223 u46 46),Z712⟩,⟨Z1516,(R Z5217 u84 84),Z1516,Z1516⟩,⟨Z2669,(R Z5958 u74 74),Z2669,Z2669⟩,⟨Z3394,(R Z6691 u46 46),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3647,(R Z6827 u118 118),(R u34 (R u1 Z45 1) 34)⟩,⟨Z978,Z4628,(R Z7567 u94 94),Z978⟩,⟨(R Z1922 u102 102),Z5442,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2953 113),(R Z6120 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z284,Z3845,Z6970,Z284⟩,⟨Z1264,Z4815,(R (R Z7730 u94 94) u118 118),Z1264⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5586,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3108,Z6263,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z524 15),(R Z4173 u112 112),(R Z7109 u74 74),(R u15 Z524 15)⟩,⟨Z1394,Z5113,Z1394,Z1394⟩,⟨(R u113 Z2538 113),(R Z5749 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3252 127),(R Z6502 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4402,(R Z7247 u94 94),(R u79 Z745 79)⟩,⟨Z1606,(R Z5236 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2706 49),(R Z5988 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,Z6719,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,Z6862,(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),Z4684,Z7611,(R Z1046 u22 22)⟩,⟨Z2029,(R Z5493 u106 106),Z2029,Z2029⟩,⟨Z2990,(R (R Z6155 u46 46) u74 74),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z341 79),Z3878,Z7006,(R u79 Z341 79)⟩,⟨Z1294,(R Z4852 u106 106),(R Z7812 u46 46),Z1294⟩,⟨Z2338,Z5630,Z2338,Z2338⟩,⟨(R u63 Z3137 63),(R Z6307 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4212 u84 84),(R Z7144 u74 74),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u76 Z1426 76),Z5138,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2594,(R Z5828 u112 112),Z2594,Z2594⟩,⟨(R u63 Z3269 63),Z6579,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4444 u106 106),(R Z7287 u46 46),(R u15 Z767 15)⟩,⟨Z1765,(R Z5258 u84 84),Z1765,Z1765⟩,⟨(R u38 Z2767 38),(R Z6024 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3517,(R Z6740 u74 74),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3579,(R Z6768 u94 94),(R u1 Z8 1)⟩,⟨(R Z885 u22 22),Z4506,(R Z7339 u46 46),(R Z885 u22 22)⟩,⟨(R u34 Z1821 34),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2870,Z6066,Z2870,Z2870⟩⟩,⟨⟨(R u76 Z185 76),Z3762,(R Z6898 u74 74),(R u76 Z185 76)⟩,⟨(R u88 Z1156 88),Z4757,Z7659,(R u88 Z1156 88)⟩,⟨(R Z2107 u33 33),Z5530,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u63 Z3031 63),Z6198,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4004,(R (R Z7042 u74 74) u94 94),(R u104 Z394 104)⟩,⟨Z1323,(R Z5062 u84 84),Z1323,Z1323⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5692 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3198 u46 46),Z6418,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z669,Z4318,Z7182,Z669⟩,⟨(R Z1495 u94 94),(R Z5188 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2652,Z5874,Z2652,Z2652⟩,⟨Z3327,Z6627,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,Z6810,(R u65 Z32 65)⟩,⟨Z960,Z4545,(R (R Z7393 u46 46) u118 118),Z960⟩,⟨(R u38 Z1874 38),Z5420,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2920 49),Z6098,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3814,(R Z6928 u46 46),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4781 u84 84),(R Z7706 u94 94),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2203,Z5561,Z2203,Z2203⟩,⟨Z3086,Z6232,Z3086,Z3086⟩⟩,⟨⟨(R Z455 u74 74),Z4130,(R (R Z7071 u74 74) u94 94),(R Z455 u74 74)⟩,⟨Z1370,Z5100,Z1370,Z1370⟩,⟨(R u113 Z2526 113),(R (R Z5734 u106 106) u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),Z6472,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4360,(R Z7227 u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1523,(R Z5221 u84 84),Z1523,Z1523⟩,⟨Z2679,Z5963,Z2679,Z2679⟩,⟨Z3412,(R Z6699 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3661,(R Z6833 u94 94),(R (R Z87 u74 74) u98 98)⟩,⟨Z985,Z4640,(R Z7576 u118 118),Z985⟩,⟨(R u38 Z1934 38),Z5452,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2961,(R (R Z6126 u74 74) u94 94),Z2961,Z2961⟩⟩,⟨⟨(R Z295 u102 102),Z3858,Z6976,(R Z295 u102 102)⟩,⟨Z1273,Z4824,(R Z7774 u118 118),Z1273⟩,⟨Z2295,Z5597,Z2295,Z2295⟩,⟨Z3112,(R Z6278 u46 46),Z3112,Z3112⟩⟩,⟨⟨(R Z536 u12 12),Z4188,(R Z7115 u74 74),(R Z536 u12 12)⟩,⟨Z1399,Z5117,Z1399,Z1399⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z5764 u112 112),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3256 127),(R Z6512 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4410,Z7262,(R u79 Z749 79)⟩,⟨(R Z1630 u24 24),(R Z5244 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),Z5998,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,Z6725,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3710,Z6873,Z139⟩,⟨(R u86 Z1053 86),Z4700,Z7622,(R u86 Z1053 86)⟩,⟨(R u104 Z2075 104),Z5506,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2998,(R (R Z6161 u74 74) u118 118),Z2998,Z2998⟩⟩,⟨⟨Z349,Z3882,(R Z7012 u46 46),Z349⟩,⟨Z1298,Z4856,Z7816,Z1298⟩,⟨Z2342,(R Z5639 u112 112),Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z6326,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4228 u84 84) u106 106),(R Z7151 u74 74),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1433,(R Z5144 u112 112),Z1433,Z1433⟩,⟨(R u49 Z2598 49),(R Z5841 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3273 63),Z6590,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4456 u112 112),Z7291,(R u79 Z787 79)⟩,⟨(R Z1787 u33 33),(R Z5263 u84 84),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u63 Z2811 63),(R Z6031 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3536,(R (R Z6746 u74 74) u118 118),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z6775 u46 46),(R u65 Z19 65)⟩,⟨(R Z889 u22 22),Z4522,(R Z7344 u94 94),(R Z889 u22 22)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5299 u84 84) u112 112),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6071,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z206 1),Z3767,Z6905,(R u1 Z206 1)⟩,⟨(R u88 Z1162 88),Z4767,(R Z7674 u46 46),(R u88 Z1162 88)⟩,⟨Z2128,(R Z5535 u106 106),Z2128,Z2128⟩,⟨(R u127 Z3049 127),Z6210,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,(R Z4024 u106 106),(R (R Z7049 u46 46) u74 74),Z406⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5067 u84 84),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z5707,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R Z3202 u46 46),(R Z6435 u46 46),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z688,Z4326,Z7187,Z688⟩,⟨Z1501,Z5192,Z1501,Z1501⟩,⟨Z2657,Z5886,Z2657,Z2657⟩,⟨Z3351,Z6663,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R Z6816 u118 118),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),Z4552,(R Z7412 u94 94),(R Z964 u84 84)⟩,⟨Z1885,Z5429,Z1885,Z1885⟩,⟨(R u49 Z2929 49),(R Z6103 u74 74),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3826,Z6943,(R u38 Z251 38)⟩,⟨Z1235,Z4803,(R Z7711 u94 94),Z1235⟩,⟨(R Z2212 u44 44),(R Z5569 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3095 u44 44),Z6243,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z478,Z4144,(R (R Z7096 u74 74) u94 94),Z478⟩,⟨Z1377,Z5104,Z1377,Z1377⟩,⟨(R u113 Z2530 113),(R Z5739 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3239 63),(R Z6486 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4368,Z7235,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5225 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2687,Z5968,Z2687,Z2687⟩,⟨Z3420,Z6706,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R Z6838 u94 94),(R u1 Z91 1)⟩,⟨(R Z993 u24 24),(R Z4656 u106 106),(R Z7585 u94 94),(R Z993 u24 24)⟩,⟨(R Z2001 u40 40),(R Z5460 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2971,(R Z6136 u74 74),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z308 15),Z3862,(R Z6983 u94 94),(R u15 Z308 15)⟩,⟨Z1286,Z4836,(R Z7793 u46 46),Z1286⟩,⟨(R Z2319 u46 46),Z5602,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u108 Z3117 108),Z6283,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4198 u84 84),(R (R Z7120 u74 74) u94 94),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1407,Z5127,Z1407,Z1407⟩,⟨(R u49 Z2548 49),(R Z5775 u112 112),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3260 127),(R (R Z6526 u94 94) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4420,(R Z7268 u46 46),(R u79 Z753 79)⟩,⟨(R Z1655 u94 94),(R Z5248 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2744 113),Z6007,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3495,Z6730,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z153,Z3721,(R Z6881 u118 118),Z153⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4716 u112 112),(R Z7630 u118 118),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5514 u106 106),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z3009,(R Z6166 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R Z375 u40 40),Z3886,Z7024,(R Z375 u40 40)⟩,⟨Z1302,(R (R Z4885 u106 106) u112 112),(R Z7839 u46 46),Z1302⟩,⟨Z2347,Z5653,Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R Z6342 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4237 u84 84) u112 112),(R (R Z7167 u46 46) u74 74),(R u15 Z621 15)⟩,⟨Z1447,(R Z5153 u112 112),Z1447,Z1447⟩,⟨(R u49 Z2610 49),(R (R Z5847 u106 106) u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3294 127),(R Z6596 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z811,Z4468,Z7299,Z811⟩,⟨Z1796,(R Z5267 u84 84),Z1796,Z1796⟩,⟨(R u127 Z2834 127),Z6036,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3543,Z6751,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R Z6782 u94 94),(R u65 Z23 65)⟩,⟨(R Z914 u84 84),Z4530,(R Z7352 u94 94),(R Z914 u84 84)⟩,⟨(R u108 Z1852 108),(R Z5305 u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6086 u46 46),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3774,(R Z6913 u46 46),(R u65 Z221 65)⟩,⟨Z1174,(R Z4772 u84 84),(R Z7682 u46 46),Z1174⟩,⟨(R Z2134 u106 106),Z5539,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),(R Z6219 u46 46),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4034 u112 112),(R Z7056 u74 74),(R u1 Z421 1)⟩,⟨Z1343,(R Z5071 u84 84),Z1343,Z1343⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5713 u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R Z3224 u118 118),Z6446,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4344 u106 106),(R Z7216 u94 94),(R Z695 u46 46)⟩,⟨Z1507,(R Z5211 u84 84),Z1507,Z1507⟩,⟨Z2665,Z5918,Z2665,Z2665⟩,⟨Z3359,Z6670,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z6821,(R u1 Z41 1)⟩,⟨Z969,Z4580,Z7458,Z969⟩,⟨Z1913,(R Z5436 u106 106),Z1913,Z1913⟩,⟨(R u113 Z2943 113),(R Z6108 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3830,Z6965,(R u38 Z262 38)⟩,⟨Z1259,Z4810,(R Z7722 u94 94),Z1259⟩,⟨(R u108 Z2219 108),(R Z5582 u112 112),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3100 108),(R Z6250 u94 94),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z483 u12 12),Z4152,(R Z7104 u74 74),(R Z483 u12 12)⟩,⟨Z1389,Z5109,Z1389,Z1389⟩,⟨(R u113 Z2534 113),Z5744,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3248 127),Z6492,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4378,(R Z7242 u94 94),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5232 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2697 u84 84),Z5983,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3455,(R Z6713 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,Z6855,(R u65 Z116 65)⟩,⟨Z1037,(R Z4672 u106 106),Z7602,Z1037⟩,⟨(R u104 Z2007 104),(R Z5488 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2981,(R Z6146 u74 74),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z328 79),Z3868,(R Z6989 u94 94),(R u79 Z328 79)⟩,⟨Z1290,Z4847,(R Z7804 u46 46),Z1290⟩,⟨Z2328,(R Z5610 u106 106),Z2328,Z2328⟩,⟨(R u63 Z3126 63),Z6290,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4206 u84 84),(R (R (R Z7126 u74 74) u94 94) u118 118),(R u79 Z556 79)⟩,⟨(R Z1420 u12 12),(R Z5134 u112 112),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u113 Z2569 113),(R Z5785 u112 112),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3265 63),(R Z6531 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4428,(R Z7279 u46 46),(R u15 Z760 15)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R (R Z5254 u84 84) u112 112),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u38 Z2756 38),Z6018,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3501,(R Z6735 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z164,Z3735,(R Z6885 u74 74),Z164⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z4726,(R Z7635 u94 94),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨Z2084,Z5521,Z2084,Z2084⟩,⟨(R Z3015 u106 106),Z6174,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z3982 u84 84),(R (R Z7032 u46 46) u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1306,(R Z4890 u112 112),(R (R Z7849 u46 46) u118 118),Z1306⟩,⟨(R (R Z2397 u106 106) u112 112),Z5661,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3175,Z6402,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),(R Z4244 u84 84),(R Z7171 u74 74),(R u79 Z646 79)⟩,⟨Z1470,Z5170,Z1470,Z1470⟩,⟨(R u113 Z2624 113),(R Z5851 u106 106),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R Z3316 u112 112),(R Z6615 u46 46),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4484,(R Z7321 u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,(R (R Z5273 u84 84) u112 112),Z1808,Z1808⟩,⟨(R u127 Z2846 127),Z6042,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3559,Z6756,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z6763,(R u1 Z4 1)⟩,⟨Z864,(R Z4500 u112 112),(R Z7330 u118 118),Z864⟩,⟨Z1815,(R (R Z5288 u84 84) u112 112),Z1815,Z1815⟩,⟨Z2855,Z6056,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z176 76),Z3759,(R Z6893 u74 74),(R u76 Z176 76)⟩,⟨(R Z1151 u24 24),Z4753,(R Z7642 u94 94),(R Z1151 u24 24)⟩,⟨Z2099,Z5527,Z2099,Z2099⟩,⟨(R u63 Z3024 63),Z6188,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3998,(R Z7037 u74 74),(R u88 Z391 88)⟩,⟨Z1314,(R Z5059 u84 84),Z1314,Z1314⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5689 u106 106) u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3188,Z6414,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z658 79),(R Z4252 u84 84),(R Z7177 u94 94),(R u79 Z658 79)⟩,⟨Z1492,(R Z5177 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2636 113),(R Z5859 u112 112),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3323,(R Z6622 u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R Z6791 u118 118),(R u65 Z28 65)⟩,⟨Z935,(R Z4538 u112 112),(R Z7386 u118 118),Z935⟩,⟨(R u108 Z1864 108),(R Z5311 u84 84),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2912,Z6092,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z233 65),Z3800,Z6923,(R u65 Z233 65)⟩,⟨(R u88 Z1217 88),(R Z4778 u84 84),(R Z7697 u94 94),(R u88 Z1217 88)⟩,⟨(R u34 Z2156 34),Z5548,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3071,(R Z6228 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),Z4046,(R Z7065 u74 74),(R u65 Z449 65)⟩,⟨Z1364,(R Z5095 u106 106),Z1364,Z1364⟩,⟨(R u49 Z2518 49),Z5730,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R (R Z3229 u94 94) u118 118),Z6463,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z4354 u112 112),Z7224,(R (R Z718 u74 74) u94 94)⟩,⟨Z1519,(R (R Z5218 u84 84) u112 112),Z1519,Z1519⟩,⟨Z2670,(R Z5959 u74 74),Z2670,Z2670⟩,⟨Z3395,(R (R Z6694 u46 46) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,Z6828,(R u65 Z62 65)⟩,⟨Z979,Z4632,Z7572,Z979⟩,⟨Z1923,Z5443,Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R Z6122 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3847,(R Z6971 u94 94),(R u86 Z285 86)⟩,⟨Z1265,(R Z4819 u106 106),(R Z7731 u94 94),Z1265⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5587,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u108 Z3109 108),Z6264,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4176 u112 112),(R Z7110 u74 74),(R u15 Z525 15)⟩,⟨Z1395,Z5114,Z1395,Z1395⟩,⟨(R u113 Z2540 113),Z5750,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3253 127),(R Z6503 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4404,Z7257,(R u79 Z746 79)⟩,⟨(R Z1627 u24 24),(R Z5237 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2707 49),Z5994,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,(R Z6720 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,(R Z6870 u46 46),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),Z4692,(R Z7619 u46 46),(R Z1048 u22 22)⟩,⟨(R u104 Z2062 104),(R Z5503 u112 112),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2991,(R (R Z6156 u46 46) u74 74),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z343 79),Z3879,(R Z7007 u118 118),(R u79 Z343 79)⟩,⟨Z1295,Z4853,(R (R Z7813 u46 46) u118 118),Z1295⟩,⟨Z2339,(R (R Z5634 u106 106) u112 112),Z2339,Z2339⟩,⟨(R u63 Z3138 63),(R Z6308 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4216 u84 84),(R (R Z7148 u46 46) u74 74),(R u76 Z608 76)⟩,⟨Z1427,Z5140,Z1427,Z1427⟩,⟨(R u49 Z2595 49),(R Z5833 u112 112),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3270 63),Z6580,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4450,(R (R Z7288 u46 46) u118 118),(R u15 Z768 15)⟩,⟨Z1770,(R Z5260 u84 84),Z1770,Z1770⟩,⟨(R Z2775 u22 22),Z6026,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3521,(R Z6742 u74 74),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3585,Z6770,(R u1 Z9 1)⟩,⟨(R Z886 u22 22),Z4508,Z7340,(R Z886 u22 22)⟩,⟨(R u34 Z1822 34),(R (R Z5295 u84 84) u106 106),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R Z2880 u40 40),Z6067,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z190 u84 84),Z3763,(R (R Z6899 u74 74) u118 118),(R Z190 u84 84)⟩,⟨(R u88 Z1158 88),(R Z4761 u106 106),(R Z7663 u46 46),(R u88 Z1158 88)⟩,⟨(R Z2108 u33 33),Z5531,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u63 Z3036 63),Z6200,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4005,(R Z7044 u74 74),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1329,(R Z5063 u84 84),Z1329,Z1329⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5703 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3199,Z6426,Z3199,Z3199⟩⟩,⟨⟨Z671,Z4320,(R Z7184 u46 46),Z671⟩,⟨(R Z1496 u94 94),(R Z5189 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2654,Z5875,Z2654,Z2654⟩,⟨Z3328,Z6628,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z6812,(R u65 Z34 65)⟩,⟨Z961,Z4548,(R Z7394 u46 46),Z961⟩,⟨(R u38 Z1879 38),(R Z5424 u106 106),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2921 49),Z6099,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z244,Z3816,Z6929,Z244⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4782 u84 84),(R (R Z7708 u46 46) u94 94),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2204,(R Z5562 u112 112),Z2204,Z2204⟩,⟨(R Z3092 u44 44),Z6234,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z466,Z4132,(R Z7074 u74 74),Z466⟩,⟨Z1371,Z5101,Z1371,Z1371⟩,⟨(R u113 Z2527 113),(R Z5735 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3235 63),(R Z6479 u46 46),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4362,Z7229,(R (R Z723 u74 74) u94 94)⟩,⟨(R Z1525 u22 22),(R Z5222 u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2681,Z5964,Z2681,Z2681⟩,⟨Z3415,(R Z6702 u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3665,(R (R Z6835 u46 46) u94 94),Z88⟩,⟨Z986,Z4644,Z7577,Z986⟩,⟨(R u38 (R u34 Z1943 34) 38),Z5453,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨Z2965,(R (R Z6128 u74 74) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z300,Z3859,(R Z6978 u46 46),Z300⟩,⟨Z1282,Z4825,(R Z7783 u46 46),Z1282⟩,⟨(R Z2316 u46 46),Z5598,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u108 Z3113 108),(R Z6279 u46 46),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4193 u84 84),(R (R Z7116 u74 74) u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1401,(R Z5120 u106 106),Z1401,Z1401⟩,⟨(R u49 Z2545 49),(R (R Z5770 u106 106) u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3257 127),(R (R Z6518 u46 46) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4412,(R Z7263 u118 118),(R u79 Z750 79)⟩,⟨(R Z1631 u24 24),(R Z5245 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2738 113),Z5999,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,(R Z6727 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3716,(R Z6878 u46 46),Z141⟩,⟨(R u86 Z1057 86),Z4704,(R Z7627 u46 46),(R u86 Z1057 86)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z5508,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z3002,(R (R Z6162 u74 74) u118 118),Z3002,Z3002⟩⟩,⟨⟨Z353,Z3883,Z7013,Z353⟩,⟨Z1299,Z4857,(R Z7817 u118 118),Z1299⟩,⟨Z2343,Z5640,Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z6328,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z4232 u84 84),(R (R Z7159 u46 46) u74 74),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u76 Z1436 76),Z5145,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2606 49),(R (R Z5843 u106 106) u112 112),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3274 63),Z6591,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4458,(R Z7292 u118 118),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1788 u33 33),(R (R Z5264 u84 84) u112 112),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u63 Z2814 63),(R Z6032 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3539,(R Z6747 u74 74),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z6776,(R u65 Z20 65)⟩,⟨(R u86 Z907 86),Z4524,(R (R Z7349 u46 46) u94 94),(R u86 Z907 86)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5300 u84 84),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6078,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z211 1),Z3769,(R Z6906 u94 94),(R u1 Z211 1)⟩,⟨(R u88 Z1165 88),(R Z4769 u84 84),Z7675,(R u88 Z1165 88)⟩,⟨(R Z2130 u106 106),Z5536,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),Z6211,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4028,(R Z7050 u74 74),(R u1 Z414 1)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5068 u84 84),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z5710 u106 106),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R Z3203 u46 46),Z6438,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z692,Z4328,Z7190,Z692⟩,⟨Z1503,(R Z5208 u84 84),Z1503,Z1503⟩,⟨Z2658,Z5887,Z2658,Z2658⟩,⟨Z3352,(R Z6666 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,Z6817,(R u1 Z38 1)⟩,⟨(R Z965 u84 84),Z4572,Z7422,(R Z965 u84 84)⟩,⟨(R Z1897 u33 33),Z5430,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2930 49),(R Z6104 u74 74),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3827,Z6945,(R u38 Z256 38)⟩,⟨Z1236,(R Z4806 u106 106),(R (R Z7719 u46 46) u94 94),Z1236⟩,⟨(R Z2214 u44 44),(R Z5571 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3096 u44 44),Z6244,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z480 u12 12),Z4145,(R Z7098 u74 74),(R Z480 u12 12)⟩,⟨Z1382,Z5105,Z1382,Z1382⟩,⟨(R u113 Z2531 113),Z5740,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),(R Z6487 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4370,(R Z7236 u118 118),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5228 u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2694,Z5970,Z2694,Z2694⟩,⟨Z3428,(R Z6710 u118 118),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,Z6848,(R u1 Z92 1)⟩,⟨(R Z995 u24 24),(R (R Z4660 u106 106) u112 112),(R (R Z7586 u94 94) u118 118),(R Z995 u24 24)⟩,⟨(R Z2002 u40 40),Z5462,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2976,(R Z6138 u74 74),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z309 15),Z3863,(R Z6984 u94 94),(R u15 Z309 15)⟩,⟨Z1287,Z4838,(R Z7794 u118 118),Z1287⟩,⟨Z2321,(R Z5604 u112 112),Z2321,Z2321⟩,⟨Z3119,(R Z6286 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z550 79),(R Z4200 u84 84),(R (R Z7122 u74 74) u94 94),(R u79 Z550 79)⟩,⟨Z1409,Z5128,Z1409,Z1409⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z5779 u112 112),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3261 127),(R (R Z6527 u94 94) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4422,Z7269,(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5251 u84 84) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),Z6008,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,(R Z6731 u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z160,Z3722,Z6882,Z160⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4718 u112 112),Z7631,(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5517 u112 112),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R Z3012 u106 106),(R Z6168 u74 74),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3922,(R Z7025 u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨Z1303,(R Z4886 u106 106),(R Z7840 u118 118),Z1303⟩,⟨Z2384,(R Z5656 u106 106),Z2384,Z2384⟩,⟨(R u127 Z3164 127),(R Z6343 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4238 u84 84) u112 112),(R (R (R Z7168 u46 46) u74 74) u118 118),(R u15 Z622 15)⟩,⟨Z1452,Z5155,Z1452,Z1452⟩,⟨(R u113 Z2621 113),(R (R Z5848 u106 106) u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3295 127),Z6598,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4470,Z7304,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1797,(R Z5269 u84 84),Z1797,Z1797⟩,⟨(R u127 Z2837 127),Z6038,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3553,Z6752,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3603,Z6784,(R u65 Z24 65)⟩,⟨Z917,Z4532,(R Z7368 u118 118),Z917⟩,⟨(R u108 Z1853 108),(R (R Z5307 u84 84) u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u104 Z2902 104),(R Z6087 u46 46),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z225 65),Z3793,Z6914,(R u65 Z225 65)⟩,⟨Z1181,(R Z4773 u84 84),(R (R Z7683 u46 46) u118 118),Z1181⟩,⟨Z2135,Z5540,Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z6222,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4036 u112 112),(R (R Z7057 u74 74) u94 94),(R u1 Z423 1)⟩,⟨Z1355,(R Z5072 u84 84),Z1355,Z1355⟩,⟨(R u49 Z2509 49),Z5714,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R (R Z3225 u94 94) u118 118),Z6448,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z696 u46 46),Z4346,Z7218,(R Z696 u46 46)⟩,⟨Z1510,(R Z5212 u84 84),Z1510,Z1510⟩,⟨Z2666,(R Z5947 u118 118),Z2666,Z2666⟩,⟨Z3366,Z6671,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3642,Z6823,(R u34 (R u1 Z42 1) 34)⟩,⟨Z972,Z4584,Z7462,Z972⟩,⟨(R Z1918 u102 102),(R Z5439 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2946 113),(R Z6110 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z275,Z3831,(R Z6967 u46 46),Z275⟩,⟨Z1260,Z4811,(R (R Z7727 u46 46) u94 94),Z1260⟩,⟨(R u108 Z2223 108),(R Z5583 u112 112),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3101,(R Z6252 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z484,(R Z4164 u106 106),(R (R Z7105 u74 74) u118 118),Z484⟩,⟨Z1390,Z5110,Z1390,Z1390⟩,⟨(R u113 Z2535 113),Z5745,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3249 127),(R Z6498 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4380,(R (R Z7244 u46 46) u94 94),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5233 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2698 u84 84),Z5984,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3456,Z6714,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,(R Z6859 u46 46),(R u65 Z117 65)⟩,⟨Z1038,Z4674,(R Z7603 u118 118),Z1038⟩,⟨(R u104 Z2009 104),(R (R Z5490 u106 106) u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2984,(R Z6147 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z331 79),Z3874,(R (R Z6990 u94 94) u118 118),(R u79 Z331 79)⟩,⟨Z1291,Z4848,Z7805,Z1291⟩,⟨Z2329,(R Z5613 u112 112),Z2329,Z2329⟩,⟨(R u63 Z3127 63),Z6292,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4208 u84 84),(R (R Z7127 u74 74) u94 94),(R u79 Z557 79)⟩,⟨Z1421,Z5135,Z1421,Z1421⟩,⟨(R u113 Z2571 113),Z5788,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3266 63),(R Z6532 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4432,Z7280,(R u15 Z761 15)⟩,⟨(R u38 (R u34 Z1729 34) 38),(R Z5255 u84 84),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨(R u38 Z2761 38),Z6019,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3506,(R Z6736 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3738,(R Z6886 u74 74),(R Z165 u12 12)⟩,⟨Z1129,Z4728,(R Z7637 u94 94),Z1129⟩,⟨Z2086,Z5522,Z2086,Z2086⟩,⟨(R Z3016 u106 106),Z6182,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z380,(R Z3984 u84 84),(R Z7033 u46 46),Z380⟩,⟨Z1307,(R Z4894 u112 112),(R Z7850 u46 46),Z1307⟩,⟨(R (R Z2398 u102 102) u112 112),Z5662,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3177,Z6404,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),(R Z4245 u84 84),(R (R Z7172 u74 74) u118 118),(R u79 Z647 79)⟩,⟨Z1471,(R Z5173 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2632 113),(R Z5852 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3317,(R Z6616 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4488 u106 106),Z7324,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1809,(R Z5274 u84 84),Z1809,Z1809⟩,⟨(R u127 Z2847 127),Z6044,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3560,Z6758,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3577,Z6764,(R u1 Z5 1)⟩,⟨Z878,Z4502,Z7331,Z878⟩,⟨Z1817,(R Z5290 u84 84),Z1817,Z1817⟩,⟨Z2859,(R Z6058 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z178 76),Z3760,(R Z6895 u74 74),(R u76 Z178 76)⟩,⟨(R Z1153 u24 24),Z4754,Z7657,(R Z1153 u24 24)⟩,⟨(R Z2104 u33 33),(R Z5528 u112 112),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u63 Z3025 63),(R Z6190 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4000,(R Z7040 u74 74),(R u104 Z392 104)⟩,⟨Z1316,(R Z5060 u84 84),Z1316,Z1316⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5690 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3190,Z6415,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z659 79),Z4314,Z7179,(R u79 Z659 79)⟩,⟨Z1493,(R Z5179 u112 112),Z1493,Z1493⟩,⟨Z2645,(R Z5869 u112 112),Z2645,Z2645⟩,⟨Z3324,(R Z6623 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R Z6807 u94 94),(R u65 Z29 65)⟩,⟨Z940,(R Z4540 u112 112),Z7387,Z940⟩,⟨Z1871,(R Z5312 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2914 49),(R Z6094 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3810,Z6924,(R u65 Z237 65)⟩,⟨(R u88 Z1218 88),(R Z4779 u84 84),(R Z7702 u94 94),(R u88 Z1218 88)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5549,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3073,Z6230,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z450 65),(R Z4122 u84 84),(R (R Z7066 u74 74) u118 118),(R u65 Z450 65)⟩,⟨Z1366,(R Z5098 u112 112),Z1366,Z1366⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z5732 u106 106),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3232 63),Z6470,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z4356 u112 112),(R Z7225 u118 118),(R (R Z720 u74 74) u94 94)⟩,⟨(R Z1521 u22 22),(R Z5219 u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2671,(R Z5960 u74 74),Z2671,Z2671⟩,⟨Z3397,(R (R Z6695 u46 46) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R Z6830 u94 94),(R u65 Z64 65)⟩,⟨Z980,(R Z4634 u112 112),(R Z7574 u46 46),Z980⟩,⟨(R u38 (R u34 Z1930 34) 38),(R Z5447 u106 106),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u113 Z2956 113),(R Z6123 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3848,Z6973,(R u86 Z287 86)⟩,⟨Z1267,(R Z4822 u112 112),(R (R Z7732 u94 94) u118 118),Z1267⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5591 u106 106),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3110,Z6270,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z529 15),Z4180,(R Z7112 u74 74),(R u15 Z529 15)⟩,⟨Z1396,Z5115,Z1396,Z1396⟩,⟨(R u49 Z2542 49),Z5751,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3254 127),(R Z6504 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4406 u112 112),Z7259,(R u79 Z747 79)⟩,⟨(R Z1628 u24 24),(R (R Z5240 u84 84) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2713 49),Z5995,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3465,Z6722,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3704,Z6871,(R u65 Z129 65)⟩,⟨(R u86 Z1051 86),(R Z4694 u112 112),Z7620,(R u86 Z1051 86)⟩,⟨(R u104 Z2063 104),(R Z5504 u112 112),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2992,(R Z6158 u74 74),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z344 79),Z3880,Z7008,(R u79 Z344 79)⟩,⟨Z1296,Z4854,(R Z7814 u46 46),Z1296⟩,⟨Z2340,(R Z5635 u106 106),Z2340,Z2340⟩,⟨(R u63 Z3140 63),Z6314,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4224 u84 84),(R Z7149 u74 74),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u76 Z1430 76),(R Z5141 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2596 49),(R (R Z5839 u106 106) u112 112),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3271 63),(R Z6587 u46 46),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4452,(R Z7289 u46 46),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1773,(R (R Z5261 u84 84) u106 106),Z1773,Z1773⟩,⟨Z2806,Z6028,Z2806,Z2806⟩,⟨Z3524,(R (R Z6744 u46 46) u74 74),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3587,Z6771,(R u1 Z12 1)⟩,⟨(R Z887 u22 22),Z4512,(R Z7341 u118 118),(R Z887 u22 22)⟩,⟨Z1828,(R (R Z5296 u84 84) u106 106),Z1828,Z1828⟩,⟨(R Z2881 u24 24),Z6068,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z194,Z3764,(R Z6900 u74 74),Z194⟩,⟨(R u88 Z1159 88),(R Z4764 u112 112),Z7664,(R u88 Z1159 88)⟩,⟨(R Z2109 u33 33),Z5532,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u63 Z3037 63),Z6202,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4006,(R Z7045 u74 74),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z5065 u84 84),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5704 u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3200 u46 46),Z6428,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z677,Z4322,Z7185,Z677⟩,⟨(R Z1497 u94 94),Z5190,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2655,Z5879,Z2655,Z2655⟩,⟨Z3335,(R Z6659 u46 46),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z6814 u46 46),Z35⟩,⟨Z962,Z4549,(R Z7395 u118 118),Z962⟩,⟨(R u38 Z1880 38),(R Z5427 u112 112),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2926 49),Z6100,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z247,Z3817,(R Z6930 u118 118),Z247⟩,⟨(R u88 Z1228 88),(R Z4783 u84 84),(R Z7709 u94 94),(R u88 Z1228 88)⟩,⟨(R Z2210 u44 44),Z5564,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3093,Z6236,Z3093,Z3093⟩⟩,⟨⟨Z469,Z4136,(R (R Z7080 u74 74) u118 118),Z469⟩,⟨Z1375,Z5102,Z1375,Z1375⟩,⟨(R u113 Z2528 113),(R Z5736 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3237 63),Z6482,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4364,Z7232,(R u15 Z726 15)⟩,⟨(R Z1526 u22 22),(R Z5223 u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2684,Z5966,Z2684,Z2684⟩,⟨Z3417,(R Z6703 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3670,(R Z6836 u94 94),(R u1 Z89 1)⟩,⟨Z990,Z4648,(R Z7579 u94 94),Z990⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z5454,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨Z2966,(R Z6134 u74 74),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z302 15),Z3860,Z6979,(R u15 Z302 15)⟩,⟨Z1283,Z4827,(R Z7791 u46 46),Z1283⟩,⟨(R Z2317 u46 46),Z5600,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u108 Z3114 108),(R Z6280 u46 46),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4194 u84 84),(R Z7117 u74 74),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1403,Z5125,Z1403,Z1403⟩,⟨(R u49 Z2546 49),(R Z5771 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3258 127),(R (R Z6519 u46 46) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4414,Z7264,(R u79 Z751 79)⟩,⟨(R u88 Z1649 88),(R Z5246 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2739 113),Z6000,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,Z6728,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z147,Z3718,(R (R Z6879 u46 46) u118 118),Z147⟩,⟨(R u86 Z1058 86),Z4708,(R (R Z7628 u46 46) u118 118),(R u86 Z1058 86)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z5509,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z3004,(R (R Z6163 u74 74) u118 118),Z3004,Z3004⟩⟩,⟨⟨Z354,Z3884,Z7015,Z354⟩,⟨Z1300,Z4858,(R Z7837 u46 46),Z1300⟩,⟨Z2344,(R Z5648 u112 112),Z2344,Z2344⟩,⟨(R u127 Z3154 127),(R Z6334 u46 46),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,(R Z4234 u84 84),(R Z7160 u74 74),Z618⟩,⟨(R u76 Z1439 76),Z5146,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2607 49),(R Z5844 u106 106),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3291 127),(R Z6594 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4460,Z7294,(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1789 u33 33),(R Z5265 u84 84),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u63 Z2815 63),Z6034,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3540,Z6748,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,(R Z6777 u118 118),(R u65 Z21 65)⟩,⟨(R u86 Z908 86),(R Z4526 u106 106),(R Z7350 u94 94),(R u86 Z908 86)⟩,⟨(R u104 Z1850 104),(R (R Z5303 u84 84) u112 112),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6079,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3771,Z6909,(R u1 Z213 1)⟩,⟨Z1167,(R Z4770 u84 84),(R Z7676 u118 118),Z1167⟩,⟨(R Z2131 u106 106),Z5537,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),Z6212,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4030,(R Z7052 u74 74),(R u1 Z415 1)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5069 u84 84) u112 112),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R Z2477 u44 44) u46 46),Z5711,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3209,(R Z6442 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R Z693 u46 46),Z4340,Z7199,(R Z693 u46 46)⟩,⟨Z1504,(R Z5209 u84 84),Z1504,Z1504⟩,⟨Z2661,Z5890,Z2661,Z2661⟩,⟨Z3355,(R Z6667 u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3637,(R Z6818 u94 94),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z966 u84 84),(R Z4573 u112 112),(R Z7423 u94 94),(R Z966 u84 84)⟩,⟨Z1911,Z5431,Z1911,Z1911⟩,⟨(R u49 Z2932 49),(R Z6106 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z258,Z3828,Z6959,Z258⟩,⟨Z1248,Z4807,(R Z7720 u94 94),Z1248⟩,⟨(R u108 Z2217 108),(R Z5573 u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3097 u44 44),Z6246,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z481 u12 12),Z4146,(R Z7099 u74 74),(R Z481 u12 12)⟩,⟨Z1383,Z5107,Z1383,Z1383⟩,⟨(R u113 Z2532 113),Z5741,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3244 63),(R Z6488 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4372,Z7237,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5229 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2695 u84 84),Z5978,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3452,(R Z6711 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3683,(R Z6852 u46 46),(R u1 Z104 1)⟩,⟨(R Z996 u24 24),(R Z4664 u106 106),(R Z7587 u94 94),(R Z996 u24 24)⟩,⟨(R u104 Z2004 104),(R Z5466 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2977,(R Z6139 u74 74),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z314 15),Z3864,(R Z6986 u94 94),(R u15 Z314 15)⟩,⟨Z1288,(R Z4842 u106 106),Z7795,Z1288⟩,⟨Z2326,Z5605,Z2326,Z2326⟩,⟨Z3124,(R Z6287 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z551 79),(R Z4202 u84 84),(R (R (R Z7124 u46 46) u74 74) u94 94),(R u79 Z551 79)⟩,⟨Z1412,(R Z5131 u106 106),Z1412,Z1412⟩,⟨(R u49 Z2550 49),(R Z5783 u112 112),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3263 127),(R (R Z6528 u94 94) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4424,(R Z7270 u118 118),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5252 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2750 u118 118),(R Z6014 u46 46),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3498,(R Z6732 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3724,(R Z6883 u118 118),(R Z162 u12 12)⟩,⟨(R u86 Z1108 86),(R Z4720 u112 112),(R Z7632 u118 118),(R u86 Z1108 86)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z5519,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨Z3013,Z6170,Z3013,Z3013⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3946 u106 106),Z7026,(R (R Z377 u24 24) u40 40)⟩,⟨Z1304,(R Z4887 u106 106),Z7841,Z1304⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z5659 u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3165 127),Z6346,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4240 u84 84) u112 112),(R (R Z7169 u46 46) u74 74),(R u15 Z634 15)⟩,⟨Z1455,Z5156,Z1455,Z1455⟩,⟨(R u113 Z2622 113),(R (R Z5849 u106 106) u112 112),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3297 127),Z6600,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4472,(R Z7305 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1798,(R (R Z5270 u84 84) u106 106),Z1798,Z1798⟩,⟨(R u127 Z2840 127),Z6039,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3555,(R Z6753 u94 94),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3604,Z6785,(R u65 Z25 65)⟩,⟨Z922,Z4534,(R Z7375 u118 118),Z922⟩,⟨(R u108 (R u104 Z1861 104) 108),(R (R Z5308 u84 84) u112 112),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u88 Z2903 88),(R Z6088 u46 46),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R Z6915 u118 118),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4774 u84 84),(R Z7684 u46 46),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u34 Z2144 34),Z5541,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u127 Z3062 127),Z6223,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4040,(R Z7059 u74 74),(R u1 Z426 1)⟩,⟨Z1356,Z5088,Z1356,Z1356⟩,⟨(R u49 Z2511 49),Z5715,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3226 u94 94),(R Z6452 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z697 u46 46),Z4348,Z7219,(R Z697 u46 46)⟩,⟨Z1512,(R Z5214 u84 84),Z1512,Z1512⟩,⟨Z2667,Z5955,Z2667,Z2667⟩,⟨Z3392,Z6672,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R Z6825 u46 46),(R u1 Z43 1)⟩,⟨Z973,Z4588,(R Z7486 u118 118),Z973⟩,⟨(R Z1919 u102 102),Z5440,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2947 113),(R Z6118 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3832,Z6968,(R u86 Z276 86)⟩,⟨Z1261,Z4812,(R (R (R Z7728 u46 46) u94 94) u118 118),Z1261⟩,⟨(R u108 Z2224 108),Z5584,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3105 108),Z6260,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z485 u12 12),Z4168,(R Z7106 u74 74),(R Z485 u12 12)⟩,⟨Z1392,(R Z5111 u112 112),Z1392,Z1392⟩,⟨(R u113 Z2536 113),(R Z5747 u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3250 127),(R Z6499 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4384,(R Z7245 u94 94),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5234 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2699 u84 84),(R Z5985 u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3458,Z6715,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3697,Z6860,(R u65 Z118 65)⟩,⟨(R Z1044 u22 22),Z4676,Z7604,(R Z1044 u22 22)⟩,⟨(R u104 Z2010 104),(R Z5491 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2986,(R Z6148 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R Z6991 u94 94),(R u79 Z335 79)⟩,⟨Z1292,Z4849,(R Z7806 u118 118),Z1292⟩,⟨Z2330,Z5615,Z2330,Z2330⟩,⟨(R u63 Z3128 63),Z6298,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4209 u84 84),(R (R Z7141 u46 46) u74 74),(R u76 Z599 76)⟩,⟨(R u76 Z1423 76),Z5136,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2576 113),(R (R Z5819 u106 106) u112 112),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3267 63),Z6571,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4438,(R Z7281 u118 118),(R u15 Z762 15)⟩,⟨(R u38 (R u34 Z1730 34) 38),(R Z5256 u84 84),(R u38 (R u34 Z1730 34) 38),(R u38 (R u34 Z1730 34) 38)⟩,⟨Z2764,(R Z6022 u118 118),Z2764,Z2764⟩,⟨Z3510,(R (R Z6737 u74 74) u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3739,(R Z6888 u74 74),(R Z166 u12 12)⟩,⟨Z1141,Z4730,(R (R Z7639 u46 46) u94 94),Z1141⟩,⟨Z2087,Z5524,Z2087,Z2087⟩,⟨(R Z3017 u106 106),Z6184,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u88 Z382 88),Z3990,(R Z7034 u118 118),(R u88 Z382 88)⟩,⟨Z1308,(R Z4899 u112 112),(R (R Z7851 u46 46) u118 118),Z1308⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5668 u112 112),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3182,(R Z6406 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z648 79),(R Z4246 u84 84),Z7173,(R u79 Z648 79)⟩,⟨Z1473,(R (R Z5174 u106 106) u112 112),Z1473,Z1473⟩,⟨(R u113 Z2633 113),(R Z5853 u112 112),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3318,Z6618,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4492,Z7326,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1812,(R Z5275 u84 84),Z1812,Z1812⟩,⟨(R u127 Z2849 127),Z6050,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3561,(R Z6760 u46 46),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,Z6767,(R u1 Z6 1)⟩,⟨Z879,Z4504,(R Z7332 u94 94),Z879⟩,⟨Z1818,(R (R Z5292 u84 84) u106 106),Z1818,Z1818⟩,⟨Z2860,(R Z6060 u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u76 Z182 76),Z3761,(R (R Z6897 u46 46) u74 74),(R u76 Z182 76)⟩,⟨(R Z1154 u24 24),Z4756,(R Z7658 u118 118),(R Z1154 u24 24)⟩,⟨(R Z2105 u33 33),Z5529,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u63 Z3030 63),(R Z6192 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4002,(R Z7041 u74 74),(R u88 Z393 88)⟩,⟨Z1318,(R Z5061 u84 84),Z1318,Z1318⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5691 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3195,Z6416,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z660 79),Z4316,Z7180,(R u79 Z660 79)⟩,⟨(R Z1494 u94 94),(R Z5187 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2647,(R Z5871 u112 112),Z2647,Z2647⟩,⟨Z3325,Z6626,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,Z6809,(R u65 Z30 65)⟩,⟨Z941,Z4544,(R Z7392 u46 46),Z941⟩,⟨(R u38 Z1873 38),Z5419,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2917 49),(R Z6095 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3813,Z6926,(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z4780 u84 84) u112 112),(R (R Z7703 u94 94) u118 118),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2189,Z5550,Z2189,Z2189⟩,⟨Z3082,Z6231,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z452 65),(R Z4124 u84 84),(R Z7067 u74 74),(R u65 Z452 65)⟩,⟨Z1369,Z5099,Z1369,Z1369⟩,⟨(R u113 Z2525 113),(R Z5733 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3233 63),Z6471,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4358,Z7226,(R Z721 u94 94)⟩,⟨(R Z1522 u22 22),(R Z5220 u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2678,Z5962,Z2678,Z2678⟩,⟨Z3399,(R (R Z6696 u46 46) u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R Z6831 u94 94),(R u65 Z67 65)⟩,⟨Z984,(R Z4636 u112 112),Z7575,Z984⟩,⟨(R u38 (R u34 Z1931 34) 38),(R Z5450 u112 112),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u113 Z2958 113),(R Z6124 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3854,Z6974,(R u86 Z290 86)⟩,⟨Z1268,Z4823,Z7773,Z1268⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),Z5596,(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,⟨(R u108 Z3111 108),Z6272,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4184,(R (R Z7114 u46 46) u74 74),(R u15 Z531 15)⟩,⟨Z1398,Z5116,Z1398,Z1398⟩,⟨(R u49 Z2543 49),Z5752,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3255 127),(R Z6510 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4408 u112 112),(R Z7261 u46 46),(R u79 Z748 79)⟩,⟨Z1629,(R (R Z5243 u84 84) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2718 49),Z5996,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3467,Z6723,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,(R Z6872 u118 118),(R u65 Z130 65)⟩,⟨(R u86 Z1052 86),(R Z4696 u112 112),(R Z7621 u118 118),(R u86 Z1052 86)⟩,⟨(R u104 Z2066 104),(R Z5505 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2995,(R Z6159 u74 74),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z346 79),Z3881,Z7010,(R u79 Z346 79)⟩,⟨Z1297,(R Z4855 u112 112),(R Z7815 u118 118),Z1297⟩,⟨Z2341,(R Z5636 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3151 127),Z6318,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4225 u84 84) u106 106),(R (R Z7150 u74 74) u118 118),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u76 Z1432 76),Z5142,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2597 49),(R Z5840 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),(R Z6588 u46 46),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4454 u112 112),(R Z7290 u118 118),(R u79 Z786 79)⟩,⟨(R Z1786 u33 33),(R Z5262 u84 84),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u63 Z2808 63),(R Z6030 u74 74),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3525,(R Z6745 u74 74),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3589,Z6773,(R (R u1 Z18 1) u33 33)⟩,⟨Z888,Z4516,Z7342,Z888⟩,⟨(R u34 Z1834 34),(R (R Z5297 u84 84) u106 106),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6070,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,Z6901,(R u1 Z200 1)⟩,⟨(R u88 Z1161 88),Z4766,(R Z7665 u118 118),(R u88 Z1161 88)⟩,⟨Z2122,Z5534,Z2122,Z2122⟩,⟨(R u127 Z3045 127),Z6203,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4008,(R Z7047 u74 74),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1336 u94 94),(R (R Z5066 u84 84) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5706,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3201 u46 46),(R Z6434 u46 46),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z683,Z4324,(R Z7186 u118 118),Z683⟩,⟨Z1499,Z5191,Z1499,Z1499⟩,⟨Z2656,(R Z5883 u74 74),Z2656,Z2656⟩,⟨Z3341,Z6662,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z6815,(R u1 Z36 1)⟩,⟨Z963,Z4550,Z7396,Z963⟩,⟨(R u38 Z1881 38),Z5428,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u49 Z2927 49),(R Z6102 u74 74),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z249,Z3823,Z6934,Z249⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4802,(R (R Z7710 u94 94) u118 118),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2211 u44 44),(R (R Z5568 u106 106) u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3094 u44 44),Z6242,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z477,Z4140,(R Z7095 u74 74),Z477⟩,⟨Z1376,Z5103,Z1376,Z1376⟩,⟨(R u113 Z2529 113),(R Z5737 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3238 63),Z6483,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4366,(R Z7234 u46 46),(R u15 Z727 15)⟩,⟨Z1553,(R Z5224 u84 84),Z1553,Z1553⟩,⟨Z2685,Z5967,Z2685,Z2685⟩,⟨Z3418,(R Z6704 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3672,(R (R Z6837 u94 94) u118 118),(R u1 Z90 1)⟩,⟨(R Z992 u24 24),(R Z4652 u106 106),(R Z7582 u94 94),(R Z992 u24 24)⟩,⟨Z1977,(R Z5457 u106 106),Z1977,Z1977⟩,⟨Z2968,(R Z6135 u74 74),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z305 15),Z3861,(R Z6980 u118 118),(R u15 Z305 15)⟩,⟨Z1285,(R Z4834 u112 112),(R (R Z7792 u46 46) u118 118),Z1285⟩,⟨(R Z2318 u46 46),(R Z5601 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u108 Z3116 108),Z6282,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4196 u84 84),(R (R Z7119 u74 74) u94 94),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1405,Z5126,Z1405,Z1405⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z5772 u106 106),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3259 127),(R Z6522 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4416,Z7266,(R u79 Z752 79)⟩,⟨(R u88 Z1650 88),(R Z5247 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2743 113),Z6006,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3493,(R Z6729 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z148,Z3719,(R Z6880 u46 46),Z148⟩,⟨Z1075,(R Z4712 u112 112),(R Z7629 u46 46),Z1075⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5510,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z3006,(R (R Z6164 u74 74) u118 118),Z3006,Z3006⟩⟩,⟨⟨Z364,Z3885,(R Z7023 u46 46),Z364⟩,⟨Z1301,(R Z4864 u112 112),(R (R Z7838 u46 46) u118 118),Z1301⟩,⟨Z2345,Z5652,Z2345,Z2345⟩,⟨(R u127 Z3162 127),Z6338,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4236 u84 84),(R (R Z7161 u74 74) u118 118),(R u15 Z619 15)⟩,⟨(R Z1442 u84 84),Z5147,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2609 49),(R Z5845 u106 106),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3292 127),(R Z6595 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4462,Z7295,(R u79 Z792 79)⟩,⟨(R Z1791 u33 33),(R Z5266 u84 84),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u63 Z2826 63),Z6035,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3542,Z6749,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3601,Z6778,(R u65 Z22 65)⟩,⟨(R u86 Z909 86),(R Z4528 u106 106),(R (R Z7351 u94 94) u118 118),(R u86 Z909 86)⟩,⟨(R u104 Z1851 104),(R Z5304 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u88 Z2892 88),Z6080,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z218,Z3773,Z6911,Z218⟩,⟨Z1168,(R Z4771 u84 84),Z7677,Z1168⟩,⟨(R Z2133 u106 106),(R Z5538 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),(R Z6218 u46 46),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4032,(R Z7055 u74 74),(R u1 Z420 1)⟩,⟨Z1341,(R Z5070 u84 84),Z1341,Z1341⟩,⟨(R (R Z2478 u40 40) u46 46),Z5712,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3215,(R Z6444 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R Z694 u46 46),(R Z4342 u106 106),Z7215,(R Z694 u46 46)⟩,⟨Z1506,(R Z5210 u84 84),Z1506,Z1506⟩,⟨Z2664,Z5895,Z2664,Z2664⟩,⟨Z3357,(R Z6668 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z6820,(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R Z4576 u112 112),(R Z7432 u118 118),(R Z967 u84 84)⟩,⟨Z1912,Z5432,Z1912,Z1912⟩,⟨(R u113 Z2940 113),(R Z6107 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u38 Z260 38),Z3829,Z6963,(R u38 Z260 38)⟩,⟨Z1256,(R Z4809 u112 112),(R (R Z7721 u94 94) u118 118),Z1256⟩,⟨(R u108 Z2218 108),(R Z5581 u112 112),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3099,Z6248,Z3099,Z3099⟩⟩,⟨⟨(R Z482 u12 12),Z4148,(R Z7101 u74 74),(R Z482 u12 12)⟩,⟨Z1388,(R Z5108 u106 106),Z1388,Z1388⟩,⟨(R u113 Z2533 113),(R Z5743 u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3247 63),Z6490,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4376,(R Z7240 u94 94),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5231 u84 84) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2696 u84 84),Z5982,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3454,(R Z6712 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,(R Z6854 u118 118),(R u65 Z115 65)⟩,⟨Z1023,(R Z4668 u106 106),(R Z7601 u46 46),Z1023⟩,⟨(R u104 Z2006 104),(R Z5469 u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2978,(R Z6140 u74 74),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R (R Z6988 u46 46) u94 94),(R u15 Z320 15)⟩,⟨Z1289,Z4844,(R Z7796 u118 118),Z1289⟩,⟨Z2327,Z5606,Z2327,Z2327⟩,⟨(R u63 Z3125 63),(R Z6288 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4204 u84 84),(R (R Z7125 u74 74) u94 94),(R u79 Z555 79)⟩,⟨(R Z1418 u12 12),Z5133,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z5784 u112 112),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3264,(R Z6530 u94 94),Z3264,Z3264⟩⟩,⟨⟨Z758,Z4426,Z7271,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5253 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2755,(R Z6015 u46 46),Z2755,Z2755⟩,⟨Z3500,(R Z6733 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3733,(R Z6884 u74 74),(R Z163 u12 12)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4724,(R Z7634 u94 94),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2083,Z5520,Z2083,Z2083⟩,⟨(R Z3014 u106 106),Z6172,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3980,(R Z7031 u46 46),(R (R Z378 u24 24) u40 40)⟩,⟨Z1305,(R Z4888 u106 106),(R Z7842 u118 118),Z1305⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z5660,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3166 127),Z6348,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4242 u84 84),(R (R Z7170 u74 74) u118 118),(R u79 Z645 79)⟩,⟨Z1456,(R Z5168 u112 112),Z1456,Z1456⟩,⟨(R u113 Z2623 113),(R Z5850 u106 106),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3299 127),Z6607,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4476,Z7320,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1800,(R Z5271 u84 84),Z1800,Z1800⟩,⟨(R u127 Z2841 127),Z6040,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3557,Z6755,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R Z6789 u46 46),(R u65 Z26 65)⟩,⟨Z926,Z4536,(R Z7384 u46 46),Z926⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z5309 u84 84) u112 112),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6090,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3795,Z6920,(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4776 u84 84),(R Z7685 u118 118),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u34 Z2145 34),(R Z5544 u106 106),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3063 127),(R Z6226 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4042,(R Z7060 u74 74),(R u65 Z446 65)⟩,⟨Z1362,Z5090,Z1362,Z1362⟩,⟨(R u49 Z2514 49),Z5716,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6460,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z706,Z4350,Z7221,Z706⟩,⟨Z1513,(R (R Z5215 u84 84) u106 106),Z1513,Z1513⟩,⟨Z2668,Z5956,Z2668,Z2668⟩,⟨Z3393,(R Z6690 u46 46),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3645,Z6826,(R u34 (R u1 Z44 1) 34)⟩,⟨Z974,(R Z4624 u106 106),(R Z7488 u118 118),Z974⟩,⟨(R Z1920 u102 102),Z5441,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2952 113),(R Z6119 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3842,(R Z6969 u118 118),(R u86 Z281 86)⟩,⟨Z1262,Z4814,(R (R Z7729 u46 46) u94 94),Z1262⟩,⟨Z2241,Z5585,Z2241,Z2241⟩,⟨(R u108 Z3107 108),Z6262,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z512,Z4172,(R (R Z7107 u74 74) u94 94),Z512⟩,⟨Z1393,Z5112,Z1393,Z1393⟩,⟨(R u113 Z2537 113),(R Z5748 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3251 127),(R Z6500 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4396 u106 106),(R (R Z7246 u94 94) u118 118),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5235 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R Z5986 u94 94),Z2700,Z2700⟩,⟨Z3460,Z6718,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,(R Z6861 u118 118),(R u65 Z126 65)⟩,⟨(R Z1045 u22 22),(R Z4680 u112 112),Z7606,(R Z1045 u22 22)⟩,⟨(R u104 Z2013 104),(R Z5492 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2989,(R (R Z6154 u46 46) u74 74),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z340 79),Z3876,Z7001,(R u79 Z340 79)⟩,⟨Z1293,Z4851,Z7807,Z1293⟩,⟨Z2331,Z5616,Z2331,Z2331⟩,⟨(R u63 Z3136 63),Z6302,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4210 u84 84),(R Z7142 u74 74),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1424,Z5137,Z1424,Z1424⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z5824 u112 112),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨(R u63 Z3268 63),Z6572,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4440,Z7282,(R u15 Z766 15)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5257 u84 84),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u38 Z2765 38),(R Z6023 u118 118),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3515,(R Z6739 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3756,(R Z6889 u74 74),(R Z167 u12 12)⟩,⟨Z1142,Z4732,(R Z7640 u94 94),Z1142⟩,⟨Z2089,(R Z5525 u106 106),Z2089,Z2089⟩,⟨Z3018,Z6186,Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3994,Z7035,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1310,(R Z4900 u112 112),(R Z7852 u118 118),Z1310⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z5670,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3184,(R Z6408 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z656 79),(R Z4248 u84 84),Z7175,(R u79 Z656 79)⟩,⟨Z1490,(R Z5175 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2634 113),(R Z5857 u112 112),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3319,Z6619,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4496,(R Z7328 u46 46),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1813,(R Z5276 u84 84),Z1813,Z1813⟩,⟨(R u127 Z2850 127),Z6052,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3566,Z6761,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35979 ok35979)
